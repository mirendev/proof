// Command corpus runs proofvet over the modules in modules.txt, the ones that
// popular Go projects depend on most, and compares what it finds with a
// committed baseline.
//
// Without contracts the passes have little to check, so a plain run mainly
// shows that they don't crash and stay quiet. With -probe, every function gets
// the named effects, such as NoPanic, so the prover runs on real code; the
// findings then measure what it can't prove, not bugs.
//
//	go run .                  # normal mode, compared with baseline/normal.txt
//	go run . -probe NoPanic   # probe mode, compared with baseline/probe-NoPanic.txt
//	go run . -update          # rewrite the baseline
//	go run . -only x/sync     # modules whose path contains x/sync
//	go run . -mutate 20       # break 20 proofs per module, compared with baseline/mutate-NoPanic.txt
//
// The corpus can't catch a false proof, which shows up as a missing finding.
// With -mutate it looks for them: it runs the probe, takes functions that
// prove, makes edits that must break a proof, such as indexing one past the
// checked bound or disabling a guard, and checks that each edit, a mutant,
// gets a finding in its function. A mutant that survives is either
// equivalent to the original, as when the code has slack, or a false proof,
// and a person decides which. The baseline lists the survivors.
//
// It exits 1 when a package fails to analyze, such as on a panic, or when the
// findings differ from the baseline.
package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"time"
)

var (
	probe  = flag.String("probe", "", "effects to give every function, such as NoPanic")
	only   = flag.String("only", "", "run only modules whose path contains this")
	update = flag.Bool("update", false, "rewrite the baseline instead of comparing with it")
	mutate = flag.Int("mutate", 0, "break this many proofs per module and check that each is caught")
)

func main() {
	flag.Parse()
	tool, err := build()
	if err != nil {
		fail(err)
	}
	mods, err := modules()
	if err != nil {
		fail(err)
	}
	if *mutate > 0 {
		runMutants(tool, mods)
		return
	}
	var lines []string
	failed := false
	for _, mod := range mods {
		if *only != "" && !strings.Contains(mod, *only) {
			continue
		}
		pkgs, skipped, err := packages(mod)
		if err != nil {
			fail(err)
		}
		start := time.Now()
		r := vet(tool, pkgs)
		fmt.Printf("%-45s %4d pkgs %3d skipped %7.1fs %5d findings %d failures\n", mod, len(pkgs), skipped, time.Since(start).Seconds(), r.total(), len(r.failures))
		for _, f := range r.failures {
			fmt.Printf("    FAILED %s\n", f)
			failed = true
		}
		lines = append(lines, r.lines(mod)...)
	}
	base := filepath.Join("baseline", "normal.txt")
	if *probe != "" {
		base = filepath.Join("baseline", "probe-"+strings.ReplaceAll(*probe, ",", "-")+".txt")
	}
	if compare(base, lines) {
		failed = true
	}
	if failed {
		os.Exit(1)
	}
}

// compare checks lines against the baseline at base, or rewrites it with
// -update, and reports whether they differ.
func compare(base string, lines []string) bool {
	slices.Sort(lines)
	got := strings.Join(lines, "\n") + "\n"
	failed := false
	if *update {
		if *only != "" {
			fail(fmt.Errorf("-update needs every module; drop -only"))
		}
		if err := os.WriteFile(base, []byte(got), 0o644); err != nil {
			fail(err)
		}
		fmt.Printf("wrote %s\n", base)
	} else if want, err := os.ReadFile(base); err != nil {
		fmt.Printf("no baseline %s; run with -update\n", base)
	} else if d := diff(string(want), got, *only); d != "" {
		fmt.Printf("findings differ from %s:\n%s", base, d)
		failed = true
	}
	return failed
}

func fail(err error) {
	fmt.Fprintln(os.Stderr, "corpus:", err)
	os.Exit(2)
}

// build compiles proofvet from the parent module.
func build() (string, error) {
	dir, err := os.MkdirTemp("", "corpus")
	if err != nil {
		return "", err
	}
	tool := filepath.Join(dir, "proofvet")
	cmd := exec.Command("go", "build", "-o", tool, "./cmd/proofvet")
	cmd.Dir = ".."
	cmd.Stdout, cmd.Stderr = os.Stdout, os.Stderr
	return tool, cmd.Run()
}

func modules() ([]string, error) {
	data, err := os.ReadFile("modules.txt")
	if err != nil {
		return nil, err
	}
	var mods []string
	for _, line := range strings.Split(string(data), "\n") {
		if line = strings.TrimSpace(line); line != "" && !strings.HasPrefix(line, "#") {
			mods = append(mods, line)
		}
	}
	return mods, nil
}

// packages lists mod's packages, leaving out those that fail to load with
// their tests, such as examples that need modules outside this graph.
func packages(mod string) (pkgs []string, skipped int, err error) {
	pattern := mod + "/..."
	if mod == "std" {
		pattern = "std"
	}
	out, err := exec.Command("go", "list", "-e", "-test", "-json=ImportPath,ForTest,Standard,Module,Error,DepsErrors", pattern).Output()
	if err != nil {
		return nil, 0, fmt.Errorf("go list %s: %v", pattern, err)
	}
	type pkg struct {
		ImportPath, ForTest string
		Standard            bool
		Module              *struct{ Path string }
		Error               *struct{ Err string }
		DepsErrors          []*struct{ Err string }
	}
	bad := map[string]bool{}
	var all []string
	dec := json.NewDecoder(bytes.NewReader(out))
	for dec.More() {
		var p pkg
		if err := dec.Decode(&p); err != nil {
			return nil, 0, err
		}
		base := p.ImportPath
		if p.ForTest != "" {
			base = p.ForTest
		}
		if p.Error != nil || len(p.DepsErrors) > 0 {
			bad[base] = true
		}
		inMod := p.Standard && mod == "std" || p.Module != nil && p.Module.Path == mod
		if p.ForTest == "" && !strings.HasSuffix(p.ImportPath, ".test") && inMod {
			all = append(all, p.ImportPath)
		}
	}
	for _, p := range all {
		if bad[p] {
			skipped++
		} else {
			pkgs = append(pkgs, p)
		}
	}
	return pkgs, skipped, nil
}

type result struct {
	kinds    map[string]int      // analyzer: message shape, to count
	posns    []string            // where each finding is, as file:line:column
	byPkg    map[string][]string // posns by the package go vet reports them in
	failures []string
}

func (r result) total() int {
	n := 0
	for _, c := range r.kinds {
		n += c
	}
	return n
}

func (r result) lines(mod string) []string {
	var out []string
	for k, n := range r.kinds {
		out = append(out, fmt.Sprintf("%s\t%s\t%d", mod, k, n))
	}
	return out
}

// vet runs proofvet over pkgs with go vet -json, which prints a JSON object of
// findings per package on stdout, holding an error for an analyzer that
// failed. Anything on stderr, such as a panic, is a failure too.
func vet(tool string, pkgs []string, extra ...string) result {
	r := result{kinds: map[string]int{}, byPkg: map[string][]string{}}
	if len(pkgs) == 0 {
		return r
	}
	args := []string{"vet", "-vettool=" + tool, "-json"}
	if *probe != "" {
		args = append(args, "-contract.probe="+*probe)
	}
	args = append(args, extra...)
	cmd := exec.Command("go", append(args, pkgs...)...)
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	runErr := cmd.Run()
	dec := json.NewDecoder(&stdout)
	for dec.More() {
		var found map[string]map[string]json.RawMessage
		if err := dec.Decode(&found); err != nil {
			r.failures = append(r.failures, "bad go vet output: "+err.Error())
			break
		}
		for pkg, analyzers := range found {
			for analyzer, raw := range analyzers {
				var diags []struct{ Message, Posn string }
				if json.Unmarshal(raw, &diags) != nil {
					var e struct{ Error string }
					json.Unmarshal(raw, &e)
					r.failures = append(r.failures, fmt.Sprintf("%s: %s: %s", pkg, analyzer, e.Error))
					continue
				}
				for _, d := range diags {
					r.kinds[analyzer+"\t"+shape(d.Message)]++
					r.posns = append(r.posns, d.Posn)
					r.byPkg[pkg] = append(r.byPkg[pkg], d.Posn)
				}
			}
		}
	}
	// stderr holds "# pkg" lines, each followed by what went wrong there.
	pkg := ""
	sc := bufio.NewScanner(&stderr)
	sc.Buffer(nil, 1<<26)
	reported := map[string]bool{}
	for sc.Scan() {
		line := sc.Text()
		if strings.HasPrefix(line, "# ") {
			pkg = strings.TrimPrefix(line, "# ")
			continue
		}
		if strings.TrimSpace(line) != "" && !reported[pkg] {
			reported[pkg] = true
			r.failures = append(r.failures, fmt.Sprintf("%s: %s", pkg, line))
		}
	}
	if runErr != nil && len(r.failures) == 0 {
		r.failures = append(r.failures, "go vet: "+runErr.Error())
	}
	return r
}

var (
	level = regexp.MustCompile(`\(level -?\d+\)|\d+`)
	name  = regexp.MustCompile(`[\w$/*()\[\].,-]*[.(*\[][\w$/*()\[\].,-]*`)
)

// shape replaces the names and numbers in a finding, so that findings of the
// same kind count together: "calls a.F, which does not promise NoPanic" and
// "calls b.G, ..." are both "calls X, which does not promise NoPanic".
func shape(msg string) string {
	msg = level.ReplaceAllString(msg, "N")
	return name.ReplaceAllStringFunc(msg, func(s string) string {
		if strings.HasSuffix(s, ",") {
			return "X,"
		}
		return "X"
	})
}

// diff lists the lines that differ between two baselines, for the modules
// that ran.
func diff(want, got, only string) string {
	count := func(s string) map[string]string {
		m := map[string]string{}
		for _, line := range strings.Split(strings.TrimSpace(s), "\n") {
			if line == "" {
				continue
			}
			i := strings.LastIndex(line, "\t")
			if only == "" || strings.Contains(strings.SplitN(line, "\t", 2)[0], only) {
				m[line[:i]] = line[i+1:]
			}
		}
		return m
	}
	w, g := count(want), count(got)
	var out []string
	for k, n := range w {
		if g[k] != n {
			out = append(out, fmt.Sprintf("  %s: %s, was %s", k, cmp(g[k]), n))
		}
	}
	for k, n := range g {
		if _, ok := w[k]; !ok {
			out = append(out, fmt.Sprintf("  %s: %s, was 0", k, n))
		}
	}
	slices.Sort(out)
	if len(out) == 0 {
		return ""
	}
	return strings.Join(out, "\n") + "\n"
}

func cmp(n string) string {
	if n == "" {
		return "0"
	}
	return n
}
