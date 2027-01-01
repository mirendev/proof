package report_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/checker"
	"golang.org/x/tools/go/packages"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/effects"
	"miren.dev/proof/passes/needs"
	"miren.dev/proof/passes/report"
)

// run loads packages from a GOPATH-style tree and returns the report text.
func run(t *testing.T, gopath string, patterns ...string) (*report.Report, string) {
	t.Helper()
	cfg := &packages.Config{
		Mode: packages.LoadAllSyntax,
		Dir:  filepath.Join(gopath, "src"),
		Env:  append(os.Environ(), "GOPATH="+gopath, "GO111MODULE=off", "GOPROXY=off"),
	}
	pkgs, err := packages.Load(cfg, patterns...)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatalf("load: %v", err)
	}
	g, err := checker.Analyze([]*analysis.Analyzer{contract.Analyzer, effects.Analyzer, needs.Analyzer}, pkgs, nil)
	if err != nil {
		t.Fatal(err)
	}
	r := report.Collect(g)
	var b strings.Builder
	r.Write(&b, filepath.Join(gopath, "src"))
	return r, b.String()
}

func TestReport(t *testing.T) {
	testdata, _ := filepath.Abs("../testdata")
	r, out := run(t, testdata, "a", "ob", "cb")
	want := []string{
		"Trusted functions (2)\n",
		`a/a.go:68:6: a.Escape: "reviewed: the send never waits because c is buffered"`,
		`ob/ob.go:`, `ob.Trusted: "callers check i"`,
		"Assumptions in function bodies (3)\n",
		"0 <= n && n < len(xs)",
		"Calls trusted for their effects (23)\n",
		"(encoding/binary.bigEndian).Uint16 is taken to be NoPanic\n",
		"the iterator from maps.All is taken to be NoBlock|NoWrite",
		"strings.LastIndex is taken to be NoPanic\n",
		"Calls relying on inferred effects (30)\n",
		"strings.HasPrefix keeps NoPanic|NoWrite by its body",
		"a/a.go:23:21: strings.ToUpper keeps NoBlock by its body, not a contract",
		"b.Id keeps NoWrite by its body",
		"b.Eq keeps NoPanic by its body",
		"Standard library contracts trusted (19)\n",
		"errors.New ensures res != nil",
		"(encoding/binary.bigEndian).AppendUint64 ensures len(res) == len(b)+8",
		"(encoding/binary.bigEndian).Uint16 keeps NoPanic only when len(b) >= 2\n",
		"maps.All returns an iterator that only reads and calls yield only during the call",
		"strings.LastIndex ensures res == -1 || 0 <= res && res <= len(s); res == -1 || len(substr) == 0 || res < len(s)",
		"strings.HasPrefix ensures !res || len(prefix) <= len(s)",
		"slices.Index ensures",
		"sort.Slice calls less only during the call",
	}
	for _, w := range want {
		if !strings.Contains(out, w) {
			t.Errorf("report lacks %q:\n%s", w, out)
		}
	}
	if len(r.Problems) != 0 || strings.Contains(out, "Problems") {
		t.Errorf("unexpected problems:\n%s", out)
	}
}

func TestRecursive(t *testing.T) {
	testdata, _ := filepath.Abs("../testdata")
	r, out := run(t, testdata, "rec")
	want := []string{
		"rec/rec.go:8:6: rec.Decode can call itself",
		"rec/rec.go:17:6: rec.Even can call itself through rec.Odd",
		"rec/rec.go:24:6: rec.Odd can call itself through rec.Even",
		"rec/rec.go:34:16: (*rec.node).Depth can call itself",
	}
	var got []string
	for _, it := range r.Recursive {
		got = append(got, strings.TrimPrefix(it.Pos.String(), filepath.Join(testdata, "src")+"/")+": "+it.Text)
	}
	if strings.Join(got, "\n") != strings.Join(want, "\n") {
		t.Errorf("recursive functions:\n%s\nwant:\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
	if !strings.Contains(out, "NoPanic functions that can recurse, which NoPanic doesn't protect from stack overflow (4)\n") {
		t.Errorf("report lacks the section:\n%s", out)
	}
}

// A refinement holds only for values that checked code makes, so the report
// lists each refined type, dependencies' included.
func TestRefinements(t *testing.T) {
	testdata, _ := filepath.Abs("../testdata")
	_, out := run(t, testdata, "refineuse")
	for _, w := range []string{
		"Refined types, whose Where nothing checks for values that reflect, unsafe or decoders such as encoding/json make (3)\n",
		"refine/refine.go:10:6: refine.Index: 0 <= i && i < 4096\n",
		"refine.Name: len(n) <= 8\n",
	} {
		if !strings.Contains(out, w) {
			t.Errorf("report lacks %q:\n%s", w, out)
		}
	}
}

// A Method rule on another package's interface is trusted for the
// implementations other packages convert to it, so the report lists it.
func TestForeignMethods(t *testing.T) {
	testdata, _ := filepath.Abs("../testdata")
	_, out := run(t, testdata, "lkforeign")
	want := `Methods of other packages' interfaces given effects here, trusted for the implementations other packages convert to them (1)
  lkforeign/lkforeign.go:20:19: (io.Writer).Write: NoLock
`
	if !strings.Contains(out, want) {
		t.Errorf("report lacks\n%s\nin:\n%s", want, out)
	}
}

// The report lists where a package reaches a capability through another,
// and only there: needspkg.Elapsed reaches the clock through its own start,
// which holds a time rather than the clock.
func TestCapabilities(t *testing.T) {
	testdata, _ := filepath.Abs("../testdata")
	_, out := run(t, testdata, "needspkg")
	want := `Capabilities reached through other packages, which Needs bounds (3)
  needspkg/needspkg.go:14:21: needspkg.init calls time.Now, which needs Clock
  needspkg/needspkg.go:19:19: needspkg.Elapsed calls time.Since, which needs Clock
  needspkg/needspkg.go:26:17: needspkg.Real calls time.Now, which needs Clock
`
	if !strings.Contains(out, want) {
		t.Errorf("report lacks\n%s\nin:\n%s", want, out)
	}
}

func TestConstrainMustBeEmpty(t *testing.T) {
	gopath := t.TempDir()
	write := func(path, src string) {
		path = filepath.Join(gopath, "src", path)
		os.MkdirAll(filepath.Dir(path), 0o755)
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write("miren.dev/proof/constrain/c.go", "package constrain\n\nfunc Requires(f func() bool) { _ = f() }\n\nfunc NoBlock() {}\n")
	write("p/p.go", "package p\n\nimport \"miren.dev/proof/constrain\"\n\nfunc F() { constrain.NoBlock() }\n")
	r, out := run(t, gopath, "p")
	if len(r.Problems) != 1 || !strings.Contains(out, "constrain.Requires has a body, so its contracts run") {
		t.Errorf("want one problem for Requires:\n%s", out)
	}
}

func TestRunMatchesCollect(t *testing.T) {
	testdata, _ := filepath.Abs("../testdata")
	srcDir := filepath.Join(testdata, "src")
	load := func(patterns ...string) []*packages.Package {
		t.Helper()
		cfg := &packages.Config{
			Mode: packages.LoadAllSyntax,
			Dir:  srcDir,
			Env:  append(os.Environ(), "GOPATH="+testdata, "GO111MODULE=off", "GOPROXY=off"),
		}
		pkgs, err := packages.Load(cfg, patterns...)
		if err != nil || packages.PrintErrors(pkgs) > 0 {
			t.Fatalf("load %v: %v", patterns, err)
		}
		return pkgs
	}
	patterns := []string{"a", "ob", "cb", "rec", "refineuse", "needspkg"}
	_, want := run(t, testdata, patterns...)
	r, err := report.Run(load(patterns...))
	if err != nil {
		t.Fatalf("Run(%v): %v", patterns, err)
	}
	var got strings.Builder
	r.Write(&got, srcDir)
	if got.String() != want {
		t.Errorf("Run(%v) differed from Collect:\ngot:\n%s\nwant:\n%s", patterns, got.String(), want)
	}

	// Verify constrain body check still fires when Run releases Syntax.
	gopath := t.TempDir()
	write := func(path, src string) {
		path = filepath.Join(gopath, "src", path)
		os.MkdirAll(filepath.Dir(path), 0o755)
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write("miren.dev/proof/constrain/c.go", "package constrain\n\nfunc Requires(f func() bool) { _ = f() }\n\nfunc NoBlock() {}\n")
	write("p/p.go", "package p\n\nimport \"miren.dev/proof/constrain\"\n\nfunc F() { constrain.NoBlock() }\n")
	pkgs, err := packages.Load(&packages.Config{
		Mode: packages.LoadAllSyntax,
		Dir:  filepath.Join(gopath, "src"),
		Env:  append(os.Environ(), "GOPATH="+gopath, "GO111MODULE=off", "GOPROXY=off"),
	}, "p")
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatalf("load p: %v", err)
	}
	r, err = report.Run(pkgs)
	if err != nil {
		t.Fatalf("Run(p): %v", err)
	}
	if len(r.Problems) != 1 || !strings.Contains(r.Problems[0].Text, "constrain.Requires has a body") {
		t.Errorf("want one problem for Requires, got %v", r.Problems)
	}
}
