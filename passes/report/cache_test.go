package report

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/checker"
	"golang.org/x/tools/go/packages"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/effects"
	"miren.dev/proof/passes/needs"
)

func loadGOPATH(t *testing.T, gopath string, mode packages.LoadMode, patterns ...string) []*packages.Package {
	t.Helper()
	cfg := &packages.Config{
		Mode: mode,
		Dir:  filepath.Join(gopath, "src"),
		Env:  append(os.Environ(), "GOPATH="+gopath, "GO111MODULE=off", "GOPROXY=off"),
	}
	pkgs, err := packages.Load(cfg, patterns...)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatalf("load %v (mode=%v): %v", patterns, mode, err)
	}
	return pkgs
}

func formatReport(r *Report, dir string) string {
	var b strings.Builder
	r.Write(&b, dir)
	return b.String()
}

func TestLoadModeColdAndWarmMatchCollect(t *testing.T) {
	t.Setenv("GOCACHE", t.TempDir())
	testdata, err := filepath.Abs("../testdata")
	if err != nil {
		t.Fatal(err)
	}
	srcDir := filepath.Join(testdata, "src")
	patterns := []string{"a", "ob", "cb", "rec", "refineuse", "needspkg", "lkforeign"}

	// Reference output from checker.Analyze + Collect.
	refPkgs := loadGOPATH(t, testdata, packages.LoadAllSyntax, patterns...)
	g, err := checker.Analyze([]*analysis.Analyzer{contract.Analyzer, effects.Analyzer, needs.Analyzer}, refPkgs, nil)
	if err != nil {
		t.Fatal(err)
	}
	want := formatReport(Collect(g), srcDir)

	// Cold run with LoadMode populates the disk cache.
	r1, hits1, misses1, err := runReport(loadGOPATH(t, testdata, LoadMode, patterns...))
	if err != nil {
		t.Fatalf("cold run: %v", err)
	}
	if hits1 != 0 || misses1 == 0 {
		t.Fatalf("cold run stats: got hits=%d misses=%d, want 0 hits and >0 misses", hits1, misses1)
	}
	if got := formatReport(r1, srcDir); got != want {
		t.Fatalf("cold LoadMode report differed from Collect:\ngot:\n%s\nwant:\n%s", got, want)
	}

	// Warm run with fresh LoadMode load hits the cache for every package.
	r2, hits2, misses2, err := runReport(loadGOPATH(t, testdata, LoadMode, patterns...))
	if err != nil {
		t.Fatalf("warm run: %v", err)
	}
	if misses2 != 0 || hits2 != misses1 {
		t.Fatalf("warm run stats: got hits=%d misses=%d, want hits=%d misses=0", hits2, misses2, misses1)
	}
	if got := formatReport(r2, srcDir); got != want {
		t.Fatalf("warm LoadMode report differed from Collect:\ngot:\n%s\nwant:\n%s", got, want)
	}

	// Promoting a previously dependency-only package ("refine") to a root must
	// compute its root report items on the first root run and hit cache on the second.
	refRefine := loadGOPATH(t, testdata, packages.LoadAllSyntax, "refine")
	gRef, err := checker.Analyze([]*analysis.Analyzer{contract.Analyzer, effects.Analyzer, needs.Analyzer}, refRefine, nil)
	if err != nil {
		t.Fatal(err)
	}
	wantRefine := formatReport(Collect(gRef), srcDir)

	r3, hits3, misses3, err := runReport(loadGOPATH(t, testdata, LoadMode, "refine"))
	if err != nil {
		t.Fatalf("promote refine: %v", err)
	}
	if misses3 != 1 || hits3 == 0 {
		t.Fatalf("promote refine stats: got hits=%d misses=%d, want >0 hits and 1 miss", hits3, misses3)
	}
	if got := formatReport(r3, srcDir); got != wantRefine {
		t.Fatalf("promoted refine report differed:\ngot:\n%s\nwant:\n%s", got, wantRefine)
	}

	_, hits4, misses4, err := runReport(loadGOPATH(t, testdata, LoadMode, "refine"))
	if err != nil {
		t.Fatalf("warm refine: %v", err)
	}
	if misses4 != 0 {
		t.Fatalf("warm refine stats: got hits=%d misses=%d, want 0 misses", hits4, misses4)
	}
}

func TestCacheInvalidationVisibilityTrimAndModes(t *testing.T) {
	gocache := t.TempDir()
	t.Setenv("GOCACHE", gocache)

	gopath := t.TempDir()
	srcDir := filepath.Join(gopath, "src")
	write := func(rel, src string) {
		t.Helper()
		full := filepath.Join(srcDir, rel)
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	write("miren.dev/proof/constrain/c.go", "package constrain\n\nfunc NoPanic() {}\nfunc Trusted(string) {}\nfunc Where[T any](func(T) bool) {}\n")
	write("dep/dep.go", `package dep

import "miren.dev/proof/constrain"

type Bounded int

func _() {
	constrain.Where(func(b Bounded) bool { return 0 <= b && b < 10 })
}

type Box struct{}

func (Box) Method() {
	constrain.NoPanic()
	constrain.Trusted("indirect trusted method")
}

func IndirectExported() {
	constrain.NoPanic()
	constrain.Trusted("indirect exported func")
}

func unexportedTrusted() {
	constrain.NoPanic()
	constrain.Trusted("indirect unexported func")
}

func Safe(x int) int { return x + 1 }
`)
	write("mid/mid.go", `package mid

import (
	"dep"
	"miren.dev/proof/constrain"
)

func DirectTrusted() {
	constrain.NoPanic()
	constrain.Trusted("direct trusted func")
}

func Wrap(x int) int { return dep.Safe(x) }
`)
	write("app/app.go", `package app

import (
	"mid"
	"miren.dev/proof/constrain"
)

func Run(x int) int {
	constrain.NoPanic()
	mid.DirectTrusted()
	return mid.Wrap(x)
}
`)

	// Reference output from checker.Analyze + Collect for two-hop indirect deps.
	refPkgs := loadGOPATH(t, gopath, packages.LoadAllSyntax, "app")
	g, err := checker.Analyze([]*analysis.Analyzer{contract.Analyzer, effects.Analyzer, needs.Analyzer}, refPkgs, nil)
	if err != nil {
		t.Fatal(err)
	}
	want := formatReport(Collect(g), srcDir)

	// Cold run with LoadMode matches Collect, including indirect visibility rules.
	r1, hits1, misses1, err := runReport(loadGOPATH(t, gopath, LoadMode, "app"))
	if err != nil {
		t.Fatalf("cold: %v", err)
	}
	if hits1 != 0 || misses1 == 0 {
		t.Fatalf("cold stats: hits=%d misses=%d", hits1, misses1)
	}
	out1 := formatReport(r1, srcDir)
	if out1 != want {
		t.Fatalf("cold report differed from Collect:\ngot:\n%s\nwant:\n%s", out1, want)
	}
	for _, must := range []string{
		"mid.DirectTrusted",
		"(dep.Box).Method",
		"dep.Bounded: 0 <= b && b < 10",
		"mid.Wrap keeps NoPanic",
	} {
		if !strings.Contains(out1, must) {
			t.Fatalf("report missing %q:\n%s", must, out1)
		}
	}
	for _, mustNot := range []string{"dep.IndirectExported", "dep.unexportedTrusted"} {
		if strings.Contains(out1, mustNot) {
			t.Fatalf("report unexpectedly contained %q:\n%s", mustNot, out1)
		}
	}

	// Warm run: 100% cache hit and identical output.
	r2, hits2, misses2, err := runReport(loadGOPATH(t, gopath, LoadMode, "app"))
	if err != nil {
		t.Fatalf("warm: %v", err)
	}
	if misses2 != 0 || hits2 != misses1 {
		t.Fatalf("warm stats: hits=%d misses=%d, want hits=%d misses=0", hits2, misses2, misses1)
	}
	if got := formatReport(r2, srcDir); got != want {
		t.Fatalf("warm report differed from Collect:\ngot:\n%s\nwant:\n%s", got, want)
	}

	// Editing dep invalidates dep, mid, and app while leaving unchanged deps (constrain) cached.
	write("dep/dep.go", "package dep\n\nfunc Safe(x int) int { panic(\"boom\") }\n")
	r3, hits3, misses3, err := runReport(loadGOPATH(t, gopath, LoadMode, "app"))
	if err != nil {
		t.Fatalf("behavior edit: %v", err)
	}
	if hits3 == 0 || misses3 != 3 {
		t.Fatalf("dep edit stats: hits=%d misses=%d, want >0 hits and 3 misses (dep, mid, app)", hits3, misses3)
	}
	if strings.Contains(formatReport(r3, srcDir), "mid.Wrap keeps NoPanic") {
		t.Fatalf("stale inferred effect survived dep edit:\n%s", formatReport(r3, srcDir))
	}

	// Giving a constrain function a non-empty body must be detected on both cold and warm runs.
	write("miren.dev/proof/constrain/c.go", "package constrain\n\nfunc NoPanic() { _ = 1 }\nfunc Trusted(string) {}\nfunc Where[T any](func(T) bool) {}\n")
	r4, _, _, err := runReport(loadGOPATH(t, gopath, LoadMode, "app"))
	if err != nil {
		t.Fatalf("constrain body cold: %v", err)
	}
	if len(r4.Problems) != 1 || !strings.Contains(r4.Problems[0].Text, "constrain.NoPanic has a body") {
		t.Fatalf("want constrain problem on cold run, got %v", r4.Problems)
	}
	r5, _, misses5, err := runReport(loadGOPATH(t, gopath, LoadMode, "app"))
	if err != nil {
		t.Fatalf("constrain body warm: %v", err)
	}
	if misses5 != 0 || len(r5.Problems) != 1 {
		t.Fatalf("want cached constrain problem with 0 misses, got misses=%d problems=%v", misses5, r5.Problems)
	}

	// Loading with packages.LoadSyntax (missing NeedExportFile) must return the clear mode error.
	_, err = Run(loadGOPATH(t, gopath, packages.LoadSyntax, "app"))
	if err == nil || !strings.Contains(err.Error(), "report.LoadMode") {
		t.Fatalf("LoadSyntax without NeedExportFile: got err=%v, want mode error", err)
	}

	// Corrupting every cache file on disk must degrade cleanly to cache misses.
	cacheRoot := filepath.Join(gocache, "proofreport")
	corrupted := 0
	err = filepath.WalkDir(cacheRoot, func(path string, d os.DirEntry, err error) error {
		if err != nil || d.IsDir() || filepath.Base(path) == "trim" {
			return err
		}
		corrupted++
		return os.WriteFile(path, []byte("corrupt-gob-data"), 0o644)
	})
	if err != nil || corrupted == 0 {
		t.Fatalf("corrupt cache walk: err=%v corrupted=%d", err, corrupted)
	}
	r6, hits6, _, err := runReport(loadGOPATH(t, gopath, LoadMode, "app"))
	if err != nil {
		t.Fatalf("corrupt cache recovery: %v", err)
	}
	if hits6 != 0 || len(r6.Problems) != 1 {
		t.Fatalf("want full rebuild on corrupt cache, got hits=%d problems=%v", hits6, r6.Problems)
	}

	// Cache trimming deletes entries older than 5 days while preserving fresh ones.
	c := openDiskCache()
	if c == nil {
		t.Fatal("openDiskCache returned nil")
	}
	now := time.Now()
	staleKey := strings.Repeat("aa", 32)
	freshKey := strings.Repeat("bb", 32)
	c.put(staleKey, &diskEntry{})
	c.put(freshKey, &diskEntry{})
	stalePath := filepath.Join(c.dir, staleKey[:2], staleKey)
	freshPath := filepath.Join(c.dir, freshKey[:2], freshKey)
	staleTime := now.Add(-6 * 24 * time.Hour)
	if err := os.Chtimes(stalePath, staleTime, staleTime); err != nil {
		t.Fatal(err)
	}
	// Reset trim marker so trim runs immediately.
	_ = os.Remove(filepath.Join(c.dir, "trim"))
	c.trim()
	if _, err := os.Stat(stalePath); !os.IsNotExist(err) {
		t.Fatalf("stale cache entry was not trimmed: err=%v", err)
	}
	if _, err := os.Stat(freshPath); err != nil {
		t.Fatalf("fresh cache entry was unexpectedly trimmed: err=%v", err)
	}

	// GOCACHE=off disables report's disk caching cleanly (load before setting GOCACHE=off,
	// since go list itself requires GOCACHE for -export).
	offPkgs := loadGOPATH(t, gopath, LoadMode, "app")
	t.Setenv("GOCACHE", "off")
	r7, hits7, _, err := runReport(offPkgs)
	if err != nil {
		t.Fatalf("GOCACHE=off: %v", err)
	}
	if hits7 != 0 || len(r7.Problems) != 1 {
		t.Fatalf("GOCACHE=off: got hits=%d problems=%v", hits7, r7.Problems)
	}
}
