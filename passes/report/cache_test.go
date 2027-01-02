package report

import (
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis/checker"
	"golang.org/x/tools/go/packages"
)

func loadTestPkgs(t *testing.T, gopath string, mode packages.LoadMode, patterns ...string) []*packages.Package {
	t.Helper()
	pkgs, err := packages.Load(&packages.Config{
		Mode: mode,
		Dir:  filepath.Join(gopath, "src"),
		Env:  append(os.Environ(), "GOPATH="+gopath, "GO111MODULE=off", "GOPROXY=off"),
	}, patterns...)
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		t.Fatalf("load %v: %v", patterns, err)
	}
	return pkgs
}

func runCompare(t *testing.T, gopath string, want string, patterns ...string) (hits, misses int64) {
	t.Helper()
	r, hits, misses, err := runReport(loadTestPkgs(t, gopath, LoadMode, patterns...))
	if err != nil {
		t.Fatalf("runReport(%v): %v", patterns, err)
	}
	var b strings.Builder
	r.Write(&b, filepath.Join(gopath, "src"))
	if want != "" && b.String() != want {
		t.Fatalf("report(%v) differed:\ngot:\n%s\nwant:\n%s", patterns, b.String(), want)
	}
	return hits, misses
}

func collectExpected(t *testing.T, gopath string, patterns ...string) string {
	t.Helper()
	g, err := checker.Analyze(reportAnalyzers, loadTestPkgs(t, gopath, packages.LoadAllSyntax, patterns...), nil)
	if err != nil {
		t.Fatal(err)
	}
	var b strings.Builder
	Collect(g).Write(&b, filepath.Join(gopath, "src"))
	return b.String()
}

func TestLoadModeColdAndWarmMatchCollect(t *testing.T) {
	t.Setenv("GOCACHE", t.TempDir())
	testdata, err := filepath.Abs("../testdata")
	if err != nil {
		t.Fatal(err)
	}
	patterns := []string{"a", "ob", "cb", "rec", "refineuse", "needspkg", "lkforeign"}
	want := collectExpected(t, testdata, patterns...)

	h1, m1 := runCompare(t, testdata, want, patterns...)
	if h1 != 0 || m1 == 0 {
		t.Fatalf("cold: hits=%d misses=%d", h1, m1)
	}
	if h2, m2 := runCompare(t, testdata, want, patterns...); m2 != 0 || h2 != m1 {
		t.Fatalf("warm: hits=%d misses=%d (want %d/0)", h2, m2, m1)
	}

	// Dependency -> root promotion ("refine"), then root -> dependency reuse ("refineuse").
	wantRefine := collectExpected(t, testdata, "refine")
	if h3, m3 := runCompare(t, testdata, wantRefine, "refine"); m3 != 1 || h3 == 0 {
		t.Fatalf("promote refine: hits=%d misses=%d", h3, m3)
	}
	if _, m4 := runCompare(t, testdata, wantRefine, "refine"); m4 != 0 {
		t.Fatalf("warm refine: misses=%d", m4)
	}
	if _, m5 := runCompare(t, testdata, collectExpected(t, testdata, "refineuse"), "refineuse"); m5 != 0 {
		t.Fatalf("refineuse reusing cached root refine: misses=%d", m5)
	}
}

func TestCacheInvalidationVisibilityTrimAndModes(t *testing.T) {
	gocache, gopath := t.TempDir(), t.TempDir()
	t.Setenv("GOCACHE", gocache)
	write := func(rel, src string) {
		p := filepath.Join(gopath, "src", rel)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	write("miren.dev/proof/constrain/c.go", "package constrain\nfunc NoPanic() {}\nfunc Trusted(string) {}\nfunc Where[T any](func(T) bool) {}\n")
	write("dep/dep.go", "package dep\nimport \"miren.dev/proof/constrain\"\ntype Bounded int\nfunc _() { constrain.Where(func(b Bounded) bool { return 0 <= b && b < 10 }) }\ntype Box struct{}\nfunc (Box) Method() { constrain.NoPanic(); constrain.Trusted(\"m\") }\nfunc Indirect() { constrain.NoPanic(); constrain.Trusted(\"i\") }\nfunc local() { constrain.NoPanic(); constrain.Trusted(\"l\") }\nfunc Safe(x int) int { return x + 1 }\n")
	write("mid/mid.go", "package mid\nimport (\"dep\"; \"miren.dev/proof/constrain\")\nfunc Direct() { constrain.NoPanic(); constrain.Trusted(\"d\") }\nfunc Wrap(x int) int { return dep.Safe(x) }\n")
	write("app/app.go", "package app\nimport (\"mid\"; \"miren.dev/proof/constrain\")\nfunc Run(x int) int { constrain.NoPanic(); mid.Direct(); return mid.Wrap(x) }\n")

	want := collectExpected(t, gopath, "app")
	for _, s := range []string{"mid.Direct", "(dep.Box).Method", "dep.Bounded: 0 <= b && b < 10", "mid.Wrap keeps NoPanic"} {
		if !strings.Contains(want, s) {
			t.Fatalf("expected %q in reference:\n%s", s, want)
		}
	}
	for _, s := range []string{"dep.Indirect", "dep.local"} {
		if strings.Contains(want, s) {
			t.Fatalf("unexpected %q in reference:\n%s", s, want)
		}
	}
	h1, m1 := runCompare(t, gopath, want, "app")
	if h1 != 0 || m1 == 0 {
		t.Fatalf("cold: hits=%d misses=%d", h1, m1)
	}
	if h2, m2 := runCompare(t, gopath, want, "app"); m2 != 0 || h2 != m1 {
		t.Fatalf("warm: hits=%d misses=%d", h2, m2)
	}

	// Promoting dep to root reports dep.local; reusing cached root dep in app keeps dep.local hidden.
	wantDep := collectExpected(t, gopath, "dep")
	if !strings.Contains(wantDep, "dep.local") {
		t.Fatalf("expected dep.local in dep reference:\n%s", wantDep)
	}
	if _, m := runCompare(t, gopath, wantDep, "dep"); m != 1 {
		t.Fatalf("promote dep: misses=%d (want 1)", m)
	}
	if _, m := runCompare(t, gopath, want, "app"); m != 0 {
		t.Fatalf("app reusing cached root dep: misses=%d (want 0)", m)
	}

	// Editing dep invalidates dep, mid, and app while leaving constrain cached.
	write("dep/dep.go", "package dep\nfunc Safe(x int) int { panic(\"boom\") }\n")
	if r3, h3, m3, err := runReport(loadTestPkgs(t, gopath, LoadMode, "app")); err != nil || h3 == 0 || m3 != 3 || len(r3.Inferred) != 0 {
		t.Fatalf("dep edit: err=%v hits=%d misses=%d report=%v", err, h3, m3, r3)
	}

	// Non-empty constrain body detected on both cold and warm runs.
	write("miren.dev/proof/constrain/c.go", "package constrain\nfunc NoPanic() { _ = 1 }\nfunc Trusted(string) {}\nfunc Where[T any](func(T) bool) {}\n")
	if r, _, _, err := runReport(loadTestPkgs(t, gopath, LoadMode, "app")); err != nil || len(r.Problems) != 1 {
		t.Fatalf("constrain cold: err=%v problems=%v", err, r)
	}
	if r, _, m, err := runReport(loadTestPkgs(t, gopath, LoadMode, "app")); err != nil || m != 0 || len(r.Problems) != 1 {
		t.Fatalf("constrain warm: err=%v misses=%d problems=%v", err, m, r)
	}

	// LoadSyntax without NeedExportFile returns the clear mode error; packages with Errors fail cleanly.
	if _, err := Run(loadTestPkgs(t, gopath, packages.LoadSyntax, "app")); err == nil || !strings.Contains(err.Error(), "report.LoadMode") {
		t.Fatalf("LoadSyntax without NeedExportFile: got %v", err)
	}
	if _, err := Run([]*packages.Package{{PkgPath: "broken", Errors: []packages.Error{{Msg: "load failed"}}}}); err == nil {
		t.Fatal("package with Errors and nil Types unexpectedly succeeded")
	}

	// Corrupt cache entries degrade cleanly to misses.
	corrupted := 0
	if err := filepath.WalkDir(filepath.Join(gocache, "proofreport"), func(p string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() && filepath.Base(p) != "trim" {
			corrupted++
			return os.WriteFile(p, []byte("corrupt"), 0o644)
		}
		return err
	}); err != nil || corrupted == 0 {
		t.Fatalf("corrupt setup: err=%v corrupted=%d", err, corrupted)
	}
	if r, h, _, err := runReport(loadTestPkgs(t, gopath, LoadMode, "app")); err != nil || h != 0 || len(r.Problems) != 1 {
		t.Fatalf("corrupt recovery: err=%v hits=%d", err, h)
	}

	// trim deletes entries older than 5 days while preserving fresh ones.
	c := openDiskCache()
	staleKey, freshKey := strings.Repeat("aa", 32), strings.Repeat("bb", 32)
	c.put(staleKey, &diskEntry{})
	c.put(freshKey, &diskEntry{})
	stalePath, freshPath := filepath.Join(c.dir, staleKey[:2], staleKey), filepath.Join(c.dir, freshKey[:2], freshKey)
	old := time.Now().Add(-6 * 24 * time.Hour)
	if err := os.Chtimes(stalePath, old, old); err != nil {
		t.Fatal(err)
	}
	if err := os.Remove(filepath.Join(c.dir, "trim")); err != nil && !os.IsNotExist(err) {
		t.Fatal(err)
	}
	c.trim()
	if _, err := os.Stat(stalePath); !os.IsNotExist(err) {
		t.Fatalf("stale entry not trimmed: %v", err)
	}
	if _, err := os.Stat(freshPath); err != nil {
		t.Fatalf("fresh entry unexpectedly trimmed: %v", err)
	}

	// GOCACHE=off disables disk caching cleanly (load first since go list needs GOCACHE).
	offPkgs := loadTestPkgs(t, gopath, LoadMode, "app")
	t.Setenv("GOCACHE", "off")
	if r, h, _, err := runReport(offPkgs); err != nil || h != 0 || len(r.Problems) != 1 {
		t.Fatalf("GOCACHE=off: err=%v hits=%d", err, h)
	}
}
