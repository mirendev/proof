package report

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis/checker"
	"golang.org/x/tools/go/packages"
)

func loadGOPATH(t *testing.T, gopath string, mode packages.LoadMode, patterns ...string) []*packages.Package {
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

func collectRef(t *testing.T, gopath string, patterns ...string) string {
	t.Helper()
	g, err := checker.Analyze(reportAnalyzers, loadGOPATH(t, gopath, packages.LoadAllSyntax, patterns...), nil)
	if err != nil {
		t.Fatal(err)
	}
	var b strings.Builder
	Collect(g).Write(&b, filepath.Join(gopath, "src"))
	return b.String()
}

func mustRun(t *testing.T, gopath string, mode packages.LoadMode, patterns ...string) (*Report, int64, int64, string) {
	t.Helper()
	r, hits, misses, err := runReport(loadGOPATH(t, gopath, mode, patterns...))
	if err != nil {
		t.Fatalf("runReport(%v): %v", patterns, err)
	}
	var b strings.Builder
	r.Write(&b, filepath.Join(gopath, "src"))
	return r, hits, misses, b.String()
}

func TestLoadModeColdAndWarmMatchCollect(t *testing.T) {
	t.Setenv("GOCACHE", t.TempDir())
	testdata, err := filepath.Abs("../testdata")
	if err != nil {
		t.Fatal(err)
	}
	patterns := []string{"a", "ob", "cb", "rec", "refineuse", "needspkg", "lkforeign"}
	want := collectRef(t, testdata, patterns...)

	_, hits1, misses1, got1 := mustRun(t, testdata, LoadMode, patterns...)
	if hits1 != 0 || misses1 == 0 {
		t.Fatalf("cold: hits=%d misses=%d, want 0 hits and >0 misses", hits1, misses1)
	}
	if got1 != want {
		t.Fatalf("cold LoadMode differed from Collect:\ngot:\n%s\nwant:\n%s", got1, want)
	}

	_, hits2, misses2, got2 := mustRun(t, testdata, LoadMode, patterns...)
	if misses2 != 0 || hits2 != misses1 {
		t.Fatalf("warm: hits=%d misses=%d, want hits=%d misses=0", hits2, misses2, misses1)
	}
	if got2 != want {
		t.Fatalf("warm LoadMode differed from Collect:\ngot:\n%s\nwant:\n%s", got2, want)
	}

	// Promoting a dependency-only cached package ("refine") to a root must
	// compute its root items once and hit cache on the next run.
	wantRefine := collectRef(t, testdata, "refine")
	_, hits3, misses3, got3 := mustRun(t, testdata, LoadMode, "refine")
	if misses3 != 1 || hits3 == 0 || got3 != wantRefine {
		t.Fatalf("promote refine: hits=%d misses=%d match=%v", hits3, misses3, got3 == wantRefine)
	}
	if _, _, misses4, _ := mustRun(t, testdata, LoadMode, "refine"); misses4 != 0 {
		t.Fatalf("warm refine: misses=%d, want 0", misses4)
	}
}

func TestCacheInvalidationVisibilityTrimAndModes(t *testing.T) {
	gocache := t.TempDir()
	t.Setenv("GOCACHE", gocache)
	gopath := t.TempDir()
	write := func(rel, src string) {
		t.Helper()
		full := filepath.Join(gopath, "src", rel)
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	write("miren.dev/proof/constrain/c.go", "package constrain\nfunc NoPanic() {}\nfunc Trusted(string) {}\nfunc Where[T any](func(T) bool) {}\n")
	write("dep/dep.go", "package dep\nimport \"miren.dev/proof/constrain\"\ntype Bounded int\nfunc _() { constrain.Where(func(b Bounded) bool { return 0 <= b && b < 10 }) }\ntype Box struct{}\nfunc (Box) Method() { constrain.NoPanic(); constrain.Trusted(\"indirect method\") }\nfunc IndirectExported() { constrain.NoPanic(); constrain.Trusted(\"indirect func\") }\nfunc unexportedTrusted() { constrain.NoPanic(); constrain.Trusted(\"unexported\") }\nfunc Safe(x int) int { return x + 1 }\n")
	write("mid/mid.go", "package mid\nimport (\n\t\"dep\"\n\t\"miren.dev/proof/constrain\"\n)\nfunc DirectTrusted() { constrain.NoPanic(); constrain.Trusted(\"direct func\") }\nfunc Wrap(x int) int { return dep.Safe(x) }\n")
	write("app/app.go", "package app\nimport (\n\t\"mid\"\n\t\"miren.dev/proof/constrain\"\n)\nfunc Run(x int) int { constrain.NoPanic(); mid.DirectTrusted(); return mid.Wrap(x) }\n")

	want := collectRef(t, gopath, "app")
	_, hits1, misses1, out1 := mustRun(t, gopath, LoadMode, "app")
	if hits1 != 0 || misses1 == 0 || out1 != want {
		t.Fatalf("cold: hits=%d misses=%d\ngot:\n%s\nwant:\n%s", hits1, misses1, out1, want)
	}
	for _, s := range []string{"mid.DirectTrusted", "(dep.Box).Method", "dep.Bounded: 0 <= b && b < 10", "mid.Wrap keeps NoPanic"} {
		if !strings.Contains(out1, s) {
			t.Fatalf("missing %q in:\n%s", s, out1)
		}
	}
	for _, s := range []string{"dep.IndirectExported", "dep.unexportedTrusted"} {
		if strings.Contains(out1, s) {
			t.Fatalf("unexpected %q in:\n%s", s, out1)
		}
	}

	_, hits2, misses2, out2 := mustRun(t, gopath, LoadMode, "app")
	if misses2 != 0 || hits2 != misses1 || out2 != want {
		t.Fatalf("warm: hits=%d misses=%d (want %d/0)", hits2, misses2, misses1)
	}

	// Editing dep invalidates dep, mid, and app while leaving constrain cached.
	write("dep/dep.go", "package dep\nfunc Safe(x int) int { panic(\"boom\") }\n")
	_, hits3, misses3, out3 := mustRun(t, gopath, LoadMode, "app")
	if hits3 == 0 || misses3 != 3 || strings.Contains(out3, "mid.Wrap keeps NoPanic") {
		t.Fatalf("dep edit: hits=%d misses=%d\n%s", hits3, misses3, out3)
	}

	// Non-empty constrain body must be caught on both cold and warm runs.
	write("miren.dev/proof/constrain/c.go", "package constrain\nfunc NoPanic() { _ = 1 }\nfunc Trusted(string) {}\nfunc Where[T any](func(T) bool) {}\n")
	r4, _, _, _ := mustRun(t, gopath, LoadMode, "app")
	if len(r4.Problems) != 1 || !strings.Contains(r4.Problems[0].Text, "constrain.NoPanic has a body") {
		t.Fatalf("constrain cold problems: %v", r4.Problems)
	}
	if r5, _, misses5, _ := mustRun(t, gopath, LoadMode, "app"); misses5 != 0 || len(r5.Problems) != 1 {
		t.Fatalf("constrain warm: misses=%d problems=%v", misses5, r5.Problems)
	}

	// LoadSyntax without NeedExportFile must fail with the mode error.
	if _, err := Run(loadGOPATH(t, gopath, packages.LoadSyntax, "app")); err == nil || !strings.Contains(err.Error(), "report.LoadMode") {
		t.Fatalf("LoadSyntax without NeedExportFile: got %v, want mode error", err)
	}

	// Corrupt cache entries must degrade cleanly to cache misses.
	corrupted := 0
	err := filepath.WalkDir(filepath.Join(gocache, "proofreport"), func(p string, d os.DirEntry, err error) error {
		if err != nil || d.IsDir() || filepath.Base(p) == "trim" {
			return err
		}
		corrupted++
		return os.WriteFile(p, []byte("corrupt-gob-data"), 0o644)
	})
	if err != nil || corrupted == 0 {
		t.Fatalf("corrupt walk: err=%v n=%d", err, corrupted)
	}
	if r6, hits6, _, _ := mustRun(t, gopath, LoadMode, "app"); hits6 != 0 || len(r6.Problems) != 1 {
		t.Fatalf("corrupt recovery: hits=%d problems=%v", hits6, r6.Problems)
	}

	// trim deletes entries older than 5 days while preserving fresh ones.
	c := openDiskCache()
	staleKey, freshKey := strings.Repeat("aa", 32), strings.Repeat("bb", 32)
	c.put(staleKey, &diskEntry{})
	c.put(freshKey, &diskEntry{})
	stalePath := filepath.Join(c.dir, staleKey[:2], staleKey)
	freshPath := filepath.Join(c.dir, freshKey[:2], freshKey)
	old := time.Now().Add(-6 * 24 * time.Hour)
	if err := os.Chtimes(stalePath, old, old); err != nil {
		t.Fatal(err)
	}
	_ = os.Remove(filepath.Join(c.dir, "trim"))
	c.trim()
	if _, err := os.Stat(stalePath); !os.IsNotExist(err) {
		t.Fatalf("stale entry not trimmed: %v", err)
	}
	if _, err := os.Stat(freshPath); err != nil {
		t.Fatalf("fresh entry unexpectedly trimmed: %v", err)
	}

	// GOCACHE=off disables disk caching cleanly (load before setting GOCACHE=off,
	// since go list itself requires GOCACHE for -export).
	offPkgs := loadGOPATH(t, gopath, LoadMode, "app")
	t.Setenv("GOCACHE", "off")
	r7, hits7, _, err := runReport(offPkgs)
	if err != nil || hits7 != 0 || len(r7.Problems) != 1 {
		t.Fatalf("GOCACHE=off: err=%v hits=%d problems=%v", err, hits7, r7.Problems)
	}
}
