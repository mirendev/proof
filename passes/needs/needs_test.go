package needs_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/checker"
	"golang.org/x/tools/go/packages"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/needs"
)

func Test(t *testing.T) {
	analysistest.Run(t, filepath.Join(analysistest.TestData(), "..", "..", "testdata"), needs.Analyzer, "needsdep", "needs", "needspkg")
}

// TestPackageDefaultSkipsTestFiles checks that a package-level Needs() in
// func _() does not fire on *_test.go files, while an explicit Needs() on a
// test function still does.
func TestPackageDefaultSkipsTestFiles(t *testing.T) {
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	gomod := "module needstest\n\ngo 1.27.5\n\nrequire miren.dev/proof v0.0.0\n\nreplace miren.dev/proof => " + root + "\n"
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(gomod), 0o666); err != nil {
		t.Fatal(err)
	}
	if sum, err := os.ReadFile(filepath.Join(root, "example", "go.sum")); err == nil {
		_ = os.WriteFile(filepath.Join(dir, "go.sum"), sum, 0o666)
	}
	if err := os.WriteFile(filepath.Join(dir, "p.go"), []byte(`package p

import "miren.dev/proof/constrain"

func _() { constrain.Needs() }

func Pure(x int) int { return x + 1 }
`), 0o666); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "p_test.go"), []byte(`package p

import (
	"testing"
	"time"

	"miren.dev/proof/constrain"
)

var testStart = time.Now()

func TestAllowed(t *testing.T) {
	if time.Since(testStart) < 0 {
		t.Errorf("backwards")
	}
}

func TestExplicit(t *testing.T) {
	constrain.Needs()
	_ = time.Now()
}
`), 0o666); err != nil {
		t.Fatal(err)
	}
	pkgs, err := packages.Load(&packages.Config{Dir: dir, Tests: true, Mode: packages.LoadAllSyntax}, ".")
	if err != nil {
		t.Fatal(err)
	}
	if packages.PrintErrors(pkgs) > 0 {
		t.Fatal("failed to load test package")
	}
	g, err := checker.Analyze([]*analysis.Analyzer{contract.Analyzer, needs.Analyzer}, pkgs, nil)
	if err != nil {
		t.Fatal(err)
	}
	var diags []string
	for act := range g.All() {
		if act.Err != nil {
			t.Fatal(act.Err)
		}
		if act.Analyzer != needs.Analyzer {
			continue
		}
		for _, d := range act.Diagnostics {
			pos := act.Package.Fset.Position(d.Pos)
			diags = append(diags, filepath.Base(pos.Filename)+":"+d.Message)
		}
	}
	if len(diags) != 1 || !strings.Contains(diags[0], "p_test.go:Needs: calls time.Now, which needs Clock") {
		t.Fatalf("got diagnostics %v, want only TestExplicit's time.Now", diags)
	}
}
