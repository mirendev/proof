package obligations_test

import (
	"fmt"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"

	"miren.dev/proof/passes/internal/prove"
	"miren.dev/proof/passes/obligations"
)

var pkgs = []string{"ob", "fields", "termloop", "vals", "refine", "refineuse", "overflow", "pure", "pureuse", "vacuous", "limits"}

func dir() string { return filepath.Join(analysistest.TestData(), "..", "..", "testdata") }

func Test(t *testing.T) {
	analysistest.Run(t, dir(), obligations.Analyzer, pkgs...)
}

func TestUnneeded(t *testing.T) {
	if err := obligations.Analyzer.Flags.Set("unneeded", "true"); err != nil {
		t.Fatal(err)
	}
	defer obligations.Analyzer.Flags.Set("unneeded", "false")
	analysistest.Run(t, dir(), obligations.Analyzer, "unneeded")
}

// TestCertificates checks every bound and contradiction the prover finds,
// in the test packages and their dependencies, with the certificate checker.
func TestCertificates(t *testing.T) {
	if testing.Short() {
		t.Skip("runs the analyzer again")
	}
	prove.Certify = true
	defer func() { prove.Certify = false }()
	unproved(t, "certified")
	prove.Certs.Lock()
	defer prove.Certs.Unlock()
	t.Logf("%d certificates checked, %d of them contradictions the search missed; %d answers without one", prove.Certs.Checked, prove.Certs.Contradictions, prove.Certs.Uncovered)
	if prove.Certs.Uncovered > 0 {
		t.Errorf("%d answers have no certificate", prove.Certs.Uncovered)
	}
	for i, f := range prove.Certs.Failed {
		if i == 10 {
			t.Errorf("and %d more", len(prove.Certs.Failed)-10)
			break
		}
		t.Error(f)
	}
}

// TestLimits checks that the prover's limits only weaken it: with more cases
// split and more passes over loops, every obligation that proved still
// proves. A limit that made it prove less would mean that dropping facts, or
// giving up on a loop bound, strengthened what it knew.
func TestLimits(t *testing.T) {
	if testing.Short() {
		t.Skip("runs the analyzer four times")
	}
	type limits struct{ split, probes int }
	defer func(l limits) { prove.MaxSplit, prove.MaxProbeRuns = l.split, l.probes }(limits{prove.MaxSplit, prove.MaxProbeRuns})
	var found [][]string
	settings := []limits{{4, 0}, {8, 1}, {prove.MaxSplit, prove.MaxProbeRuns}, {4 * prove.MaxSplit, 3 * prove.MaxProbeRuns}}
	for _, l := range settings {
		prove.MaxSplit, prove.MaxProbeRuns = l.split, l.probes
		found = append(found, unproved(t, l))
		t.Logf("%+v: %d unproved", l, len(found[len(found)-1]))
	}
	for i := 1; i < len(settings); i++ {
		for _, f := range found[i] {
			if _, ok := slices.BinarySearch(found[i-1], f); !ok {
				t.Errorf("with %+v, %s; with %+v, it proves", settings[i], f, settings[i-1])
			}
		}
	}
}

// unproved returns the obligations that don't prove, sorted, without the
// note that names a limit. A postcondition is reported on its first failing
// return only, and that return can change with the limits, so it is keyed by
// its file instead.
func unproved(t *testing.T, l any) []string {
	var out []string
	for _, r := range analysistest.Run(ignore{}, dir(), obligations.Analyzer, pkgs...) {
		if r.Err != nil {
			t.Fatalf("%+v: %v", l, r.Err)
		}
		for _, d := range r.Diagnostics {
			msg, _, _ := strings.Cut(d.Message, " (the prover ")
			if !strings.Contains(msg, "cannot prove") {
				continue
			}
			pos := r.Pass.Fset.Position(d.Pos)
			at := pos.String()
			if strings.Contains(msg, "postcondition") {
				at = pos.Filename
			}
			out = append(out, fmt.Sprintf("%s: %s", at, msg))
		}
	}
	slices.Sort(out)
	return slices.Compact(out)
}

// ignore drops the want comments' mismatches, which hold for the default
// limits only.
type ignore struct{}

func (ignore) Errorf(string, ...any) {}
