package obligations_test

import (
	"path/filepath"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"

	"miren.dev/proof/passes/obligations"
)

func Test(t *testing.T) {
	analysistest.Run(t, filepath.Join(analysistest.TestData(), "..", "..", "testdata"), obligations.Analyzer, "ob", "fields", "termloop", "vals", "refine", "refineuse", "overflow", "pure", "pureuse", "globals", "globalsmain")
}
