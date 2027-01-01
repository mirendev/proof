package effects_test

import (
	"path/filepath"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"

	"miren.dev/proof/passes/effects"
)

func Test(t *testing.T) {
	analysistest.Run(t, filepath.Join(analysistest.TestData(), "..", "..", "testdata"), effects.Analyzer, "a", "ifc", "cb", "termfx", "stdreq")
}

func TestInfer(t *testing.T) {
	analysistest.Run(t, filepath.Join(analysistest.TestData(), "..", "..", "testdata"), effects.Infer, "inf")
}
