package release_test

import (
	"path/filepath"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/release"
)

func Test(t *testing.T) {
	analysistest.Run(t, filepath.Join(analysistest.TestData(), "..", "..", "testdata"), release.Analyzer, "releasedep", "releasesrv", "release")
}

// -checked turns the checks on in packages that don't import constrain.
func TestChecked(t *testing.T) {
	contract.Checked = "optin/..."
	t.Cleanup(func() { contract.Checked = "" })
	analysistest.Run(t, filepath.Join(analysistest.TestData(), "..", "..", "testdata"), release.Analyzer, "optin", "optin/sub", "optout")
}

func TestDeferFix(t *testing.T) {
	analysistest.RunWithSuggestedFixes(t, filepath.Join(analysistest.TestData(), "..", "..", "testdata"), release.Analyzer, "releasefix")
}
