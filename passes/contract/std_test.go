package contract

import (
	"go/importer"
	"go/token"
	"go/types"
	"strings"
	"testing"
)

// TestStdTable compiles every entry against the real standard library, so a
// misspelled function or parameter fails here instead of dropping a contract.
func TestStdTable(t *testing.T) {
	imp := importer.ForCompiler(token.NewFileSet(), "source", nil)
	sizes := types.SizesFor("gc", "amd64")
	for name, e := range stdTable {
		path, fname, _ := strings.Cut(name, ".")
		if i := strings.LastIndex(name, "."); i >= 0 {
			path, fname = name[:i], name[i+1:]
		}
		pkg, err := imp.Import(path)
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		fn, ok := pkg.Scope().Lookup(fname).(*types.Func)
		if !ok {
			t.Errorf("%s is not a function", name)
			continue
		}
		preds, err := StdEnsures(fn, sizes)
		if err != nil {
			t.Errorf("%s: %v", name, err)
		}
		if len(preds) != len(e.ensures) {
			t.Errorf("%s: compiled %d of %d ensures", name, len(preds), len(e.ensures))
		}
	}
}
