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

// TestStdScoped checks that every Scoped entry names a func parameter of a
// real function, and counts a method's receiver as parameter 0.
func TestStdScoped(t *testing.T) {
	imp := importer.ForCompiler(token.NewFileSet(), "source", nil)
	sizes := types.SizesFor("gc", "amd64")
	for name := range stdScoped {
		fn := lookup(t, imp, name)
		if fn == nil {
			continue
		}
		c, err := StdContract(fn, sizes)
		if err != nil || c == nil || len(c.Funcs) != len(stdScoped[name]) {
			t.Errorf("%s: %v, %v", name, c, err)
		}
	}
	once := lookup(t, imp, "(*sync.Once).Do")
	if c, _ := StdContract(once, sizes); c == nil || c.Funcs[1] != Scoped {
		t.Errorf("(*sync.Once).Do: want f as parameter 1, got %v", c)
	}
}

// lookup finds a function or method by its FullName.
func lookup(t *testing.T, imp types.Importer, name string) *types.Func {
	if strings.HasPrefix(name, "(*") {
		recv, method, _ := strings.Cut(strings.TrimPrefix(name, "(*"), ").")
		i := strings.LastIndex(recv, ".")
		pkg, err := imp.Import(recv[:i])
		if err != nil {
			t.Fatal(err)
		}
		obj, _, _ := types.LookupFieldOrMethod(types.NewPointer(pkg.Scope().Lookup(recv[i+1:]).Type()), false, pkg, method)
		fn, _ := obj.(*types.Func)
		return fn
	}
	i := strings.LastIndex(name, ".")
	pkg, err := imp.Import(name[:i])
	if err != nil {
		t.Fatal(err)
	}
	fn, ok := pkg.Scope().Lookup(name[i+1:]).(*types.Func)
	if !ok {
		t.Errorf("%s is not a function", name)
	}
	return fn
}
