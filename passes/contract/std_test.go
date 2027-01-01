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
		fn := lookup(t, imp, name)
		if fn == nil {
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

// TestStdRequires checks that every Requires entry compiles against a real
// function, which the table gives NoPanic, and counts a method's receiver as
// parameter 0.
func TestStdRequires(t *testing.T) {
	imp := importer.ForCompiler(token.NewFileSet(), "source", nil)
	sizes := types.SizesFor("gc", "amd64")
	for name, srcs := range stdRequires {
		if stdTable[name].effects&NoPanic == 0 {
			t.Errorf("%s: has Requires but no NoPanic to keep", name)
		}
		fn := lookup(t, imp, name)
		if fn == nil {
			continue
		}
		c, err := StdContract(fn, sizes)
		if err != nil || c == nil || len(c.Requires) != len(srcs) {
			t.Errorf("%s: %v, %v", name, c, err)
		}
	}
	u16 := lookup(t, imp, "(encoding/binary.bigEndian).Uint16")
	c, _ := StdContract(u16, sizes)
	if c == nil || len(c.Requires) != 1 {
		t.Fatalf("(encoding/binary.bigEndian).Uint16: got %v", c)
	}
	for _, d := range c.Requires[0].Cases[0].Diffs {
		for _, a := range []Atom{d.X, d.Y} {
			if a.Kind == Len && a.Slot != (Slot{Index: 1}) {
				t.Errorf("(encoding/binary.bigEndian).Uint16: want b as parameter 1, got %+v", a.Slot)
			}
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
	if strings.HasPrefix(name, "(") {
		ptr := strings.HasPrefix(name, "(*")
		trimmed := strings.TrimPrefix(strings.TrimPrefix(name, "(*"), "(")
		recv, method, _ := strings.Cut(trimmed, ").")
		i := strings.LastIndex(recv, ".")
		pkg, err := imp.Import(recv[:i])
		if err != nil {
			t.Fatal(err)
		}
		typ := pkg.Scope().Lookup(recv[i+1:]).Type()
		if ptr {
			typ = types.NewPointer(typ)
		}
		obj, _, _ := types.LookupFieldOrMethod(typ, false, pkg, method)
		fn, _ := obj.(*types.Func)
		if fn == nil {
			t.Errorf("%s is not a method", name)
		}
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

// TestStdIterators checks that every iterator entry names a real function
// whose only result is an iterator: a func taking a yield func that returns
// bool.
func TestStdIterators(t *testing.T) {
	imp := importer.ForCompiler(token.NewFileSet(), "source", nil)
	for name := range stdIterators {
		fn := lookup(t, imp, name)
		if fn == nil {
			continue
		}
		res := fn.Signature().Results()
		if res.Len() != 1 {
			t.Errorf("%s returns %d results", name, res.Len())
			continue
		}
		it, ok := res.At(0).Type().Underlying().(*types.Signature)
		if !ok || it.Params().Len() != 1 || it.Results().Len() != 0 {
			t.Errorf("%s doesn't return an iterator: %v", name, res.At(0).Type())
			continue
		}
		yield, ok := it.Params().At(0).Type().Underlying().(*types.Signature)
		if !ok || yield.Results().Len() != 1 || yield.Results().At(0).Type().String() != "bool" {
			t.Errorf("%s's iterator doesn't take a yield func: %v", name, it)
		}
	}
}
