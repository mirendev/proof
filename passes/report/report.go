// Package report lists what the proofs rest on: functions taken as Trusted,
// facts stated with Assume, calls whose effects come from the trusted table of
// standard library packages, NoPanic functions that can recurse, refined
// types, where the code reaches capabilities such as the clock, and the
// assumptions every proof shares. This is
// the part of a program a reviewer has to read, as Rattle prints its axioms.
//
// The report doesn't check proofs; proofvet does. It does check one piece of
// the trusted base itself: that every function in package constrain has an
// empty body, so a contract never runs.
package report

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"io"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis/checker"
	"golang.org/x/tools/go/packages"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/effects"
	"miren.dev/proof/passes/needs"
)

const constrainPath = "miren.dev/proof/constrain"

// LoadMode loads typed syntax for root packages and export data, file lists,
// imports, and module info for dependencies so cached dependencies skip
// parsing and type-checking.
const LoadMode = packages.LoadSyntax | packages.NeedExportFile | packages.NeedModule

// Global lists the assumptions that every proof makes, wherever they are
// used. Each names the pass that relies on it.
var Global = []string{
	"go/types and go/ssa describe the program that the gc compiler builds (all passes)",
	"no unsafe, reflect, cgo, assembly or go:linkname changes what the analyzed code does (all passes)",
	"a slice's length times its element size fits in the address space (obligations)",
	"the standard library packages and functions in the trusted tables have the effects, results and callbacks they list, and the generics they list make no new values of their type arguments (effects, obligations, locks)",
	"data races don't occur; a goroutine's writes are seen only at channel operations and calls (obligations, locks)",
	"the sealed packages in the capability table reach only what it lists, functions written in assembly elsewhere reach nothing, and no code stores a value that carries a capability into another package's variable (needs)",
	"the functions in the release tables hand over values as they list, and whatever stores, captures or is passed a value to release through a func value or interface releases it (release)",
	"the functions in the wait table wait as it lists, and calls through interfaces and func values don't wait (cancel)",
}

// Item is one entry of the report.
type Item struct {
	Pos  token.Position
	Text string
}

type Report struct {
	Trusted      []Item // functions that meet their contracts without proof
	Assumes      []Item // facts stated without proof
	TrustedCalls []Item // calls whose effects come from the trusted table
	Inferred     []Item // calls whose effects were inferred from the callee's body
	StdEnsures   []Item // standard library results and callbacks taken from the trusted tables
	Recursive    []Item // NoPanic functions that can call themselves, so may overflow the stack
	Refinements  []Item // refined types, whose Where nothing checks for values that reflect, unsafe or decoders make
	Foreign      []Item // methods of other packages' interfaces given effects here, trusted for implementations converted elsewhere
	Capabilities []Item // where the packages reach the clock, files, network, environment, randomness or processes through others
	Problems     []Item // checks of the trusted base that failed
}

// Collect builds the report from a graph that ran contract.Analyzer,
// effects.Analyzer and needs.Analyzer over the root packages.
func Collect(g *checker.Graph) *Report {
	var r Report
	for _, act := range g.Roots {
		r.addRoot(act.Package, act.Result)
		if cres, ok := act.Result.(*contract.Result); ok {
			r.addContractExports(act.Package.Fset, cres)
		}
	}
	r.Problems = checkConstrain(rootPackages(g))
	return r.finish()
}

func trustedItem(fset *token.FileSet, fn *types.Func, reason string) Item {
	return Item{fset.Position(fn.Pos()), fmt.Sprintf("%s: %q", fn.FullName(), reason)}
}

func refinementItem(fset *token.FileSet, tn *types.TypeName, pred string) Item {
	return Item{fset.Position(tn.Pos()), tn.Pkg().Path() + "." + tn.Name() + ": " + pred}
}

func (r *Report) addContractExports(fset *token.FileSet, res *contract.Result) {
	// Contracts and Types include every dependency's, read from facts.
	for fn, ct := range res.Contracts {
		if ct.Trusted != "" {
			r.Trusted = append(r.Trusted, trustedItem(fset, fn, ct.Trusted))
		}
	}
	for tn, tc := range res.Types {
		if tc.Where != nil {
			r.Refinements = append(r.Refinements, refinementItem(fset, tn, tc.Where.Pred.Src))
		}
	}
}

func (r *Report) addRoot(pkg *packages.Package, result any) {
	fset := pkg.Fset
	switch res := result.(type) {
	case *contract.Result:
		for m, pos := range res.Foreign {
			r.Foreign = append(r.Foreign, Item{fset.Position(pos), fmt.Sprintf("%s: %v", m.FullName(), res.Contracts[m].Effects)})
		}
		// The first use of each standard library function with Ensures.
		first := map[*types.Func]token.Pos{}
		for id, obj := range pkg.TypesInfo.Uses {
			if fn, ok := obj.(*types.Func); ok && (res.Std[fn.Origin()] != nil || contract.IsStdIterator(fn)) {
				if p, seen := first[fn.Origin()]; !seen || id.Pos() < p {
					first[fn.Origin()] = id.Pos()
				}
			}
		}
		for fn, pos := range first {
			var claims []string
			if contract.IsStdIterator(fn) {
				claims = append(claims, "returns an iterator that only reads and calls yield only during the call")
			}
			if std := res.Std[fn]; std != nil && len(std.Ensures) > 0 {
				var srcs []string
				for _, p := range std.Ensures {
					srcs = append(srcs, p.Src)
				}
				claims = append(claims, "ensures "+strings.Join(srcs, "; "))
			}
			if std := res.Std[fn]; std != nil && len(std.Requires) > 0 {
				var srcs []string
				for _, p := range std.Requires {
					srcs = append(srcs, p.Src)
				}
				claims = append(claims, "keeps NoPanic only when "+strings.Join(srcs, "; "))
			}
			sig := fn.Type().(*types.Signature)
			for i := range sig.Params().Len() {
				k := i
				if sig.Recv() != nil {
					k++
				}
				if std := res.Std[fn]; std != nil && std.Funcs[k]&contract.Scoped != 0 {
					claims = append(claims, "calls "+sig.Params().At(i).Name()+" only during the call")
				}
			}
			r.StdEnsures = append(r.StdEnsures, Item{fset.Position(pos), fn.FullName() + " " + strings.Join(claims, ", and ")})
		}
		for call, a := range res.Assumes {
			r.Assumes = append(r.Assumes, Item{fset.Position(call.Pos()), a.Pred.Src})
		}
	case *needs.Result:
		for _, site := range res.Sites {
			r.Capabilities = append(r.Capabilities, Item{fset.Position(site.Pos), site.String()})
		}
	case *effects.Result:
		for _, tc := range res.TrustedCalls {
			r.TrustedCalls = append(r.TrustedCalls, Item{fset.Position(tc.Pos), fmt.Sprintf("%s is taken to be %s", tc.Callee, tc.Effects)})
		}
		for _, ic := range res.InferredCalls {
			r.Inferred = append(r.Inferred, Item{fset.Position(ic.Pos), fmt.Sprintf("%s keeps %s by its body, not a contract", ic.Callee, ic.Effects)})
		}
		for _, rc := range res.Recursive {
			text := rc.Fn.FullName() + " can call itself"
			if len(rc.Via) > 0 {
				var names []string
				for _, f := range rc.Via {
					names = append(names, f.FullName())
				}
				text += " through " + strings.Join(names, ", ")
			}
			r.Recursive = append(r.Recursive, Item{fset.Position(rc.Pos), text})
		}
	}
}

func (r *Report) sections() []*[]Item {
	return []*[]Item{
		&r.Trusted, &r.Assumes, &r.TrustedCalls, &r.Inferred,
		&r.StdEnsures, &r.Recursive, &r.Refinements, &r.Foreign,
		&r.Capabilities, &r.Problems,
	}
}

func (r *Report) merge(o *Report) {
	dst, src := r.sections(), o.sections()
	for i := range dst {
		*dst[i] = append(*dst[i], *src[i]...)
	}
}

func (r *Report) finish() *Report {
	for _, items := range r.sections() {
		slices.SortFunc(*items, compareItems)
	}
	eq := func(a, b Item) bool { return compareItems(a, b) == 0 }
	r.Trusted = slices.CompactFunc(r.Trusted, eq)
	r.Refinements = slices.CompactFunc(r.Refinements, eq)
	return r
}

func compareItems(a, b Item) int {
	return cmp.Or(
		cmp.Compare(a.Pos.Filename, b.Pos.Filename),
		cmp.Compare(a.Pos.Line, b.Pos.Line),
		cmp.Compare(a.Pos.Column, b.Pos.Column),
		cmp.Compare(a.Text, b.Text),
	)
}

func rootPackages(g *checker.Graph) []*packages.Package {
	var pkgs []*packages.Package
	for _, act := range g.Roots {
		if !slices.Contains(pkgs, act.Package) {
			pkgs = append(pkgs, act.Package)
		}
	}
	return pkgs
}

// checkConstrain reports any function in package constrain, among the roots
// and their dependencies, whose body does anything.
func checkConstrain(roots []*packages.Package) []Item {
	var problems []Item
	packages.Visit(roots, nil, func(p *packages.Package) {
		if p.PkgPath == constrainPath {
			problems = append(problems, checkConstrainFiles(p.Fset, p.Syntax)...)
		}
	})
	return problems
}

func checkConstrainFiles(fset *token.FileSet, files []*ast.File) []Item {
	var problems []Item
	for _, f := range files {
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil && len(fd.Body.List) > 0 {
				problems = append(problems, Item{fset.Position(fd.Pos()), fmt.Sprintf("constrain.%s has a body, so its contracts run", fd.Name.Name)})
			}
		}
	}
	return problems
}

// Write prints the report, with file names relative to dir when possible.
func (r *Report) Write(w io.Writer, dir string) {
	where := func(p token.Position) string {
		if rel, err := filepath.Rel(dir, p.Filename); err == nil && !strings.HasPrefix(rel, "..") {
			p.Filename = rel
		}
		return p.String()
	}
	section := func(title, none string, items []Item) {
		fmt.Fprintf(w, "%s (%d)\n", title, len(items))
		if len(items) == 0 {
			fmt.Fprintf(w, "  %s\n", none)
		}
		for _, it := range items {
			fmt.Fprintf(w, "  %s: %s\n", where(it.Pos), it.Text)
		}
		fmt.Fprintln(w)
	}
	if len(r.Problems) > 0 {
		section("Problems with the trusted base", "", r.Problems)
	}
	section("Trusted functions", "none", r.Trusted)
	section("Assumptions in function bodies", "none", r.Assumes)
	section("Calls trusted for their effects", "none", r.TrustedCalls)
	section("Calls relying on inferred effects", "none", r.Inferred)
	section("Standard library contracts trusted", "none", r.StdEnsures)
	section("NoPanic functions that can recurse, which NoPanic doesn't protect from stack overflow", "none", r.Recursive)
	section("Refined types, whose Where nothing checks for values that reflect, unsafe or decoders such as encoding/json make", "none", r.Refinements)
	section("Methods of other packages' interfaces given effects here, trusted for the implementations other packages convert to them", "none", r.Foreign)
	section("Capabilities reached through other packages, which Needs bounds", "none", r.Capabilities)
	fmt.Fprintf(w, "Every proof also assumes (%d)\n", len(Global))
	for _, g := range Global {
		fmt.Fprintf(w, "  %s\n", g)
	}
}
