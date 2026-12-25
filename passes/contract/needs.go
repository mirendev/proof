package contract

import (
	"go/ast"
	"go/constant"
	"go/types"
	"strings"

	"golang.org/x/tools/go/analysis"
)

// Caps is a set of capabilities, with the bits of constrain.Capability.
type Caps uint8

const (
	Clock Caps = 1 << iota
	Fs
	Net
	Env
	Random
	Proc

	// AllCaps holds every capability.
	AllCaps = Clock | Fs | Net | Env | Random | Proc
	// declaredCaps marks a set that a Needs clause states, which may be
	// empty.
	declaredCaps Caps = 1 << 7
)

// CapNames names each capability, in bit order.
var CapNames = []string{"Clock", "Fs", "Net", "Env", "Random", "Proc"}

func (c Caps) String() string {
	var names []string
	for i, n := range CapNames {
		if c&(1<<i) != 0 {
			names = append(names, n)
		}
	}
	if len(names) == 0 {
		return "nothing"
	}
	return strings.Join(names, "|")
}

// Declared reports whether a Needs clause states the set.
func (c Caps) Declared() bool { return c&declaredCaps != 0 }

// Set returns the capabilities, without the mark of a declaration.
func (c Caps) Set() Caps { return c & AllCaps }

// NeedsOf returns the capabilities that fn may reach by its own Needs or
// the package default, and whether either declares them.
func (r *Result) NeedsOf(fn *types.Func) (Caps, bool) {
	if c := r.Contracts[fn]; c != nil && c.Needs.Declared() {
		return c.Needs.Set(), true
	}
	if fn.Pkg() != nil && r.PackageNeeds.Declared() && fn.Pkg().Path() == r.pkg {
		return r.PackageNeeds.Set(), true
	}
	return 0, false
}

// readNeeds reads constrain.Needs(caps...), whose arguments are constant
// capabilities, and returns them marked as declared.
func readNeeds(pass *analysis.Pass, call *ast.CallExpr) Caps {
	caps := declaredCaps
	if call.Ellipsis.IsValid() {
		pass.Reportf(call.Ellipsis, "constrain.Needs takes constant capabilities, such as constrain.Clock")
		return caps
	}
	for _, arg := range call.Args {
		tv := pass.TypesInfo.Types[arg]
		var v uint64
		ok := tv.Value != nil && tv.Value.Kind() == constant.Int
		if ok {
			v, ok = constant.Uint64Val(tv.Value)
		}
		if !ok || Caps(v)&^AllCaps != 0 {
			pass.Reportf(arg.Pos(), "constrain.Needs takes constant capabilities, such as constrain.Clock")
			continue
		}
		caps |= Caps(v)
	}
	return caps
}
