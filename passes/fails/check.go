package fails

import (
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"miren.dev/proof/passes/contract"
)

// checkFails reports each error fn returns that its Fails clause doesn't
// list.
func (c *checker) checkFails(fn *ssa.Function) {
	allowed := c.declared(fn.Object().(*types.Func))
	done := map[string]bool{}
	c.budget = walkBudget
	report := func(pos token.Pos, msg string) {
		if key := c.pass.Fset.Position(pos).String() + msg; !done[key] {
			done[key] = true
			c.pass.Reportf(pos, "%s", msg)
		}
	}
	for _, s := range c.returns(fn) {
		for _, p := range []token.Pos{s.ret, s.pos, fn.Pos()} {
			if p.IsValid() {
				s.pos = p
				break
			}
		}
		if s.unknown != "" {
			report(s.pos, "constrain.Fails: returns "+s.unknown+"; wrap it in an error that Fails lists")
			continue
		}
		if !slices.ContainsFunc(allowed, func(a source) bool { return a.kind.Same(s.kind) }) {
			report(s.pos, "constrain.Fails: returns "+describe(s)+", which Fails doesn't list")
		}
	}
}

func describe(s source) string {
	if s.via != "" && !(s.via == "fmt.Errorf" && s.kind == errorString) {
		return s.kind.String() + " from " + s.via
	}
	if s.kind == errorString && s.via == "fmt.Errorf" {
		return "an fmt.Errorf error without %w"
	}
	return s.kind.String()
}

// holds describes what an error whose sources are srcs may be.
func holds(srcs []source) string {
	if len(srcs) == 0 {
		return "the error is always nil"
	}
	var names []string
	for _, s := range srcs {
		if d := describe(s); !slices.Contains(names, d) {
			names = append(names, d)
		}
	}
	slices.Sort(names)
	return "the error is only " + strings.Join(names, ", ")
}

// checkTests reports errors.Is, errors.As and == tests in fn that can never
// be true for the errors they test.
func (c *checker) checkTests(fn *ssa.Function) {
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			switch instr := instr.(type) {
			case *ssa.Call:
				c.checkCall(instr.Common())
			case *ssa.BinOp:
				if instr.Op == token.EQL || instr.Op == token.NEQ {
					c.checkCompare(instr)
				}
			}
		}
	}
}

// known lists the sources of the errors v may hold, or false when one of
// them is of unknown kind.
func (c *checker) known(v ssa.Value, pos token.Pos) ([]source, bool) {
	c.budget = walkBudget
	srcs := c.eval(v, map[ssa.Value]bool{}, pos)
	for _, s := range srcs {
		if s.unknown != "" {
			return nil, false
		}
	}
	return srcs, true
}

// sentinelOf returns the kind of a value loaded from an error variable.
func (c *checker) sentinelOf(v ssa.Value) (contract.ErrKind, bool) {
	load, ok := v.(*ssa.UnOp)
	if !ok || load.Op != token.MUL {
		return contract.ErrKind{}, false
	}
	g, ok := load.X.(*ssa.Global)
	if !ok {
		return contract.ErrKind{}, false
	}
	obj, ok := g.Object().(*types.Var)
	if !ok || !contract.IsError(obj.Type()) {
		return contract.ErrKind{}, false
	}
	return c.sentinel(obj), true
}

func (c *checker) checkCall(common *ssa.CallCommon) {
	callee := common.StaticCallee()
	if callee == nil || callee.Parent() != nil {
		return
	}
	obj, ok := callee.Object().(*types.Func)
	if !ok {
		return
	}
	switch obj.FullName() {
	case "errors.Is":
		t, ok := c.sentinelOf(common.Args[1])
		if !ok || t.Wraps {
			return
		}
		srcs, ok := c.known(common.Args[0], common.Pos())
		if !ok || slices.ContainsFunc(srcs, func(s source) bool { return s.kind.Same(t) || s.kind.Wraps }) {
			return
		}
		c.pass.Reportf(common.Pos(), "errors.Is(..., %v) is never true: %s", t, holds(srcs))
	case "errors.As":
		mi, ok := common.Args[1].(*ssa.MakeInterface)
		if !ok {
			return
		}
		ptr, ok := mi.X.Type().Underlying().(*types.Pointer)
		if !ok || types.IsInterface(ptr.Elem()) {
			return
		}
		t, ok := contract.KindOfType(ptr.Elem())
		if !ok {
			return
		}
		srcs, ok := c.known(common.Args[0], common.Pos())
		if !ok || slices.ContainsFunc(srcs, func(s source) bool { return s.kind.Wraps || !s.kind.Var && s.kind.Same(t) }) {
			return
		}
		c.pass.Reportf(common.Pos(), "errors.As(..., %v) is never true: %s", t, holds(srcs))
	}
}

func (c *checker) checkCompare(op *ssa.BinOp) {
	if !contract.IsError(op.X.Type()) || !contract.IsError(op.Y.Type()) {
		return
	}
	t, ok := c.sentinelOf(op.Y)
	other := op.X
	if !ok {
		t, ok = c.sentinelOf(op.X)
		other = op.Y
	}
	if k, isConst := other.(*ssa.Const); !ok || t.Wraps || isConst && k.IsNil() {
		return
	}
	srcs, ok := c.known(other, op.Pos())
	if !ok || slices.ContainsFunc(srcs, func(s source) bool {
		return !s.kind.Wrapped && (s.kind.Same(t) || s.kind.Var && s.kind.Wraps)
	}) {
		return
	}
	verdict := "== is never true"
	if op.Op == token.NEQ {
		verdict = "!= is always true"
	}
	hint := ""
	if slices.ContainsFunc(srcs, func(s source) bool { return s.kind.Same(t) }) {
		hint = "; use errors.Is, which sees through %w"
	}
	c.pass.Reportf(op.Pos(), "this %s for %v: %s%s", verdict, t, holds(srcs), hint)
}
