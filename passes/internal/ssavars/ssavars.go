// Package ssavars answers questions about local variables in go/ssa, which
// keeps a variable in memory when a closure captures it, as predicates do.
package ssavars

import (
	"go/token"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// LocalVar reports whether a variable's address is only used to load and
// store it, read its fields, and be captured by closures that ignore accepts,
// such as predicates, which never run.
func LocalVar(alloc *ssa.Alloc, ignore func(*ssa.Function) bool) bool {
	for _, r := range *alloc.Referrers() {
		switch r := r.(type) {
		case *ssa.Store:
			if r.Addr != alloc {
				return false
			}
		case *ssa.UnOp:
			if r.Op != token.MUL {
				return false
			}
		case *ssa.DebugRef:
		case *ssa.MakeClosure:
			if !ignore(r.Fn.(*ssa.Function)) {
				return false
			}
		case *ssa.FieldAddr:
			if !readOnly(r) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// readOnly reports whether a field's address is only used to load it.
func readOnly(addr *ssa.FieldAddr) bool {
	for _, r := range *addr.Referrers() {
		switch r := r.(type) {
		case *ssa.UnOp:
			if r.Op != token.MUL {
				return false
			}
		case *ssa.DebugRef:
		case *ssa.FieldAddr:
			if !readOnly(r) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// Frozen returns the value of a local variable that is stored exactly once,
// where it is declared, and only read after that, or nil. Closures may
// capture it if ignore accepts them or they only read it.
func Frozen(alloc *ssa.Alloc, ignore func(*ssa.Function) bool) ssa.Value {
	var store *ssa.Store
	var reads []ssa.Instruction
	for _, r := range *alloc.Referrers() {
		switch r := r.(type) {
		case *ssa.Store:
			if r.Addr != alloc || store != nil {
				return nil
			}
			store = r
			continue
		case *ssa.DebugRef:
			continue
		case *ssa.UnOp:
			if r.Op != token.MUL {
				return nil
			}
		case *ssa.FieldAddr:
			if !readOnly(r) {
				return nil
			}
		case *ssa.MakeClosure:
			if !ignore(r.Fn.(*ssa.Function)) && !capturesToRead(r, alloc) {
				return nil
			}
		default:
			return nil
		}
		reads = append(reads, r)
	}
	if store == nil || store.Block() != alloc.Block() {
		return nil
	}
	for _, r := range reads {
		if !Before(store, r) {
			return nil
		}
	}
	return store.Val
}

// capturesToRead reports whether a closure, and any closure inside it that
// captures the variable again, only reads the variable v.
func capturesToRead(mc *ssa.MakeClosure, v ssa.Value) bool {
	fn := mc.Fn.(*ssa.Function)
	for i, b := range mc.Bindings {
		if b != v {
			continue
		}
		fv := fn.FreeVars[i]
		for _, r := range *fv.Referrers() {
			switch r := r.(type) {
			case *ssa.UnOp:
				if r.Op != token.MUL {
					return false
				}
			case *ssa.DebugRef:
			case *ssa.FieldAddr:
				if !readOnly(r) {
					return false
				}
			case *ssa.MakeClosure:
				if !capturesToRead(r, fv) {
					return false
				}
			default:
				return false
			}
		}
	}
	return true
}

// FrozenFree reports whether a closure's free variable is a variable that
// Frozen accepts, so every read of it in the closure sees one value.
func FrozenFree(fv *ssa.FreeVar, ignore func(*ssa.Function) bool) bool {
	fn := fv.Parent()
	parent := fn.Parent()
	if parent == nil {
		return false
	}
	idx := slices.Index(fn.FreeVars, fv)
	var found ssa.Value
	var made ssa.Instruction
	for _, b := range parent.Blocks {
		for _, instr := range b.Instrs {
			mc, ok := instr.(*ssa.MakeClosure)
			if !ok || mc.Fn != fn {
				continue
			}
			if found != nil {
				return false // made in more than one place
			}
			found, made = mc.Bindings[idx], mc
		}
	}
	switch v := found.(type) {
	case *ssa.Alloc:
		return Frozen(v, ignore) != nil || Settled(v, made, ignore)
	case *ssa.FreeVar:
		return FrozenFree(v, ignore)
	}
	return false
}

// Settled reports whether a local variable holds one value from at on: it is
// only loaded and stored, and captured by closures that ignore accepts or
// that only read it, and no store that can run after at changes it. A store
// of the variable's own value, as returning a named result makes, doesn't.
func Settled(alloc *ssa.Alloc, at ssa.Instruction, ignore func(*ssa.Function) bool) bool {
	var stores []ssa.Instruction
	for _, r := range *alloc.Referrers() {
		switch r := r.(type) {
		case *ssa.Store:
			if r.Addr != alloc {
				return false
			}
			if u, ok := r.Val.(*ssa.UnOp); ok && u.Op == token.MUL && u.X == alloc {
				continue
			}
			stores = append(stores, r)
		case *ssa.DebugRef:
		case *ssa.UnOp:
			if r.Op != token.MUL {
				return false
			}
		case *ssa.FieldAddr:
			if !readOnly(r) {
				return false
			}
		case *ssa.MakeClosure:
			if !ignore(r.Fn.(*ssa.Function)) && !capturesToRead(r, alloc) {
				return false
			}
		default:
			return false
		}
	}
	for _, st := range stores {
		if reaches(at, st) {
			return false
		}
	}
	return true
}

// reaches reports whether y can run after x.
func reaches(x, y ssa.Instruction) bool {
	b := x.Block()
	if y.Block() == b && slices.Index(b.Instrs, x) < slices.Index(b.Instrs, y) {
		return true
	}
	seen := map[*ssa.BasicBlock]bool{}
	work := slices.Clone(b.Succs)
	for len(work) > 0 {
		c := work[len(work)-1]
		work = work[:len(work)-1]
		if seen[c] {
			continue
		}
		seen[c] = true
		if c == y.Block() {
			return true
		}
		work = append(work, c.Succs...)
	}
	return false
}

// Before reports whether x runs before y on every path to y.
func Before(x, y ssa.Instruction) bool {
	if x.Block() != y.Block() {
		return x.Block().Dominates(y.Block())
	}
	for _, instr := range x.Block().Instrs {
		switch instr {
		case x:
			return true
		case y:
			return false
		}
	}
	return false
}
