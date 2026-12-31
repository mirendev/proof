package effects

import (
	"go/types"
	"math/bits"

	"golang.org/x/tools/go/ssa"
)

// comparableType reports whether comparing or hashing values of type t cannot
// panic, returning the bitmask of type parameters in params that must also be
// free of interfaces. With nil params, no type parameter is allowed.
func comparableType(t types.Type, params *types.TypeParamList) (uint64, bool) {
	if tp, ok := types.Unalias(t).(*types.TypeParam); ok {
		for i := range min(params.Len(), 64) {
			if params.At(i) == tp {
				return 1 << i, true
			}
		}
		return 0, false
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return 0, u.Info()&types.IsUntyped == 0
	case *types.Pointer, *types.Chan:
		return 0, true
	case *types.Struct:
		var mask uint64
		for f := range u.Fields() {
			m, ok := comparableType(f.Type(), params)
			if !ok {
				return 0, false
			}
			mask |= m
		}
		return mask, true
	case *types.Array:
		return comparableType(u.Elem(), params)
	default:
		return 0, false
	}
}

// hashes reports whether hashing v can't panic, returning any type parameters
// in params that must be free of interfaces.
func hashes(v ssa.Value, params *types.TypeParamList) (uint64, bool) {
	if k, ok := v.(*ssa.Const); ok && k.Value == nil {
		return 0, true
	}
	if mi, ok := v.(*ssa.MakeInterface); ok {
		v = mi.X
	}
	return comparableType(v.Type(), params)
}

// compares reports whether x == y or x != y can't panic. Comparing with nil,
// or with a value of a statically comparable type converted to an interface,
// can't panic because unequal dynamic types aren't compared.
func compares(x, y ssa.Value, params *types.TypeParamList) (uint64, bool) {
	mx, okx := hashes(x, params)
	my, oky := hashes(y, params)
	if okx && mx == 0 || oky && my == 0 {
		return 0, true
	}
	if okx && (!oky || bits.OnesCount64(mx) <= bits.OnesCount64(my)) {
		return mx, true
	}
	return my, oky
}

// comparableArgs reports whether every type argument indexed by need can be
// compared without panicking, returning any type parameters in params that
// must also be free of interfaces.
func comparableArgs(need []int, targs []types.Type, params *types.TypeParamList) (uint64, bool) {
	var mask uint64
	for _, i := range need {
		if i >= len(targs) {
			return 0, false
		}
		m, ok := comparableType(targs[i], params)
		if !ok {
			return 0, false
		}
		mask |= m
	}
	return mask, true
}

// maskToSlice returns the set bit indexes of mask in ascending order.
func maskToSlice(mask uint64) []int {
	if mask == 0 {
		return nil
	}
	out := make([]int, 0, bits.OnesCount64(mask))
	for mask != 0 {
		i := bits.TrailingZeros64(mask)
		out = append(out, i)
		mask &^= 1 << i
	}
	return out
}
