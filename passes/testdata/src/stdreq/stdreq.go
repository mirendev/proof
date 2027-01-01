// Package stdreq checks standard library functions whose NoPanic holds only
// under Requires.
package stdreq

import (
	"bytes"
	"encoding/binary"
	"maps"
	"slices"

	"miren.dev/proof/constrain"
)

// A method value's wrapper calls the method for the caller, so the call
// through it can't be checked.
func ReadBound(b []byte) uint16 {
	constrain.NoPanic()
	f := binary.BigEndian.Uint16
	return f(b) // want `calls \(encoding/binary.bigEndian\).Uint16 through a method value`
}

func boundHelper(b []byte) uint16 {
	if len(b) < 2 {
		return 0
	}
	f := binary.BigEndian.Uint16
	return f(b)
}

// A helper's NoPanic, inferred from its body, holds only if it checks.
func peek(b []byte) uint16 { return binary.BigEndian.Uint16(b) }

func checkedPeek(b []byte) uint16 {
	if len(b) < 2 {
		return 0
	}
	return binary.BigEndian.Uint16(b)
}

func Peeks(b []byte) uint16 {
	constrain.NoPanic()
	return checkedPeek(b) + peek(b) // want `NoPanic: calls stdreq.peek, which does not promise NoPanic`
}

func Helpers(b []byte) uint16 {
	constrain.NoPanic()
	return boundHelper(b) // want `NoPanic: calls stdreq.boundHelper, which does not promise NoPanic`
}

// slices.SortFunc keeps NoPanic when cmp does: a closure is checked with
// its caller, and a function value by its own contract or body.
func SortIDs(ids [][32]byte, bs [][]byte) {
	constrain.NoPanic()
	slices.SortFunc(ids, func(a, b [32]byte) int { return bytes.Compare(a[:], b[:]) })
	slices.SortFunc(bs, bytes.Compare)
	slices.SortFunc(bs, byLen)
}

func byLen(a, b []byte) int { return len(a) - len(b) }

func firstByte(a, b []byte) int { return int(a[0]) - int(b[0]) }

func SortPanics(bs [][]byte, xs []int) {
	constrain.NoPanic()
	slices.SortFunc(bs, firstByte) // want `NoPanic: can't show that the function passed to slices.SortFunc promises NoPanic`
	slices.SortFunc(xs, func(a, b int) int {
		if a == b {
			panic("equal") // want `NoPanic`
		}
		return a - b
	})
}

func SortBy(bs [][]byte, less func(a, b []byte) int) {
	constrain.NoPanic()
	slices.SortFunc(bs, less) // want `NoPanic: can't show that the function passed to slices.SortFunc promises NoPanic`
}

// slices.Compact keeps NoPanic unless its elements hold an interface,
// whose == panics on an uncomparable dynamic value.
type withErr struct {
	n   int
	err error
}

func CompactIDs(ids [][32]byte, ns []int) ([][32]byte, []int) {
	constrain.NoPanic()
	return slices.Compact(ids), slices.Compact(ns)
}

func CompactAny(xs []any, ws []withErr, as [][2]any) {
	constrain.NoPanic()
	slices.Compact(xs) // want `NoPanic: slices.Compact compares elements with ==`
	slices.Compact(ws) // want `NoPanic: slices.Compact compares elements with ==`
	slices.Compact(as) // want `NoPanic: slices.Compact compares elements with ==`
}

func CompactParam[E comparable](xs []E) []E {
	constrain.NoPanic()
	return slices.Compact(xs) // want `NoPanic: slices.Compact compares elements with ==`
}

// Contains, Index and Equal compare with == too.
func Finds(ids [][32]byte, id [32]byte, ns, ms []int) bool {
	constrain.NoPanic()
	constrain.NoWrite()
	return slices.Contains(ids, id) && slices.Index(ns, 3) >= 0 && slices.Equal(ns, ms)
}

func FindsAny(xs, ys []any, ws []withErr, w withErr) bool {
	constrain.NoPanic()
	return slices.Contains(xs, 1) && // want `NoPanic: slices.Contains compares elements with ==`
		slices.Index(ws, w) >= 0 && // want `NoPanic: slices.Index compares elements with ==`
		slices.Equal(xs, ys) // want `NoPanic: slices.Equal compares elements with ==`
}

// maps.Equal compares values with ==; its keys are already hashed.
func SameMaps(a, b map[any][32]byte) bool {
	constrain.NoPanic()
	constrain.NoWrite()
	return maps.Equal(a, b)
}

func SameAnyMaps(a, b map[string]any, c, d map[int]withErr) bool {
	constrain.NoPanic()
	return maps.Equal(a, b) && // want `NoPanic: maps.Equal compares elements with ==`
		maps.Equal(c, d) // want `NoPanic: maps.Equal compares elements with ==`
}
