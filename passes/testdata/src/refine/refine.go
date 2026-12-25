package refine

import (
	"slices"

	"miren.dev/proof/constrain"
)

// Index names a slot of slots.
type Index int

// Small is narrower than int, so converting to it can change the value.
type Small int8

// Name is a short string.
type Name string

// Other has Index's underlying type and no refinement.
type Other int

func _() {
	constrain.Where(func(i Index) bool { return 0 <= i && i < 4096 })
	constrain.Where(func(s Small) bool { return 0 <= s })
	constrain.Where(func(n Name) bool { return len(n) <= 8 })
}

var slots [4096]int

// Every value of a refined type carries its Where, so these need no Requires.
func At(i Index) int {
	constrain.NoPanic()
	return slots[i]
}

func First(xs []Index) int {
	constrain.NoPanic()
	if len(xs) == 0 {
		return 0
	}
	return slots[xs[0]] // proved: an element carries the Where too
}

type Cursor struct {
	pos Index
}

func (c Cursor) Peek() int {
	constrain.NoPanic()
	return slots[c.pos]
}

func Get(m map[string]Index, k string) int {
	constrain.NoPanic()
	return slots[m[k]] // proved: a missing key gives the zero value, which meets the Where
}

// Without the Where, the same index fails.
func AtOther(o Other) int {
	constrain.NoPanic()
	return slots[o] // want `NoPanic: cannot prove the index is in range`
}

// Making a value of the type has to prove the Where.
func Parse(n int) (Index, bool) {
	if n < 0 || n >= len(slots) {
		return 0, false
	}
	return Index(n), true
}

func Unchecked(n int) Index {
	return Index(n) // want `cannot prove this Index meets its refinement 0 <= i && i < 4096`
}

func FromOther(o Other) Index {
	return Index(o) // want `cannot prove this Index meets its refinement`
}

func Next(i Index) Index {
	if i < 4095 {
		return i + 1
	}
	return i
}

func NextUnchecked(i Index) Index {
	return i + 1 // want `cannot prove this Index meets its refinement`
}

func Negate(i Index) Index {
	return -i // want `cannot prove this Index meets its refinement`
}

func Bump(c *Cursor) {
	c.pos++ // want `cannot prove this Index meets its refinement`
}

func Count(n Index) int {
	s := 0
	for i := Index(0); i < n; i++ { // proved: i < n <= 4095
		s += slots[i]
	}
	return s
}

func Constants(i Index) Index {
	var xs []Index
	xs = append(xs, 4095)
	if i < 5000 { // comparing makes no value
		xs = append(xs, 5000) // want `constant 5000 doesn't meet Index's refinement`
	}
	return xs[0]
}

// A lossy conversion keeps the value when it is in range of the type.
func ToSmall(n int) Small {
	if 0 <= n && n < 100 {
		return Small(n)
	}
	return Small(n) // want `cannot prove this Small meets its refinement 0 <= s`
}

func Shorten(s string) (Name, bool) {
	if len(s) > 8 {
		return "", false
	}
	return Name(s), true
}

func Long() Name {
	return "far too long" // want `constant "far too long" doesn't meet Name's refinement`
}

func Grow(n Name) Name {
	return n + "x" // want `cannot prove this Name meets its refinement len\(n\) <= 8`
}

func Tail(n Name) Name {
	return n[1:] // proved: slicing only shortens it
}

var lens [9]int

func Width(n Name) int {
	constrain.NoPanic()
	return lens[len(n)] // proved: len(n) <= 8
}

// Generic code isn't checked against the Where, except standard library
// generics that only move values.
func inc[N ~int](n N) N { return n + 1 }

func Sorted(xs []Index, i Index) bool {
	slices.Sort(xs)
	return slices.Contains(xs, i)
}

func Generic(i Index) Index {
	return inc(i) // want `inc is generic, and nothing checks that it keeps Index's refinement`
}

func GenericInt(n int) int {
	return inc(n)
}

// Package-level initializers run in the package's init function.
var start = Index(7)

var past Index = 5000 // want `constant 5000 doesn't meet Index's refinement`

// A pointer conversion between *int and *Index has no value to prove, and
// would let either side write what the other reads.
func ViaPointer(n *int) int {
	constrain.Requires(func() bool { return n != nil })
	constrain.NoPanic()
	p := (*Index)(n) // want `converts \*int to \*refine.Index, which would skip Index's refinement`
	return slots[*p]
}

func IntoRefined(c *Cursor) {
	q := (*int)(&c.pos) // want `converts \*refine.Index to \*int, which would skip Index's refinement`
	*q = 99999
}

// Function literals in package-level initializers are checked too.
var parse = func(n int) Index {
	return Index(n) // want `cannot prove this Index meets its refinement`
}
