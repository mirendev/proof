package globals

import "miren.dev/proof/constrain"

type Base struct {
	Base int
	Name string
	Tags []string
}

var bases = [...]Base{
	{Base: 2, Name: "bin", Tags: []string{"b"}},
	{Base: 8, Name: "oct"},
	{Base: 10, Name: "dec"},
	{Base: 16, Name: "hex"},
}

func DefaultBase() Base {
	constrain.Ensures(func(b Base) bool {
		return b.Base == 10 && len(b.Name) == 3
	})
	return bases[2]
}

func WrongDefaultBase() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 11 })
	return bases[2] // want `cannot prove postcondition b.Base == 11`
}

func BinBase() Base {
	constrain.Ensures(func(b Base) bool {
		return b.Base == 2 && len(b.Name) == 3
	})
	return bases[0]
}

func DirectFieldDiv(x int) int {
	constrain.NoPanic()
	return x / bases[2].Base
}

type Inner struct{ X int }
type Outer struct {
	Inner Inner
	Arr   [3]int
}

var (
	outer  = Outer{Inner: Inner{X: 5}, Arr: [3]int{10, 20, 30}}
	nested = [2][2]int{{1, 2}, {3, 4}}
	sparse = [10]int{5: 42}
	empty  = Base{}
	limit  = 42
	msg    = "hello"
	flag   = true
)

func NestedAndOuter() int {
	constrain.Ensures(func(n int) bool { return n == 5 })
	return outer.Inner.X
}

func OuterArr() int {
	constrain.Ensures(func(n int) bool { return n == 30 })
	return outer.Arr[2]
}

func NestedArr() int {
	constrain.Ensures(func(n int) bool { return n == 3 })
	return nested[1][0]
}

func SparseConst() (int, int) {
	constrain.Ensures(func(a, b int) bool { return a == 42 && b == 0 })
	return sparse[5], sparse[0]
}

func EmptyStructLit() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 0 && len(b.Name) == 0 })
	return empty
}

func Scalars() (int, string, bool) {
	constrain.Ensures(func(n int, s string, ok bool) bool {
		return n == 42 && len(s) == 5 && ok
	})
	return limit, msg, flag
}

func StringByte() byte {
	constrain.NoPanic()
	constrain.Ensures(func(b byte) bool { return b == 'e' })
	return msg[1]
}

// Mixed constant and dynamic fields: dynamic field is NOT mistaken for zero.
type Mixed struct {
	Base    int
	Dynamic int
	Inner   Inner
}

func makeInt() int     { return 99 }
func makeInner() Inner { return Inner{X: 7} }

var mixed = Mixed{Base: 10, Dynamic: makeInt(), Inner: makeInner()}

func MixedConstField() int {
	constrain.Ensures(func(n int) bool { return n == 10 })
	return mixed.Base
}

func MixedDynamicField() int {
	constrain.Ensures(func(n int) bool { return n == 0 })
	return mixed.Dynamic // want `cannot prove postcondition n == 0`
}

func MixedDynamicInner() int {
	constrain.Ensures(func(n int) bool { return n == 0 })
	return mixed.Inner.X // want `cannot prove postcondition n == 0`
}

// Soundness: exported globals in a library package can be mutated by importers.
var Bases = [...]Base{
	{Base: 2, Name: "bin"},
	{Base: 8, Name: "oct"},
	{Base: 10, Name: "dec"},
}

func ExportedDefault() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 10 })
	return Bases[2] // want `cannot prove postcondition b.Base == 10`
}

// Soundness: mutated in a function.
var mutated = [...]Base{{Base: 10}}

func Mutate() { mutated[0].Base = 1 }

func MutatedGlobal() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 10 })
	return mutated[0] // want `cannot prove postcondition b.Base == 10`
}

// Soundness: mutated in user init().
var initMut = [...]Base{{Base: 10}}

func init() {
	initMut[0].Base = 0
}

func InitMutGlobal() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 10 })
	return initMut[0] // want `cannot prove postcondition b.Base == 10`
}

// Soundness: mutated in a closure inside a global initializer.
var closureMut = 10
var mutator = func() { closureMut = 0 }

func ClosureMutGlobal() int {
	constrain.Ensures(func(n int) bool { return n == 10 })
	return closureMut // want `cannot prove postcondition n == 10`
}

// Soundness: address escapes via &elem.
var escapedElem = [...]Base{{Base: 10}}

func LeakElem() *Base { return &escapedElem[0] }

func EscapedElemGlobal() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 10 })
	return escapedElem[0] // want `cannot prove postcondition b.Base == 10`
}

// Soundness: address escapes via slice expression.
var escapedSlice = [...]Base{{Base: 10}}

func LeakSlice() []Base { return escapedSlice[:] }

func EscapedSliceGlobal() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 10 })
	return escapedSlice[0] // want `cannot prove postcondition b.Base == 10`
}

// Soundness: pointer receiver method takes address of global.
var ptrMethod = Base{Base: 10}

func (b *Base) Touch() {}

func CallTouch() { ptrMethod.Touch() }

func PtrMethodGlobal() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 10 })
	return ptrMethod // want `cannot prove postcondition b.Base == 10`
}

// Soundness: uninitialized globals have no init store and are not assumed zero.
var uninit Base

func UninitGlobal() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 0 })
	return uninit // want `cannot prove postcondition b.Base == 0`
}
