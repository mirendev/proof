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

var defaultBase = bases[2]

func DefaultBase() Base {
	constrain.Ensures(func(b Base) bool {
		return b.Base == 10 && len(b.Name) == 3 && len(b.Tags) == 0 && b.Tags == nil
	})
	return bases[2]
}

func WrongDefaultBase() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 11 })
	return bases[2] // want `cannot prove postcondition b.Base == 11`
}

func BinBase() Base {
	constrain.Ensures(func(b Base) bool {
		return b.Base == 2 && len(b.Tags) == 1 && b.Tags != nil
	})
	return bases[0]
}

// A copy of Base copies the Tags slice header (so len/nil stay immutable), but
// callers could mutate Tags[0], so element contents of nested slices are not
// assumed immutable.
func BinBaseTagElem() string {
	constrain.Ensures(func(s string) bool { return len(s) == 1 })
	return bases[0].Tags[0] // want `cannot prove postcondition len\(s\) == 1`
}

func FromCopiedGlobal() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 10 && len(b.Name) == 3 })
	return defaultBase
}

func DirectFieldDiv(x int) int {
	constrain.NoPanic()
	return x / bases[2].Base
}

func DynamicBase(i int) Base {
	constrain.Requires(func() bool { return 0 <= i && i < len(bases) })
	constrain.Ensures(func(b Base) bool { return 2 <= b.Base && b.Base <= 16 && len(b.Name) == 3 })
	return bases[i]
}

func DynamicBaseTooTight(i int) Base {
	constrain.Requires(func() bool { return 0 <= i && i < len(bases) })
	constrain.Ensures(func(b Base) bool { return b.Base >= 8 })
	return bases[i] // want `cannot prove postcondition b.Base >= 8`
}

func DynamicBaseNoPanic(x int, i int) byte {
	constrain.Requires(func() bool { return 0 <= i && i < len(bases) })
	constrain.NoPanic()
	_ = x / bases[i].Base
	return bases[i].Name[0]
}

func RangeBasesNoPanic(x int) int {
	constrain.NoPanic()
	s := 0
	for _, b := range bases {
		s += x / b.Base
	}
	return s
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

func SparseDynamic(i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < len(sparse) })
	constrain.Ensures(func(n int) bool { return 0 <= n && n <= 42 })
	return sparse[i]
}

func SparseDynamicDiv(x, i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < len(sparse) })
	constrain.NoPanic()
	return x / sparse[i] // want `NoPanic: cannot prove the divisor is not zero`
}

// Read-only slice and pointer globals.
var (
	primes   = []int{2, 3, 5, 7}
	bytesLit = []byte("abcd")
	cfgPtr   = &Base{Base: 16, Name: "hex"}
	limit    = 42
	msg      = "hello"
	flag     = true
)

func ReadOnlySlice(x, i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < 4 })
	constrain.NoPanic()
	constrain.Ensures(func(n int) bool { return n == 5 })
	_ = x / primes[i]
	return primes[2]
}

func ReadOnlySliceGuard(x, i int) int {
	constrain.NoPanic()
	if i < 0 || i >= len(primes) {
		return 0
	}
	return x / primes[i]
}

func ReadOnlyBytes() byte {
	constrain.NoPanic()
	constrain.Ensures(func(b byte) bool { return b == 'a' })
	return bytesLit[0]
}

func ReadOnlyPtr() int {
	constrain.NoPanic()
	constrain.Ensures(func(n int) bool { return n == 16 })
	return cfgPtr.Base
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

// Escaped slice keeps header facts (len/cap/non-nil) but not element values.
var sharedSlice = []int{2, 3, 5}

func GetSharedSlice() []int { return sharedSlice }

func SharedSliceHeader() int {
	constrain.NoPanic()
	constrain.Ensures(func(n int) bool { return n == 3 })
	_ = sharedSlice[2]
	return len(sharedSlice)
}

func SharedSliceElem() int {
	constrain.Ensures(func(n int) bool { return n == 3 })
	return sharedSlice[1] // want `cannot prove postcondition n == 3`
}

// Escaped pointer keeps non-nilness, but not pointee field values.
var sharedPtr = &Base{Base: 16}

func GetSharedPtr() *Base { return sharedPtr }

func SharedPtrNonNil() *Base {
	constrain.Ensures(func(p *Base) bool { return p != nil })
	return sharedPtr
}

func SharedPtrField() int {
	constrain.Ensures(func(n int) bool { return n == 16 })
	return sharedPtr.Base // want `cannot prove postcondition n == 16`
}

// Mixed constant and dynamic fields: dynamic field is NOT mistaken for zero.
type Mixed struct {
	Base    int
	Dynamic int
}

func makeInt() int { return 99 }

var mixed = Mixed{Base: 10, Dynamic: makeInt()}

func MixedConstField() int {
	constrain.Ensures(func(n int) bool { return n == 10 })
	return mixed.Base
}

func MixedDynamicField() int {
	constrain.Ensures(func(n int) bool { return n == 0 })
	return mixed.Dynamic // want `cannot prove postcondition n == 0`
}

// Invariance across calls for immutable globals with dynamic values.
var runtimeVal = makeInt()

func sideEffect() { mutated[0].Base = 1 }

func InvariantAcrossCall(x int) int {
	constrain.NoPanic()
	if runtimeVal == 0 {
		return 0
	}
	sideEffect()
	return x / runtimeVal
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
