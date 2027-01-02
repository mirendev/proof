package ob

import (
	"b"
	"encoding/binary"
	"errors"
	"math"

	"miren.dev/proof/constrain"
)

func At(xs []int, i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < len(xs) })
	constrain.NoPanic()
	return xs[i]
}

func Unchecked(xs []int, i int) int {
	constrain.NoPanic()
	return xs[i] // want `NoPanic: cannot prove the index is in range`
}

func Callers(xs []int, i int) {
	_ = At(xs, 0) // want `cannot prove At's precondition 0 <= i && i < len\(xs\)`
	if len(xs) > 0 {
		_ = At(xs, 0)
		_ = At(xs, len(xs)-1)
		_ = At(xs, len(xs)) // want `precondition`
	}
	if i >= 0 && i < len(xs) {
		_ = At(xs, i)
		_ = b.Get(xs, i)
	}
	if i < len(xs) {
		_ = At(xs, i) // want `precondition`
	}
	_ = b.Get(xs, i) // want `cannot prove Get's precondition`
	go At(xs, i)     // want `precondition`
}

func Loops(xs []int) int {
	constrain.NoPanic()
	s := 0
	for i := 0; i < len(xs); i++ {
		s += xs[i]
	}
	for i := range xs {
		s += xs[i]
	}
	for i := len(xs) - 1; i >= 0; i-- {
		s += xs[i]
	}
	for i := 0; i < len(xs); i += 2 {
		s += xs[i]
	}
	for i := 1; i < len(xs); i++ {
		s += xs[i-1] + xs[i]
	}
	return s
}

func NeverExits(xs []int) int {
	constrain.NoPanic()
	s := 0
	for i := 0; i <= len(xs); i++ {
		s += xs[i] // want `index is in range`
	}
	// This loop panics on its last iteration, so the code after it can't
	// run and its goals hold.
	return s + xs[len(xs)]
}

func Doubling(xs []int) int {
	constrain.NoPanic()
	s := 0
	for i := 0; i < len(xs); i = i * 2 {
		s += xs[i] // want `index is in range`
	}
	return s
}

func ByteSteps(bs []byte, es []struct{}) int {
	constrain.NoPanic()
	s := 0
	// A []byte is shorter than the largest allocation, so i += 2 can't wrap.
	for i := 0; i < len(bs); i += 2 {
		s += int(bs[i])
	}
	// A slice of empty structs can be as long as the largest int.
	for i := 0; i < len(es); i += 2 {
		_ = es[i] // want `index is in range`
	}
	return s
}

func Wrap(xs []int, i int) int {
	constrain.NoPanic()
	if i < 0 {
		return 0
	}
	if i < len(xs)-1 {
		return xs[i+1]
	}
	j := i + 1 // may wrap to a negative number
	if j < len(xs) {
		return xs[j] // want `index is in range`
	}
	return 0
}

func Bytes(t [256]int, u uint8) int {
	constrain.NoPanic()
	return t[u]
}

func Window(xs []int, n int) []int {
	constrain.Requires(func() bool { return 0 <= n && n <= len(xs) })
	constrain.Ensures(func(r []int) bool { return len(r) == n })
	constrain.NoPanic()
	return xs[:n]
}

func BadWindow(xs []int, n int) []int {
	constrain.Requires(func() bool { return 0 <= n && n <= len(xs) })
	constrain.Ensures(func(r []int) bool { return len(r) == n })
	return xs[1:] // want `cannot prove postcondition len\(r\) == n on this return`
}

func UseWindow(xs []int) int {
	constrain.NoPanic()
	if len(xs) < 3 {
		return 0
	}
	w := Window(xs, 3)
	s := w[2] + w[0]
	h := b.Half(len(xs))
	s += xs[h] // want `index is in range`
	if h < len(xs) {
		s += xs[h]
	}
	return s + w[3] // want `index is in range`
}

func Slices(xs []int, s string, i int) {
	constrain.NoPanic()
	_ = s[1:] // want `slice bounds`
	if len(s) >= 2 && i >= 0 && i <= len(xs) {
		_ = s[1:]
		_ = s[:2]
		_ = xs[i:]
		_ = xs[:i]
		_ = xs[i:i]
		_ = xs[:i:cap(xs)]
	}
	if len(xs) > 4 {
		ys := xs[1:4]
		_ = ys[2]
		_ = ys[3] // want `index is in range`
	}
}

func Div(a, n int, u uint) int {
	constrain.NoPanic()
	_ = a / 2
	_ = u / (u + 0) // want `divisor`
	if n > 0 {
		return a / n
	}
	if n < 0 {
		return a % n
	}
	if n != 0 {
		return a / n
	}
	return a / n // want `divisor`
}

func Shift(x uint, s int, u uint) uint {
	constrain.NoPanic()
	_ = x << u
	if s >= 0 {
		_ = x << s
	}
	return x >> s // want `shift count`
}

type Node struct {
	next *Node
	v    int
}

func Val(n *Node) int {
	constrain.Requires(func() bool { return n != nil })
	constrain.NoPanic()
	return n.v
}

func Walk(n *Node) int {
	constrain.NoPanic()
	s := 0
	for n != nil {
		s += Val(n)
		n = n.next
	}
	return s + n.v // want `pointer to struct is not nil`
}

func Maps(m map[string]int) {
	constrain.NoPanic()
	m2 := map[string]int{}
	m2["c"] = 3
	if m != nil {
		m["b"] = 2
	}
	m["a"] = 1 // want `map is not nil`
}

// A range loop's body runs only for an element of the map or string, so the
// map isn't nil there and the string isn't empty, even after a delete.
func RangeMap(v any, other map[string]any) any {
	constrain.NoPanic()
	if m, ok := v.(map[string]any); ok {
		for k, item := range m {
			delete(m, k)
			m[k] = item
			other[k] = item // want `map is not nil`
		}
		m["done"] = true // want `map is not nil`
	}
	return v
}

func RangeString(s string) byte {
	constrain.NoPanic()
	for range s {
		return s[0]
	}
	return s[0] // want `index is in range`
}

func Assumed(xs []int) int {
	constrain.NoPanic()
	n := len(xs) / 2
	constrain.Assume(func() bool { return 0 <= n && n < len(xs) })
	return xs[n]
}

func HalfUnknown(xs []int) int {
	constrain.NoPanic()
	n := len(xs) - 5
	constrain.Assume(func() bool { return n < len(xs) })
	return xs[n] // want `index is in range`
}

func Reassigned(xs []int) int {
	constrain.NoPanic()
	n := 0
	n = len(xs) / 2
	constrain.Assume(func() bool { return n < len(xs) }) // want `Assume mentions n, which must be a local variable assigned once`
	return xs[n]                                         // want `index is in range`
}

func Make(n int) []int {
	constrain.NoPanic()
	xs := make([]int, 4)
	xs[3] = 1
	if n > 0 {
		ys := make([]int, n, n+1) // want `length and capacity`
		ys[n-1] = 1
	}
	return make([]int, n) // want `length and capacity`
}

func Trusted(xs []int, i int) int {
	constrain.Trusted("callers check i")
	constrain.NoPanic()
	return xs[i]
}

func Closure(xs []int) func() int {
	constrain.NoPanic()
	return func() int {
		return xs[0] // want `index is in range`
	}
}

type ParseErr struct{}

func (*ParseErr) Error() string { return "parse" }

func Last(xs []int) (n int, err error) {
	constrain.Ensures(func(n int, err error) bool { return err != nil || (0 <= n && n < len(xs)) })
	if len(xs) == 0 {
		return 0, &ParseErr{}
	}
	return len(xs) - 1, nil
}

func BadLast(xs []int) (n int, err error) {
	constrain.Ensures(func(n int, err error) bool { return err != nil || (0 <= n && n < len(xs)) })
	return len(xs), nil // want `cannot prove postcondition`
}

func UseLast(xs []int) int {
	constrain.NoPanic()
	n, err := Last(xs)
	if err != nil {
		return 0
	}
	return xs[n]
}

func UseLastUnchecked(xs []int) int {
	constrain.NoPanic()
	n, err := Last(xs)
	if err == nil {
		return xs[n]
	}
	return xs[n] // want `index is in range`
}

func UseLastIgnored(xs []int) int {
	constrain.NoPanic()
	n, _ := Last(xs)
	return xs[n] // want `index is in range`
}

func Pick(xs []int, i int) int {
	constrain.Requires(func() bool { return len(xs) == 0 || (0 <= i && i < len(xs)) })
	constrain.NoPanic()
	if len(xs) == 0 {
		return 0
	}
	return xs[i]
}

func BadPick(xs []int, i int) int {
	constrain.Requires(func() bool { return len(xs) == 0 || (0 <= i && i < len(xs)) })
	constrain.NoPanic()
	return xs[i] // want `index is in range`
}

func UsePick(xs []int) {
	_ = Pick(nil, 5)
	_ = Pick(xs, 0) // want `precondition`
	if len(xs) > 0 {
		_ = Pick(xs, 0)
		_ = Pick(xs, len(xs)) // want `precondition`
	}
}

func Ratio(a, d int) int {
	constrain.Requires(func() bool { return d != 0 })
	constrain.NoPanic()
	return a / d
}

func UseRatio(a, d int) int {
	if d == 0 {
		return Ratio(a, d) // want `precondition`
	}
	return Ratio(a, d) + Ratio(a, 3)
}

func NotEqualLoop(xs []int) int {
	constrain.NoPanic()
	s := 0
	for i := 0; i != len(xs); i++ {
		s += xs[i]
	}
	for i := 1; i != len(xs); i++ {
		s += xs[i] // want `index is in range`
	}
	return s
}

// The prover doesn't model a type parameter's values, so a NoPanic function
// can't index one or divide by one.
func GenericAt[T string | []byte](s T, i int) byte {
	constrain.NoPanic()
	return s[i] // want `NoPanic: cannot prove the index is in range`
}

func GenericDiv[T ~int](x, y T) T {
	constrain.NoPanic()
	return x / y // want `NoPanic: cannot prove the divisor is not zero`
}

// Slicing a pointer to an array dereferences it.
func SliceArrayPtr(p *[8]byte) []byte {
	constrain.NoPanic()
	return p[2:] // want `NoPanic: cannot prove pointer to array is not nil`
}

func SliceArrayPtrOK(p *[8]byte) []byte {
	constrain.Requires(func() bool { return p != nil })
	constrain.NoPanic()
	return p[2:]
}

// A callee whose NoPanic was inferred for a non-nil receiver needs its
// caller to prove the receiver isn't nil.
type cell struct{ v int }

func (c *cell) get() int { return c.v }

func GetCell(c *cell) int {
	constrain.NoPanic()
	return c.get() // want `NoPanic: cannot prove c != nil, which get needs to keep NoPanic`
}

func GetCellOK(c *cell) int {
	constrain.Requires(func() bool { return c != nil })
	constrain.NoPanic()
	return c.get()
}

// A callee without a contract gets its postconditions inferred.
func idxOf(xs []int, v int) int {
	for i, x := range xs {
		if x == v {
			return i
		}
	}
	return -1
}

func GetIdx(xs []int) int {
	constrain.NoPanic()
	if i := idxOf(xs, 1); i >= 0 {
		return xs[i]
	}
	return 0
}

func GetIdxUnchecked(xs []int) int {
	constrain.NoPanic()
	return xs[idxOf(xs, 1)] // want `NoPanic: cannot prove the index is in range`
}

// Knowing a length exactly makes the loop bound from the entry edge too
// tight to be inductive; the prover widens it to what the back edge keeps.
func exactly200() []int {
	constrain.Ensures(func(r []int) bool { return len(r) == 200 })
	return make([]int, 200)
}

func SumExact() int {
	constrain.NoPanic()
	xs := exactly200()
	s := 0
	for i := range xs {
		s += xs[i]
	}
	return s
}

// go/ssa rotates a loop over an integer: its condition is on the back edge
// into the body, which has two predecessors.
func RangeInt(xs []int) int {
	constrain.NoPanic()
	s := 0
	for i := range 64 {
		if i < len(xs) {
			s += xs[i]
		}
	}
	return s
}

func RangeLen(xs []int) int {
	constrain.NoPanic()
	s := 0
	for i := range len(xs) {
		s += xs[i]
	}
	return s
}

func RangeArray() int {
	constrain.NoPanic()
	var a [64]int
	s := 0
	for i := range 64 {
		s += a[i]
	}
	for i := range 65 {
		s += a[i] // want `NoPanic: cannot prove the index is in range`
	}
	return s
}

func RangeOther(xs []int, n int) int {
	constrain.NoPanic()
	s := 0
	for i := range n {
		s += xs[i] // want `NoPanic: cannot prove the index is in range`
	}
	return s
}

// The inner loop's bound widens first, and only then does the outer loop's
// break; each hypothesis gets its own widening.
func NestedLiterals() int {
	constrain.NoPanic()
	s := 0
	for _, a := range []int{1, 2} {
		for _, b := range []int{4, 10} {
			s += a * b
		}
	}
	return s
}

// continue makes a second back edge, and a hypothesis that both break is
// widened once.
func TwoBackEdges() int {
	constrain.NoPanic()
	s := 0
	for _, x := range []int{1, 2, 3} {
		if x > 1 {
			continue
		}
		s += x
	}
	return s
}

func SliceToArrayOK(b []byte) [4]byte {
	constrain.NoPanic()
	if len(b) < 4 {
		return [4]byte{}
	}
	return [4]byte(b[:4])
}

func SliceToArrayTooShort(b []byte) [4]byte { // want "the slice is long enough to convert"
	constrain.NoPanic()
	return [4]byte(b)
}

func SliceToZeroArrayPtr(b []byte) [0]byte {
	constrain.NoPanic()
	p := (*[0]byte)(b)
	return *p // want "pointer is not nil"
}

// Repeated reads of the same slice element without intervening writes share facts.
func RepeatedIndexRead(b []byte, i int) byte {
	constrain.Requires(func() bool { return 0 <= i && i < len(b) })
	constrain.NoPanic()
	constrain.NoOverflow()
	if b[i] == 0xff {
		return 0
	}
	return b[i] + 1
}

// Distinct elements can have different fields. The comparison can succeed
// even when j is the last index, as in an insertion sort of [2, 1].
func AdjacentFields(t []struct{ next int }, j int) int {
	constrain.NoPanic()
	if j > 0 && j < len(t) && t[j-1].next > t[j].next {
		return t[j+1].next // want "cannot prove the index is in range"
	}
	return 0
}

// Remainder-quotient bounds prove filter[b/64] when len(filter)*64 cannot wrap.
func BloomProbe(filter []uint64, h uint64) bool {
	constrain.NoPanic()
	if len(filter) == 0 || len(filter) > math.MaxInt/64 {
		return true
	}
	n := uint64(len(filter)) * 64
	if n == 0 {
		return true
	}
	b := h % n
	return filter[b/64]&(1<<(b%64)) != 0
}

// Without the length cap, uint64(len(filter))*64 can wrap on 64-bit platforms.
func BloomProbeUncapped(filter []uint64, h uint64) bool {
	constrain.NoPanic()
	if len(filter) == 0 {
		return true
	}
	// Under the largest allocation, len(filter) * 64 fits, but this wraps.
	n := uint64(len(filter)) * (1 << 20)
	if n == 0 {
		return true
	}
	b := h % n
	return filter[b/(1<<20)] != 0 // want `NoPanic: cannot prove the index is in range`
}

// Shrinking a slice or string by at least 1 byte per iteration terminates.
func ShrinkSlice(b []byte) uint64 {
	constrain.NoPanic()
	constrain.Terminates()
	var h uint64
	for len(b) >= 8 {
		h ^= uint64(b[0])
		b = b[8:]
	}
	return h
}

func ShrinkSliceStuck(b []byte) uint64 {
	constrain.NoPanic()
	constrain.Terminates()
	var h uint64
	for len(b) >= 8 { // want `Terminates: cannot prove this loop ends`
		h ^= uint64(b[0])
		b = b[0:]
	}
	return h
}

// encoding/binary's fixed-size reads and writes keep NoPanic when the slice
// is long enough.
func ReadHeader(data []byte) (uint16, uint64) {
	constrain.NoPanic()
	if len(data) < 10 {
		return 0, 0
	}
	return binary.BigEndian.Uint16(data), binary.LittleEndian.Uint64(data[2:10])
}

func ReadShort(data []byte) uint32 {
	constrain.NoPanic()
	if len(data) < 2 {
		return 0
	}
	return binary.BigEndian.Uint32(data) // want `NoPanic: cannot prove len\(b\) >= 4, which Uint32 needs to keep NoPanic`
}

func WriteSeq(n uint64) [8]byte {
	constrain.NoPanic()
	var buf [8]byte
	binary.BigEndian.PutUint64(buf[:], n)
	return buf
}

func WriteShort(b []byte, n uint64) {
	constrain.NoPanic()
	binary.LittleEndian.PutUint64(b, n) // want `NoPanic: cannot prove len\(b\) >= 8, which PutUint64 needs to keep NoPanic`
}

// append's result is at least as long as what it appends.
func firstOf(xs []int) int {
	constrain.Requires(func() bool { return len(xs) > 0 })
	constrain.NoPanic()
	return xs[0]
}

func FirstOfBoth(a, b []int) int {
	if len(b) == 0 {
		return 0
	}
	return firstOf(append(a, b...))
}

func FirstOfEither(a, b []int) int {
	return firstOf(append(a, b...)) // want `cannot prove firstOf's precondition`
}

// A remainder states a congruence: with len(slots) a multiple of 32, a
// non-empty rest holds at least 32 bytes, and stepping by 32 keeps it a
// multiple. The loop steps a variable of its own: one that the Requires
// captures is kept in memory, where the prover has no loop facts for it.
func pieces(slots []byte) int {
	constrain.Requires(func() bool { return len(slots)%32 == 0 })
	constrain.NoPanic()
	n := 0
	for rest := slots; len(rest) > 0; rest = rest[32:] {
		id := [32]byte(rest)
		n += int(id[0])
	}
	return n
}

// Stepping by 16 breaks the loop's congruence.
func piecesHalf(slots []byte) int { // want `NoPanic: cannot prove the slice is long enough to convert`
	constrain.Requires(func() bool { return len(slots)%32 == 0 })
	constrain.NoPanic()
	n := 0
	for rest := slots; len(rest) > 0; rest = rest[16:] {
		id := [32]byte(rest)
		n += int(id[0])
	}
	return n
}

func piecesUnstated(slots []byte) byte { // want `NoPanic: cannot prove the slice is long enough to convert`
	constrain.NoPanic()
	if len(slots) > 0 {
		return [32]byte(slots)[0]
	}
	return 0
}

// A remainder checked in the code states the same congruence.
func piecesChecked(slots []byte) byte {
	constrain.NoPanic()
	if len(slots)%32 != 0 || len(slots) == 0 {
		return 0
	}
	return [32]byte(slots)[0]
}

// A prefix of 8 bytes before the multiple.
func indexed(index []byte) byte {
	constrain.Requires(func() bool { return len(index)%32 == 8 })
	constrain.NoPanic()
	if len(index) > 8 {
		return [32]byte(index[8:])[31]
	}
	return index[7]
}

func CallsPieces(index []byte) int {
	if len(index) < 8 || len(index)%32 != 8 {
		return 0
	}
	return pieces(index[8:]) + int(indexed(index))
}

func CallsPiecesWrong(index []byte) int {
	if len(index) < 8 || len(index)%32 != 0 {
		return 0
	}
	return pieces(index[8:]) // want `cannot prove pieces's precondition`
}

// A product by a power of two is a multiple of it, even if it wraps; a
// product by 24 only of 8.
func Multiples(n int) int {
	x := make([]byte, 8+(n&0xffff)*32)
	y := make([]byte, (n&0xffff)*24)
	return pieces(x[8:]) + pieces(y) // want `cannot prove pieces's precondition`
}

func Shifted(n uint) int {
	return pieces(make([]byte, (n&0xff)<<5))
}

// A negative remainder means a negative value, so i is -1 or -5: its
// bounds -7 and 0 round to those.
func negRem(i int) int {
	constrain.Requires(func() bool { return i%4 == -1 && i > -8 })
	constrain.NoPanic()
	var xs [5]int
	return xs[i+5]
}

func CallsNegRem() int {
	return negRem(-5) + negRem(3) // want `cannot prove negRem's precondition`
}

// Ensures can state a remainder too, which callers then use.
func slotsFor(n int) int {
	constrain.Ensures(func(r int) bool { return r%32 == 0 })
	return (n & 0xff) * 32
}

func slotsOff(n int) int {
	constrain.Ensures(func(r int) bool { return r%32 == 0 })
	return (n&0xff)*32 + 8 // want `cannot prove postcondition r % 32 == 0 on this return`
}

func UsesSlots(n int) int {
	return pieces(make([]byte, slotsFor(n)))
}

// A constant plus a multiple of 32 keeps its remainder even if it wraps, and
// errors.New never returns nil.
func checkedIndex(data []byte, n int64) ([]byte, error) {
	constrain.Ensures(func(d []byte, err error) bool { return err != nil || len(d)%32 == 8 })
	if len(data) != 8+int(n)*32 {
		return nil, errors.New("bad index")
	}
	return data, nil
}

func checkedIndexOff(data []byte, n int64) ([]byte, error) {
	constrain.Ensures(func(d []byte, err error) bool { return err != nil || len(d)%32 == 8 })
	if len(data) != 8+int(n)*16 {
		return nil, errors.New("bad index")
	}
	return data, nil // want `cannot prove postcondition`
}

func UsesIndex(data []byte, n int64) byte {
	d, err := checkedIndex(data, n)
	if err != nil {
		return 0
	}
	return indexed(d)
}

// A loop that starts from a constant tries the moduli the function works
// with, here from indexed's Requires.
func BuildIndex(n uint64, ids [][32]byte) byte {
	index := binary.BigEndian.AppendUint64(nil, n)
	for _, id := range ids {
		index = append(index, id[:]...)
	}
	return indexed(index)
}

func BuildIndexOff(n uint64, ids [][32]byte) byte {
	index := binary.BigEndian.AppendUint32(nil, uint32(n))
	for _, id := range ids {
		index = append(index, id[:]...)
	}
	return indexed(index) // want `cannot prove indexed's precondition`
}

// A loop may step the variable that a Requires captures: go/ssa keeps it in
// memory, and the prover merges its values at the loop header as a phi's.
func piecesInPlace(slots []byte) int {
	constrain.Requires(func() bool { return len(slots)%32 == 0 })
	constrain.NoPanic()
	constrain.Terminates()
	n := 0
	for len(slots) > 0 {
		id := [32]byte(slots)
		n += int(id[0])
		slots = slots[32:]
	}
	return n
}

func piecesInPlaceHalf(slots []byte) int { // want `NoPanic: cannot prove the slice is long enough to convert`
	constrain.Requires(func() bool { return len(slots)%32 == 0 })
	constrain.NoPanic()
	n := 0
	for len(slots) > 0 {
		id := [32]byte(slots)
		n += int(id[0])
		slots = slots[16:]
	}
	return n
}

func countDown(n int) int {
	constrain.Requires(func() bool { return 0 <= n && n <= 8 })
	constrain.NoPanic()
	constrain.Terminates()
	var xs [8]int
	s := 0
	for n > 0 {
		n--
		s += xs[n]
	}
	return s
}

func countUp(n int) int {
	constrain.Requires(func() bool { return 0 <= n && n <= 8 })
	constrain.NoPanic()
	var xs [8]int
	s := 0
	for n < 100 {
		s += xs[n] // want `NoPanic: cannot prove the index is in range`
		n++
	}
	return s
}

// A store on one branch merges with the value from the other.
func branchy(i int, wide bool) int {
	constrain.Requires(func() bool { return 0 <= i && i < 4 })
	constrain.NoPanic()
	var xs [8]int
	if wide {
		i += 4
	}
	return xs[i]
}

func branchyWrong(i int, wide bool) int {
	constrain.Requires(func() bool { return 0 <= i && i < 4 })
	constrain.NoPanic()
	var xs [8]int
	if wide {
		i += 5
	}
	return xs[i] // want `NoPanic: cannot prove the index is in range`
}

// Slice-constrained type parameters (S ~[]E) carry lengths like ordinary slices.
func RangeGenericSlice[S ~[]E, E any](s S) E {
	constrain.NoPanic()
	var last E
	for i := range s {
		last = s[i]
	}
	return last
}

func BadGenericSlice[S ~[]E, E any](s S) E {
	constrain.NoPanic()
	return s[0] // want `NoPanic: cannot prove the index is in range`
}

// A mask or a shift bounds a table index.
func Masks(t [16]int, u [32]int, x uint8, y int, z int8) int {
	constrain.NoPanic()
	s := t[x&0xF] + t[x>>4] + u[x>>3]
	s += t[y&15]   // a nonnegative mask bounds a negative value too
	s += t[x&0x10] // want `NoPanic: cannot prove the index is in range`
	s += t[x>>3]   // want `NoPanic: cannot prove the index is in range`
	s += t[z>>4]   // want `NoPanic: cannot prove the index is in range`
	return s
}

// A length is below the largest allocation, so i++ after i <= len(s) can't
// wrap. A slice of empty structs takes no memory, so its length can reach
// MaxInt.
func UpTo(s string, e []struct{}) int {
	constrain.NoPanic()
	n := 0
	for i := 0; i <= len(s); i++ {
		if i < len(s) {
			n += int(s[i])
		}
	}
	for i := 0; i <= len(e); i++ {
		if i < len(e) {
			_ = e[i] // want `NoPanic: cannot prove the index is in range`
		}
	}
	return n
}
