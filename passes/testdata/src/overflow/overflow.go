package overflow

import (
	"bytes"
	"math"
	"strings"
	"unicode/utf8"

	"miren.dev/proof/constrain"
)

func Add(a, b int) int {
	constrain.NoOverflow()
	return a + b // want `^NoOverflow: cannot prove this addition doesn't overflow int$`
}

func AddBounded(a, b int) int {
	constrain.NoOverflow()
	if a < 0 || a > 1000 || b < 0 || b > 1000 {
		return 0
	}
	return a + b
}

// Opposite signs move toward each other, with no bounds.
func AddOpposite(a, b int) int {
	constrain.NoOverflow()
	if a < 0 || b > 0 {
		return 0
	}
	return a + b
}

func Inc8(x int8) int8 {
	constrain.NoOverflow()
	if x < 127 {
		return x + 1
	}
	return x
}

func Inc8Edge(x int8) int8 {
	constrain.NoOverflow()
	if x <= 127 {
		return x + 1 // want `addition doesn't overflow int8`
	}
	return x
}

func Rest(n, hdr uint) uint {
	constrain.NoOverflow()
	return n - hdr // want `subtraction doesn't overflow uint`
}

func RestChecked(n, hdr uint) uint {
	constrain.NoOverflow()
	if hdr > n {
		return 0
	}
	return n - hdr
}

func SubSameSign(x, y int) int {
	constrain.NoOverflow()
	if x >= 0 && y >= 0 {
		return x - y
	}
	if x < 0 && y <= 0 {
		return x - y
	}
	return 0
}

// 0 - MinInt wraps.
func SubFromZero(x, y int) int {
	constrain.NoOverflow()
	if x <= 0 && y <= 0 {
		return x - y // want `subtraction doesn't overflow int`
	}
	return 0
}

// 524287 * 4096 is 1<<31 - 4096, and 524288 * 4096 is 1<<31.
func Size32(n int32) int32 {
	constrain.NoOverflow()
	if n < 0 || n > 524287 {
		return 0
	}
	return n * 4096
}

func Size32Edge(n int32) int32 {
	constrain.NoOverflow()
	if n < 0 || n > 524288 {
		return 0
	}
	return n * 4096 // want `multiplication doesn't overflow int32`
}

// A negative bound matters too: -524289 * 4096 is below MinInt32.
func Size32Negative(n int32) int32 {
	constrain.NoOverflow()
	if n < -524289 || n > 0 {
		return 0
	}
	return n * 4096 // want `multiplication doesn't overflow int32`
}

func Mul(n, size int) int {
	constrain.NoOverflow()
	if n < 0 || n > 1<<20 {
		return 0
	}
	return n * size // want `multiplication doesn't overflow int`
}

// The product's bounds carry to the sum. Without the parentheses, a +
// int(b) + math.MaxInt would wrap before the subtractions.
func Chain(n int) int {
	constrain.NoOverflow()
	if n < 0 || n > 1000 {
		return 0
	}
	a := n * 1000
	var b int8 = 100
	if a < 10 {
		b = int8(a) + 27
	}
	return a + int(b) + (math.MaxInt - 1_000_000 - 127)
}

func ChainEdge(n int) int {
	constrain.NoOverflow()
	if n < 0 || n > 1000 {
		return 0
	}
	a := n * 1000
	return a + (math.MaxInt - 999_999) // want `addition doesn't overflow int`
}

func Neg(x int) int {
	constrain.NoOverflow()
	return -x // want `negation doesn't overflow int`
}

func NegChecked(x int) int {
	constrain.NoOverflow()
	if x == math.MinInt {
		return 0
	}
	return -x
}

func NegUnsigned(x uint) uint {
	constrain.NoOverflow()
	return -x // want `negation doesn't overflow uint`
}

func Div(x, y int) int {
	constrain.NoOverflow()
	if y == 0 {
		return 0
	}
	return x / y // want `division isn't the minimum int divided by -1`
}

func DivPositive(x, y int) int {
	constrain.NoOverflow()
	if y <= 0 {
		return 0
	}
	return x / y
}

func Narrow(x int) int32 {
	constrain.NoOverflow()
	return int32(x) // want `conversion to int32 keeps its value`
}

func NarrowChecked(x int) int32 {
	constrain.NoOverflow()
	if x < math.MinInt32 || x > math.MaxInt32 {
		return 0
	}
	return int32(x)
}

func NarrowEdge(x int) int32 {
	constrain.NoOverflow()
	if x < math.MinInt32 || x > math.MaxInt32+1 {
		return 0
	}
	return int32(x) // want `conversion to int32 keeps its value`
}

func ToUnsigned(x int) uint {
	constrain.NoOverflow()
	if x >= 0 {
		return uint(x)
	}
	return uint(x) // want `conversion to uint keeps its value`
}

func FromUnsigned(u uint32) int32 {
	constrain.NoOverflow()
	if u < 1<<31 {
		return int32(u)
	}
	return 0
}

func FromUint64(u uint64) int {
	constrain.NoOverflow()
	return int(u) // want `conversion to int keeps its value`
}

// A widening conversion always keeps its value.
func Widen(x int32, u uint8) (int64, uint16, int) {
	constrain.NoOverflow()
	return int64(x), uint16(u), int(u)
}

// 255 << 56 is below 1<<64, and 255 << 57 isn't.
func Shift(x uint64, s uint) uint64 {
	constrain.NoOverflow()
	if x < 256 && s < 57 {
		return x << s
	}
	return 0
}

func ShiftEdge(x uint64, s uint) uint64 {
	constrain.NoOverflow()
	if x < 256 && s < 58 {
		return x << s // want `shift doesn't overflow uint64`
	}
	return 0
}

func ShiftAny(x uint64, s uint) uint64 {
	constrain.NoOverflow()
	return x << s // want `shift doesn't overflow uint64`
}

func ShiftRight(x uint64, s uint) uint64 {
	constrain.NoOverflow()
	return x >> s
}

// The counters prove, and the sum doesn't.
func Sum(xs []int) int {
	constrain.NoOverflow()
	s := 0
	for i := 0; i < len(xs); i++ {
		s += xs[i] // want `addition doesn't overflow int`
	}
	for i := range xs {
		_ = i
	}
	for i := range 10 {
		_ = i
	}
	return s
}

func Count(xs []byte) int {
	constrain.NoOverflow()
	n := 0
	for _, b := range xs {
		if b == ' ' && n < len(xs) {
			n++
		}
	}
	return n
}

func Closure(a, b int) func() int {
	constrain.NoOverflow()
	return func() int {
		return a * b // want `multiplication doesn't overflow int`
	}
}

func Generic[T ~int | ~int8](a, b T) T {
	constrain.NoOverflow()
	return a + b // want `because its type is a type parameter`
}

// Without NoOverflow, nothing is checked, and a callee's arithmetic is its
// own.
func Hash(x uint64) uint64 {
	return x*0x9e3779b97f4a7c15 + 1
}

func UsesHash(x uint64) uint64 {
	constrain.NoOverflow()
	return Hash(x)
}

func Trusted(a, b int) int {
	constrain.NoOverflow()
	constrain.Trusted("callers keep a and b small")
	return a + b
}

// Quotient bounds propagate through multiplication and addition.
func ChunkOffset(b []byte) int {
	constrain.NoOverflow()
	ks := make([][32]byte, len(b)/32)
	var sum int
	for i := range ks {
		sum = i * 32
	}
	return sum
}

func ChunkOffsetTooWide(b []byte) int {
	constrain.NoOverflow()
	ks := make([][32]byte, len(b)/32)
	var sum int
	for i := range ks {
		sum = i * (1 << 21) // want `multiplication doesn't overflow int`
	}
	return sum
}

func CeilBlocks(p, bs int64) int64 {
	constrain.Requires(func() bool { return p >= 0 && bs >= 1 })
	constrain.NoOverflow()
	if p == 0 {
		return 1
	}
	return (p-1)/bs + 1
}

// Addition bounded by an existing difference p - off does not overflow and stays <= p.
func ClampedSpan(p, off, length int64) (int64, int64) {
	constrain.Requires(func() bool { return 0 <= off && off <= p && length >= 0 })
	constrain.NoOverflow()
	constrain.Ensures(func(start, end int64) bool { return 0 <= start && start <= end && end <= p })
	return off, off + min(length, p-off)
}

func UnclampedSpan(p, off, length int64) int64 {
	constrain.Requires(func() bool { return 0 <= off && off <= p && length >= 0 })
	constrain.NoOverflow()
	return off + length // want `addition doesn't overflow int64`
}

func ClampedStringLen(s string) uint8 {
	constrain.NoOverflow()
	if len(s) > 255 {
		s = s[:255]
	}
	return uint8(len(s))
}

func ClampedStringLenTooWide(s string) uint8 {
	constrain.NoOverflow()
	if len(s) > 256 {
		s = s[:256]
	}
	return uint8(len(s)) // want `conversion to uint8 keeps its value`
}

// Checked signed arithmetic using diamond joins and addBounds/diffBounds/mulBounds.
func CheckedAdd64(p, q int64) (int64, bool) {
	constrain.NoOverflow()
	if q > 0 && p > math.MaxInt64-q || q < 0 && p < math.MinInt64-q {
		return 0, false
	}
	return p + q, true
}

func CheckedAdd64MissingNeg(p, q int64) (int64, bool) {
	constrain.NoOverflow()
	if q > 0 && p > math.MaxInt64-q {
		return 0, false
	}
	return p + q, true // want `addition doesn't overflow int64`
}

func CheckedSub64(p, q int64) (int64, bool) {
	constrain.NoOverflow()
	if q < 0 && p > math.MaxInt64+q || q > 0 && p < math.MinInt64+q {
		return 0, false
	}
	return p - q, true
}

func CheckedSub64MissingPos(p, q int64) (int64, bool) {
	constrain.NoOverflow()
	if q < 0 && p > math.MaxInt64+q {
		return 0, false
	}
	return p - q, true // want `subtraction doesn't overflow int64`
}

func CheckedDiv64(p, q int64) (int64, bool) {
	constrain.NoPanic()
	constrain.NoOverflow()
	if q == 0 || p == math.MinInt64 && q == -1 {
		return 0, false
	}
	return p / q, true
}

func CheckedMul64(p, q int64) (int64, bool) {
	constrain.NoOverflow()
	if p == 0 || q == 0 {
		return 0, true
	}
	if p > 0 {
		if q > 0 {
			if p > math.MaxInt64/q {
				return 0, false
			}
		} else {
			if q < math.MinInt64/p {
				return 0, false
			}
		}
	} else {
		if q > 0 {
			if p < math.MinInt64/q {
				return 0, false
			}
		} else {
			if p < math.MaxInt64/q {
				return 0, false
			}
		}
	}
	return p * q, true
}

func CheckedMul64WrongBound(p, q int64) (int64, bool) {
	constrain.NoOverflow()
	if p <= 0 || q <= 0 || p > math.MaxInt64/q+1 { // want `addition doesn't overflow int64`
		return 0, false
	}
	return p * q, true // want `multiplication doesn't overflow int64`
}

type table struct {
	count int
	keys  [31][]byte
}

// Binary search proves midpoint bounds and preserves field facts across a
// NoWrite standard library call (bytes.Compare).
func (t *table) BinarySearch(key []byte) (int, bool) {
	constrain.Requires(func() bool { return t != nil && 0 <= t.count && t.count <= 31 })
	constrain.NoPanic()
	constrain.NoOverflow()
	constrain.Ensures(func(i int, found bool) bool { return 0 <= i && i <= t.count && (!found || i < t.count) })
	lo, hi := 0, t.count
	for lo < hi {
		mid := (lo + hi) / 2
		c := bytes.Compare(t.keys[mid], key)
		if c < 0 {
			lo = mid + 1
		} else if c > 0 {
			hi = mid
		} else {
			return mid, true
		}
	}
	return lo, false
}

// Slice length as a difference proves j + n <= len(s) across DecodeRuneInString.
func WalkRunes(s string) string {
	constrain.NoPanic()
	constrain.NoOverflow()
	j := 0
	for j < len(s) {
		_, n := utf8.DecodeRuneInString(s[j:])
		j += n
	}
	return s[:j]
}

// NoOverflow propagates the non-zero product bound into % n and b/64.
func BloomProbeNoOverflow(filter []uint64, h uint64) bool {
	constrain.NoPanic()
	constrain.NoOverflow()
	if len(filter) == 0 || len(filter) > math.MaxInt/64 {
		return true
	}
	n := uint64(len(filter)) * 64
	b := h % n
	return filter[b/64]&(1<<(b%64)) != 0
}

// String inequality with "" proves len(s) >= 1, and len(map) >= 0 proves uint64(len(m)).
func NonEmptyAndMapLen(s string, m map[string]uint64) uint64 {
	constrain.NoPanic()
	constrain.NoOverflow()
	if s == "" {
		return uint64(len(m))
	}
	if s[0] == '-' || s[len(s)-1] == '-' {
		return 0
	}
	return uint64(len(m))
}

// Split non-empty separator and Index+len(p) sum bound prove glob matching.
func GlobMatch(pattern, s string) bool {
	constrain.NoPanic()
	constrain.NoOverflow()
	parts := strings.Split(pattern, "*")
	if len(parts) == 1 {
		return pattern == s
	}
	rest, ok := strings.CutPrefix(s, parts[0])
	if !ok {
		return false
	}
	for _, p := range parts[1 : len(parts)-1] {
		i := strings.Index(rest, p)
		if i < 0 {
			return false
		}
		rest = rest[i+len(p):]
	}
	return strings.HasSuffix(rest, parts[len(parts)-1])
}

// Decimal uint64 parsing guarded by (math.MaxUint64-d)/10 proves NoOverflow.
func ParseUint64(s string) (uint64, bool) {
	constrain.NoPanic()
	constrain.NoOverflow()
	if s == "" {
		return 0, false
	}
	var n uint64
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c < '0' || c > '9' {
			return 0, false
		}
		d := uint64(c - '0')
		if n > (math.MaxUint64-d)/10 {
			return 0, false
		}
		n = n*10 + d
	}
	return n, true
}

// Dividing math.MaxUint64 alone misses the + d carry on the last digit.
func ParseUint64Bad(s string) (uint64, bool) {
	constrain.NoPanic()
	constrain.NoOverflow()
	if s == "" {
		return 0, false
	}
	var n uint64
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c < '0' || c > '9' {
			return 0, false
		}
		d := uint64(c - '0')
		if n > math.MaxUint64/10 {
			return 0, false
		}
		n = n*10 + d // want `^NoOverflow: cannot prove this addition doesn't overflow uint64$`
	}
	return n, true
}
