package overflow

import (
	"math"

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
		sum = i * 33 // want `multiplication doesn't overflow int`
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
