package vals

import (
	"bytes"
	"errors"
	"fmt"
	"path/filepath"
	"slices"
	"strings"
	"unicode/utf8"

	"miren.dev/proof/constrain"
)

func Find(xs []int, v int) (int, bool) {
	constrain.Ensures(func(i int, ok bool) bool { return !ok || 0 <= i && i < len(xs) })
	for j := 0; j < len(xs); j++ {
		if xs[j] == v {
			return j, true
		}
	}
	return len(xs), false
}

// The element size of []T depends on T, so the slice length gets only the
// int bound. These used to crash the prover.
func FindAny[T comparable](xs []T, v T) (int, bool) {
	constrain.Ensures(func(i int, ok bool) bool { return !ok || 0 <= i && i < len(xs) })
	for j := 0; j < len(xs); j++ {
		if xs[j] == v {
			return j, true
		}
	}
	return len(xs), false
}

// A nil *string is not a string: len reaches through pointers to arrays only.
var zone *string

func ResetZone() {
	constrain.NoPanic()
	zone = nil
}

type pair[T any] struct {
	a T
	n int
}

func FindPair[T any](xs []pair[T], n int) (int, bool) {
	constrain.Ensures(func(i int, ok bool) bool { return !ok || 0 <= i && i < len(xs) })
	for j := 0; j < len(xs); j++ {
		if xs[j].n == n {
			return j, true
		}
	}
	return len(xs), false
}

func WrongFind(xs []int) (int, bool) {
	constrain.Ensures(func(i int, ok bool) bool { return !ok || 0 <= i && i < len(xs) })
	return len(xs), true // want `cannot prove postcondition`
}

func UseFind(xs []int) int {
	constrain.NoPanic()
	i, ok := Find(xs, 3)
	if !ok {
		return 0
	}
	return xs[i]
}

func UseFindIgnored(xs []int) int {
	constrain.NoPanic()
	i, _ := Find(xs, 3)
	return xs[i] // want `cannot prove the index is in range`
}

func UseFindInverted(xs []int) int {
	constrain.NoPanic()
	i, ok := Find(xs, 3)
	if ok {
		return 0
	}
	return xs[i] // want `cannot prove the index is in range`
}

func Negated(xs []int, i int) int {
	constrain.Requires(func() bool { return !(i < 0 || i >= len(xs)) })
	constrain.NoPanic()
	return xs[i]
}

func NegatedWeak(xs []int, i int) int {
	constrain.Requires(func() bool { return !(i < 0 && i >= len(xs)) })
	constrain.NoPanic()
	return xs[i] // want `cannot prove the index is in range`
}

const alphabet = "0123456789abcdef"

func Pick(b []byte) []byte {
	constrain.NoPanic()
	for i := range b {
		b[i] = alphabet[int(b[i])%len(alphabet)]
	}
	return b
}

func PickSigned(xs []int, n int) byte {
	constrain.NoPanic()
	return alphabet[n%len(alphabet)] // want `cannot prove the index is in range`
}

func PickRem(xs []int, n int) int {
	constrain.Requires(func() bool { return len(xs) > 0 && n >= 0 })
	constrain.NoPanic()
	return xs[n%len(xs)]
}

func PickNegRem(xs []int, n int) int {
	constrain.Requires(func() bool { return len(xs) > 0 })
	constrain.NoPanic()
	i := n % len(xs)
	if i < 0 {
		// Needs i + len(xs) >= 1, a sum, which difference constraints can't state.
		return xs[i+len(xs)] // want `cannot prove the index is in range`
	}
	return xs[i]
}

func PickNegRemWrong(xs []int, n int) int {
	constrain.Requires(func() bool { return len(xs) > 1 })
	constrain.NoPanic()
	i := n % len(xs)
	return xs[i+1] // want `cannot prove the index is in range`
}

func Half(xs []int) int {
	constrain.Requires(func() bool { return len(xs) > 0 })
	constrain.NoPanic()
	return xs[len(xs)/2]
}

func HalfOf(xs []int, n int) int {
	constrain.Requires(func() bool { return len(xs) > 0 && n < len(xs) })
	constrain.NoPanic()
	return xs[n/2] // want `cannot prove the index is in range`
}

func SuffixVar(s string, n int) string {
	constrain.Requires(func() bool { return 0 <= n && n <= len(s) })
	constrain.NoPanic()
	return s[len(s)-n:]
}

func SuffixVarWrong(s string, n int) string {
	constrain.Requires(func() bool { return 0 <= n })
	constrain.NoPanic()
	return s[len(s)-n:] // want `cannot prove the slice bounds are in range`
}

func Suffix(s string, n int) string {
	constrain.Requires(func() bool { return n >= 0 })
	constrain.NoPanic()
	return s[len(s)-min(len(s), n):]
}

func SuffixMax(s string, n int) string {
	constrain.NoPanic()
	return s[max(n, 0):] // want `cannot prove the slice bounds are in range`
}

func Clamp(xs []int, i int) int {
	constrain.Requires(func() bool { return len(xs) > 0 })
	constrain.NoPanic()
	return xs[min(max(i, 0), len(xs)-1)]
}

func MinWrong(xs []int, i int) int {
	constrain.NoPanic()
	return xs[min(i, len(xs))] // want `cannot prove the index is in range`
}

func Bytes(s string) string {
	constrain.Ensures(func(r string) bool { return len(r) == len(s) })
	b := []byte(s)
	return string(b)
}

func Runes(s string) string {
	constrain.Ensures(func(r string) bool { return len(r) == len(s) })
	return string([]rune(s)) // want `cannot prove postcondition`
}

// With unsigned integers, a - b wraps when b > a, so it isn't at most a.
func UnsignedMinus(xs []int, a, b uint32) int {
	constrain.Requires(func() bool { return int(a) < len(xs) })
	constrain.NoPanic()
	return xs[a-b] // want `cannot prove the index is in range`
}

func UnsignedMinusOK(xs []int, a, b uint32) int {
	constrain.Requires(func() bool { return int(a) < len(xs) && b <= a })
	constrain.NoPanic()
	return xs[a-b]
}

func AfterSlash(id string) string {
	constrain.NoPanic()
	if i := strings.LastIndex(id, "/"); i >= 0 {
		return id[i+1:]
	}
	return id
}

// sep may be empty, so i may equal len(id).
func AfterSep(id, sep string) string {
	constrain.NoPanic()
	if i := strings.LastIndex(id, sep); i >= 0 {
		return id[i+1:] // want `cannot prove the slice bounds are in range`
	}
	return id
}

func AfterSepIgnored(id string) string {
	constrain.NoPanic()
	i := strings.Index(id, "-")
	_ = id[i+1:]  // i+1 is 0 when there is no "-"
	return id[i:] // want `cannot prove the slice bounds are in range`
}

func TrimOb(id string) string {
	constrain.NoPanic()
	if strings.HasPrefix(id, "ob") {
		return id[len("ob"):]
	}
	return id
}

func TrimVar(id, p string) string {
	constrain.NoPanic()
	if !strings.HasPrefix(id, p) {
		return id
	}
	return id[len(p):]
}

func TrimUnchecked(id string) string {
	constrain.NoPanic()
	_ = strings.HasPrefix(id, "ob")
	return id[2:] // want `cannot prove the slice bounds are in range`
}

func Rest(s string) string {
	constrain.NoPanic()
	_, n := utf8.DecodeRuneInString(s)
	return s[n:]
}

func SecondRune(s string) byte {
	constrain.NoPanic()
	_, n := utf8.DecodeRuneInString(s)
	return s[n] // want `cannot prove the index is in range`
}

func Found(xs []int) int {
	i := slices.Index(xs, 3)
	if i < 0 {
		return 0
	}
	return At(xs, i)
}

func NotFound(xs []int) int {
	return At(xs, slices.Index(xs, 3)) // want `cannot prove At's precondition`
}

func At(xs []int, i int) int {
	constrain.Requires(func() bool { return 0 <= i && i < len(xs) })
	return xs[i]
}

// The check and the index compute the same value, so a wrapped one fails
// both.
func Next(xs []int, i int) int {
	constrain.NoPanic()
	if i+1 < 0 || i+1 >= len(xs) {
		return 0
	}
	return xs[i+1]
}

func Twice(xs []int, i int) int {
	constrain.NoPanic()
	if i*2 < 0 || i*2 >= len(xs) {
		return 0
	}
	return xs[2*i]
}

func Sum(xs []int, i, j int) int {
	constrain.NoPanic()
	if i+j < 0 || i+j >= len(xs) {
		return 0
	}
	return xs[j+i]
}

// With i = MaxInt, i+1 wraps below 0 and passes the check.
func NextWraps(xs []int, i int) int {
	constrain.NoPanic()
	if i < 0 || i+1 >= len(xs) {
		return 0
	}
	return xs[i+1] // want `cannot prove the index is in range`
}

func Other(xs []int, i, j int) int {
	constrain.NoPanic()
	if i+j < 0 || i+j >= len(xs) {
		return 0
	}
	return xs[i-j] // want `cannot prove the index is in range`
}

// A check in one branch says nothing in the other.
func Branch(xs []int, i int, ok bool) int {
	constrain.NoPanic()
	if ok {
		if i+1 < 0 || i+1 >= len(xs) {
			return 0
		}
	}
	return xs[i+1] // want `cannot prove the index is in range`
}

type Buf struct{ n int }

// A write between the two reads makes b.n another operand.
func Field(xs []int, b *Buf) int {
	constrain.NoPanic()
	if b == nil || b.n+1 < 0 || b.n+1 >= len(xs) {
		return 0
	}
	b.n = len(xs)
	return xs[b.n+1] // want `cannot prove the index is in range`
}

// The first n+1 may wrap, so it gives no fact. The second is the same value,
// and the check before it shows it doesn't wrap, so its fact must still count.
func Later(dst []byte, n int) int {
	constrain.NoPanic()
	_ = n + 1
	if n < 0 || n >= len(dst) {
		return 0
	}
	dst[n] = 1
	n = n + 1
	if n >= len(dst) {
		return n
	}
	dst[n] = 2
	return n
}

// The bytes search helpers return -1 or an index into their first argument,
// and Ext returns a suffix of its path.
func LineEnd(data []byte) []byte {
	constrain.NoPanic()
	if i := bytes.IndexAny(data, "\r\n"); i >= 0 {
		return data[:i+1]
	}
	if i := bytes.LastIndexAny(data, "/."); i >= 0 {
		return data[i:]
	}
	if i := bytes.IndexRune(data, 'é'); i >= 0 {
		return data[i+1:]
	}
	return nil
}

func LineEndUnchecked(data []byte) byte {
	constrain.NoPanic()
	i := bytes.IndexAny(data, "\r\n")
	return data[i] // want `cannot prove the index is in range`
}

func Stem(p string) string {
	constrain.NoPanic()
	return p[:len(p)-len(filepath.Ext(p))]
}

func PastExt(p string) string {
	constrain.NoPanic()
	return p[len(filepath.Ext(p))+1:] // want `cannot prove the slice bounds are in range`
}

func ParseIndex(xs []int, i int) (int, error) {
	constrain.Ensures(func(v int, err error) bool { return err != nil || 0 <= v && v < len(xs) })
	if i < 0 {
		return -1, errors.New("negative")
	}
	if i >= len(xs) {
		return -1, fmt.Errorf("index %d out of range", i)
	}
	return i, nil
}
