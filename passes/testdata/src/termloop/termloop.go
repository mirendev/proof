package termloop

import "miren.dev/proof/constrain"

func Up(xs []int) int {
	constrain.Terminates()
	s := 0
	for i := 0; i < len(xs); i++ {
		s += xs[i]
	}
	return s
}

func Range(xs []int) int {
	constrain.Terminates()
	s := 0
	for i := range xs {
		s += xs[i]
	}
	return s
}

func Down(xs []int) int {
	constrain.Terminates()
	s := 0
	for i := len(xs) - 1; i >= 0; i-- {
		s += xs[i]
	}
	return s
}

func ByTwo() int {
	constrain.Terminates()
	s := 0
	for i := 0; i < 100; i += 2 {
		s++
	}
	return s
}

// With n = MaxInt, i += 2 wraps from MaxInt-1 to a negative number.
func ByTwoWraps(n int) int {
	constrain.Terminates()
	s := 0
	for i := 0; i < n; i += 2 { // want `cannot prove this loop ends`
		s++
	}
	return s
}

func NotEqual(xs []int) int {
	constrain.Terminates()
	s := 0
	for i := 0; i != len(xs); i++ {
		s++
	}
	return s
}

func Nested() int {
	constrain.Terminates()
	s := 0
	for i := 0; i < 10; i++ {
		for j := i; j < 10; j++ {
			s++
		}
	}
	return s
}

func Doubling(n int) int {
	constrain.Terminates()
	s := 0
	for i := 0; i < n; i *= 2 { // want `cannot prove this loop ends`
		s++
	}
	return s
}

func Forever() {
	constrain.Terminates()
	for { // want `cannot prove this loop ends`
	}
}

func Skips(xs []int) int {
	constrain.Terminates()
	s := 0
	for i := 0; i < len(xs); { // want `cannot prove this loop ends`
		if xs[i] > 0 {
			s++
			continue
		}
		i++
	}
	return s
}

func PastEnd(xs []int) int {
	constrain.Terminates()
	s := 0
	for i := 1; i != len(xs); i++ { // want `cannot prove this loop ends`
		s++
	}
	return s
}

type V struct{ xs []int }

// The bound grows, but i < len can't pass MaxInt, so i++ never wraps and
// the loop still ends.
func Growing(v *V) {
	constrain.Requires(func() bool { return v != nil })
	constrain.Terminates()
	for i := 0; i < len(v.xs); i++ {
		v.xs = append(v.xs, i)
	}
}

func Fixed(v *V) int {
	constrain.Requires(func() bool { return v != nil })
	constrain.Terminates()
	s := 0
	n := len(v.xs)
	for i := 0; i < n; i++ {
		s += i
	}
	return s
}

func limit() int {
	constrain.Terminates()
	return 10
}

func CallBound() int {
	constrain.Terminates()
	s := 0
	for i := 0; i < limit(); i++ {
		s++
	}
	return s
}

type Node struct{ next *Node }

// s++ could wrap on a cyclic list, so nothing bounds the passes.
func Walk(n *Node) int {
	constrain.Terminates()
	s := 0
	for n != nil { // want `cannot prove this loop ends`
		n = n.next
		s++
	}
	return s
}

func WalkCapped(n *Node) int {
	constrain.Terminates()
	s := 0
	for n != nil && s < 100 {
		n = n.next
		s++
	}
	return s
}

func Unsigned(n uint8) int {
	constrain.Terminates()
	s := 0
	for i := uint8(0); i <= n; i++ { // want `cannot prove this loop ends`
		s++
	}
	return s
}

func Goto(n int) int { // want `a loop that goto enters in the middle can't be checked`
	constrain.Terminates()
	i := 0
	if n > 5 {
		goto mid
	}
top:
	i++
mid:
	i++
	if i < n {
		goto top
	}
	return i
}

func Closure(n int) func() {
	constrain.Terminates()
	return func() {
		for { // want `cannot prove this loop ends`
		}
	}
}

func Unchecked(n int) int {
	s := 0
	for {
		s++
	}
}

func RangeInt(n int) int {
	constrain.Terminates()
	s := 0
	for range n {
		s++
	}
	return s
}

func RangeString(s string) int {
	constrain.Terminates()
	n := 0
	for _, r := range s {
		if r == 'a' {
			n++
		}
	}
	return n
}

func RangeMapReadOnly(m map[string]int) int {
	constrain.Terminates()
	sum := 0
	for _, v := range m {
		sum += v
	}
	return sum
}

func RangeMapMutates(m map[string]int) {
	constrain.Terminates()
	for k := range m { // want `cannot prove this loop ends`
		m[k+"x"] = 1
	}
}
