// Package rec has NoPanic functions that recurse, which proofreport lists
// because NoPanic doesn't rule out a stack overflow.
package rec

import "miren.dev/proof/constrain"

// Decode recurses once per nested tag, as edb's datom.Decode did.
func Decode(b []byte) int {
	constrain.NoPanic()
	if len(b) == 0 || b[0] != 0x40 {
		return 0
	}
	return 1 + Decode(b[1:])
}

// Even and Odd keep NoPanic by inference and call each other.
func Even(n uint) bool {
	if n == 0 {
		return true
	}
	return Odd(n - 1)
}

func Odd(n uint) bool {
	if n == 0 {
		return false
	}
	return Even(n - 1)
}

type node struct{ l, r *node }

// Depth keeps NoPanic for any receiver, since it checks for nil.
func (n *node) Depth() int {
	if n == nil {
		return 0
	}
	return 1 + max(n.l.Depth(), n.r.Depth())
}

// Fail recurses but may panic, so NoPanic isn't at stake.
func Fail(n int) int {
	if n < 0 {
		panic("negative")
	}
	if n == 0 {
		return 0
	}
	return Fail(n - 1)
}

// Leaf keeps NoPanic and calls Decode, but Decode never calls Leaf back.
func Leaf(b []byte) int {
	constrain.NoPanic()
	return Decode(b)
}
