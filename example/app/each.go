package app

import "example/lib"

func Sum(cs []*lib.Counter, out chan int) int {
	s := 0
	lib.Visit(cs, func(n int) { s += n })
	// Flagged: Visit requires f to be NoBlock, and this closure sends on a
	// channel.
	lib.Visit(cs, func(n int) { out <- n })
	return s
}
