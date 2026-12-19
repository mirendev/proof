package app

import (
	"example/lib"

	"miren.dev/proof/constrain"
)

type Discard struct{}

func (Discard) Record(n int) { constrain.NoBlock() }

type Chan struct{ c chan int }

func (s Chan) Record(n int) { s.c <- n }

func Serve(s lib.Sink, n int) {
	constrain.NoBlock()
	s.Record(n)
}

func Wire(c chan int) {
	Serve(Discard{}, 1)
	// Flagged: Chan's Record sends on a channel, so Chan can't be a Sink.
	Serve(Chan{c}, 2)
}
