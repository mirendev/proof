package lib

import "miren.dev/proof/constrain"

// Sink receives metrics on hot paths, so it must never block.
type Sink interface {
	Record(n int)
}

func _() {
	var s Sink
	constrain.Method(s.Record, constrain.NoBlock)
}
