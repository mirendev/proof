// Package needspkg reaches nothing unless a function says otherwise.
package needspkg

import (
	"time"

	"miren.dev/proof/constrain"
)

func _() {
	constrain.Needs()
}

var start = time.Now() // want `Needs: calls time.Now, which needs Clock`

// start holds a time, not a way to read the clock, so using it reaches
// nothing.
func Elapsed() time.Duration {
	return time.Since(start) // want `Needs: calls time.Since, which needs Clock`
}

func Started() int64 { return start.Unix() }

func Real() time.Time { // want Real:"needs\\(Clock via time.Now\\)"
	constrain.Needs(constrain.Clock)
	return time.Now()
}

func Pure(d time.Duration) time.Duration { return d * 2 }

func init() {
	_ = Real() // want `Needs: calls needspkg.Real, which needs Clock`
}
