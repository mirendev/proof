// Package needsdep doesn't use constrain; its facts come from its bodies.
package needsdep

import (
	"io"
	"os"
	"time"
)

func Load(name string) ([]byte, error) { // want Load:"needs\\(Fs via os.ReadFile\\)"
	return os.ReadFile(name)
}

func Stamp() int64 { // want Stamp:"needs\\(Clock via time.Now\\)"
	return time.Now().Unix()
}

// Twice reaches what Stamp does, through it.
func Twice() int64 { // want Twice:"needs\\(Clock via time.Now\\)"
	return Stamp() * 2
}

func Pure(x int) int { return x + 1 }

var Out io.Writer = os.Stderr // want Out:"needs\\(Fs via os.Stderr\\)"

var Count int
