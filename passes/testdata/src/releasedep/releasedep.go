// Package releasedep doesn't use constrain; its facts come from its bodies.
package releasedep

import "os"

func OpenLog(name string) (*os.File, error) { // want OpenLog:"owns\\(gives=\\[0\\] takes=\\[\\]\\)"
	return os.OpenFile(name, os.O_APPEND, 0)
}

func CloseIt(f *os.File) { // want CloseIt:"owns\\(gives=\\[\\] takes=\\[0\\]\\)"
	f.Close()
}

func Name(f *os.File) string { return f.Name() }

// Leaky leaks, but this package doesn't import constrain, so nothing is
// reported here.
func Leaky(name string) {
	f, _ := os.Open(name)
	_ = f
}
