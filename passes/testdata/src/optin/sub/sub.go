// Package sub matches -checked=optin/... too.
package sub

import "os"

func Leaky(name string) {
	f, _ := os.Open(name)
	_ = f
} // want `Release: returns without releasing the \*os.File from os.Open`
