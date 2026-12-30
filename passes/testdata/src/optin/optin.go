// Package optin doesn't import constrain, but -checked names it.
package optin

import "os"

func Leaky(name string) {
	f, _ := os.Open(name)
	_ = f
} // want `Release: returns without releasing the \*os.File from os.Open`
