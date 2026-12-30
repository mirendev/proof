// Package optout doesn't import constrain and -checked=optin/... doesn't
// name it, so nothing is reported.
package optout

import "os"

func Leaky(name string) {
	f, _ := os.Open(name)
	_ = f
}
