// Package plain has no contracts, like the standard library.
package plain

type Namer interface{ Name() string }

// Describe calls through an interface, as fmt does with String methods.
func Describe(n Namer) string { return n.Name() }
