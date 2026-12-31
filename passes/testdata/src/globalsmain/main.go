package main

import "miren.dev/proof/constrain"

type Base struct {
	Base int
	Name string
}

// Package main cannot be imported, so exported globals that main never mutates
// or escapes are effectively immutable too.
var Bases = [...]Base{
	{Base: 2, Name: "bin"},
	{Base: 8, Name: "oct"},
	{Base: 10, Name: "dec"},
}

var Mutated = [...]Base{{Base: 10}}

func DefaultBase() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 10 && len(b.Name) == 3 })
	return Bases[2]
}

func MutatedBase() Base {
	constrain.Ensures(func(b Base) bool { return b.Base == 10 })
	return Mutated[0] // want `cannot prove postcondition b.Base == 10`
}

func main() {
	Mutated[0].Base = 0
}
