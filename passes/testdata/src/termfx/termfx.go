package termfx

import (
	"errors"
	"fmt"
	"strings"

	"miren.dev/proof/constrain"
)

func Leaf(n int) int {
	constrain.Terminates()
	return n + 1
}

func Plain(n int) int { return n }

type Shape interface{ Area() int }

func Calls(s Shape, f func() int, c chan int, x string) int {
	constrain.Terminates()
	n := Leaf(1) + len(strings.ToUpper(x))
	n += Plain(n) // want `^Terminates: calls termfx.Plain, which does not promise Terminates$`
	n += s.Area() // want `calls \(termfx.Shape\).Area through an interface, which does not promise NoBlock\|Terminates`
	n += f()      // want `Terminates: dynamic call through func\(\) int`
	<-c           // want `NoBlock: channel receive may block`
	go Plain(n)
	return n
}

func Fact(n int) int {
	constrain.Terminates()
	if n <= 0 {
		return 1
	}
	return n * Fact(n-1) // want `Terminates: calls Fact, which can call Fact again; recursion isn't supported`
}

func Even(n int) bool {
	constrain.Terminates()
	if n == 0 {
		return true
	}
	return Odd(n - 1) // want `calls Odd, which can call Even again`
}

func Odd(n int) bool {
	constrain.Terminates()
	if n == 0 {
		return false
	}
	return Even(n - 1) // want `calls Even, which can call Odd again`
}

func Uses() int {
	constrain.Terminates()
	return Leaf(2) + Leaf(3)
}

func Loopy(n int) int {
	constrain.Terminates()
	g := func() int { return Loopy(n - 1) } // want `calls Loopy, which can call Loopy again`
	return g()
}

// NoOverflow is about the function's own arithmetic, so it asks nothing of
// what it calls.
func Wraps(n int) int {
	constrain.NoOverflow()
	return Plain(n)
}

func NewErr(b bool) error {
	constrain.NoBlock()
	constrain.NoPanic()
	constrain.NoWrite()
	constrain.Terminates()
	if b {
		return errors.New("bad")
	}
	return nil
}

func NewErrAlloc() error {
	constrain.NoAlloc()
	return errors.New("bad") // want `NoAlloc: calls errors.New, which does not promise NoAlloc`
}

func ErrorfEffects(x int) error {
	constrain.NoPanic()
	constrain.Terminates()
	return fmt.Errorf("bad: %d", x) // want `calls fmt.Errorf, which does not promise NoBlock\|NoPanic\|Terminates`
}
