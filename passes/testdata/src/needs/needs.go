package needs

import (
	"fmt"
	"log"
	"math/rand"
	"os"
	"time"

	"miren.dev/proof/constrain"
	"needsdep"
)

type Clock interface{ Now() time.Time }

type realClock struct{}

func (realClock) Now() time.Time { return time.Now() } // want Now:"needs\\(Clock via time.Now\\)"

func Direct() time.Time {
	constrain.Needs()
	return time.Now() // want `Needs: calls time.Now, which needs Clock`
}

func Allowed() time.Time { // want Allowed:"needs\\(Clock via time.Now\\)"
	constrain.Needs(constrain.Clock)
	return time.Now()
}

func helper() int64 { return time.Now().Unix() } // want helper:"needs\\(Clock via time.Now\\)"

func Indirect() int64 {
	constrain.Needs()
	return helper() // want `Needs: calls needs.helper, which needs Clock \(through time.Now\)`
}

func Imported() ([]byte, int64, int) { // want Imported:"needs\\(Fs via os.ReadFile\\)"
	constrain.Needs(constrain.Fs)
	b, _ := needsdep.Load("x")
	return b, needsdep.Twice(), needsdep.Pure(1) // want `Needs: calls needsdep.Twice, which needs Clock \(through time.Now\)`
}

// Through an interface, the caller chose the clock.
func Injected(c Clock) time.Time {
	constrain.Needs()
	return c.Now()
}

func Through(f func() time.Time) time.Time {
	constrain.Needs()
	return f()
}

func Converts() Clock {
	constrain.Needs()
	return realClock{} // want `Needs: converts needs.realClock to needs.Clock, which needs Clock \(through time.Now\)`
}

func Value() time.Time {
	constrain.Needs()
	return Through(time.Now) // want `Needs: uses time.Now as a value, which needs Clock`
}

func Closure() func() string {
	constrain.Needs()
	return func() string {
		return os.Getenv("HOME") // want `Needs: calls os.Getenv, which needs Env`
	}
}

func Print(x int) string {
	constrain.Needs()
	fmt.Println(x) // want `Needs: calls fmt.Println, which needs Fs \(through os.Stdout\)`
	return fmt.Sprintf("%d", x)
}

func Global() {
	constrain.Needs()
	fmt.Fprintln(needsdep.Out, "hi") // want `Needs: uses needsdep.Out, which needs Fs \(through os.Stderr\)`
	needsdep.Count++
}

func Random() int {
	constrain.Needs()
	r := rand.New(rand.NewSource(1))
	return r.Intn(10) + rand.Intn(10) // want `Needs: calls math/rand.Intn, which needs Random`
}

func Times(t time.Time, d time.Duration) string {
	constrain.Needs()
	return t.Add(d).Format(time.RFC3339) + d.String()
}

func Now[C Clock](c C) time.Time {
	constrain.Needs()
	return c.Now()
}

func Instantiates() time.Time {
	constrain.Needs()
	return Now(realClock{}) // want `Needs: instantiates needs.Now with needs.realClock, which needs Clock \(through time.Now\)`
}

func Both() { // want Both:"needs\\(Fs via os.ReadFile, Net via needs.Both\\)"
	constrain.Needs(constrain.Fs | constrain.Net)
	_, _ = os.ReadFile("x")
}

func Trusted() time.Time { // want Trusted:"needs\\(Clock via time.Now\\)"
	constrain.Trusted("the caller replaces the clock in tests")
	constrain.Needs(constrain.Clock)
	return time.Now()
}

// log's package logger writes to os.Stderr, which its initializer stores.
func Log() { // want Log:"needs\\(Clock via time.Now\\)"
	constrain.Needs(constrain.Clock)
	log.Printf("x") // want `Needs: calls log.Printf, which needs Fs \(through os.Stderr\)`
}

func Bound() time.Time {
	constrain.Needs()
	return Through(realClock{}.Now) // want `Needs: uses \(needs.realClock\).Now as a value, which needs Clock \(through time.Now\)`
}
