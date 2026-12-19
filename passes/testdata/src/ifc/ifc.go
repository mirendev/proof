package ifc

import (
	"strings"
	"sync"

	"b"

	"miren.dev/proof/constrain"
)

type Reader interface {
	Read() int
}

type Loose interface{ Read() int }

type ReadWriter interface {
	Reader
	Write(int)
}

type Lener interface {
	Len() int
}

func _() {
	var r Reader
	constrain.Method(r.Read, constrain.NoBlock)
	var l Lener
	constrain.Method(l.Len, constrain.NoBlock)
}

type Quiet struct{ n int }

func (q Quiet) Read() int {
	constrain.NoBlock()
	return q.n
}

type PtrQuiet struct{ n int }

func (q *PtrQuiet) Read() int {
	constrain.NoBlock()
	return q.n
}

type Loud struct{ c chan int }

func (l Loud) Read() int { return <-l.c }

type Wrapped struct{ Quiet }

type Holder struct{ Reader }

type Size struct{}

func (Size) Size() int { return 1 }

type GoodSize struct{}

func (GoodSize) Size() int {
	constrain.NoBlock()
	constrain.NoPanic()
	return 1
}

var global Reader = Loud{} // want `NoBlock: converts ifc.Loud to ifc.Reader, but \(ifc.Loud\).Read does not promise NoBlock`

func Calls(r Reader, rw ReadWriter, lo Loose, s b.Sizer) int {
	constrain.NoBlock()
	n := r.Read() + rw.Read() + s.Size()
	rw.Write(1)          // want `calls \(ifc.ReadWriter\).Write through an interface, which does not promise NoBlock`
	return n + lo.Read() // want `calls \(ifc.Loose\).Read through an interface`
}

func use(Reader)       {}
func useLener(Lener)   {}
func useSizer(b.Sizer) {}
func useLoose(Loose)   {}

func Conversions(c chan int, x any, lo Loose, h Holder) Reader {
	use(Quiet{})
	use(&PtrQuiet{})
	use(Wrapped{})
	use(h)
	use(Loud{c})                 // want `NoBlock: converts ifc.Loud to ifc.Reader, but \(ifc.Loud\).Read does not promise NoBlock`
	use(lo)                      // want `NoBlock: converts ifc.Loose to ifc.Reader, but \(ifc.Loose\).Read does not promise NoBlock`
	use(x.(Reader))              // want `asserting to ifc.Reader can't check`
	if r, ok := x.(Reader); ok { // want `asserting to ifc.Reader can't check`
		use(r)
	}
	useLener(&strings.Builder{})
	useSizer(GoodSize{})
	useSizer(Size{}) // want `NoBlock\|NoPanic: converts ifc.Size to b.Sizer, but \(ifc.Size\).Size does not promise NoBlock\|NoPanic`
	useLoose(Loud{c})
	return Loud{c} // want `converts ifc.Loud to ifc.Reader`
}

func Generic[T Reader](t T) Reader {
	return t // want `converting type parameter T to ifc.Reader can't check`
}

type Counter struct {
	mu sync.Mutex
	n  int
}

func _() {
	var c Counter
	constrain.LockLevel(&c.mu, 1)
}
