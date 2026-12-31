package lk

import (
	"errors"
	"maps"
	"slices"
	"sort"
	"strings"
	"sync"
	"time"

	"b"
	"plain"

	"miren.dev/proof/constrain"
)

type Counter struct {
	mu   sync.Mutex
	n    int
	free int
}

type Bank struct {
	mu    sync.Mutex
	total int
}

type Cache struct {
	mu sync.RWMutex
	m  map[string]int
}

func _() {
	var c Counter
	constrain.GuardedBy(&c.n, &c.mu)
	constrain.LockLevel(&c.mu, 2)
	var k Bank
	constrain.GuardedBy(&k.total, &k.mu)
	constrain.LockLevel(&k.mu, 3)
	var ca Cache
	constrain.GuardedBy(&ca.m, &ca.mu)
}

func (c *Counter) Inc() { // want Inc:`acquires\(max=2 unknown=false\)`
	c.mu.Lock()
	c.n++
	c.free++
	c.mu.Unlock()
	c.free++
}

func (c *Counter) IncDefer() int { // want IncDefer:`max=2`
	c.mu.Lock()
	defer c.mu.Unlock()
	c.n++
	return c.n
}

func (c *Counter) Racy() int {
	return c.n // want `reads c.n without holding c.mu`
}

func (c *Counter) RacyWrite() {
	c.n = 1 // want `writes c.n without holding c.mu`
}

func (c *Counter) incLocked() {
	constrain.Holds(func() *sync.Mutex { return &c.mu })
	c.n++
}

func (c *Counter) Twice() { // want Twice:`max=2`
	c.mu.Lock()
	c.incLocked()
	c.mu.Unlock()
	c.incLocked() // want `calls incLocked without holding c.mu`
}

func (c *Counter) Leak() { // want Leak:`max=2`
	c.mu.Lock()
} // want `may return holding c.mu`

func (c *Counter) Double() { // want Double:`max=2`
	c.mu.Lock()
	c.mu.Lock() // want `locks c.mu, which it may already hold`
	c.mu.Unlock()
}

func (c *Counter) Releases() {
	constrain.Holds(func() *sync.Mutex { return &c.mu })
	c.mu.Unlock()
} // want `may return without c.mu, which its caller holds`

func (c *Counter) NoLock() {
	c.mu.Unlock() // want `unlocks c.mu, which it doesn't hold`
}

func Branch(c *Counter, x bool) { // want Branch:`max=2`
	if x {
		c.mu.Lock()
	}
	c.n++ // want `reads c.n without holding c.mu`
	if x {
		c.mu.Unlock()
	}
} // want `may return holding c.mu`

func Other(a, z *Counter) { // want Other:`max=2`
	a.mu.Lock()
	z.n++ // want `reads z.n without holding z.mu`
	a.mu.Unlock()
}

func Loop(cs []*Counter) { // want Loop:`max=2`
	for _, c := range cs {
		c.mu.Lock()
		c.n++
		c.mu.Unlock()
	}
}

func New() *Counter {
	c := &Counter{n: 1}
	return c
}

func Local() int {
	var c Counter
	c.n = 3
	return c.n
}

func Escaped(c *Counter) {
	p := &c.n
	*p = 2 // want `writes c.n without holding c.mu`
}

func (ca *Cache) Get(k string) int {
	ca.mu.RLock()
	defer ca.mu.RUnlock()
	return ca.m[k]
}

func (ca *Cache) Put(k string, v int) {
	ca.mu.RLock()
	ca.m[k] = v // want `writes ca.m holding only a read lock on ca.mu`
	ca.m = nil  // want `writes ca.m holding only a read lock on ca.mu`
	ca.mu.RUnlock()
}

func (ca *Cache) get(k string) int {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	return ca.m[k]
}

func (ca *Cache) Use(k string) int {
	ca.mu.Lock()
	defer ca.mu.Unlock()
	return ca.get(k)
}

func (k *Bank) Deposit(n int) { // want Deposit:`acquires\(max=3 unknown=false\)`
	k.mu.Lock()
	k.total += n
	k.mu.Unlock()
}

func Order(k *Bank, c *Counter) { // want Order:`acquires\(max=3`
	k.mu.Lock()
	c.mu.Lock()
	c.n = k.total
	c.mu.Unlock()
	k.mu.Unlock()
}

func BadOrder(k *Bank, c *Counter) { // want BadOrder:`max=3`
	c.mu.Lock()
	k.mu.Lock() // want `locks k.mu \(level 3\) while holding c.mu \(level 2\)`
	k.mu.Unlock()
	c.mu.Unlock()
}

// f is only called, so it is inferred Scoped: what it acquires is charged to
// each call of CallWhileHolding, and its summary is not unknown.
func CallWhileHolding(k *Bank, c *Counter, s *b.Shared, f func()) { // want CallWhileHolding:`acquires\(max=5 unknown=false\)`
	c.mu.Lock()
	k.Deposit(1) // want `calls Deposit, which may acquire a lock of level 3, while holding c.mu \(level 2\)`
	s.Bump()     // want `calls Bump, which may acquire a lock of level 5`
	f()          // want `calls through an unknown target while holding c.mu`
	c.mu.Unlock()
	f()
}

func Imported(s *b.Shared) int { // want Imported:`max=5`
	s.Mu.Lock()
	n := s.N
	s.Mu.Unlock()
	return n + s.N // want `reads s.N without holding s.Mu`
}

func Spawn(c *Counter) { // want Spawn:`max=2`
	c.mu.Lock()
	go c.incLocked() // want `a goroutine doesn't share its creator's locks`
	c.mu.Unlock()
}

type Embedded struct {
	sync.Mutex
	n int
}

func _() {
	var e Embedded
	constrain.GuardedBy(&e.n, &e.Mutex)
}

func (e *Embedded) Inc() {
	e.Lock()
	e.n++
	e.Unlock()
	e.n++ // want `reads e.n without holding e.Mutex`
}

func Closure(c *Counter) { // want Closure:`max=2`
	c.mu.Lock()
	// A closure is checked on its own, so it doesn't see its parent's lock.
	func() {
		c.n++ // want `without holding`
	}()
	c.mu.Unlock()
}

type Notifier interface{ Notify() }

type Hook interface{ Fire() }

func _() {
	var n Notifier
	constrain.Method(n.Notify, constrain.NoBlock)
}

func Notify(c *Counter, n Notifier, h Hook) { // want Notify:`acquires\(max=2 unknown=true\)`
	c.mu.Lock()
	n.Notify()
	h.Fire() // want `calls through an unknown target while holding c.mu`
	c.mu.Unlock()
}

func Visit(c *Counter, f func()) { // want Visit:`max=2`
	constrain.Func(f, constrain.NoBlock)
	c.mu.Lock()
	f()
	c.mu.Unlock()
}

func (c *Counter) Lock() { // want Lock:`max=2`
	constrain.Acquires(func() *sync.Mutex { return &c.mu })
	c.mu.Lock()
}

func (c *Counter) Unlock() {
	constrain.Releases(func() *sync.Mutex { return &c.mu })
	c.n++ // still held here
	c.mu.Unlock()
}

func (c *Counter) BadLock() { // want BadLock:`max=2`
	constrain.Acquires(func() *sync.Mutex { return &c.mu })
	if c.free > 0 {
		c.mu.Lock()
	}
} // want `may return without c.mu, which it promises to acquire`

func (c *Counter) BadUnlock() {
	constrain.Releases(func() *sync.Mutex { return &c.mu })
} // want `may return holding c.mu`

func (c *Counter) DeferUnlock() {
	constrain.Releases(func() *sync.Mutex { return &c.mu })
	defer c.mu.Unlock()
	c.n++
}

func Wrappers(c *Counter, k *Bank, s *b.Shared) { // want Wrappers:`max=5`
	c.Lock()
	c.n++
	c.Unlock()
	c.n++ // want `reads c.n without holding c.mu`
	c.Lock()
	defer c.Unlock()
	c.Lock()     // want `locks c.mu, which it may already hold`
	k.Deposit(1) // want `calls Deposit, which may acquire a lock of level 3`
	s.Lock()     // want `locks s.Mu \(level 5\) while holding c.mu \(level 2\)`
	s.N++
	s.Unlock()
}

func Forgets(c *Counter) { // want Forgets:`max=2`
	c.Lock()
} // want `may return holding c.mu`

func UnlockFree(c *Counter) {
	c.Unlock() // want `calls Unlock without holding c.mu`
}

func Imports(s *b.Shared) int { // want Imports:`max=5`
	s.Lock()
	defer s.Unlock()
	return s.N
}

func (ca *Cache) RLock() {
	constrain.AcquiresRead(func() *sync.RWMutex { return &ca.mu })
	ca.mu.RLock()
}

func (ca *Cache) RUnlock() {
	constrain.ReleasesRead(func() *sync.RWMutex { return &ca.mu })
	ca.mu.RUnlock()
}

func ReadWrap(ca *Cache) int {
	ca.RLock()
	n := len(ca.m)
	ca.m = nil // want `writes ca.m holding only a read lock on ca.mu`
	ca.RUnlock()
	return n
}

type named struct{}

func (named) Name() string { return "n" }

// sum calls through a func value, but promises not to block.
func sum(f func() int) int { // want sum:`unknown=true`
	constrain.NoBlock()
	constrain.Trusted("f only does arithmetic")
	return f()
}

func CallsWithoutLocks(c *Counter) { // want CallsWithoutLocks:`acquires\(max=2 unknown=false\)`
	c.mu.Lock()
	_ = plain.Describe(named{})
	_ = sum(func() int { return 1 })
	c.mu.Unlock()
}

// Search calls f only while it runs.
func Search(keys []string, f func(string) bool) bool {
	constrain.Func(f, constrain.Scoped)
	for _, k := range keys {
		if f(k) {
			return true
		}
	}
	return false
}

// Later may keep f.
func Later(keys []string, f func(string) bool) bool {
	constrain.Func(f, constrain.NoBlock)
	kept = f
	return f(keys[0])
}

// searchPlain has no contract, but its body only calls f, so f is inferred
// Scoped and a closure passed to it is checked under its creator's locks.
func searchPlain(keys []string, f func(string) bool) bool {
	for _, k := range keys {
		if f(k) {
			return true
		}
	}
	return false
}

func (ca *Cache) HasPlain(keys []string) bool {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	return searchPlain(keys, func(k string) bool { return ca.m[k] > 0 })
}

var kept func(string) bool

func (ca *Cache) Has(keys []string) bool {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	return Search(keys, func(k string) bool { return ca.m[k] > 0 })
}

func (ca *Cache) HasUnlocked(keys []string) bool {
	return Search(keys, func(k string) bool {
		return ca.m[k] > 0 // want `reads ca.m without holding`
	})
}

func (ca *Cache) HasKept(keys []string) bool {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	f := func(k string) bool {
		return ca.m[k] > 0 // want `reads ca.m without holding`
	}
	kept = f
	return Search(keys, f)
}

func (ca *Cache) HasLater(keys []string) bool {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	return Later(keys, func(k string) bool {
		return ca.m[k] > 0 // want `reads ca.m without holding`
	})
}

func (ca *Cache) Write(keys []string) {
	constrain.Holds(func() *sync.RWMutex { return &ca.mu })
	Search(keys, func(k string) bool {
		ca.m[k] = 1
		return false
	})
}

func (ca *Cache) WriteUnderRead(keys []string) {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	Search(keys, func(k string) bool {
		ca.m = nil // want `writes ca.m holding only a read lock on ca.mu`
		return false
	})
}

func (ca *Cache) Relock(keys []string) {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	Search(keys, func(k string) bool {
		ca.mu.RLock() // want `locks ca.mu, which it may already hold`
		ca.mu.RUnlock()
		return false // want `may return without ca.mu`
	})
}

func (ca *Cache) Drops(keys []string) {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	Search(keys, func(k string) bool {
		ca.mu.RUnlock()
		return false // want `may return without ca.mu, which its caller holds`
	})
}

// SearchUnlocked releases ca.mu before it calls f.
func (ca *Cache) SearchUnlocked(f func()) {
	constrain.ReleasesRead(func() *sync.RWMutex { return &ca.mu })
	constrain.Func(f, constrain.Scoped)
	ca.mu.RUnlock()
	f()
}

func (ca *Cache) AfterRelease() {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	ca.SearchUnlocked(func() {
		_ = ca.m["a"] // want `reads ca.m without holding`
	})
	ca.mu.RLock()
}

// SearchHeld keeps ca.mu held while calling f, so a Scoped closure inherits it.
func (ca *Cache) SearchHeld(f func()) {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	constrain.Func(f, constrain.Scoped)
	f()
}

// SearchRelock drops and retakes ca.mu around f, so a Scoped closure must not inherit it.
func (ca *Cache) SearchRelock(f func()) {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	constrain.Func(f, constrain.Scoped)
	ca.mu.RUnlock()
	f()
	ca.mu.RLock()
}

func (ca *Cache) UnderHeld() {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	ca.SearchHeld(func() {
		_ = ca.m["a"]
	})
}

func (ca *Cache) UnderRelock() {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	ca.SearchRelock(func() {
		_ = ca.m["a"] // want `reads ca.m without holding`
	})
}

func (k *Bank) Each(f func()) {
	constrain.Func(f, constrain.Scoped)
	f()
}

func (c *Counter) DepositUnder(k *Bank) { // want DepositUnder:`acquires\(max=3 unknown=false\)`
	c.mu.Lock()
	k.Each(func() { k.Deposit(1) }) // want `calls Each, which may acquire a lock of level 3, while holding c.mu \(level 2\)`
	k.Each(func() {})
	c.mu.Unlock()
}

func (c *Counter) Under(f func()) { // want Under:`acquires\(max=2 unknown=false\)`
	constrain.Func(f, constrain.Scoped)
	c.mu.Lock()
	f() // want `calls through an unknown target while holding c.mu`
	c.mu.Unlock()
}

type Check func(string) bool

func SearchCheck(keys []string, f Check) bool {
	constrain.Func(f, constrain.Scoped)
	return len(keys) > 0 && f(keys[0])
}

func (ca *Cache) HasCheck(keys []string) bool {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	return SearchCheck(keys, func(k string) bool { return ca.m[k] > 0 })
}

func (ca *Cache) HasCheckKept(keys []string) bool {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	var f Check = func(k string) bool {
		return ca.m[k] > 0 // want `reads ca.m without holding`
	}
	kept = f
	return SearchCheck(keys, f)
}

func (ca *Cache) PassesNamed(keys []string) bool {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	return Search(keys, isEmpty) && SearchCheck(keys, nil) && strings.HasPrefix(keys[0], "a")
}

func isEmpty(s string) bool { return s == "" }

type Table struct {
	mu  sync.RWMutex
	m   map[string]int
	xs  []int
	arr [4]int
}

func _() {
	var t Table
	constrain.GuardedBy(&t.m, &t.mu)
	constrain.GuardedBy(&t.xs, &t.mu)
	constrain.GuardedBy(&t.arr, &t.mu)
}

func (t *Table) ReadAll(k string, i int) int {
	constrain.HoldsRead(func() *sync.RWMutex { return &t.mu })
	return t.m[k] + t.xs[i] + t.arr[i] + len(t.m)
}

func (t *Table) WriteAll(k string, i int) {
	constrain.Holds(func() *sync.RWMutex { return &t.mu })
	t.m[k] = 1
	delete(t.m, k)
	clear(t.m)
	t.xs[i] = 1
	t.xs[i]++
	t.arr[i] = 1
	clear(t.xs)
}

func (t *Table) WriteUnderRead(k string, i int) {
	constrain.HoldsRead(func() *sync.RWMutex { return &t.mu })
	t.m[k] = 1     // want `writes t.m holding only a read lock on t.mu`
	delete(t.m, k) // want `writes t.m holding only a read lock on t.mu`
	clear(t.m)     // want `writes t.m holding only a read lock on t.mu`
	t.xs[i] = 1    // want `writes t.xs holding only a read lock on t.mu`
	t.arr[i] = 1   // want `writes t.arr holding only a read lock on t.mu`
	m := t.m       // want `writes t.m holding only a read lock on t.mu`
	m[k] = 2
}

func (t *Table) WriteUnlocked(k string) {
	t.m[k] = 1 // want `writes t.m without holding t.mu`
}

func (t *Table) MoreReads(dst []int) int {
	constrain.HoldsRead(func() *sync.RWMutex { return &t.mu })
	n := copy(dst, t.xs)
	for k := range t.m {
		n += len(k)
	}
	return n + t.xs[1:][0]
}

func (t *Table) MoreWrites(src []int) {
	constrain.HoldsRead(func() *sync.RWMutex { return &t.mu })
	copy(t.xs, src) // want `writes t.xs holding only a read lock`
	t.xs[1:][0] = 1 // want `writes t.xs holding only a read lock`
	bump(&t.xs[0])  // want `writes t.xs holding only a read lock`
	_ = t.arr[1]
}

func bump(p *int) { *p++ }

func (t *Table) Sorted() {
	constrain.Holds(func() *sync.RWMutex { return &t.mu })
	sort.Slice(t.xs, func(i, j int) bool { return t.xs[i] < t.xs[j] })
}

func (t *Table) Find(v int) int {
	constrain.HoldsRead(func() *sync.RWMutex { return &t.mu })
	return slices.IndexFunc(t.xs, func(x int) bool { return t.m["k"] == x })
}

func (t *Table) Init(once *sync.Once) {
	constrain.Holds(func() *sync.RWMutex { return &t.mu })
	once.Do(func() { t.m = map[string]int{} })
}

func (t *Table) Later() {
	constrain.HoldsRead(func() *sync.RWMutex { return &t.mu })
	time.AfterFunc(time.Second, func() {
		_ = t.m["k"] // want `reads t.m without holding`
	})
	_ = sync.OnceFunc(func() {
		_ = t.xs[0] // want `reads t.xs without holding`
	})
}

func (c *Counter) SortDeposit(k *Bank, xs []int) { // want SortDeposit:`acquires\(max=3 unknown=false\)`
	c.mu.Lock()
	sort.Slice(xs, func(i, j int) bool { // want `calls Slice, which may acquire a lock of level 3, while holding c.mu \(level 2\)`
		k.Deposit(1)
		return false
	})
	c.mu.Unlock()
}

var global sync.Mutex

func MaybeLock(shared bool) {
	if shared {
		global.Lock()
		defer global.Unlock()
	}
}

func MaybeLockWrongBranch(shared bool) {
	if shared {
		global.Lock()
	} else {
		defer global.Unlock()
	}
} // want `may return holding global`

// Iterators from maps and slices take no locks and call yield only during
// the call, so passing one on, or ranging over one, keeps the caller's
// locks.
func (ca *Cache) SortedKeys() []string {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	return slices.Sorted(maps.Keys(ca.m))
}

func (ca *Cache) Sum() int {
	constrain.HoldsRead(func() *sync.RWMutex { return &ca.mu })
	n := 0
	for k := range maps.Keys(ca.m) {
		n += ca.m[k]
	}
	return n
}

func (c *Counter) SortedUnder(xs []int) []int { // want SortedUnder:`acquires\(max=2 unknown=false\)`
	c.mu.Lock()
	defer c.mu.Unlock()
	for range slices.Values(xs) {
		c.n++
	}
	return slices.Sorted(slices.Values(xs))
}

func (c *Counter) RangeDeposit(k *Bank, xs []int) { // want RangeDeposit:`acquires\(max=3 unknown=false\)`
	c.mu.Lock()
	for range slices.Values(xs) { // want `calls the iterator from slices.Values, which may acquire a lock of level 3, while holding c.mu \(level 2\)`
		k.Deposit(1)
	}
	c.mu.Unlock()
}

func keysOf(m map[string]int) func(func(string) bool) {
	return func(yield func(string) bool) {
		for k := range m {
			if !yield(k) {
				return
			}
		}
	}
}

// keysOf's result only reads m and calls yield, so inference gives it the
// same contract as an iterator in the table.
func (c *Counter) RangeLocal(m map[string]int) { // want RangeLocal:`acquires\(max=2 unknown=false\)`
	c.mu.Lock()
	for range keysOf(m) {
		c.n++
	}
	c.mu.Unlock()
}

var waits chan int

// An iterator that may block may take any lock.
func waiting() func(func(int) bool) {
	return func(yield func(int) bool) { yield(<-waits) }
}

func (c *Counter) RangeWaiting() { // want RangeWaiting:`acquires\(max=2 unknown=true\)`
	c.mu.Lock()
	for range waiting() { // want `calls through an unknown target while holding c.mu`
	}
	c.mu.Unlock()
}

// A lock reached through a pointer field: each f.d is a new load, but they
// name one lock while nothing in the function assigns d.
type disk struct {
	mu sync.Mutex
	n  int
}

func _() {
	var d disk
	constrain.GuardedBy(&d.n, &d.mu)
}

type file struct{ d, other *disk }

func (f *file) Bump() {
	f.d.mu.Lock()
	defer f.d.mu.Unlock()
	f.d.n++
}

func (f *file) Swap() {
	f.d.mu.Lock()
	f.d = f.other
	f.d.mu.Unlock() // want `unlocks f.d.mu, which it doesn't hold`
} // want `may return holding f.d.mu`

func (f *file) Mixed() {
	f.d.mu.Lock()
	f.other.n++ // want `f.other.n without holding f.other.mu`
	f.d.mu.Unlock()
}

// A method on a struct embedded by value checks its own accesses, so
// calling it through the field isn't an access by the caller.
type table struct {
	mu sync.Mutex
	m  map[int]int
}

func _() {
	var t table
	constrain.GuardedBy(&t.m, &t.mu)
}

func (t *table) set(k int) {
	t.mu.Lock()
	t.m[k] = 1
	t.mu.Unlock()
}

func touch(m *map[int]int) {}

type engine struct{ tab table }

func (e *engine) Set() { e.tab.set(1) }

func (e *engine) Direct() {
	e.tab.m = nil   // want `writes e.tab.m without holding e.tab.mu`
	touch(&e.tab.m) // want `writes e.tab.m without holding e.tab.mu`
}

// NoLock: a target that may block, such as on a disk, but takes no leveled
// lock, so lock holders may call it.
type Syncer interface{ Sync() }

func _() {
	var s Syncer
	constrain.Method(s.Sync, constrain.NoLock)
}

type platter struct{}

func (platter) Sync() { time.Sleep(time.Millisecond) }

type cachedDisk struct{ ca *Cache }

// Cache.mu has no level, so taking it keeps NoLock.
func (d cachedDisk) Sync() {
	d.ca.mu.Lock()
	d.ca.m = nil
	d.ca.mu.Unlock()
}

type countingDisk struct{ c *Counter }

func (d countingDisk) Sync() { d.c.Inc() } // want Sync:`max=2`

func Commit(c *Counter, s Syncer) { // want Commit:`max=2`
	c.mu.Lock()
	s.Sync()
	c.mu.Unlock()
}

type plainSyncer interface{ Sync() }

func UseDisks(c *Counter, ca *Cache) { // want UseDisks:`max=2`
	Commit(c, platter{})
	Commit(c, cachedDisk{ca})
	Commit(c, countingDisk{c}) // want `NoLock: converts lk.countingDisk to lk.Syncer, but \(lk.countingDisk\).Sync may acquire a lock of level 2`
	var p plainSyncer = platter{}
	Commit(c, p) // want `NoLock: converts lk.plainSyncer to lk.Syncer, but \(lk.plainSyncer\).Sync does not promise NoLock`
}

func WithSync(c *Counter, f func()) { // want WithSync:`max=2`
	constrain.Func(f, constrain.NoLock)
	c.mu.Lock()
	f()
	c.mu.Unlock()
}

func UseWithSync(c *Counter) { // want UseWithSync:`max=2`
	WithSync(c, func() { time.Sleep(time.Millisecond) })
	WithSync(c, func() { c.Inc() }) // want `NoLock: passes a function for f that may acquire a lock of level 2`
	WithSync(c, Fsync)
}

// Fsync promises NoLock and keeps it, so lock holders may call it.
func Fsync() {
	constrain.NoLock()
	time.Sleep(time.Millisecond)
}

func FsyncUnder(c *Counter) { // want FsyncUnder:`max=2`
	c.mu.Lock()
	Fsync()
	c.mu.Unlock()
}

func BadFsync(c *Counter, h Hook, ca *Cache) { // want BadFsync:`max=2 unknown=true`
	constrain.NoLock()
	ca.mu.Lock()
	ca.m = nil
	ca.mu.Unlock()
	c.mu.Lock() // want `NoLock: locks c.mu \(level 2\)`
	c.mu.Unlock()
	c.Inc()  // want `NoLock: calls \(\*lk.Counter\).Inc, which may acquire a lock of level 2`
	h.Fire() // want `NoLock: calls \(lk.Hook\).Fire, which may acquire any lock`
	go c.Inc()
}

// TryLock holds the lock only where it returned true.
func (ca *Cache) TryWrite() bool {
	if !ca.mu.TryLock() {
		return false
	}
	ca.m = nil
	ca.mu.Unlock()
	return true
}

func (ca *Cache) TryStored() {
	ok := ca.mu.TryLock()
	if ok {
		ca.m = nil
		ca.mu.Unlock()
	}
}

func (ca *Cache) TryAnd(x bool) {
	if x && ca.mu.TryLock() {
		defer ca.mu.Unlock()
		ca.m = nil
	}
}

func (ca *Cache) TryRead() int {
	if !ca.mu.TryRLock() {
		return 0
	}
	defer ca.mu.RUnlock()
	ca.m = nil // want `writes ca.m holding only a read lock on ca.mu`
	return len(ca.m)
}

func (ca *Cache) TryFailed() {
	if !ca.mu.TryLock() {
		ca.m = nil     // want `writes ca.m without holding ca.mu`
		ca.mu.Unlock() // want `unlocks ca.mu, which it doesn't hold`
	}
} // want `may return holding ca.mu`

func (ca *Cache) TryLeak() {
	if ca.mu.TryLock() {
		return // want `may return holding ca.mu`
	}
}

// A TryLock never waits, so taking one out of level order can't deadlock.
func TryOrder(k *Bank, c *Counter) { // want TryOrder:`max=2`
	c.mu.Lock()
	defer c.mu.Unlock()
	if k.mu.TryLock() {
		k.total++
		k.mu.Unlock()
	}
}

// A function may return holding a lock along with a func that releases it.
func (ca *Cache) lockClosure() func() {
	ca.mu.Lock()
	return func() {
		ca.m = nil // the closure starts holding ca.mu
		ca.mu.Unlock()
	}
}

func (ca *Cache) lockMethodValue() func() {
	ca.mu.Lock()
	return ca.mu.Unlock
}

func (ca *Cache) rlockMethodValue() func() {
	ca.mu.RLock()
	return ca.mu.RUnlock
}

func (ca *Cache) lockWrapperValue() func() {
	ca.RLock()
	return ca.RUnlock
}

func (ca *Cache) lockDeferred(x bool) (func(), error) {
	ca.mu.Lock()
	if x {
		ca.mu.Unlock()
		return nil, nil
	}
	return func() {
		defer ca.mu.Unlock()
		ca.m = nil
	}, nil
}

func lockGlobal() func() {
	global.Lock()
	return func() { global.Unlock() }
}

func (ca *Cache) UseLockHelpers() { // want UseLockHelpers:`unknown=true`
	unlock := ca.lockClosure()
	unlock()
	ca.lockMethodValue()()
	defer lockGlobal()()
}

func (ca *Cache) lockNoRelease() func() {
	ca.mu.Lock()
	return func() {} // want `may return holding ca.mu`
}

func (ca *Cache) lockSomePaths() func(bool) {
	ca.mu.Lock()
	return func(x bool) {
		if x {
			ca.mu.Unlock()
		}
	} // want `may return holding ca.mu`
}

func (ca *Cache) lockMaybe(x bool) func() {
	if x {
		ca.mu.Lock()
	}
	return ca.mu.Unlock // want `may return holding ca.mu`
}

func (ca *Cache) lockSometimes(x bool) func() {
	unlock := func() {
		ca.mu.Unlock() // want `unlocks ca.mu, which it doesn't hold`
	}
	if x {
		return unlock
	}
	ca.mu.Lock()
	return unlock
}

// A deferred closure that unlocks releases the lock on every return, and
// starts holding it.
func (ca *Cache) DeferClosure(x bool) int {
	ca.mu.Lock()
	changed := false
	defer func() {
		if changed {
			ca.m = nil
		}
		ca.mu.Unlock()
	}()
	if x {
		return 0
	}
	changed = true
	return len(ca.m)
}

func DeferGlobalClosure(x bool) {
	global.Lock()
	defer func() { global.Unlock() }()
	if x {
		return
	}
}

func (ca *Cache) DeferClosureNoUnlock(x bool) {
	ca.mu.Lock()
	defer func() {}()
	if x {
		return // want `may return holding ca.mu`
	}
	ca.mu.Unlock()
}

func (ca *Cache) DeferClosureSomePaths(x bool) {
	ca.mu.Lock()
	defer func() {
		if x {
			ca.mu.Unlock()
		}
	}() // want `may return holding ca.mu`
}

func (ca *Cache) DeferClosureUnheld() {
	defer func() {
		ca.mu.Unlock() // want `unlocks ca.mu, which it doesn't hold`
	}()
}

// A lock reached through a value without a source name is named by the
// receiver of its first Lock or Unlock, not by the SSA value.
func findCache(m map[string]*Cache, k string) (*Cache, bool) {
	ca, ok := m[k]
	return ca, ok
}

func NameExtract(m map[string]*Cache) {
	ca, _ := findCache(m, "a")
	ca.mu.Lock()
} // want `may return holding ca.mu`

func NameAssert(v any) {
	mu := v.(*sync.Mutex)
	mu.Lock()
} // want `may return holding mu`

func NameIndex(m map[string]*Cache, k string) {
	m[k].mu.Lock()
} // want `may return holding m\[k\].mu`

func NameCall(m map[string]*Cache) {
	firstCache(m).mu.Unlock() // want `unlocks firstCache\(m\).mu, which it doesn't hold`
}

func firstCache(m map[string]*Cache) *Cache { return m["a"] }

func NameLiteral() {
	ca := &Cache{}
	ca.mu.Unlock() // want `unlocks ca.mu, which it doesn't hold`
}

// Every read of a package variable the function doesn't assign names one
// lock.
var store = &Cache{}

func GlobalPointer(k string) int {
	store.mu.RLock()
	defer store.mu.RUnlock()
	if v, ok := store.m[k]; ok {
		return v
	}
	return 0
}

func GlobalPointerReassigned() {
	store.mu.Lock()
	store = &Cache{}
	store.mu.Unlock() // want `unlocks store.mu, which it doesn't hold`
} // want `may return holding store.mu`

func GlobalPointerDeferClosure() {
	store.mu.Lock()
	defer func() {
		store.m = nil
		store.mu.Unlock()
	}()
}

// A closure or method value called here that unlocks releases the lock,
// and starts holding it.
func (ca *Cache) Abort(x, y bool) error {
	ca.mu.Lock()
	abort := func() error {
		ca.m = nil
		ca.mu.Unlock()
		return nil
	}
	if x {
		return abort()
	}
	if y {
		return abort()
	}
	ca.mu.Unlock()
	return nil
}

func (ca *Cache) Inline() {
	ca.mu.Lock()
	func() {
		defer ca.mu.Unlock()
		ca.m = nil
	}()
}

func (ca *Cache) BoundCall() {
	ca.mu.Lock()
	unlock := ca.mu.Unlock
	ca.m = nil
	unlock()
	ca.m = nil // want `writes ca.m without holding ca.mu`
}

func (ca *Cache) AbortUnheld(x bool) {
	abort := func() {
		ca.mu.Unlock() // want `unlocks ca.mu, which it doesn't hold`
	}
	if x {
		abort()
		return
	}
	ca.mu.Lock()
	abort()
}

// A variable stored more than once, but never after a closure captures
// it, holds one value in the closure.
func NamedResultLock() (mu *sync.Mutex, stop func()) {
	mu = &sync.Mutex{}
	go func() {
		for range 3 {
			mu.Lock()
			mu.Unlock()
		}
	}()
	return mu, func() {}
}

func (ca *Cache) lockPicked(alt *Cache, x bool) func() {
	c := ca
	if x {
		c = alt
	}
	c.mu.Lock()
	return func() { c.mu.Unlock() }
}

func (ca *Cache) lockRepicked(alt *Cache) func() {
	c := ca
	c.mu.Lock()
	unlock := func() {
		c.mu.Unlock() // want `unlocks c.mu, which it doesn't hold`
	}
	c = alt
	return unlock // want `may return holding c.mu`
}

// A Trusted function's closures are trusted with it.
func stream(f func()) func() { return f }

func (ca *Cache) TrustedStream() func() {
	constrain.Trusted("the stream's callback releases ca.mu")
	ca.mu.Lock()
	return stream(func() {
		ca.m = nil
		ca.mu.Unlock()
	})
}

// A closure deferred after a deferred Unlock runs first, while the lock is
// still held.
func (ca *Cache) DeferAfterUnlock(x bool) (err error) {
	ca.mu.Lock()
	defer ca.mu.Unlock()
	defer func() {
		if err != nil {
			ca.m = nil
		}
	}()
	if x {
		return errors.New("failed")
	}
	return nil
}

// One deferred before the Unlock runs after it.
func (ca *Cache) DeferBeforeUnlock() {
	defer func() {
		ca.m = nil // want `writes ca.m without holding ca.mu`
	}()
	ca.mu.Lock()
	defer ca.mu.Unlock()
}

// The closure must not release the lock its creator's deferred Unlock will.
func (ca *Cache) DeferAfterUnlockReleases() {
	ca.mu.Lock()
	defer ca.mu.Unlock()
	defer func() {
		ca.mu.Unlock()
	}() // want `may return without ca.mu, which its caller holds`
}

// A value literal is not yet shared when it initializes a variable that a
// goroutine captures later.
func LiteralValue() *Cache {
	ca := Cache{m: map[string]int{}}
	go func() {
		ca.mu.Lock()
		ca.m = nil
		ca.mu.Unlock()
	}()
	return &ca
}

func LiteralReassigned() {
	ca := Cache{}
	go func() {
		ca.mu.Lock()
		ca.m = nil
		ca.mu.Unlock()
	}()
	ca = Cache{} // want `writes ca.m without holding ca.mu`
}

// A field guarded by a lock that the struct points to and shares, named by
// the pointer field.
type sessions struct {
	mu    *sync.Mutex
	m     map[string]int
	spare *sync.Mutex
}

func _() {
	var s sessions
	constrain.GuardedBy(&s.m, s.mu)
}

func (s *sessions) Put(k string) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.m[k] = 1
}

func (s *sessions) Alias(k string) int {
	mu := s.mu
	mu.Lock()
	defer mu.Unlock()
	return s.m[k]
}

func (s *sessions) Unlocked(k string) int {
	return s.m[k] // want `reads s.m without holding s.mu`
}

func (s *sessions) Wrong(k string) {
	s.spare.Lock()
	s.m[k] = 1 // want `writes s.m without holding s.mu`
	s.spare.Unlock()
}

func (s *sessions) Other(o *sessions, k string) {
	o.mu.Lock()
	s.m[k] = 1 // want `writes s.m without holding s.mu`
	o.mu.Unlock()
}

// Assigning the pointer makes each load its own lock.
func (s *sessions) Replace(k string) {
	s.mu.Lock()
	s.mu = s.spare
	s.m[k] = 1    // want `writes s.m without holding s.mu`
	s.mu.Unlock() // want `unlocks s.mu, which it doesn't hold`
} // want `may return holding s.mu`
