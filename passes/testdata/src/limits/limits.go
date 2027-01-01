// Package limits has findings that a limit of the prover causes, which say
// so, and findings that no limit causes, which don't.
package limits

import "miren.dev/proof/constrain"

// Five disjunctions of two make 32 cases, so the sixth is set aside, and
// with it the only fact that bounds x.
func Split(a, b, c, d, e, x int, xs [2]int) int {
	constrain.Requires(func() bool { return a == 0 || a == 1 })
	constrain.Requires(func() bool { return b == 0 || b == 1 })
	constrain.Requires(func() bool { return c == 0 || c == 1 })
	constrain.Requires(func() bool { return d == 0 || d == 1 })
	constrain.Requires(func() bool { return e == 0 || e == 1 })
	constrain.Requires(func() bool { return x == 0 || x == 1 })
	constrain.NoPanic()
	return xs[x] // want `NoPanic: cannot prove the index is in range \(the prover set aside some branch conditions past its limit of 32 cases, so this may still hold\)`
}

// With one disjunction fewer, every case is split and the index proves.
func UnderSplit(a, b, c, d, x int, xs [2]int) int {
	constrain.Requires(func() bool { return a == 0 || a == 1 })
	constrain.Requires(func() bool { return b == 0 || b == 1 })
	constrain.Requires(func() bool { return c == 0 || c == 1 })
	constrain.Requires(func() bool { return d == 0 || d == 1 })
	constrain.Requires(func() bool { return x == 0 || x == 1 })
	constrain.NoPanic()
	return xs[x]
}

// A finding that no limit causes has no note, even in a function where the
// cases were split.
func NoLimit(a, x int, xs [2]int) int {
	constrain.Requires(func() bool { return a == 0 || a == 1 })
	constrain.NoPanic()
	return xs[x] // want `NoPanic: cannot prove the index is in range$`
}

type finder struct {
	pattern        string
	badCharSkip    [256]int
	goodSuffixSkip []int
}

// strings.makeStringFinder. Its loops use up the passes that refine loop
// bounds, so a bound on the last loop's i is given up rather than refuted. A
// finding that doesn't depend on that loop has no note.
func makeFinder(pattern string) *finder {
	constrain.NoPanic()
	f := &finder{
		pattern:        pattern,
		goodSuffixSkip: make([]int, len(pattern)),
	}
	last := len(pattern) - 1
	for i := range f.badCharSkip {
		f.badCharSkip[i] = len(pattern)
	}
	for i := 0; i < last; i++ {
		f.badCharSkip[pattern[i]] = last - i
	}
	lastPrefix := last
	for i := last; i >= 0; i-- {
		if hasPrefix(pattern, pattern[i+1:]) {
			lastPrefix = i + 1
		}
		f.goodSuffixSkip[i] = lastPrefix + last - i // want `NoPanic: cannot prove the index is in range$`
	}
	for i := 0; i < last; i++ {
		lenSuffix := commonSuffix(pattern, pattern[1:i+1])
		if pattern[i-lenSuffix] != pattern[last-lenSuffix] {
			f.goodSuffixSkip[last-lenSuffix] = lenSuffix + last - i // want `cannot prove the index is in range \(the prover stopped refining the bounds of the loop at line 68 after 3 passes, so this may still hold\)`
		}
	}
	return f
}

func hasPrefix(s, prefix string) bool {
	constrain.NoPanic()
	return len(s) >= len(prefix) && s[:len(prefix)] == prefix
}

func commonSuffix(a, b string) (i int) {
	constrain.NoPanic()
	constrain.Ensures(func(i int) bool { return 0 <= i && i <= len(a) && i <= len(b) })
	for ; i < len(a) && i < len(b); i++ {
		if a[len(a)-1-i] != b[len(b)-1-i] {
			break
		}
	}
	return
}
