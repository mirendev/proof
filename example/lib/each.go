package lib

import "miren.dev/proof/constrain"

// Visit calls f on each counter's value while holding its lock, so f must
// never block.
func Visit(cs []*Counter, f func(int)) {
	constrain.Func(f, constrain.NoBlock)
	for _, c := range cs {
		c.mu.Lock()
		f(c.n)
		c.mu.Unlock()
	}
}
