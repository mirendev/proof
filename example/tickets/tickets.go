// Package tickets sells the last seats of a show, as tickets.qnt designs it:
// a buyer chooses while a seat is left, and the payment checks again, since
// another buyer may have paid in between.
package tickets

import (
	"sync"

	"miren.dev/proof/constrain"
)

// Page is the page that a buyer is on.
type Page int

const (
	Choosing Page = iota
	Paying
	Done
)

// Shop sells at most seats tickets.
type Shop struct {
	mu    sync.Mutex
	seats int
	sold  int
	pages map[string]Page
}

func _() {
	var s Shop
	constrain.GuardedBy(&s.sold, &s.mu)
	constrain.GuardedBy(&s.pages, &s.mu)
}

func NewShop(seats int) *Shop {
	return &Shop{seats: seats, pages: map[string]Page{}}
}

// Choose lets b go on to pay if a seat is left.
func (s *Shop) Choose(b string) bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.pages[b] != Choosing || s.sold >= s.seats {
		return false
	}
	s.pages[b] = Paying
	return true
}

// Pay takes b's payment, and sells a ticket if a seat is still left, or
// gives the money back.
func (s *Shop) Pay(b string) bool {
	constrain.NoOverflow()
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.pages[b] != Paying {
		return false
	}
	s.pages[b] = Done
	if s.sold < s.seats {
		s.sold++
		return true
	}
	return false
}

// Sold returns how many tickets are sold.
func (s *Shop) Sold() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.sold
}

// PageOf returns the page that b is on.
func (s *Shop) PageOf(b string) Page {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.pages[b]
}
