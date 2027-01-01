package tickets

import (
	"fmt"
	"strconv"
	"testing"

	"github.com/ymmt2005/goint/mbt"
)

// state has the variables of the spec.
type state struct {
	Sold int                    `json:"sold"`
	Page map[string]mbt.Variant `json:"page"`
}

var names = map[Page]mbt.Variant{Choosing: "Choosing", Paying: "Paying", Done: "Done"}

// TestHistories makes the runs of the spec happen in the shop, and compares
// the shop with the spec after each step.
func TestHistories(t *testing.T) {
	for i, h := range mbt.Histories[state](t, mbt.Spec{File: "tickets.qnt", Module: "tickets"}) {
		t.Run(strconv.Itoa(i), func(t *testing.T) {
			shop := NewShop(1)
			h.Replay(t, func(n int) error {
				s := h.Steps[n]
				var in struct {
					B string `json:"b"`
				}
				if err := s.With(&in); err != nil {
					return err
				}
				switch s.Action {
				case "choose":
					shop.Choose(in.B)
				case "pay":
					shop.Pay(in.B)
				default:
					return fmt.Errorf("there is no step %v", s)
				}
				return nil
			}, func(want state) error {
				got := state{Sold: shop.Sold(), Page: map[string]mbt.Variant{}}
				for b := range want.Page {
					got.Page[b] = names[shop.PageOf(b)]
				}
				if got.Sold != want.Sold || fmt.Sprint(got.Page) != fmt.Sprint(want.Page) {
					return fmt.Errorf("the shop has %+v, want %+v", got, want)
				}
				return nil
			})
		})
	}
}
