package ownerfix

import "bytes"

type Holder struct{ buf bytes.Buffer }

func (h *Holder) View() []byte {
	return h.buf.Bytes() // want `returns, without declaring constrain.Borrowed, a view from Bytes`
}

// No fix: bytes names a local variable here.
func (h *Holder) Shadowed() []byte {
	bytes := 1
	_ = bytes
	return h.buf.Bytes() // want `returns, without declaring constrain.Borrowed, a view from Bytes`
}
