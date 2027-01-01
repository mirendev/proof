// Package stdreq checks standard library functions whose NoPanic holds only
// under Requires.
package stdreq

import (
	"encoding/binary"

	"miren.dev/proof/constrain"
)

// A method value's wrapper calls the method for the caller, so the call
// through it can't be checked.
func ReadBound(b []byte) uint16 {
	constrain.NoPanic()
	f := binary.BigEndian.Uint16
	return f(b) // want `calls \(encoding/binary.bigEndian\).Uint16 through a method value`
}

func boundHelper(b []byte) uint16 {
	if len(b) < 2 {
		return 0
	}
	f := binary.BigEndian.Uint16
	return f(b)
}

// A helper's NoPanic, inferred from its body, holds only if it checks.
func peek(b []byte) uint16 { return binary.BigEndian.Uint16(b) }

func checkedPeek(b []byte) uint16 {
	if len(b) < 2 {
		return 0
	}
	return binary.BigEndian.Uint16(b)
}

func Peeks(b []byte) uint16 {
	constrain.NoPanic()
	return checkedPeek(b) + peek(b) // want `NoPanic: calls stdreq.peek, which does not promise NoPanic`
}

func Helpers(b []byte) uint16 {
	constrain.NoPanic()
	return boundHelper(b) // want `NoPanic: calls stdreq.boundHelper, which does not promise NoPanic`
}
