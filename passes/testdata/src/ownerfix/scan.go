// Package ownerfix checks the suggested bytes.Clone fixes.
package ownerfix

import (
	"bufio"
	"io"

	_ "miren.dev/proof/constrain"
)

func Lines(r io.Reader) (out [][]byte) {
	sc := bufio.NewScanner(r)
	for sc.Scan() {
		out = append(out, sc.Bytes()) // want `stores a view from Bytes`
	}
	return out
}

// No fix: ReadSlice returns two results.
func First(rd *bufio.Reader) []byte {
	line, _ := rd.ReadSlice('\n')
	rd.Discard(0)
	rd.ReadByte()
	return line // want `returns a view from ReadSlice` `uses a view from ReadSlice`
}
