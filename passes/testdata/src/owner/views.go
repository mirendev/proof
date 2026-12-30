package owner

import (
	"bytes"
	"os/exec"
)

// Storing the buffer in a local value that doesn't escape, such as a
// command's Stdout, keeps it the function's own.
func CmdOutput() []byte {
	var out bytes.Buffer
	cmd := exec.Command("true")
	cmd.Stdout = &out
	_ = cmd.Run()
	return out.Bytes()
}

type capWriter struct {
	w *bytes.Buffer
	n int
}

func (c *capWriter) Write(p []byte) (int, error) { return c.w.Write(p) }

func CmdThroughWriter() ([]byte, error) {
	cmd := exec.Command("true")
	var out bytes.Buffer
	cmd.Stdout = &capWriter{w: &out}
	if err := cmd.Run(); err != nil {
		return nil, err
	}
	return out.Bytes(), nil
}

// A call on the holder after the view is taken may write the buffer.
func CmdWaitAfter() []byte {
	var out bytes.Buffer
	cmd := exec.Command("true")
	cmd.Stdout = &out
	_ = cmd.Start()
	b := out.Bytes()
	_ = cmd.Wait()
	return b // want `uses a view from Bytes at line \d+ after a call that may change its receiver`
}

// A holder that escapes takes the buffer with it.
var lastCmd *exec.Cmd

func CmdEscapes() []byte {
	var out bytes.Buffer
	cmd := exec.Command("true")
	cmd.Stdout = &out
	lastCmd = cmd
	_ = cmd.Run()
	return out.Bytes() // want `returns a view from Bytes`
}

// A buffer inside a struct variable is the function's own, and so is what
// a value a call returned points to.
type limited struct{ pcm bytes.Buffer }

func Embedded() []byte {
	l := &limited{}
	l.pcm.WriteString("x")
	return l.pcm.Bytes()
}

type recorder struct{ Body *bytes.Buffer }

func newRecorder() *recorder { return &recorder{Body: new(bytes.Buffer)} }

func (r *recorder) WriteString(s string) { r.Body.WriteString(s) }

func Recorded() []byte {
	rec := newRecorder()
	rec.WriteString("x")
	return rec.Body.Bytes()
}

// A buffer declared in a loop body is a new one each pass, so the next
// pass's writes don't reach the view kept from this one.
func PerPass(n int) [][]byte {
	var out [][]byte
	for i := range n {
		var buf bytes.Buffer
		buf.WriteByte(byte(i))
		out = append(out, buf.Bytes())
	}
	return out
}

func SharedAcrossPasses(n int) [][]byte {
	var out [][]byte
	var buf bytes.Buffer
	for i := range n {
		buf.WriteByte(byte(i))
		out = append(out, buf.Bytes()) // want `stores a view from Bytes`
	}
	return out
}
