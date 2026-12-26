// Package failsdep doesn't use constrain; its error sets come from its
// bodies.
package failsdep

import (
	"errors"
	"fmt"
	"io"
	"io/fs"
	"strconv"
)

var ErrMissing = errors.New("missing") // want ErrMissing:`sentinel\(failsdep.ErrMissing\)`

var ErrAlias = ErrMissing // want ErrAlias:`sentinel\(failsdep.ErrMissing\)`

var ErrEOF = io.EOF // want ErrEOF:`sentinel\(io.EOF\)`

var ErrCustom error = &CodeError{1} // want ErrCustom:`sentinel\(failsdep.ErrCustom\)`

type CodeError struct{ Code int }

func (e *CodeError) Error() string { return strconv.Itoa(e.Code) }

func Find(k string) (int, error) { // want Find:`fails\(failsdep.ErrMissing\)`
	if k == "" {
		return 0, ErrAlias
	}
	return len(k), nil
}

func Parse(s string) (int, error) { // want Parse:`fails\(\*failsdep.CodeError, failsdep.ErrMissing \(wrapped\)\)`
	if s == "" {
		return 0, &CodeError{2}
	}
	if _, err := Find(s); err != nil {
		return 0, fmt.Errorf("parse %q: %w", s, err)
	}
	return 1, nil
}

func Plain(s string) error { // want Plain:`fails\(an errors.New error\)`
	if s == "" {
		return fmt.Errorf("empty %v", s)
	}
	return nil
}

func Nothing() error { // want Nothing:`fails\(\)`
	return nil
}

func Through(r io.Reader) error { // want Through:`fails\(unknown\)`
	_, err := r.Read(nil)
	return err
}

func Joined() error { // want Joined:`fails\(failsdep.ErrMissing \(wrapped\), io.EOF \(wrapped\)\)`
	return errors.Join(ErrMissing, ErrEOF)
}

// Both reaches err once wrapped and once not, so == still matches.
func Both(c bool) error { // want Both:`fails\(failsdep.ErrMissing, failsdep.ErrMissing \(wrapped\)\)`
	err := ErrMissing
	if c {
		err = fmt.Errorf("x: %w", err)
	}
	return err
}

func Recur(n int) error { // want Recur:`fails\(io.EOF\)`
	if n == 0 {
		return io.EOF
	}
	return Recur(n - 1)
}

func Path() error { // want Path:`fails\(\*fs.PathError\)`
	return &fs.PathError{Op: "x", Err: io.EOF}
}

// Never-true tests aren't reported here, since this package doesn't
// import constrain.
func Quiet() bool {
	_, err := Find("")
	return errors.Is(err, io.EOF)
}

// Loop wraps the error it loops on, which a walk must not follow forever.
func Loop(n int) error { // want Loop:`fails\(io.EOF, io.EOF \(wrapped\)\)`
	var err error = io.EOF
	for range n {
		err = fmt.Errorf("again: %w", err)
	}
	return err
}
