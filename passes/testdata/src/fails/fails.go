package fails

import (
	"errors"
	"failsdep"
	"fmt"
	"io"
	"io/fs"
	"os"

	"miren.dev/proof/constrain"
)

var ErrNotFound = errors.New("not found") // want ErrNotFound:`sentinel\(fails.ErrNotFound\)`

var ErrConflict = errors.New("conflict") // want ErrConflict:`sentinel\(fails.ErrConflict\)`

type CorruptError struct{ Off int64 }

func (*CorruptError) Error() string { return "corrupt" }

type Store struct {
	r  io.Reader
	db map[string][]byte
}

func (s *Store) Get(k string) ([]byte, error) { // want Get:`fails\(\*fails.CorruptError, fails.ErrNotFound\)`
	constrain.Fails(ErrNotFound, (*CorruptError)(nil))
	v, ok := s.db[k]
	if !ok {
		return nil, fmt.Errorf("get %q: %w", k, ErrNotFound) // fine: wraps ErrNotFound
	}
	if len(v) == 0 {
		return nil, &CorruptError{} // fine
	}
	if len(v) == 1 {
		return nil, ErrConflict // want `constrain.Fails: returns fails.ErrConflict, which Fails doesn't list`
	}
	if len(v) == 2 {
		return nil, errors.New("short") // want `returns an errors.New error from errors.New, which Fails doesn't list`
	}
	if len(v) == 3 {
		return nil, fmt.Errorf("short %d", len(v)) // want `returns an fmt.Errorf error without %w, which Fails doesn't list`
	}
	if _, err := s.r.Read(v); err != nil {
		return nil, err // want `returns an error from a call to the interface method Read; wrap it in an error that Fails lists`
	}
	if _, err := s.r.Read(v); err != nil {
		return nil, fmt.Errorf("%w: %v", ErrNotFound, err) // fine: %v doesn't wrap
	}
	if _, err := failsdep.Find(k); err != nil {
		return nil, err // want `returns failsdep.ErrMissing from miren.dev/fails/failsdep.Find|returns failsdep.ErrMissing from failsdep.Find`
	}
	return v, nil
}

func (s *Store) Must(k string) error { // want Must:`fails\(\)`
	constrain.Fails()
	if k == "" {
		return io.EOF // want `returns io.EOF, which Fails doesn't list`
	}
	return nil
}

func (s *Store) Lookup(k string) error { // want Lookup:`fails\(fails.ErrNotFound\)`
	constrain.Fails(ErrNotFound)
	_, err := s.Get(k)
	return err // want `returns \*fails.CorruptError from \(\*fails.Store\).Get, which Fails doesn't list`
}

func Named(k string) (err error) { // want Named:`fails\(fails.ErrNotFound\)`
	constrain.Fails(ErrNotFound)
	defer func() {
		if err != nil {
			err = ErrNotFound
		}
	}()
	return ErrNotFound // want `returns a variable that a closure or call may set`
}

func Alias() error { // want Alias:`fails\(failsdep.ErrMissing\)`
	constrain.Fails(failsdep.ErrMissing)
	return failsdep.ErrAlias // fine: ErrAlias is ErrMissing
}

func Trusted(k string) error { // want Trusted:`fails\(fails.ErrNotFound\)`
	constrain.Fails(ErrNotFound)
	constrain.Trusted("reviewed")
	return io.EOF // fine: not checked
}

// Clean keeps its contract, so callers get the set its body has, which
// knows that ErrNotFound is wrapped.
func (s *Store) Clean(k string) ([]byte, error) { // want Clean:`fails\(\*fails.CorruptError, fails.ErrNotFound \(wrapped\)\)`
	constrain.Fails(ErrNotFound, (*CorruptError)(nil))
	if _, ok := s.db[k]; !ok {
		return nil, fmt.Errorf("get %q: %w", k, ErrNotFound)
	}
	return nil, &CorruptError{}
}

func Tests(s *Store) {
	_, err := s.Clean("k")
	if errors.Is(err, ErrNotFound) { // fine
		return
	}
	if errors.Is(err, ErrConflict) { // want `errors.Is\(..., fails.ErrConflict\) is never true: the error is only \*fails.CorruptError from \(\*fails.Store\).Clean, fails.ErrNotFound \(wrapped\) from \(\*fails.Store\).Clean`
		return
	}
	if err == ErrNotFound { // want `this == is never true for fails.ErrNotFound: .*; use errors.Is, which sees through %w`
		return
	}
	var ce *CorruptError
	if errors.As(err, &ce) { // fine
		return
	}
	var pe *fs.PathError
	if errors.As(err, &pe) { // want `errors.As\(..., \*fs.PathError\) is never true`
		return
	}
	err = s.Must("k")
	if err != io.EOF { // want `this != is always true for io.EOF: the error is always nil`
		return
	}
}

func Unknowns(r io.Reader) {
	_, err := r.Read(nil)
	if errors.Is(err, ErrConflict) { // fine: unknown kind
		return
	}
	_, err = failsdep.Find("")
	if err == failsdep.ErrMissing { // fine
		return
	}
	if err == failsdep.ErrCustom { // fine: ErrCustom may be anything
		return
	}
	_, err = os.Open("x")
	if errors.Is(err, fs.ErrNotExist) { // fine: *PathError unwraps
		return
	}
	err = failsdep.Path()
	if errors.Is(err, io.ErrUnexpectedEOF) { // fine: *fs.PathError unwraps
		return
	}
	err = failsdep.Recur(3)
	if errors.Is(err, os.ErrNotExist) { // want `errors.Is\(..., oserror.ErrNotExist\) is never true: the error is only io.EOF from failsdep.Recur`
		return
	}
}

// linked has no body, as a go:linkname function doesn't.
func linked() error

func Linked() {
	if err := linked(); err == io.EOF { // fine: unknown kind
		return
	}
}

type errMsg string

func (e errMsg) Error() string { return string(e) }

func FailsStringError(bad bool) error { // want FailsStringError:`fails\(fails\.errMsg\)`
	constrain.Fails(errMsg(""))
	if bad {
		return errMsg("bad")
	}
	return nil
}

func FailsStringErrorMiss(bad bool) error { // want FailsStringErrorMiss:`fails\(fails\.errMsg\)`
	constrain.Fails(errMsg(""))
	if bad {
		return io.EOF // want `Fails doesn't list`
	}
	return nil
}
