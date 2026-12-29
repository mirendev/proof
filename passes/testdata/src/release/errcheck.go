package release

import (
	"errors"
	"os"
)

// errors.Is with a non-nil target implies err != nil, so nothing is held.
func CreateOnce(name string) error {
	f, err := os.OpenFile(name, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o600)
	if errors.Is(err, os.ErrExist) {
		return nil
	}
	if err != nil {
		return err
	}
	return f.Close()
}
