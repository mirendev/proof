// Package releasefix checks the suggested defer Close fixes.
package releasefix

import (
	"database/sql"
	"os"

	_ "miren.dev/proof/constrain"
)

func Rows(db *sql.DB) (int, error) {
	rows, err := db.Query("select 1")
	if err != nil {
		return 0, err
	}
	n := 0
	for rows.Next() {
		if err := rows.Scan(&n); err != nil {
			return 0, err // want `Release: returns without releasing`
		}
	}
	return n, rows.Close()
}

func IfInit(name string) []byte {
	if f, err := os.Open(name); err == nil {
		b := make([]byte, 1)
		_, _ = f.Read(b)
		return b // want `Release: returns without releasing`
	}
	return nil
}

func newFile() *os.File { // want newFile:"owns"
	f, _ := os.Open("x")
	return f
}

func NoError() string {
	f := newFile()
	return f.Name() // want `Release: returns without releasing`
}

// No fix: a defer in a loop holds every file until the function returns.
func Loop(names []string) {
	for _, n := range names {
		f, err := os.Open(n) // want `Release: gets another`
		if err != nil {
			continue
		}
		_ = f
	}
} // want `Release: returns without releasing`

// No fix: a transaction has two ways to release it.
func Tx(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	_ = tx
	return nil // want `Release: returns without releasing`
}

// No fix: the error branch doesn't return.
func Fallback(name string) {
	f, err := os.Open(name)
	if err != nil {
		f = nil
	}
	_ = f
} // want `Release: returns without releasing`
