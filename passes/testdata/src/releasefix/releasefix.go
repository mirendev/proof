// Package releasefix checks the suggested defer Close fixes.
package releasefix

import (
	"context"
	"database/sql"
	"log"
	"os"

	_ "miren.dev/proof/constrain"
)

func scan(s interface{ Scan(...any) error }, n *int) error { return s.Scan(n) }

func Rows(db *sql.DB) (int, error) {
	rows, err := db.Query("select 1")
	if err != nil {
		return 0, err
	}
	n := 0
	for rows.Next() {
		if err := scan(rows, &n); err != nil {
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

// No fix: the logger writes to f after NewLogger returns.
func NewLogger(name string) *log.Logger {
	if f, err := os.Create(name); err == nil {
		return log.New(f, "", 0) // want `Release: returns without releasing`
	}
	return nil
}

// No fix: a helper can keep the file without returning it.
var output any

func keep(w any) { output = w }

func SetOutput() {
	f := newFile()
	keep(f)
} // want `Release: returns without releasing`

// No fix: the defer would close the file on the path that hands it back.
func MaybeKeep(keep bool) *os.File { // want MaybeKeep:"owns"
	f := newFile()
	if keep {
		return f
	}
	return nil // want `Release: returns without releasing`
}

// No fix: closing conn here would wait for the caller to close the rows.
func Query(ctx context.Context, db *sql.DB) (*sql.Rows, error) { // want Query:"owns"
	conn, err := db.Conn(ctx)
	if err != nil {
		return nil, err
	}
	return conn.QueryContext(ctx, "select 1") // want `Release: returns without releasing`
}

func LateDefer(early bool) {
	f := newFile()
	if early {
		return // want `Release: returns without releasing`
	}
	defer f.Close()
}
