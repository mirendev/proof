// Command proofreport lists what the proofs in the named packages rest on:
//
//	proofreport ./...
//
// It exits 1 if the packages don't load or the trusted base fails a check,
// and 0 otherwise. Run proofvet to check the proofs themselves.
package main

import (
	"fmt"
	"os"

	"golang.org/x/tools/go/packages"

	"miren.dev/proof/cmd/internal/toolchain"
	"miren.dev/proof/passes/report"
)

func main() {
	patterns := os.Args[1:]
	if len(patterns) == 0 {
		patterns = []string{"./..."}
	}
	pkgs, err := toolchain.Load("", packages.LoadAllSyntax, patterns...)
	if err != nil {
		fmt.Fprintln(os.Stderr, "proofreport:", err)
		os.Exit(1)
	}
	if packages.PrintErrors(pkgs) > 0 {
		os.Exit(1)
	}
	r, err := report.Run(pkgs)
	if err != nil {
		fmt.Fprintln(os.Stderr, "proofreport:", err)
		os.Exit(1)
	}
	dir, _ := os.Getwd()
	r.Write(os.Stdout, dir)
	if len(r.Problems) > 0 {
		os.Exit(1)
	}
}
