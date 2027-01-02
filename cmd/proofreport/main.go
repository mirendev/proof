// Command proofreport lists what the proofs in the named packages rest on:
//
//	proofreport ./...
//
// It exits 1 if the packages don't load or the trusted base fails a check,
// and 0 otherwise. Run proofvet to check the proofs themselves.
package main

import (
	"fmt"
	"io"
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
	os.Exit(run("", patterns, os.Stdout, os.Stderr))
}

func run(dir string, patterns []string, stdout, stderr io.Writer) int {
	pkgs, err := toolchain.Load(&packages.Config{Dir: dir, Mode: packages.LoadAllSyntax}, patterns...)
	if err != nil {
		fmt.Fprintln(stderr, "proofreport:", err)
		return 1
	}
	if packages.PrintErrors(pkgs) > 0 {
		return 1
	}
	r, err := report.Run(pkgs)
	if err != nil {
		fmt.Fprintln(stderr, "proofreport:", err)
		return 1
	}
	cwd := dir
	if cwd == "" {
		cwd, _ = os.Getwd()
	}
	r.Write(stdout, cwd)
	if len(r.Problems) > 0 {
		return 1
	}
	return 0
}
