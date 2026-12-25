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

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/checker"
	"golang.org/x/tools/go/packages"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/effects"
	"miren.dev/proof/passes/needs"
	"miren.dev/proof/passes/report"
)

func main() {
	patterns := os.Args[1:]
	if len(patterns) == 0 {
		patterns = []string{"./..."}
	}
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax}, patterns...)
	if err != nil {
		fmt.Fprintln(os.Stderr, "proofreport:", err)
		os.Exit(1)
	}
	if packages.PrintErrors(pkgs) > 0 {
		os.Exit(1)
	}
	g, err := checker.Analyze([]*analysis.Analyzer{contract.Analyzer, effects.Analyzer, needs.Analyzer}, pkgs, nil)
	if err != nil {
		fmt.Fprintln(os.Stderr, "proofreport:", err)
		os.Exit(1)
	}
	for act := range g.All() {
		if act.Err != nil {
			fmt.Fprintf(os.Stderr, "proofreport: %v: %v\n", act, act.Err)
			os.Exit(1)
		}
	}
	r := report.Collect(g)
	dir, _ := os.Getwd()
	r.Write(os.Stdout, dir)
	if len(r.Problems) > 0 {
		os.Exit(1)
	}
}
