// Command proofvet runs the proof analyzers. Use it directly or as
// go vet -vettool=$(which proofvet) ./...
package main

import (
	"flag"

	"golang.org/x/tools/go/analysis/multichecker"

	"miren.dev/proof/passes/cancel"
	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/effects"
	"miren.dev/proof/passes/fails"
	"miren.dev/proof/passes/locks"
	"miren.dev/proof/passes/needs"
	"miren.dev/proof/passes/obligations"
	"miren.dev/proof/passes/owner"
	"miren.dev/proof/passes/release"
)

func main() {
	flag.StringVar(&contract.Checked, "checked", "", "comma-separated import path patterns, such as example.com/m/..., whose packages are checked as if they imported constrain")
	multichecker.Main(cancel.Analyzer, contract.Analyzer, effects.Analyzer, fails.Analyzer, locks.Analyzer, needs.Analyzer, obligations.Analyzer, owner.Analyzer, release.Analyzer)
}
