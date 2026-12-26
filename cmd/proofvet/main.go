// Command proofvet runs the proof analyzers. Use it directly or as
// go vet -vettool=$(which proofvet) ./...
package main

import (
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
	multichecker.Main(cancel.Analyzer, contract.Analyzer, effects.Analyzer, fails.Analyzer, locks.Analyzer, needs.Analyzer, obligations.Analyzer, owner.Analyzer, release.Analyzer)
}
