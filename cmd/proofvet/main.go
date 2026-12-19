// Command proofvet runs the proof analyzers. Use it directly or as
// go vet -vettool=$(which proofvet) ./...
package main

import (
	"golang.org/x/tools/go/analysis/multichecker"

	"miren.dev/proof/passes/contract"
	"miren.dev/proof/passes/effects"
	"miren.dev/proof/passes/locks"
	"miren.dev/proof/passes/obligations"
)

func main() {
	multichecker.Main(contract.Analyzer, effects.Analyzer, locks.Analyzer, obligations.Analyzer)
}
