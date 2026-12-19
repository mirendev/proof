package contract_test

import (
	"bytes"
	"encoding/gob"
	"path/filepath"
	"reflect"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"

	"miren.dev/proof/passes/contract"
)

func Test(t *testing.T) {
	analysistest.Run(t, filepath.Join(analysistest.TestData(), "..", "..", "testdata"), contract.Analyzer, "form", "b")
}

// go vet keys a package's cached facts on its dependencies' fact files, so
// the same contract must encode to the same bytes every time.
func TestFactEncodingIsStable(t *testing.T) {
	c := &contract.Contract{Effects: contract.NoBlock, Funcs: contract.ParamEffects{}}
	for i := range 16 {
		c.Funcs[i] = contract.Effect(i%3 + 1)
	}
	var first []byte
	for range 20 {
		var b bytes.Buffer
		if err := gob.NewEncoder(&b).Encode(c); err != nil {
			t.Fatal(err)
		}
		if first == nil {
			first = b.Bytes()
			var back contract.Contract
			if err := gob.NewDecoder(bytes.NewReader(first)).Decode(&back); err != nil {
				t.Fatal(err)
			}
			if !reflect.DeepEqual(back.Funcs, c.Funcs) {
				t.Fatalf("round trip: got %v, want %v", back.Funcs, c.Funcs)
			}
		} else if !bytes.Equal(b.Bytes(), first) {
			t.Fatal("the same contract encoded to different bytes")
		}
	}
}
