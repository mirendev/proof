package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"miren.dev/proof/cmd/internal/toolchain/toolchaintest"
)

// Test generates the tests of testdata in a module of its own and runs
// their seeds: good's contracts hold and bad's break at the seeded
// boundaries.
func Test(t *testing.T) {
	if testing.Short() {
		t.Skip("runs go test on a generated module")
	}
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	if err := os.CopyFS(dir, os.DirFS("testdata")); err != nil {
		t.Fatal(err)
	}
	sum, err := os.ReadFile(filepath.Join(root, "example", "go.sum"))
	if err != nil {
		t.Fatal(err)
	}
	gomod := "module gen\n\ngo 1.27.5\n\nrequire miren.dev/proof v0.0.0\n\nreplace miren.dev/proof => " + root + "\n"
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(gomod), 0o666); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "go.sum"), sum, 0o666); err != nil {
		t.Fatal(err)
	}

	var log bytes.Buffer
	if err := run(dir, []string{"./..."}, &log); err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"wrote good/proof_fuzz_test.go: 15 fuzz tests",
		"wrote bad/proof_fuzz_test.go: 10 fuzz tests",
		"skipped (*gen/good.Box).Get: can't build a receiver of type *Box: no function in its package returns one",
		"skipped gen/good.Drain: can't fuzz ch of type chan int",
	} {
		if !strings.Contains(log.String(), want) {
			t.Errorf("proofgen output lacks %q:\n%s", want, log.String())
		}
	}

	goTest := func(pkg string) (string, error) {
		cmd := exec.Command("go", "test", "-count=1", pkg)
		cmd.Dir = dir
		out, err := cmd.CombinedOutput()
		return string(out), err
	}
	if out, err := goTest("./good"); err != nil {
		t.Errorf("good's generated tests fail: %v\n%s", err, out)
	}
	out, err := goTest("./bad")
	if err == nil {
		t.Fatalf("bad's generated tests pass:\n%s", out)
	}
	for _, want := range []string{
		"Clamp(11) = 11, which breaks the Ensures at bad.go:14: r <= 10",
		"--- FAIL: FuzzProofAt",
		"index out of range [-1]",
		"--- FAIL: FuzzProofStack_Pop",
		"--- FAIL: FuzzProofQueue_Second",
		"index out of range [1] with length 1",
		"q.Small() = 3, which breaks the Ensures",
		"WrongSentinel(0) returned *errors.errorString (\"other\"), which breaks the Fails at",
		"JoinedLeak(0) returned *fmt.wrapError (\"outer: missing\\nother\"), which breaks the Fails at",
		"UncomparableErr(0) returned bad.sliceError (\"slice error\"), which breaks the Fails at",
		"BreaksEmptyFails(0) returned *errors.errorString (\"EOF\"), which breaks the Fails at",
		": Fails()",
		"WrongPtr(0) returned *bad.TagError (\"ptr\"), which breaks the Fails at",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("bad's test output lacks %q:\n%s", want, out)
		}
	}

	// A second run leaves the same files, and one after the contracts go
	// removes them.
	before, _ := os.ReadFile(filepath.Join(dir, "good", fileName))
	if err := run(dir, []string{"./..."}, &log); err != nil {
		t.Fatal(err)
	}
	if after, _ := os.ReadFile(filepath.Join(dir, "good", fileName)); !bytes.Equal(before, after) {
		t.Errorf("a second run changed good's tests")
	}
	if err := os.WriteFile(filepath.Join(dir, "bad", "bad.go"), []byte("package bad\n"), 0o666); err != nil {
		t.Fatal(err)
	}
	if err := run(dir, []string{"./..."}, &log); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(filepath.Join(dir, "bad", fileName)); !os.IsNotExist(err) {
		t.Errorf("bad's tests outlive its contracts: %v", err)
	}
}

func TestOlderAmbientGo(t *testing.T) {
	if testing.Short() {
		t.Skip("loads standard library packages")
	}
	staleHit := toolchaintest.FakeOlderGo(t)

	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	sum, err := os.ReadFile(filepath.Join(root, "example", "go.sum"))
	if err != nil {
		t.Fatal(err)
	}

	proj := t.TempDir()
	gomod := "module proj\n\ngo 1.27.5\n\nrequire miren.dev/proof v0.0.0\n\nreplace miren.dev/proof => " + root + "\n"
	if err := os.WriteFile(filepath.Join(proj, "go.mod"), []byte(gomod), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(proj, "go.sum"), sum, 0o644); err != nil {
		t.Fatal(err)
	}
	src := "package proj\n\nimport (\n\t\"os\"\n\n\t\"miren.dev/proof/constrain\"\n)\n\nfunc NonNeg(n int) int {\n\tconstrain.Ensures(func(r int) bool { return r >= 0 })\n\tif n < 0 {\n\t\treturn -n\n\t}\n\treturn n\n}\n\nfunc UseOS() error { _, err := os.Getwd(); return err }\n"
	if err := os.WriteFile(filepath.Join(proj, "p.go"), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	var log bytes.Buffer
	if err := run(proj, []string{"./..."}, &log); err != nil {
		t.Fatalf("proofgen failed under older ambient go: %v", err)
	}
	if !strings.Contains(log.String(), "wrote proof_fuzz_test.go: 1 fuzz tests") {
		t.Errorf("unexpected proofgen output:\n%s", log.String())
	}
	if _, err := os.Stat(staleHit); !os.IsNotExist(err) {
		t.Errorf("proofgen invoked stale ambient go with GO111MODULE=off")
	}
}
