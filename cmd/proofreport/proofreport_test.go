package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"miren.dev/proof/cmd/internal/toolchain/toolchaintest"
)

func TestProofreportOlderAmbientGo(t *testing.T) {
	staleHit := toolchaintest.FakeOlderGo(t)

	proj := t.TempDir()
	if err := os.WriteFile(filepath.Join(proj, "go.mod"), []byte("module proj\n\ngo 1.27.5\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(proj, "p.go"), []byte("package proj\n\nfunc F(x int) int { return x + 1 }\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	var stdout, stderr bytes.Buffer
	code := run(proj, []string{"./..."}, &stdout, &stderr)
	if code != 0 {
		t.Fatalf("proofreport exited %d:\nstderr:\n%s\nstdout:\n%s", code, stderr.String(), stdout.String())
	}
	if !strings.Contains(stdout.String(), "Every proof also assumes") {
		t.Errorf("unexpected report output:\n%s", stdout.String())
	}
	if _, err := os.Stat(staleHit); !os.IsNotExist(err) {
		t.Errorf("proofreport invoked stale ambient go with GO111MODULE=off")
	}
}
