// Package toolchaintest provides test helpers for multi-version Go toolchain tests.
package toolchaintest

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// FakeOlderGo puts a shim "go" binary first on PATH and clears GOROOT to
// simulate an older ambient Go toolchain under GOTOOLCHAIN=auto: when called
// with GO111MODULE=off (as go/packages does to probe context.ReleaseTags), the
// shim records the call in the returned marker file and prints old release
// tags; otherwise it execs the real go binary.
func FakeOlderGo(t *testing.T) (staleHit string) {
	t.Helper()
	if runtime.GOOS == "windows" {
		t.Skip("uses POSIX shell wrapper to simulate older ambient go")
	}
	realGo, err := exec.LookPath("go")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	binDir := filepath.Join(dir, "bin")
	if err := os.MkdirAll(binDir, 0o755); err != nil {
		t.Fatal(err)
	}
	staleHit = filepath.Join(dir, "stale-go-invoked")
	script := "#!/bin/sh\n" +
		"if [ \"$GO111MODULE\" = \"off\" ] && [ \"$1\" = \"list\" ]; then\n" +
		"  touch " + shellQuote(staleHit) + "\n" +
		"  echo '[go1.1 go1.25]'\n" +
		"  exit 0\n" +
		"fi\n" +
		"exec " + shellQuote(realGo) + " \"$@\"\n"
	if err := os.WriteFile(filepath.Join(binDir, "go"), []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOROOT", "")
	t.Setenv("PATH", binDir+string(os.PathListSeparator)+os.Getenv("PATH"))
	return staleHit
}

func shellQuote(s string) string {
	return "'" + strings.ReplaceAll(s, "'", "'\"'\"'") + "'"
}
