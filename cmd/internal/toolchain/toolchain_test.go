package toolchain

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
)

func TestCheckVersion(t *testing.T) {
	tests := []struct {
		name, bin, tc, wantErr string
	}{
		{"exact match", "go1.27.5", "go1.27.5", ""},
		{"older patch allowed", "go1.27.0", "go1.27.5", ""},
		{"newer binary", "go1.27.5", "go1.26.4", ""},
		{"older binary", "go1.26.4", "go1.27.5", "GOTOOLCHAIN=go1.27.5"},
		{"devel newer binary", "devel go1.28-abc1234 Thu Jan 1", "go1.27.5", ""},
		{"devel active toolchain", "go1.27.5", "devel go1.28-abc1234 Thu Jan 1", "GOTOOLCHAIN=go1.28.0 "},
		{"custom suffix", "go1.27.5-X:boringcrypto", "go1.27.5", ""},
		{"unknown skipped", "custom-dev", "go1.27.5", ""},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			err := checkVersion(tt.bin, tt.tc)
			if tt.wantErr == "" && err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if tt.wantErr != "" && (err == nil || !strings.Contains(err.Error(), tt.wantErr)) {
				t.Fatalf("err = %v, want substring %q", err, tt.wantErr)
			}
		})
	}
}

func TestLoad(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("uses POSIX shell shim")
	}
	realGo, err := exec.LookPath("go")
	if err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(realGo, "env", "GOROOT").Output()
	if err != nil {
		t.Fatal(err)
	}
	realGoroot := strings.TrimSpace(string(out))

	proj := t.TempDir()
	mustWrite(t, filepath.Join(proj, "go.mod"), "module proj\n\ngo 1.27.5\n", 0o644)
	mustWrite(t, filepath.Join(proj, "p.go"), "package proj\n\nimport \"os\"\n\nfunc F() error { _, err := os.Getwd(); return err }\n", 0o644)

	for _, tc := range []struct{ name, goroot string }{{"unset GOROOT", ""}, {"stale GOROOT", "/stale/go1.25"}} {
		t.Run(tc.name, func(t *testing.T) {
			binDir := t.TempDir()
			staleHit := filepath.Join(binDir, "stale-hit")
			script := fmt.Sprintf("#!/bin/sh\nif [ \"$GO111MODULE\" = \"off\" ] && [ \"$1\" = \"list\" ]; then\n  touch %q; echo '[go1.1 go1.25]'; exit 0\nfi\nGOROOT=%q exec %q \"$@\"\n", staleHit, realGoroot, realGo)
			mustWrite(t, filepath.Join(binDir, "go"), script, 0o755)
			t.Setenv("GOROOT", tc.goroot)
			t.Setenv("PATH", binDir+string(os.PathListSeparator)+os.Getenv("PATH"))
			wantPath := os.Getenv("PATH")

			pkgs, err := Load(proj, packages.LoadAllSyntax, "./...")
			if err != nil {
				t.Fatalf("Load: %v", err)
			}
			packages.Visit(pkgs, nil, func(p *packages.Package) {
				for _, e := range p.Errors {
					t.Errorf("%s: %v", p.PkgPath, e)
				}
			})
			if _, err := os.Stat(staleHit); !os.IsNotExist(err) {
				t.Errorf("invoked stale ambient go with GO111MODULE=off")
			}
			if got := os.Getenv("PATH"); got != wantPath {
				t.Errorf("PATH not restored: got %q, want %q", got, wantPath)
			}
		})
	}

	t.Run("binary too old", func(t *testing.T) {
		binDir := t.TempDir()
		mustWrite(t, filepath.Join(binDir, "go"), fmt.Sprintf("#!/bin/sh\nprintf '%%s\\ngo1.99.0\\n' %q\n", realGoroot), 0o755)
		t.Setenv("PATH", binDir+string(os.PathListSeparator)+os.Getenv("PATH"))
		if _, err := Load(proj, packages.NeedName, "./..."); err == nil || !strings.Contains(err.Error(), "GOTOOLCHAIN=go1.99.0") {
			t.Fatalf("err = %v, want reinstall hint for go1.99.0", err)
		}
	})
}

func mustWrite(t *testing.T, path, content string, perm os.FileMode) {
	t.Helper()
	if err := os.WriteFile(path, []byte(content), perm); err != nil {
		t.Fatal(err)
	}
}
