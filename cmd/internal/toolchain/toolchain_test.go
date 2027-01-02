package toolchain

import (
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
		name, bin, tc string
		wantErr       []string
	}{
		{"exact match", "go1.27.5", "go1.27.5", nil},
		{"older patch allowed", "go1.27.0", "go1.27.5", nil},
		{"newer binary", "go1.27.5", "go1.26.4", nil},
		{"older binary", "go1.26.4", "go1.27.5", []string{"built with go1.26.4", "Go toolchain go1.27.5", "GOTOOLCHAIN=go1.27.5"}},
		{"devel newer binary", "devel go1.28-abc1234 Thu Jan 1", "go1.27.5", nil},
		{"devel active toolchain", "go1.27.5", "devel go1.28-abc1234 Thu Jan 1", []string{"Go toolchain devel go1.28", "GOTOOLCHAIN=go1.28.0 "}},
		{"custom suffix", "go1.27.5-X:boringcrypto", "go1.27.5", nil},
		{"unknown skipped", "custom-dev", "go1.27.5", nil},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			err := checkVersion(tt.bin, tt.tc)
			if len(tt.wantErr) == 0 {
				if err != nil {
					t.Fatalf("unexpected error: %v", err)
				}
				return
			}
			if err == nil {
				t.Fatalf("expected error containing %v, got nil", tt.wantErr)
			}
			for _, sub := range tt.wantErr {
				if !strings.Contains(err.Error(), sub) {
					t.Errorf("error %q lacks %q", err.Error(), sub)
				}
			}
		})
	}
}

func TestLoad(t *testing.T) {
	if runtime.GOOS == "windows" {
		return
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

	setupFakeGo := func(t *testing.T, goroot string) (staleHit, proj string) {
		t.Helper()
		tmp := t.TempDir()
		binDir := filepath.Join(tmp, "bin")
		proj = filepath.Join(tmp, "proj")
		for _, d := range []string{binDir, proj} {
			if err := os.MkdirAll(d, 0o755); err != nil {
				t.Fatal(err)
			}
		}
		staleHit = filepath.Join(tmp, "stale-hit")
		q := func(s string) string { return "'" + strings.ReplaceAll(s, "'", "'\"'\"'") + "'" }
		script := "#!/bin/sh\n" +
			"if [ \"$GO111MODULE\" = \"off\" ] && [ \"$1\" = \"list\" ]; then\n" +
			"  touch " + q(staleHit) + "\n" +
			"  echo '[go1.1 go1.25]'\n" +
			"  exit 0\n" +
			"fi\n" +
			"GOROOT=" + q(realGoroot) + " exec " + q(realGo) + " \"$@\"\n"
		if err := os.WriteFile(filepath.Join(binDir, "go"), []byte(script), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(proj, "go.mod"), []byte("module proj\n\ngo 1.27.5\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(proj, "p.go"), []byte("package proj\n\nimport \"os\"\n\nfunc F() error { _, err := os.Getwd(); return err }\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		t.Setenv("GOROOT", goroot)
		t.Setenv("PATH", binDir+string(os.PathListSeparator)+os.Getenv("PATH"))
		return staleHit, proj
	}

	// Covers both unset GOROOT (mise/system) and stale exported GOROOT (asdf/dotfiles).
	for _, tc := range []struct{ name, goroot string }{
		{"unset GOROOT", ""},
		{"stale GOROOT", "/stale/go1.25"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			staleHit, proj := setupFakeGo(t, tc.goroot)
			wantPath := os.Getenv("PATH")

			if tc.goroot == "" {
				raw, err := packages.Load(&packages.Config{Dir: proj, Mode: packages.LoadAllSyntax}, "./...")
				if err != nil {
					t.Fatalf("raw packages.Load: %v", err)
				}
				if _, err := os.Stat(staleHit); err != nil {
					t.Fatalf("expected raw packages.Load to hit stale go: %v", err)
				}
				if runtime.GOOS == "linux" {
					hasErr := false
					packages.Visit(raw, nil, func(p *packages.Package) { hasErr = hasErr || len(p.Errors) > 0 })
					if !hasErr {
						t.Fatalf("expected raw packages.Load to fail on Linux stdlib")
					}
				}
				_ = os.Remove(staleHit)
			}

			pkgs, err := Load(proj, packages.LoadAllSyntax, "./...")
			if err != nil {
				t.Fatalf("Load failed: %v", err)
			}
			packages.Visit(pkgs, nil, func(p *packages.Package) {
				for _, e := range p.Errors {
					t.Errorf("package %s: %v", p.PkgPath, e)
				}
			})
			if _, err := os.Stat(staleHit); !os.IsNotExist(err) {
				t.Errorf("Load invoked stale ambient go with GO111MODULE=off")
			}
			if got := os.Getenv("PATH"); got != wantPath {
				t.Errorf("process PATH not restored: got %q, want %q", got, wantPath)
			}
		})
	}
}
