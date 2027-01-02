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
	dir := t.TempDir()
	write := func(name, content string) string {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
		return p
	}
	mod1275 := write("go1275.mod", "module m\n\nrequire (\n\texample.com/a v1.0.0\n)\n\ngo 1.27.5\n")
	mod127 := write("go127.mod", "module m\n\ngo 1.27\n")
	mod126 := write("go126.mod", "module m\n\ngo 1.26.0\n")
	work1275 := write("go1275.work", "go 1.27.5\n\nuse (\n\t.\n)\n")

	tests := []struct {
		name, bin string
		info      goEnv
		wantErr   []string
	}{
		{"exact match", "go1.27.5", goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"}, nil},
		{"older patch allowed", "go1.27.0", goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"}, nil},
		{"newer binary", "go1.27.5", goEnv{GOMOD: mod126, GOVERSION: "go1.26.4"}, nil},
		{"older than go.mod", "go1.26.4", goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"}, []string{"built with go1.26.4", "older than go 1.27.5 in go.mod", "reinstall", "GOTOOLCHAIN=go1.27.5"}},
		{"minor-only go.mod uses GOVERSION hint", "go1.26.4", goEnv{GOMOD: mod127, GOVERSION: "go1.27.5"}, []string{"older than go 1.27 in go.mod", "GOTOOLCHAIN=go1.27.5"}},
		{"minor-only go.mod adds .0", "go1.26.4", goEnv{GOMOD: mod127}, []string{"older than go 1.27 in go.mod", "GOTOOLCHAIN=go1.27.0"}},
		{"older than go.work", "go1.26.4", goEnv{GOMOD: mod126, GOWORK: work1275, GOVERSION: "go1.27.5"}, []string{"older than go 1.27.5 in go.work", "GOTOOLCHAIN=go1.27.5"}},
		{"older than active toolchain", "go1.26.4", goEnv{GOMOD: mod126, GOVERSION: "go1.27.5"}, []string{"older than the active Go toolchain go1.27.5", "GOTOOLCHAIN=go1.27.5"}},
		{"devel active toolchain hint", "go1.27.5", goEnv{GOMOD: mod1275, GOVERSION: "devel go1.28-abc1234 Thu Jan 1"}, []string{"older than the active Go toolchain devel go1.28", "GOTOOLCHAIN=go1.28.0 "}},
		{"no module", "go1.26.4", goEnv{GOMOD: os.DevNull, GOVERSION: "go1.26.4"}, nil},
		{"devel newer binary", "devel go1.28-abc1234 Thu Jan 1", goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"}, nil},
		{"go1.28-devel binary", "go1.28-devel_abc1234", goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"}, nil},
		{"devel older binary", "devel go1.26-abc1234", goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"}, []string{"older than go 1.27.5 in go.mod"}},
		{"custom suffix", "go1.27.5-X:boringcrypto", goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"}, nil},
		{"unknown runtime skipped", "custom-dev", goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"}, nil},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			err := checkVersion(tt.bin, tt.info)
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
	// End-to-end check that Load rejects a module requiring a newer Go version.
	t.Run("binary too old", func(t *testing.T) {
		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module m\n\ngo 1.99.0\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "p.go"), []byte("package m\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		t.Setenv("GOTOOLCHAIN", "local")
		if _, err := Load(dir, packages.NeedName, "./..."); err == nil {
			t.Fatalf("expected error for go 1.99.0 module")
		} else if !strings.Contains(err.Error(), "older than go 1.99.0 in go.mod") || !strings.Contains(err.Error(), "GOTOOLCHAIN=go1.99.0") {
			t.Errorf("unexpected error: %v", err)
		}
	})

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
