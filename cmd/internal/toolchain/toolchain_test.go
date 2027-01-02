package toolchain

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"

	"miren.dev/proof/cmd/internal/toolchain/toolchaintest"
)

func TestCheckVersion(t *testing.T) {
	dir := t.TempDir()
	writeFile := func(name, content string) string {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
		return p
	}
	mod1275 := writeFile("go1275.mod", "module m\n\nrequire (\n\texample.com/a v1.0.0\n)\n\ngo 1.27.5\n")
	mod127 := writeFile("go127.mod", "module m\n\ngo 1.27\n")
	mod126 := writeFile("go126.mod", "module m\n\ngo 1.26.0\n")
	work1275 := writeFile("go1275.work", "go 1.27.5\n\nuse (\n\t.\n)\n")

	tests := []struct {
		name      string
		binaryVer string
		info      goEnv
		wantErr   []string // substrings expected in error; nil means expect nil error
	}{
		{
			name:      "exact match",
			binaryVer: "go1.27.5",
			info:      goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"},
		},
		{
			name:      "same minor older patch allowed",
			binaryVer: "go1.27.0",
			info:      goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"},
		},
		{
			name:      "newer binary than module and toolchain",
			binaryVer: "go1.27.5",
			info:      goEnv{GOMOD: mod126, GOVERSION: "go1.26.4"},
		},
		{
			name:      "binary older than go.mod",
			binaryVer: "go1.26.4",
			info:      goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"},
			wantErr:   []string{"built with go1.26.4", "older than go 1.27.5 in go.mod", "reinstall", "GOTOOLCHAIN=go1.27.5"},
		},
		{
			name:      "binary older than minor-only go.mod uses GOVERSION hint",
			binaryVer: "go1.26.4",
			info:      goEnv{GOMOD: mod127, GOVERSION: "go1.27.5"},
			wantErr:   []string{"built with go1.26.4", "older than go 1.27 in go.mod", "GOTOOLCHAIN=go1.27.5"},
		},
		{
			name:      "binary older than minor-only go.mod without GOVERSION adds .0",
			binaryVer: "go1.26.4",
			info:      goEnv{GOMOD: mod127},
			wantErr:   []string{"built with go1.26.4", "older than go 1.27 in go.mod", "GOTOOLCHAIN=go1.27.0"},
		},
		{
			name:      "binary older than go.work",
			binaryVer: "go1.26.4",
			info:      goEnv{GOMOD: mod126, GOWORK: work1275, GOVERSION: "go1.27.5"},
			wantErr:   []string{"built with go1.26.4", "older than go 1.27.5 in go.work", "GOTOOLCHAIN=go1.27.5"},
		},
		{
			name:      "binary older than active toolchain with older go.mod",
			binaryVer: "go1.26.4",
			info:      goEnv{GOMOD: mod126, GOVERSION: "go1.27.5"},
			wantErr:   []string{"built with go1.26.4", "older than the active Go toolchain go1.27.5", "GOTOOLCHAIN=go1.27.5"},
		},
		{
			name:      "binary older than devel active toolchain produces clean GOTOOLCHAIN hint",
			binaryVer: "go1.27.5",
			info:      goEnv{GOMOD: mod1275, GOVERSION: "devel go1.28-abc1234 Thu Jan 1 00:00:00 2027 +0000"},
			wantErr:   []string{"built with go1.27.5", "older than the active Go toolchain devel go1.28", "GOTOOLCHAIN=go1.28.0 "},
		},
		{
			name:      "no module and matching toolchain",
			binaryVer: "go1.26.4",
			info:      goEnv{GOMOD: os.DevNull, GOVERSION: "go1.26.4"},
		},
		{
			name:      "devel newer binary allowed",
			binaryVer: "devel go1.28-abc1234 Thu Jan 1 00:00:00 2027 +0000",
			info:      goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"},
		},
		{
			name:      "go1.28-devel newer binary allowed",
			binaryVer: "go1.28-devel_abc1234",
			info:      goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"},
		},
		{
			name:      "devel older binary rejected",
			binaryVer: "devel go1.26-abc1234",
			info:      goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"},
			wantErr:   []string{"older than go 1.27.5 in go.mod"},
		},
		{
			name:      "custom suffix on binary version",
			binaryVer: "go1.27.5-X:boringcrypto",
			info:      goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"},
		},
		{
			name:      "unrecognized runtime version skipped",
			binaryVer: "custom-dev",
			info:      goEnv{GOMOD: mod1275, GOVERSION: "go1.27.5"},
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			err := checkVersion(tt.binaryVer, tt.info)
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
					t.Errorf("error %q does not contain %q", err.Error(), sub)
				}
			}
		})
	}
}

// TestLoadWithOlderAmbientGo simulates a multi-version Go setup (GOTOOLCHAIN=auto /
// mise / asdf) where the ambient "go" on PATH is older than go.mod: when called
// with GO111MODULE=off (as go/packages does to probe context.ReleaseTags), the
// older go stays on its older version, whereas normal invocations switch to the
// module's toolchain.
func TestLoadWithOlderAmbientGo(t *testing.T) {
	staleHit := toolchaintest.FakeOlderGo(t)
	expectedPathAfter, hadOrigPath := os.LookupEnv("PATH")

	proj := t.TempDir()
	if err := os.WriteFile(filepath.Join(proj, "go.mod"), []byte("module proj\n\ngo 1.27.5\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(proj, "p.go"), []byte("package proj\n\nimport \"os\"\n\nfunc F() error { _, err := os.Getwd(); return err }\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	// Sanity check: raw packages.Load hits the stale ambient go and fails on Linux stdlib.
	rawPkgs, err := packages.Load(&packages.Config{Dir: proj, Mode: packages.LoadAllSyntax}, "./...")
	if err != nil {
		t.Fatalf("raw packages.Load error: %v", err)
	}
	if _, statErr := os.Stat(staleHit); statErr != nil {
		t.Fatalf("expected raw packages.Load to invoke stale go with GO111MODULE=off: %v", statErr)
	}
	if runtime.GOOS == "linux" {
		hasErr := false
		packages.Visit(rawPkgs, nil, func(p *packages.Package) {
			if len(p.Errors) > 0 {
				hasErr = true
			}
		})
		if !hasErr {
			t.Fatalf("expected raw packages.Load to fail on Linux stdlib under simulated Go 1.25")
		}
	}
	if err := os.Remove(staleHit); err != nil {
		t.Fatal(err)
	}

	// toolchain.Load resolves GOROOT and puts GOROOT/bin first on PATH, so
	// packages.Load never calls the stale ambient go and loads stdlib cleanly.
	pkgs, err := Load(proj, packages.LoadAllSyntax, "./...")
	if err != nil {
		t.Fatalf("toolchain.Load failed: %v", err)
	}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		for _, e := range p.Errors {
			t.Errorf("package %s error: %v", p.PkgPath, e)
		}
	})
	if _, statErr := os.Stat(staleHit); !os.IsNotExist(statErr) {
		t.Errorf("toolchain.Load still invoked stale ambient go with GO111MODULE=off")
	}

	// Process PATH must be restored after Load returns.
	if gotPath, gotHas := os.LookupEnv("PATH"); gotHas != hadOrigPath || gotPath != expectedPathAfter {
		t.Errorf("process PATH was not restored: got %q (present=%v), want %q", gotPath, gotHas, expectedPathAfter)
	}
}

func TestLoadStaleGOROOTAndTooOldBinary(t *testing.T) {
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

	// Stale GOROOT (as exported by asdf-golang or shell profiles) must be
	// overridden when go env switches to the module's toolchain.
	staleDir := t.TempDir()
	staleHit := filepath.Join(staleDir, "stale-hit")
	binDir := filepath.Join(staleDir, "bin")
	if err := os.MkdirAll(binDir, 0o755); err != nil {
		t.Fatal(err)
	}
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
	proj := filepath.Join(staleDir, "proj")
	if err := os.MkdirAll(proj, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(proj, "go.mod"), []byte("module proj\n\ngo 1.27.5\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(proj, "p.go"), []byte("package proj\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOTOOLCHAIN", "auto")
	t.Setenv("GOROOT", "/stale/go1.25")
	t.Setenv("PATH", binDir+string(os.PathListSeparator)+os.Getenv("PATH"))
	if _, err := Load(proj, packages.NeedName, "./..."); err != nil {
		t.Fatalf("Load with stale GOROOT failed: %v", err)
	}
	if _, err := os.Stat(staleHit); !os.IsNotExist(err) {
		t.Errorf("Load with stale GOROOT still invoked stale go with GO111MODULE=off")
	}
}
