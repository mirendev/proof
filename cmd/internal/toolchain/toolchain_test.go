package toolchain

import (
	"context"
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

func TestEnvHelpers(t *testing.T) {
	sep := string(os.PathListSeparator)

	env := []string{"GOROOT=/first", "PATH=/a" + sep + "/b", "GOROOT=/second"}
	if got, ok := envValue(env, "GOROOT"); !ok || got != "/second" {
		t.Fatalf("envValue(GOROOT) = %q, %v; want /second, true", got, ok)
	}

	env = setEnv(env, "GOROOT", "/third")
	if got, ok := envValue(env, "GOROOT"); !ok || got != "/third" {
		t.Fatalf("after setEnv, GOROOT = %q, %v; want /third, true", got, ok)
	}
	count := 0
	for _, kv := range env {
		if strings.HasPrefix(kv, "GOROOT=") {
			count++
		}
	}
	if count != 1 {
		t.Fatalf("expected 1 GOROOT entry after setEnv, got %d: %v", count, env)
	}

	env = prependPath(env, "/go/bin")
	if got, _ := envValue(env, "PATH"); got != "/go/bin"+sep+"/a"+sep+"/b" {
		t.Fatalf("prependPath = %q, want %q", got, "/go/bin"+sep+"/a"+sep+"/b")
	}

	env = prependPath(env, "/go/bin")
	if got, _ := envValue(env, "PATH"); got != "/go/bin"+sep+"/a"+sep+"/b" {
		t.Fatalf("second prependPath = %q, want no duplicate", got)
	}

	empty := prependPath([]string{"FOO=bar"}, "/go/bin")
	if got, _ := envValue(empty, "PATH"); got != "/go/bin" {
		t.Fatalf("prependPath on unset PATH = %q, want /go/bin", got)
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
	pkgs, err := Load(&packages.Config{Dir: proj, Mode: packages.LoadAllSyntax}, "./...")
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

func TestResolveRespectsExplicitGOROOT(t *testing.T) {
	realGo, err := exec.LookPath("go")
	if err != nil {
		t.Fatal(err)
	}
	realGorootOut, err := exec.Command(realGo, "env", "GOROOT").Output()
	if err != nil {
		t.Fatal(err)
	}
	realGoroot := strings.TrimSpace(string(realGorootOut))

	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module m\n\ngo 1.27.5\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	// When GOROOT is explicitly set, resolve must not overwrite GOROOT or PATH.
	base := setEnv(os.Environ(), "GOROOT", realGoroot)
	base = setEnv(base, "PATH", filepath.Dir(realGo))
	got, err := resolve(context.Background(), dir, base, runtime.Version())
	if err != nil {
		t.Fatalf("resolve with explicit GOROOT failed: %v", err)
	}
	if v, _ := envValue(got, "GOROOT"); v != realGoroot {
		t.Errorf("GOROOT = %q, want %q", v, realGoroot)
	}
	if v, _ := envValue(got, "PATH"); v != filepath.Dir(realGo) {
		t.Errorf("PATH was modified despite explicit GOROOT: got %q, want %q", v, filepath.Dir(realGo))
	}

	// When GOROOT is unset, resolve sets GOROOT and prepends GOROOT/bin to PATH.
	unsetBase := setEnv(os.Environ(), "GOROOT", "")
	unsetBase = setEnv(unsetBase, "PATH", "/unrelated/bin"+string(os.PathListSeparator)+filepath.Dir(realGo))
	got2, err := resolve(context.Background(), dir, unsetBase, runtime.Version())
	if err != nil {
		t.Fatalf("resolve with unset GOROOT failed: %v", err)
	}
	if v, _ := envValue(got2, "GOROOT"); v != realGoroot {
		t.Errorf("resolved GOROOT = %q, want %q", v, realGoroot)
	}
	wantPrefix := filepath.Join(realGoroot, "bin") + string(os.PathListSeparator)
	if v, _ := envValue(got2, "PATH"); !strings.HasPrefix(v, wantPrefix) {
		t.Errorf("resolved PATH = %q, want prefix %q", v, wantPrefix)
	}

	// When a stale GOROOT (e.g. from asdf or shell dotfiles) differs from the
	// toolchain selected by go env, resolve updates GOROOT and prepends its bin.
	if runtime.GOOS != "windows" {
		switchBin := filepath.Join(t.TempDir(), "bin")
		if err := os.MkdirAll(switchBin, 0o755); err != nil {
			t.Fatal(err)
		}
		script := "#!/bin/sh\nGOROOT='" + strings.ReplaceAll(realGoroot, "'", "'\"'\"'") + "' exec '" + strings.ReplaceAll(realGo, "'", "'\"'\"'") + "' \"$@\"\n"
		if err := os.WriteFile(filepath.Join(switchBin, "go"), []byte(script), 0o755); err != nil {
			t.Fatal(err)
		}
		staleBase := setEnv(os.Environ(), "GOROOT", "/stale/go1.25")
		staleBase = setEnv(staleBase, "PATH", switchBin+string(os.PathListSeparator)+filepath.Dir(realGo))
		gotStale, err := resolve(context.Background(), dir, staleBase, runtime.Version())
		if err != nil {
			t.Fatalf("resolve with stale GOROOT failed: %v", err)
		}
		if v, _ := envValue(gotStale, "GOROOT"); v != realGoroot {
			t.Errorf("stale GOROOT = %q, want %q", v, realGoroot)
		}
		if v, _ := envValue(gotStale, "PATH"); !strings.HasPrefix(v, wantPrefix) {
			t.Errorf("stale PATH = %q, want prefix %q", v, wantPrefix)
		}
	}

	// When the binary is older than go.mod, resolve fails with a clear message.
	if _, err := resolve(context.Background(), dir, unsetBase, "go1.26.4"); err == nil {
		t.Fatalf("expected error for older binary version")
	} else if !strings.Contains(err.Error(), "built with go1.26.4") || !strings.Contains(err.Error(), "reinstall") {
		t.Errorf("unexpected error message: %v", err)
	}
}
