// Package toolchain resolves the target module's Go toolchain before invoking
// golang.org/x/tools/go/packages.Load.
//
// When a module's go.mod requires a newer Go version than the ambient go on
// PATH (under GOTOOLCHAIN=auto, mise, asdf, etc.), go/packages runs
// "GO111MODULE=off go list" to detect the Go version, which bypasses toolchain
// switching and causes go/types to check the newer standard library against
// the older language version. Resolving the active toolchain's GOROOT and
// putting GOROOT/bin first on PATH ensures every go invocation inside
// packages.Load uses the selected toolchain.
package toolchain

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/version"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"strings"
	"sync"

	"golang.org/x/mod/modfile"
	"golang.org/x/tools/go/packages"
)

// pathMu serializes temporary updates to the process PATH needed because
// golang.org/x/tools/internal/gocommand invokes exec.Command("go", ...),
// which resolves "go" against the process PATH rather than packages.Config.Env.
var pathMu sync.Mutex

type goEnv struct {
	GOROOT, GOVERSION, GOMOD, GOWORK string
}

// Load resolves the target module's Go toolchain in dir and loads patterns.
//
// Unless GOPACKAGESDRIVER selects an external driver, Load runs "go env" in dir
// (honoring GOTOOLCHAIN and go.mod/go.work), fails early if this binary was
// built with an older Go language version than the module or active toolchain,
// and passes GOROOT=<dir> and PATH=<dir>/bin:... to packages.Load when GOROOT
// is unset or differs from the resolved toolchain.
func Load(dir string, mode packages.LoadMode, patterns ...string) ([]*packages.Package, error) {
	cfg := &packages.Config{Dir: dir, Mode: mode}
	if d := os.Getenv("GOPACKAGESDRIVER"); d != "" && d != "off" {
		return packages.Load(cfg, patterns...)
	}
	info, err := queryGoEnv(dir)
	if err != nil {
		return nil, err
	}
	if err := checkVersion(runtime.Version(), info); err != nil {
		return nil, err
	}

	pathMu.Lock()
	defer pathMu.Unlock()

	if goroot := os.Getenv("GOROOT"); info.GOROOT != "" && (goroot == "" || filepath.Clean(goroot) != filepath.Clean(info.GOROOT)) {
		bin := filepath.Join(info.GOROOT, "bin")
		origPath, hadPath := os.LookupEnv("PATH")
		newPath := prependPath(origPath, bin)
		cfg.Env = append(os.Environ(), "GOROOT="+info.GOROOT, "PATH="+newPath)
		if !hadPath || newPath != origPath {
			if err := os.Setenv("PATH", newPath); err != nil {
				return nil, err
			}
			defer func() {
				if hadPath {
					_ = os.Setenv("PATH", origPath)
				} else {
					_ = os.Unsetenv("PATH")
				}
			}()
		}
	}
	return packages.Load(cfg, patterns...)
}

func queryGoEnv(dir string) (goEnv, error) {
	pathMu.Lock()
	cmd := exec.Command("go", "env", "-json", "GOROOT", "GOVERSION", "GOMOD", "GOWORK")
	pathMu.Unlock()
	if dir != "" {
		cmd.Dir = dir
		if abs, err := filepath.Abs(dir); err == nil {
			cmd.Env = append(os.Environ(), "PWD="+abs)
		}
	}
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	if err := cmd.Run(); err != nil {
		if msg := strings.TrimSpace(stderr.String()); msg != "" {
			return goEnv{}, fmt.Errorf("resolve Go toolchain (go env): %s", msg)
		}
		return goEnv{}, fmt.Errorf("resolve Go toolchain (go env): %w", err)
	}
	var info goEnv
	if err := json.Unmarshal(stdout.Bytes(), &info); err != nil {
		return goEnv{}, fmt.Errorf("parse go env output: %w", err)
	}
	return info, nil
}

func checkVersion(binaryVer string, info goEnv) error {
	binLang := version.Lang(normVer(binaryVer))
	if binLang == "" {
		return nil
	}
	var need, desc string
	for _, src := range []struct{ path, name string }{{info.GOMOD, "go.mod"}, {info.GOWORK, "go.work"}} {
		if v := goDirective(src.path); v != "" && (need == "" || version.Compare(v, need) > 0) {
			need, desc = v, "go "+strings.TrimPrefix(v, "go")+" in "+src.name
		}
	}
	if v := normVer(info.GOVERSION); v != "" && (need == "" || version.Compare(version.Lang(v), version.Lang(need)) > 0) {
		need, desc = v, "the active Go toolchain "+info.GOVERSION
	}
	if need == "" || version.Compare(binLang, version.Lang(need)) >= 0 {
		return nil
	}
	hint := need
	if gv := normVer(info.GOVERSION); gv != "" && version.Compare(gv, hint) >= 0 {
		hint = gv
	}
	if version.Lang(hint) == hint {
		// Go 1.21+ GOTOOLCHAIN requires a patch version (e.g. go1.27.0, not go1.27).
		hint += ".0"
	}
	ver := "latest"
	if bi, ok := debug.ReadBuildInfo(); ok && bi.Main.Version != "" && bi.Main.Version != "(devel)" {
		ver = bi.Main.Version
	}
	return fmt.Errorf(
		"built with %s, which is older than %s; reinstall the Proof tools with a matching Go toolchain (e.g. GOTOOLCHAIN=%s go install miren.dev/proof/cmd/...@%s)",
		binaryVer, desc, hint, ver,
	)
}

func normVer(v string) string {
	v, _, _ = strings.Cut(strings.TrimPrefix(strings.TrimSpace(v), "devel "), " ")
	v, _, _ = strings.Cut(v, "-")
	if !version.IsValid(v) {
		return ""
	}
	return v
}

func goDirective(path string) string {
	if path == "" || path == os.DevNull || path == "off" {
		return ""
	}
	data, err := os.ReadFile(path)
	if err != nil {
		return ""
	}
	f, err := modfile.ParseLax(path, data, nil)
	if err != nil || f.Go == nil {
		return ""
	}
	return normVer("go" + f.Go.Version)
}

func prependPath(pathVal, dir string) string {
	if pathVal == "" {
		return dir
	}
	sep := string(os.PathListSeparator)
	if first, _, _ := strings.Cut(pathVal, sep); first != "" && filepath.Clean(first) == filepath.Clean(dir) {
		return pathVal
	}
	return dir + sep + pathVal
}
