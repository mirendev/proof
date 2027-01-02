// Package toolchain resolves the target module's Go toolchain before invoking
// golang.org/x/tools/go/packages.Load.
package toolchain

import (
	"errors"
	"fmt"
	"go/version"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"

	"golang.org/x/tools/go/packages"
)

// Load resolves the active Go toolchain in dir and loads packages.
// shortcut: CLI-only; temporarily mutates process PATH, so not safe for concurrent Load calls.
func Load(dir string, mode packages.LoadMode, patterns ...string) ([]*packages.Package, error) {
	cfg := &packages.Config{Dir: dir, Mode: mode}
	if d := os.Getenv("GOPACKAGESDRIVER"); d != "" && d != "off" {
		return packages.Load(cfg, patterns...)
	}
	goroot, goversion, err := queryGoEnv(dir)
	if err != nil {
		return nil, err
	}
	if err := checkVersion(runtime.Version(), goversion); err != nil {
		return nil, err
	}
	if cur := os.Getenv("GOROOT"); goroot != "" && (cur == "" || filepath.Clean(cur) != filepath.Clean(goroot)) {
		newPath := filepath.Join(goroot, "bin")
		origPath, hadPath := os.LookupEnv("PATH")
		if origPath != "" {
			newPath += string(os.PathListSeparator) + origPath
		}
		cfg.Env = append(os.Environ(), "GOROOT="+goroot, "PATH="+newPath)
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
	return packages.Load(cfg, patterns...)
}

func queryGoEnv(dir string) (goroot, goversion string, err error) {
	cmd := exec.Command("go", "env", "GOROOT", "GOVERSION")
	cmd.Dir = dir
	out, err := cmd.Output()
	if err != nil {
		var ee *exec.ExitError
		if errors.As(err, &ee) && len(ee.Stderr) > 0 {
			return "", "", fmt.Errorf("go env: %s", strings.TrimSpace(string(ee.Stderr)))
		}
		return "", "", fmt.Errorf("go env: %w", err)
	}
	goroot, goversion, _ = strings.Cut(strings.TrimRight(string(out), "\r\n"), "\n")
	return strings.TrimSpace(goroot), strings.TrimSpace(goversion), nil
}

func checkVersion(binaryVer, toolchainVer string) error {
	clean := func(v string) string {
		v, _, _ = strings.Cut(strings.TrimPrefix(strings.TrimSpace(v), "devel "), " ")
		return v
	}
	binLang := version.Lang(clean(binaryVer))
	tcVer := clean(toolchainVer)
	tcLang := version.Lang(tcVer)
	if binLang == "" || tcLang == "" || version.Compare(binLang, tcLang) >= 0 {
		return nil
	}
	hint, _, _ := strings.Cut(tcVer, "-")
	if version.Lang(hint) == hint {
		hint += ".0"
	}
	return fmt.Errorf(
		"built with %s, which is older than Go toolchain %s; reinstall with GOTOOLCHAIN=%s go install miren.dev/proof/cmd/...@latest",
		binaryVer, toolchainVer, hint,
	)
}
