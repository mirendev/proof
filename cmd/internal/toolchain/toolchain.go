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
	"context"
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

// pathMu serializes temporary updates to the process PATH environment variable
// needed because golang.org/x/tools/internal/gocommand invokes exec.Command("go", ...),
// which resolves "go" against the process PATH rather than packages.Config.Env.
var pathMu sync.Mutex

type goEnv struct {
	GOROOT    string `json:"GOROOT"`
	GOVERSION string `json:"GOVERSION"`
	GOMOD     string `json:"GOMOD"`
	GOWORK    string `json:"GOWORK"`
}

// Load resolves the target module's Go toolchain and loads packages with cfg.
//
// When GOROOT is not already explicitly set in the environment, Load runs
// "go env" in cfg.Dir (honoring GOTOOLCHAIN and go.mod/go.work) and passes
// GOROOT=<dir> and PATH=<dir>/bin:... to packages.Load. It also fails early
// with an actionable message if this binary was built with an older Go
// language version than the target module or active toolchain requires.
func Load(cfg *packages.Config, patterns ...string) ([]*packages.Package, error) {
	var copyCfg packages.Config
	if cfg != nil {
		copyCfg = *cfg
	}
	baseEnv := copyCfg.Env
	if baseEnv == nil {
		baseEnv = os.Environ()
	}
	if driver, _ := envValue(baseEnv, "GOPACKAGESDRIVER"); driver != "" && driver != "off" {
		return packages.Load(cfg, patterns...)
	}

	env, err := resolve(copyCfg.Context, copyCfg.Dir, baseEnv, runtime.Version())
	if err != nil {
		return nil, err
	}
	copyCfg.Env = env

	restore, err := setProcessPath(env)
	if err != nil {
		return nil, err
	}
	defer restore()
	return packages.Load(&copyCfg, patterns...)
}

// resolve queries the active Go toolchain in dir, verifies binary compatibility
// against binaryVer, and returns the environment slice to pass to packages.Load.
func resolve(ctx context.Context, dir string, baseEnv []string, binaryVer string) ([]string, error) {
	info, err := queryGoEnv(ctx, dir, baseEnv)
	if err != nil {
		return nil, err
	}
	if err := checkVersion(binaryVer, info); err != nil {
		return nil, err
	}
	if goroot, _ := envValue(baseEnv, "GOROOT"); info.GOROOT != "" && (goroot == "" || filepath.Clean(goroot) != filepath.Clean(info.GOROOT)) {
		env := setEnv(baseEnv, "GOROOT", info.GOROOT)
		return prependPath(env, filepath.Join(info.GOROOT, "bin")), nil
	}
	return baseEnv, nil
}

func queryGoEnv(ctx context.Context, dir string, baseEnv []string) (goEnv, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	restore, err := setProcessPath(baseEnv)
	if err != nil {
		return goEnv{}, err
	}
	cmd := exec.CommandContext(ctx, "go", "env", "-json", "GOROOT", "GOVERSION", "GOMOD", "GOWORK")
	restore()
	cmd.Env = baseEnv
	if dir != "" {
		cmd.Dir = dir
		if abs, err := filepath.Abs(dir); err == nil {
			cmd.Env = setEnv(baseEnv, "PWD", abs)
		}
	}
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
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

// setProcessPath temporarily sets the process PATH to match env's PATH (if
// present), returning a restore function that reverts PATH and releases pathMu.
func setProcessPath(env []string) (func(), error) {
	pathMu.Lock()
	pathVal, hasPath := envValue(env, "PATH")
	if !hasPath {
		return pathMu.Unlock, nil
	}
	orig, hadOrig := os.LookupEnv("PATH")
	if hadOrig && orig == pathVal {
		return pathMu.Unlock, nil
	}
	if err := os.Setenv("PATH", pathVal); err != nil {
		pathMu.Unlock()
		return nil, err
	}
	return func() {
		if hadOrig {
			_ = os.Setenv("PATH", orig)
		} else {
			_ = os.Unsetenv("PATH")
		}
		pathMu.Unlock()
	}, nil
}

// checkVersion reports an error if binaryVer's Go language version is older
// than the go directive in info.GOMOD / info.GOWORK or the active toolchain
// version in info.GOVERSION.
func checkVersion(binaryVer string, info goEnv) error {
	binLang := version.Lang(normalizeVersion(binaryVer))
	if binLang == "" {
		return nil
	}
	needVer, needDesc := requiredVersion(info)
	if needVer == "" || version.Compare(binLang, version.Lang(needVer)) >= 0 {
		return nil
	}
	return fmt.Errorf(
		"built with %s, which is older than %s; reinstall the Proof tools with a matching Go toolchain (e.g. GOTOOLCHAIN=%s go install miren.dev/proof/cmd/...@%s)",
		binaryVer, needDesc, toolchainHint(needVer, info.GOVERSION), toolVersion(),
	)
}

func requiredVersion(info goEnv) (ver, desc string) {
	if v := goDirective(info.GOMOD); v != "" {
		ver, desc = v, "go "+strings.TrimPrefix(v, "go")+" in go.mod"
	}
	if v := goDirective(info.GOWORK); v != "" && (ver == "" || version.Compare(v, ver) > 0) {
		ver, desc = v, "go "+strings.TrimPrefix(v, "go")+" in go.work"
	}
	if v := normalizeVersion(info.GOVERSION); v != "" && (ver == "" || version.Compare(version.Lang(v), version.Lang(ver)) > 0) {
		ver, desc = v, "the active Go toolchain "+info.GOVERSION
	}
	return ver, desc
}

// normalizeVersion strips "devel " prefixes and "-custom" suffixes from a Go
// version string, returning a go/version-valid string or "".
func normalizeVersion(v string) string {
	v = strings.TrimSpace(v)
	v = strings.TrimPrefix(v, "devel ")
	v, _, _ = strings.Cut(v, " ")
	v, _, _ = strings.Cut(v, "-")
	if !version.IsValid(v) {
		return ""
	}
	return v
}

func toolchainHint(wantVer, goversion string) string {
	v := normalizeVersion(wantVer)
	if gv := normalizeVersion(goversion); gv != "" && version.Compare(gv, v) >= 0 {
		v = gv
	}
	if v != "" && version.Lang(v) == v {
		// Go 1.21+ GOTOOLCHAIN requires a patch version (e.g. go1.27.0, not go1.27).
		v += ".0"
	}
	return v
}

func toolVersion() string {
	if bi, ok := debug.ReadBuildInfo(); ok {
		v := bi.Main.Version
		if v != "" && v != "(devel)" {
			return v
		}
	}
	return "latest"
}

// goDirective reads the "go X.Y[.Z]" directive from a go.mod or go.work file,
// returning a "go"-prefixed version such as "go1.27.5", or "" if none is found.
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
	v := "go" + f.Go.Version
	if !version.IsValid(v) {
		return ""
	}
	return v
}

func envKeyEqual(a, b string) bool {
	if runtime.GOOS == "windows" {
		return strings.EqualFold(a, b)
	}
	return a == b
}

// envValue returns the last value for key in env, matching os/exec semantics.
func envValue(env []string, key string) (string, bool) {
	var val string
	found := false
	for _, kv := range env {
		k, v, ok := strings.Cut(kv, "=")
		if ok && envKeyEqual(k, key) {
			val = v
			found = true
		}
	}
	return val, found
}

// setEnv replaces all entries matching key in env with key=val (preserving the
// original key casing on Windows if present).
func setEnv(env []string, key, val string) []string {
	out := make([]string, 0, len(env)+1)
	name := key
	for _, kv := range env {
		k, _, ok := strings.Cut(kv, "=")
		if ok && envKeyEqual(k, key) {
			name = k
			continue
		}
		out = append(out, kv)
	}
	return append(out, name+"="+val)
}

// prependPath puts dir at the front of PATH in env unless it is already first.
func prependPath(env []string, dir string) []string {
	if dir == "" {
		return env
	}
	cur, _ := envValue(env, "PATH")
	if cur == "" {
		return setEnv(env, "PATH", dir)
	}
	sep := string(os.PathListSeparator)
	first, _, _ := strings.Cut(cur, sep)
	if first != "" && filepath.Clean(first) == filepath.Clean(dir) {
		return env
	}
	return setEnv(env, "PATH", dir+sep+cur)
}
