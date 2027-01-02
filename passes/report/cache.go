package report

import (
	"crypto/sha256"
	"encoding/gob"
	"encoding/hex"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/gcexportdata"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/types/objectpath"

	"miren.dev/proof/passes/contract"
)

const cacheFormatVersion = "proofreport-cache-v1"

type cachedFact struct {
	Object objectpath.Path
	Fact   analysis.Fact
}

type diskEntry struct {
	Facts         []cachedFact
	HasRoot       bool
	Report        Report // root sections (when HasRoot), plus Problems, Refinements, and method Trusted
	DirectTrusted []Item // exported package-level Trusted funcs (included if root or direct dep)
	LocalTrusted  []Item // unexported package-level Trusted funcs (included if root)
}

type diskCache struct {
	dir     string
	toolSum [32]byte
}

var (
	registerFactsOnce sync.Once
	exeHash           = sync.OnceValues(func() ([32]byte, bool) {
		exe, err := os.Executable()
		if err != nil {
			return [32]byte{}, false
		}
		return hashFile(exe)
	})
)

func registerFactTypes(analyzers []*analysis.Analyzer) {
	registerFactsOnce.Do(func() {
		for _, a := range analyzers {
			for _, f := range a.FactTypes {
				gob.Register(f)
			}
		}
	})
}

func openDiskCache() *diskCache {
	dir := os.Getenv("GOCACHE")
	if dir == "off" {
		return nil
	}
	if dir == "" {
		uc, err := os.UserCacheDir()
		if err != nil {
			return nil
		}
		dir = filepath.Join(uc, "go-build")
	}
	exeSum, ok := exeHash()
	if !filepath.IsAbs(dir) || !ok {
		return nil
	}
	var probe string
	if f := contract.Analyzer.Flags.Lookup("probe"); f != nil {
		probe = f.Value.String()
	}
	h := sha256.New()
	fmt.Fprintf(h, "%s %x %q %q\n", cacheFormatVersion, exeSum, contract.Checked, probe)
	var sum [32]byte
	h.Sum(sum[:0])
	return &diskCache{dir: filepath.Join(dir, "proofreport"), toolSum: sum}
}

func (c *diskCache) key(srcHash [32]byte, p *packages.Package, pkgID map[*packages.Package]int, pkgKey [][32]byte) ([32]byte, string) {
	h := sha256.New()
	h.Write(c.toolSum[:])
	h.Write(srcHash[:])
	for _, k := range slices.Sorted(maps.Keys(p.Imports)) {
		fmt.Fprintf(h, "imp %q %x\n", k, pkgKey[pkgID[p.Imports[k]]])
	}
	var sum [32]byte
	h.Sum(sum[:0])
	return sum, hex.EncodeToString(sum[:])
}

func (c *diskCache) get(key string) (*diskEntry, bool) {
	p := filepath.Join(c.dir, key[:2], key)
	f, err := os.Open(p)
	if err != nil {
		return nil, false
	}
	defer f.Close()
	var entry diskEntry
	if gob.NewDecoder(f).Decode(&entry) != nil {
		return nil, false
	}
	if info, err := f.Stat(); err == nil && time.Since(info.ModTime()) >= time.Hour {
		now := time.Now()
		_ = os.Chtimes(p, now, now)
	}
	return &entry, true
}

func (c *diskCache) put(key string, entry *diskEntry) {
	dst := filepath.Join(c.dir, key[:2], key)
	if os.MkdirAll(filepath.Dir(dst), 0o755) != nil {
		return
	}
	tmp, err := os.CreateTemp(filepath.Dir(dst), "tmp-*")
	if err != nil {
		return
	}
	tmpName := tmp.Name()
	if gob.NewEncoder(tmp).Encode(entry) != nil || tmp.Close() != nil || os.Rename(tmpName, dst) != nil {
		tmp.Close()
		os.Remove(tmpName)
	}
}

// trim deletes cache entries older than 5 days at most once per day, matching
// Go's build cache policy since go clean -cache ignores proofreport/.
func (c *diskCache) trim() {
	stamp := filepath.Join(c.dir, "trim")
	if info, err := os.Stat(stamp); err == nil && time.Since(info.ModTime()) < 24*time.Hour {
		return
	}
	_ = os.MkdirAll(c.dir, 0o755)
	_ = os.WriteFile(stamp, []byte("1"), 0o644)
	cutoff := time.Now().Add(-5 * 24 * time.Hour)
	_ = filepath.WalkDir(c.dir, func(p string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() && p != stamp {
			if info, err := d.Info(); err == nil && info.ModTime().Before(cutoff) {
				_ = os.Remove(p)
			}
		}
		return nil
	})
}

func hashFile(path string) ([32]byte, bool) {
	f, err := os.Open(path)
	if err != nil {
		return [32]byte{}, false
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return [32]byte{}, false
	}
	var sum [32]byte
	h.Sum(sum[:0])
	return sum, true
}

// packageHash hashes a package's identity, build settings, and compiled Go files.
// shortcut: hashes CompiledGoFiles from disk (ignores packages.Config.Overlay),
// callers using overlays should set GOCACHE=off.
func packageHash(p *packages.Package) ([32]byte, bool) {
	if p.IllTyped || len(p.Errors) > 0 {
		return [32]byte{}, false
	}
	if p.PkgPath == "unsafe" {
		return sha256.Sum256([]byte("unsafe")), true
	}
	var goVer string
	if p.Module != nil {
		goVer = p.Module.GoVersion
	}
	h := sha256.New()
	fmt.Fprintf(h, "pkg %q %q %q %q\nother %q\nignored %q\n", p.ID, p.PkgPath, p.Name, goVer, p.OtherFiles, p.IgnoredFiles)
	if p.TypesSizes != nil {
		fmt.Fprintf(h, "sizes %d %d\n", p.TypesSizes.Sizeof(types.Typ[types.Int]), p.TypesSizes.Alignof(types.Typ[types.Int64]))
	}
	for _, f := range p.CompiledGoFiles {
		fh, ok := hashFile(f)
		if !ok {
			return [32]byte{}, false
		}
		fmt.Fprintf(h, "file %q %x\n", f, fh)
	}
	var sum [32]byte
	h.Sum(sum[:0])
	return sum, true
}

func resolveFacts(facts []cachedFact, tpkg *types.Package) map[objectFactKey]analysis.Fact {
	if len(facts) == 0 || tpkg == nil || tpkg.Scope().Len() == 0 {
		return nil
	}
	out := make(map[objectFactKey]analysis.Fact, len(facts))
	for _, cf := range facts {
		if obj, err := objectpath.Object(tpkg, cf.Object); err == nil && obj != nil {
			out[objectFactKey{obj, factType(cf.Fact)}] = cf.Fact
		}
	}
	return out
}

type importerFunc func(path string) (*types.Package, error)

func (f importerFunc) Import(path string) (*types.Package, error) { return f(path) }

// typecheckFromSource parses p.CompiledGoFiles and type-checks p into u in an
// isolated FileSet and package map, loading direct imports from ExportFile.
func typecheckFromSource(p *packages.Package, u *pkgUnit) (map[string]*types.Package, error) {
	u.fset = token.NewFileSet()
	u.files = make([]*ast.File, 0, len(p.CompiledGoFiles))
	for _, filename := range p.CompiledGoFiles {
		f, err := parser.ParseFile(u.fset, filename, nil, parser.AllErrors|parser.ParseComments)
		if err != nil {
			return nil, err
		}
		u.files = append(u.files, f)
	}

	imports := make(map[string]*types.Package, len(p.Imports))
	importer := importerFunc(func(importPath string) (*types.Package, error) {
		if importPath == "unsafe" {
			return types.Unsafe, nil
		}
		dep, ok := p.Imports[importPath]
		if !ok {
			return nil, fmt.Errorf("can't resolve import %q in %s", importPath, p.PkgPath)
		}
		if tpkg, ok := imports[dep.PkgPath]; ok && tpkg.Complete() {
			return tpkg, nil
		}
		if dep.ExportFile == "" {
			return nil, fmt.Errorf("missing export data for %s (imported by %s)", dep.PkgPath, p.PkgPath)
		}
		ef, err := os.Open(dep.ExportFile)
		if err != nil {
			return nil, err
		}
		defer ef.Close()
		r, err := gcexportdata.NewReader(ef)
		if err != nil {
			return nil, fmt.Errorf("reading %s: %w", dep.ExportFile, err)
		}
		return gcexportdata.Read(r, u.fset, imports, dep.PkgPath)
	})

	var goVersion string
	if p.Module != nil && p.Module.GoVersion != "" {
		goVersion = "go" + strings.TrimPrefix(p.Module.GoVersion, "go")
	}
	tc := &types.Config{Importer: importer, Sizes: p.TypesSizes, GoVersion: goVersion}
	u.info = &types.Info{
		Types:        make(map[ast.Expr]types.TypeAndValue),
		Defs:         make(map[*ast.Ident]types.Object),
		Uses:         make(map[*ast.Ident]types.Object),
		Implicits:    make(map[ast.Node]types.Object),
		Instances:    make(map[*ast.Ident]types.Instance),
		Scopes:       make(map[ast.Node]*types.Scope),
		Selections:   make(map[*ast.SelectorExpr]*types.Selection),
		FileVersions: make(map[*ast.File]string),
	}
	u.pkg = types.NewPackage(p.PkgPath, p.Name)
	if err := types.NewChecker(tc, u.fset, u.pkg, u.info).Files(u.files); err != nil {
		return nil, err
	}
	return imports, nil
}
