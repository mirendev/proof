package report

import (
	"bytes"
	"cmp"
	"crypto/sha256"
	"encoding/binary"
	"encoding/gob"
	"encoding/hex"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"hash"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/gcexportdata"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/types/objectpath"

	"miren.dev/proof/passes/contract"
)

const (
	cacheFormatVersion = "proofreport-cache-v1"
	cacheMtimeInterval = time.Hour
	cacheTrimInterval  = 24 * time.Hour
	cacheTrimLimit     = 5 * 24 * time.Hour
)

type cachedFact struct {
	Analyzer string
	Object   objectpath.Path
	Fact     analysis.Fact
}

type cachedItem struct {
	Key  string
	Item Item
}

type trustedItem struct {
	Key      string
	Item     Item
	Exported bool
	Method   bool
}

type diskEntry struct {
	FactsHash   [32]byte
	FactsBytes  []byte
	HasRoot     bool
	Root        Report        // non-deduped sections for root packages only
	Trusted     []trustedItem // this package's own Trusted functions
	Refinements []cachedItem  // this package's own Where refinements
	Problems    []Item        // non-empty constrain bodies
}

type depEdge struct {
	importKey string
	depID     int
}

type diskCache struct {
	dir     string
	toolSum [32]byte
}

var (
	registerFactsOnce sync.Once
	exeHashOnce       sync.Once
	exeHashVal        [32]byte
	exeHashOK         bool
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
	if !filepath.IsAbs(dir) {
		return nil
	}

	exeHashOnce.Do(func() {
		if exe, err := os.Executable(); err == nil {
			exeHashVal, exeHashOK = hashFile(exe)
		}
	})
	if !exeHashOK {
		return nil
	}

	h := sha256.New()
	writeStr(h, cacheFormatVersion)
	h.Write(exeHashVal[:])
	writeStr(h, contract.Checked)
	if f := contract.Analyzer.Flags.Lookup("probe"); f != nil {
		writeStr(h, f.Value.String())
	}
	var sum [32]byte
	copy(sum[:], h.Sum(nil))
	return &diskCache{dir: filepath.Join(dir, "proofreport"), toolSum: sum}
}

func (c *diskCache) key(srcHash [32]byte, edges []depEdge, pkgKey [][32]byte) ([32]byte, string) {
	h := sha256.New()
	h.Write(c.toolSum[:])
	h.Write(srcHash[:])
	writeInt64(h, int64(len(edges)))
	for _, e := range edges {
		writeStr(h, e.importKey)
		h.Write(pkgKey[e.depID][:])
	}
	var sum [32]byte
	copy(sum[:], h.Sum(nil))
	return sum, hex.EncodeToString(sum[:])
}

func (c *diskCache) path(key string) string {
	return filepath.Join(c.dir, key[:2], key)
}

func (c *diskCache) get(key string) (*diskEntry, bool) {
	p := c.path(key)
	data, err := os.ReadFile(p)
	if err != nil {
		return nil, false
	}
	var entry diskEntry
	if err := gob.NewDecoder(bytes.NewReader(data)).Decode(&entry); err != nil {
		return nil, false
	}
	if sha256.Sum256(entry.FactsBytes) != entry.FactsHash {
		return nil, false
	}
	if info, err := os.Stat(p); err == nil {
		if now := time.Now(); now.Sub(info.ModTime()) >= cacheMtimeInterval {
			_ = os.Chtimes(p, now, now)
		}
	}
	return &entry, true
}

func (c *diskCache) put(key string, entry *diskEntry) {
	var buf bytes.Buffer
	if err := gob.NewEncoder(&buf).Encode(entry); err != nil {
		return
	}
	writeAtomic(c.path(key), buf.Bytes())
}

// trim deletes cache entries older than cacheTrimLimit at most once per day,
// matching Go's build cache policy since go clean -cache ignores proofreport/.
func (c *diskCache) trim(now time.Time) {
	trimFile := filepath.Join(c.dir, "trim.txt")
	if data, err := os.ReadFile(trimFile); err == nil {
		if sec, err := strconv.ParseInt(strings.TrimSpace(string(data)), 10, 64); err == nil {
			if d := now.Sub(time.Unix(sec, 0)); d < cacheTrimInterval && d > -cacheMtimeInterval {
				return
			}
		}
	}
	writeAtomic(trimFile, []byte(strconv.FormatInt(now.Unix(), 10)))

	cutoff := now.Add(-cacheTrimLimit - cacheMtimeInterval)
	subdirs, err := os.ReadDir(c.dir)
	if err != nil {
		return
	}
	for _, sd := range subdirs {
		if !sd.IsDir() || len(sd.Name()) != 2 {
			continue
		}
		subpath := filepath.Join(c.dir, sd.Name())
		files, err := os.ReadDir(subpath)
		if err != nil {
			continue
		}
		for _, f := range files {
			if f.IsDir() {
				continue
			}
			if info, err := f.Info(); err == nil && info.ModTime().Before(cutoff) {
				_ = os.Remove(filepath.Join(subpath, f.Name()))
			}
		}
	}
}

func writeAtomic(dst string, data []byte) {
	dir := filepath.Dir(dst)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return
	}
	tmp, err := os.CreateTemp(dir, "tmp-*")
	if err != nil {
		return
	}
	tmpName := tmp.Name()
	if _, err := tmp.Write(data); err != nil {
		tmp.Close()
		os.Remove(tmpName)
		return
	}
	if err := tmp.Close(); err != nil {
		os.Remove(tmpName)
		return
	}
	if err := os.Rename(tmpName, dst); err != nil {
		os.Remove(tmpName)
	}
}

func hashFile(path string) ([32]byte, bool) {
	f, err := os.Open(path)
	if err != nil {
		return [32]byte{}, false
	}
	defer f.Close()
	h := sha256.New()
	var buf [32 * 1024]byte
	if _, err := io.CopyBuffer(h, f, buf[:]); err != nil {
		return [32]byte{}, false
	}
	var sum [32]byte
	copy(sum[:], h.Sum(nil))
	return sum, true
}

func writeStr(h hash.Hash, s string) {
	writeInt64(h, int64(len(s)))
	io.WriteString(h, s)
}

func writeInt64(h hash.Hash, v int64) {
	var b [8]byte
	binary.LittleEndian.PutUint64(b[:], uint64(v))
	h.Write(b[:])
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
	h := sha256.New()
	writeStr(h, p.ID)
	writeStr(h, p.PkgPath)
	writeStr(h, p.Name)
	if p.Module != nil {
		writeStr(h, p.Module.GoVersion)
	} else {
		writeStr(h, "")
	}
	if p.TypesSizes != nil {
		writeInt64(h, p.TypesSizes.Sizeof(types.Typ[types.Int]))
		writeInt64(h, p.TypesSizes.Alignof(types.Typ[types.Int64]))
	}
	writeInt64(h, int64(len(p.CompiledGoFiles)))
	for _, f := range p.CompiledGoFiles {
		fh, ok := hashFile(f)
		if !ok {
			return [32]byte{}, false
		}
		writeStr(h, f)
		h.Write(fh[:])
	}
	writeInt64(h, int64(len(p.OtherFiles)))
	for _, f := range p.OtherFiles {
		writeStr(h, f)
	}
	writeInt64(h, int64(len(p.IgnoredFiles)))
	for _, f := range p.IgnoredFiles {
		writeStr(h, f)
	}
	var sum [32]byte
	copy(sum[:], h.Sum(nil))
	return sum, true
}

func encodeFacts(facts []cachedFact) ([]byte, [32]byte, error) {
	slices.SortFunc(facts, func(a, b cachedFact) int {
		return cmp.Or(
			cmp.Compare(a.Analyzer, b.Analyzer),
			cmp.Compare(a.Object, b.Object),
			cmp.Compare(reflect.TypeOf(a.Fact).String(), reflect.TypeOf(b.Fact).String()),
		)
	})
	var buf bytes.Buffer
	if len(facts) > 0 {
		if err := gob.NewEncoder(&buf).Encode(facts); err != nil {
			return nil, [32]byte{}, err
		}
	}
	b := buf.Bytes()
	return b, sha256.Sum256(b), nil
}

func decodeFacts(factsBytes []byte, tpkg *types.Package, analyzerByName map[string]int, numAnalyzers int) []map[objectFactKey]analysis.Fact {
	out := make([]map[objectFactKey]analysis.Fact, numAnalyzers)
	if len(factsBytes) == 0 || tpkg == nil || tpkg.Scope().Len() == 0 {
		return out
	}
	var list []cachedFact
	if err := gob.NewDecoder(bytes.NewReader(factsBytes)).Decode(&list); err != nil {
		return out
	}
	for _, cf := range list {
		ai, ok := analyzerByName[cf.Analyzer]
		if !ok {
			continue
		}
		obj, err := objectpath.Object(tpkg, cf.Object)
		if err != nil || obj == nil {
			continue
		}
		if out[ai] == nil {
			out[ai] = make(map[objectFactKey]analysis.Fact)
		}
		out[ai][objectFactKey{obj, factType(cf.Fact)}] = cf.Fact
	}
	return out
}

type importerFunc func(path string) (*types.Package, error)

func (f importerFunc) Import(path string) (*types.Package, error) { return f(path) }

// typecheckFromSource parses p.CompiledGoFiles and type-checks p in an
// isolated FileSet and package map, loading direct imports from ExportFile.
func typecheckFromSource(p *packages.Package) (*token.FileSet, []*ast.File, *types.Package, *types.Info, map[string]*types.Package, error) {
	fset := token.NewFileSet()
	files := make([]*ast.File, 0, len(p.CompiledGoFiles))
	for _, filename := range p.CompiledGoFiles {
		f, err := parser.ParseFile(fset, filename, nil, parser.AllErrors|parser.ParseComments)
		if err != nil {
			return nil, nil, nil, nil, nil, err
		}
		files = append(files, f)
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
		if dep.PkgPath == "unsafe" {
			return types.Unsafe, nil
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
		return gcexportdata.Read(r, fset, imports, dep.PkgPath)
	})

	var goVersion string
	if p.Module != nil && p.Module.GoVersion != "" {
		goVersion = "go" + strings.TrimPrefix(p.Module.GoVersion, "go")
	}
	tc := &types.Config{
		Importer:  importer,
		Sizes:     p.TypesSizes,
		GoVersion: goVersion,
	}
	info := &types.Info{
		Types:        make(map[ast.Expr]types.TypeAndValue),
		Defs:         make(map[*ast.Ident]types.Object),
		Uses:         make(map[*ast.Ident]types.Object),
		Implicits:    make(map[ast.Node]types.Object),
		Instances:    make(map[*ast.Ident]types.Instance),
		Scopes:       make(map[ast.Node]*types.Scope),
		Selections:   make(map[*ast.SelectorExpr]*types.Selection),
		FileVersions: make(map[*ast.File]string),
	}
	tpkg := types.NewPackage(p.PkgPath, p.Name)
	if err := types.NewChecker(tc, fset, tpkg, info).Files(files); err != nil {
		return nil, nil, nil, nil, nil, err
	}
	return fset, files, tpkg, info, imports, nil
}
