package main

import (
	stdcmp "cmp"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"hash/fnv"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"

	gopackages "golang.org/x/tools/go/packages"
)

// A mutant is one edit to a function that proves, which must break a proof.
type mutant struct {
	mod, pkg    string
	file        string // the file in the scratch copy
	rel         string // the file relative to its module, or to GOROOT/src
	fn          string
	op          string
	first, last int // the function's lines
	line, col   int
	edits       []edit
	key         uint64
	overlay     string // the mutated file, once written
}

// An edit replaces the bytes from off to end with text. Edits never add a
// line, so findings in the mutant fall on the original's lines.
type edit struct {
	off, end int
	text     string
}

func (m *mutant) String() string {
	return fmt.Sprintf("%s:%d:%d: %s in %s", m.rel, m.line, m.col, m.op, m.fn)
}

// maxPerFunc keeps one long function from taking a module's whole sample.
const maxPerFunc = 2

// batchSize is how many packages one go vet run checks mutants in.
const batchSize = 16

// runMutants breaks *mutate proofs per module and checks that the passes
// notice each one. The modules, apart from std, are copied into a scratch
// workspace and replaced there, because go refuses overlays for files in
// the module cache.
func runMutants(tool string, mods []string) {
	if *probe == "" {
		*probe = "NoPanic"
	}
	var selected []string
	for _, mod := range mods {
		if *only == "" || strings.Contains(mod, *only) {
			selected = append(selected, mod)
		}
	}
	work, err := os.MkdirTemp("", "mutate")
	if err != nil {
		fail(err)
	}
	defer os.RemoveAll(work)
	roots, err := workspace(work, selected)
	if err != nil {
		fail(err)
	}
	here, _ := os.Getwd()
	if err := os.Chdir(filepath.Join(work, "w")); err != nil {
		fail(err)
	}
	var lines []string
	failed := false
	for _, mod := range selected {
		start := time.Now()
		pkgs, skipped, err := packages(mod)
		if err != nil {
			fail(err)
		}
		if skipped > 0 {
			fmt.Printf("    %s: %d packages skipped loading tests\n", mod, skipped)
		}
		r := vet(tool, pkgs)
		for _, f := range r.failures {
			fmt.Printf("    FAILED %s\n", f)
			failed = true
		}
		ms, err := mutants(mod, roots[mod], pkgs, findingLines(r.posns))
		if err != nil {
			fail(err)
		}
		caught, invalid := 0, 0
		var survived []*mutant
		for _, batch := range batches(ms) {
			got, bad, err := runBatch(tool, work, batch)
			if err != nil {
				fail(err)
			}
			for _, m := range batch {
				switch {
				case bad[m] != "":
					invalid++
					fmt.Printf("    INVALID %s: %s\n", m, bad[m])
				case got[m]:
					caught++
				default:
					survived = append(survived, m)
				}
			}
		}
		slices.SortFunc(survived, func(a, b *mutant) int { return stdcmp.Or(stdcmp.Compare(a.rel, b.rel), stdcmp.Compare(a.line, b.line)) })
		fmt.Printf("%-45s %4d mutants %4d caught %3d survived %3d invalid %7.1fs\n", mod, len(ms), caught, len(survived), invalid, time.Since(start).Seconds())
		for _, m := range survived {
			fmt.Printf("    SURVIVED %s\n", m)
			lines = append(lines, fmt.Sprintf("%s\t%s\t1", mod, m))
		}
	}
	if err := os.Chdir(here); err != nil {
		fail(err)
	}
	if compare(filepath.Join("baseline", "mutate-"+strings.ReplaceAll(*probe, ",", "-")+".txt"), lines) {
		failed = true
	}
	if failed {
		os.Exit(1)
	}
}

// workspace makes work/w a copy of this module's go.mod with each selected
// module, apart from std, replaced by a writable copy, and returns the
// directory that each module's files are relative to.
func workspace(work string, mods []string) (map[string]string, error) {
	w := filepath.Join(work, "w")
	if err := os.MkdirAll(w, 0o755); err != nil {
		return nil, err
	}
	for _, f := range []string{"go.mod", "go.sum"} {
		data, err := os.ReadFile(f)
		if err != nil {
			return nil, err
		}
		if err := os.WriteFile(filepath.Join(w, f), data, 0o644); err != nil {
			return nil, err
		}
	}
	roots := map[string]string{}
	for i, mod := range mods {
		if mod == "std" {
			out, err := exec.Command("go", "env", "GOROOT").Output()
			if err != nil {
				return nil, err
			}
			roots[mod] = filepath.Join(strings.TrimSpace(string(out)), "src")
			continue
		}
		out, err := exec.Command("go", "list", "-m", "-f", "{{.Dir}}\n{{.GoMod}}", mod).Output()
		if err != nil {
			return nil, fmt.Errorf("go list -m %s: %v", mod, err)
		}
		src, manifest, _ := strings.Cut(strings.TrimSpace(string(out)), "\n")
		dst := filepath.Join(work, "m", strconv.Itoa(i))
		if err := os.MkdirAll(filepath.Dir(dst), 0o755); err != nil {
			return nil, err
		}
		for _, args := range [][]string{
			{"cp", "-r", src, dst},
			{"chmod", "-R", "u+w", dst},
			// For pre-module releases Go synthesizes go.mod in its cache.
			// A local replacement needs that file in the source tree.
			{"cp", manifest, filepath.Join(dst, "go.mod")},
		} {
			if out, err := exec.Command(args[0], args[1:]...).CombinedOutput(); err != nil {
				return nil, fmt.Errorf("%s: %v: %s", strings.Join(args, " "), err, out)
			}
		}
		edit := exec.Command("go", "mod", "edit", "-replace", mod+"="+dst)
		edit.Dir = w
		if out, err := edit.CombinedOutput(); err != nil {
			return nil, fmt.Errorf("go mod edit: %v: %s", err, out)
		}
		roots[mod] = dst
	}
	return roots, nil
}

// findingLines indexes findings by file and line.
func findingLines(posns []string) map[string]map[int]bool {
	out := map[string]map[int]bool{}
	for _, p := range posns {
		file, line, ok := splitPosn(p)
		if !ok {
			continue
		}
		if out[file] == nil {
			out[file] = map[int]bool{}
		}
		out[file][line] = true
	}
	return out
}

func splitPosn(p string) (string, int, bool) {
	// file:line:column, where the file may hold colons of its own.
	i := strings.LastIndex(p, ":")
	if i < 0 {
		return "", 0, false
	}
	j := strings.LastIndex(p[:i], ":")
	if j < 0 {
		return "", 0, false
	}
	line, err := strconv.Atoi(p[j+1 : i])
	return p[:j], line, err == nil
}

// mutants loads pkgs with types and returns up to *mutate mutants of
// functions in mod that have no finding, chosen by a hash of where they
// are so that the same ones are chosen each run.
func mutants(mod, root string, pkgs []string, found map[string]map[int]bool) ([]*mutant, error) {
	if len(pkgs) == 0 {
		return nil, nil
	}
	cfg := &gopackages.Config{Mode: gopackages.LoadSyntax}
	loaded, err := gopackages.Load(cfg, pkgs...)
	if err != nil {
		return nil, err
	}
	var all []*mutant
	for _, p := range loaded {
		if len(p.Errors) > 0 {
			continue
		}
		for _, f := range p.Syntax {
			file := p.Fset.File(f.Pos()).Name()
			if !slices.Contains(p.GoFiles, file) || strings.HasSuffix(file, "_test.go") || ast.IsGenerated(f) {
				continue // made by cgo or a generator, or a test
			}
			rel, err := filepath.Rel(root, file)
			if err != nil || strings.HasPrefix(rel, "..") {
				continue
			}
			for _, d := range f.Decls {
				decl, ok := d.(*ast.FuncDecl)
				if !ok || decl.Body == nil {
					continue
				}
				first, last := p.Fset.Position(decl.Pos()).Line, p.Fset.Position(decl.End()).Line
				proves := true
				for l := first; l <= last; l++ {
					proves = proves && !found[file][l]
				}
				if !proves {
					continue
				}
				name := decl.Name.Name
				if decl.Recv != nil && len(decl.Recv.List) == 1 {
					name = types.ExprString(decl.Recv.List[0].Type) + "." + name
				}
				for _, m := range sites(p.Fset, p.TypesInfo, decl) {
					m.mod, m.pkg, m.file, m.rel, m.fn = mod, p.PkgPath, file, filepath.ToSlash(rel), name
					m.first, m.last = first, last
					h := fnv.New64a()
					fmt.Fprintf(h, "%s %s %s %s %d", mod, m.rel, name, m.op, m.edits[0].off-p.Fset.Position(decl.Pos()).Offset)
					m.key = h.Sum64()
					all = append(all, m)
				}
			}
		}
	}
	slices.SortFunc(all, func(a, b *mutant) int { return stdcmp.Compare(a.key, b.key) })
	var out []*mutant
	per := map[string]int{}
	for _, m := range all {
		if len(out) == *mutate {
			break
		}
		if k := m.file + " " + m.fn; per[k] < maxPerFunc {
			per[k]++
			out = append(out, m)
		}
	}
	return out, nil
}

// sites returns the mutants of one function. Each must break a proof that
// the function can't panic, unless the code has slack:
//
//   - index+1 adds 1 to a slice, array or string index or slice bound that
//     isn't constant, as in s[i] to s[(i)+1];
//   - skip-guard disables an if, without else, that leaves the function or
//     loop when a bounds or nil check holds, when the statements after it
//     index or dereference what it checks, as in
//     if (i >= len(s)) && false { return }; use(s[i]);
//   - force-branch runs the body of an if, without else, whose condition is a
//     bounds or nil check of something the body indexes or dereferences, as
//     in if (p != nil) || true { return p.x };
//   - loop-bound lets a three-clause for loop whose counter indexes in the
//     body run once more, as in i <= n.
//
// A bounds check compares with len or cap, and a nil check tests a pointer.
// Other conditions, such as err != nil, rarely guard a panic, so mutating
// them mostly makes equivalent mutants.
func sites(fset *token.FileSet, info *types.Info, decl *ast.FuncDecl) []*mutant {
	var out []*mutant
	add := func(op string, at token.Pos, edits ...edit) {
		p := fset.Position(at)
		out = append(out, &mutant{op: op, line: p.Line, col: p.Column, edits: edits})
	}
	off := func(p token.Pos) int { return fset.Position(p).Offset }
	wrap := func(e ast.Expr, after string) []edit {
		return []edit{{off(e.Pos()), off(e.Pos()), "("}, {off(e.End()), off(e.End()), ")" + after}}
	}
	plusOne := func(x, i ast.Expr) bool {
		if i == nil {
			return false
		}
		if tv, ok := info.Types[i]; !ok || tv.Value != nil || tv.IsType() {
			return false
		}
		t := info.TypeOf(x)
		if t == nil {
			return false
		}
		if _, ok := types.Unalias(t).(*types.TypeParam); ok {
			return false
		}
		u := t.Underlying()
		if p, ok := u.(*types.Pointer); ok {
			u = p.Elem().Underlying()
		}
		switch u := u.(type) {
		case *types.Slice, *types.Array:
			return true
		case *types.Basic:
			return u.Info()&types.IsString != 0
		}
		return false
	}
	// after holds, for each if statement in a list of statements, the
	// statements that follow it.
	after := map[*ast.IfStmt]*ast.BlockStmt{}
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		var list []ast.Stmt
		switch n := n.(type) {
		case *ast.BlockStmt:
			list = n.List
		case *ast.CaseClause:
			list = n.Body
		case *ast.CommClause:
			list = n.Body
		}
		for k, st := range list {
			if ifs, ok := st.(*ast.IfStmt); ok {
				after[ifs] = &ast.BlockStmt{List: list[k+1:]}
			}
		}
		return true
	})
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.IndexExpr:
			if plusOne(n.X, n.Index) {
				add("index+1", n.Index.Pos(), wrap(n.Index, "+1")...)
			}
		case *ast.SliceExpr:
			bound := n.High
			if bound == nil {
				bound = n.Low
			}
			if n.Max == nil && plusOne(n.X, bound) {
				add("index+1", bound.Pos(), wrap(bound, "+1")...)
			}
		case *ast.IfStmt:
			if n.Else != nil || !guards(info, n.Cond) {
				break
			}
			// The check protects the body when the body uses what it
			// checks, as in if p != nil { return p.x }, and otherwise the
			// code after an early exit.
			if terminates(n.Body) && !protects(info, n.Cond, n.Body) {
				if rest := after[n]; rest != nil && protects(info, n.Cond, rest) {
					add("skip-guard", n.Cond.Pos(), wrap(n.Cond, " && false")...)
				}
			} else if protects(info, n.Cond, n.Body) {
				add("force-branch", n.Cond.Pos(), wrap(n.Cond, " || true")...)
			}
		case *ast.ForStmt:
			if b, ok := n.Cond.(*ast.BinaryExpr); ok && (b.Op == token.LSS || b.Op == token.GTR) && indexes(info, b, n.Body) {
				add("loop-bound", b.OpPos, edit{off(b.OpPos), off(b.OpPos) + 1, b.Op.String() + "="})
			}
		}
		return true
	})
	return out
}

// guards reports whether a condition is a bounds or nil check.
func guards(info *types.Info, e ast.Expr) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		b, ok := n.(*ast.BinaryExpr)
		if !ok {
			return !found
		}
		switch b.Op {
		case token.LSS, token.GTR, token.LEQ, token.GEQ:
			found = found || measures(info, b.X) || measures(info, b.Y)
		case token.EQL, token.NEQ:
			for _, pair := range [][2]ast.Expr{{b.X, b.Y}, {b.Y, b.X}} {
				if isNil(pair[1]) {
					if t := info.TypeOf(pair[0]); t != nil {
						_, ptr := t.Underlying().(*types.Pointer)
						found = found || ptr
					}
				}
			}
		}
		return !found
	})
	return found
}

// measures reports whether e calls len or cap.
func measures(info *types.Info, e ast.Expr) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		if call, ok := n.(*ast.CallExpr); ok {
			if id, ok := ast.Unparen(call.Fun).(*ast.Ident); ok {
				if b, ok := info.Uses[id].(*types.Builtin); ok && (b.Name() == "len" || b.Name() == "cap") {
					found = true
				}
			}
		}
		return !found
	})
	return found
}

// protects reports whether body indexes, slices or dereferences through a
// variable that cond mentions.
func protects(info *types.Info, cond ast.Expr, body *ast.BlockStmt) bool {
	vars := map[types.Object]bool{}
	ast.Inspect(cond, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if v, ok := info.Uses[id].(*types.Var); ok {
				vars[v] = true
			}
		}
		return true
	})
	mentions := func(e ast.Expr) bool {
		found := false
		if e != nil {
			ast.Inspect(e, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok && vars[info.Uses[id]] {
					found = true
				}
				return !found
			})
		}
		return found
	}
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.IndexExpr:
			found = found || mentions(n.X) || mentions(n.Index)
		case *ast.SliceExpr:
			found = found || mentions(n.X) || mentions(n.Low) || mentions(n.High)
		case *ast.StarExpr:
			found = found || mentions(n.X)
		case *ast.SelectorExpr:
			if sel := info.Selections[n]; sel != nil && sel.Kind() == types.FieldVal && sel.Indirect() {
				found = found || mentions(n.X)
			}
		}
		return !found
	})
	return found
}

// indexes reports whether a variable that the loop condition compares is
// used in an index or slice bound in the body.
func indexes(info *types.Info, cond *ast.BinaryExpr, body *ast.BlockStmt) bool {
	vars := map[types.Object]bool{}
	for _, side := range []ast.Expr{cond.X, cond.Y} {
		if id, ok := ast.Unparen(side).(*ast.Ident); ok && info.Uses[id] != nil {
			vars[info.Uses[id]] = true
		}
	}
	uses := func(e ast.Expr) bool {
		found := false
		if e != nil {
			ast.Inspect(e, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok && vars[info.Uses[id]] {
					found = true
				}
				return !found
			})
		}
		return found
	}
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.IndexExpr:
			found = found || uses(n.Index)
		case *ast.SliceExpr:
			found = found || uses(n.Low) || uses(n.High)
		}
		return !found
	})
	return found
}

func isNil(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && id.Name == "nil"
}

// terminates reports whether a block ends by leaving the function or the
// loop around it.
func terminates(b *ast.BlockStmt) bool {
	if len(b.List) == 0 {
		return false
	}
	switch s := b.List[len(b.List)-1].(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.BranchStmt:
		return s.Tok != token.FALLTHROUGH
	case *ast.ExprStmt:
		call, ok := s.X.(*ast.CallExpr)
		if !ok {
			return false
		}
		id, ok := call.Fun.(*ast.Ident)
		return ok && id.Name == "panic"
	}
	return false
}

// batches groups mutants so that one go vet run checks each group: one
// mutant per package, and no package depending on another in the group,
// whose facts it would read.
func batches(ms []*mutant) [][]*mutant {
	var pkgs []string
	for _, m := range ms {
		if !slices.Contains(pkgs, m.pkg) {
			pkgs = append(pkgs, m.pkg)
		}
	}
	deps := map[string]map[string]bool{}
	if len(pkgs) > 0 {
		out, err := exec.Command("go", append([]string{"list", "-e", "-f", "{{.ImportPath}} {{join .Deps \" \"}}"}, pkgs...)...).Output()
		if err != nil {
			fail(fmt.Errorf("go list -deps: %v", err))
		}
		for _, line := range strings.Split(strings.TrimSpace(string(out)), "\n") {
			fields := strings.Fields(line)
			if len(fields) == 0 {
				continue
			}
			deps[fields[0]] = map[string]bool{}
			for _, d := range fields[1:] {
				deps[fields[0]][d] = true
			}
		}
	}
	var out [][]*mutant
next:
	for _, m := range ms {
		for i, b := range out {
			if len(b) == batchSize {
				continue
			}
			ok := true
			for _, o := range b {
				if o.pkg == m.pkg || deps[o.pkg][m.pkg] || deps[m.pkg][o.pkg] {
					ok = false
					break
				}
			}
			if ok {
				out[i] = append(b, m)
				continue next
			}
		}
		out = append(out, []*mutant{m})
	}
	return out
}

// runBatch writes the batch's mutants, vets their packages with them in
// place of the originals, and reports which got a finding in their function
// and why any failed to analyze.
func runBatch(tool, work string, batch []*mutant) (map[*mutant]bool, map[*mutant]string, error) {
	dir, err := os.MkdirTemp(work, "batch")
	if err != nil {
		return nil, nil, err
	}
	replace := map[string]string{}
	var pkgs []string
	for i, m := range batch {
		src, err := os.ReadFile(m.file)
		if err != nil {
			return nil, nil, err
		}
		edits := slices.Clone(m.edits)
		slices.SortFunc(edits, func(a, b edit) int { return b.off - a.off })
		for _, e := range edits {
			src = append(src[:e.off:e.off], append([]byte(e.text), src[e.end:]...)...)
		}
		m.overlay = filepath.Join(dir, strconv.Itoa(i), filepath.Base(m.file))
		if err := os.MkdirAll(filepath.Dir(m.overlay), 0o755); err != nil {
			return nil, nil, err
		}
		if err := os.WriteFile(m.overlay, src, 0o644); err != nil {
			return nil, nil, err
		}
		replace[m.file] = m.overlay
		pkgs = append(pkgs, m.pkg)
	}
	data, err := json.Marshal(map[string]any{"Replace": replace})
	if err != nil {
		return nil, nil, err
	}
	overlay := filepath.Join(dir, "overlay.json")
	if err := os.WriteFile(overlay, data, 0o644); err != nil {
		return nil, nil, err
	}
	r := vet(tool, pkgs, "-overlay="+overlay)
	// go vet caches results by file content and replays the overlay path
	// of the run that made them, so findings are matched by package and
	// file name, not by path.
	caught, bad := map[*mutant]bool{}, map[*mutant]string{}
	for _, m := range batch {
		for pkg, posns := range r.byPkg {
			if pkg != m.pkg && !strings.HasPrefix(pkg, m.pkg+" [") {
				continue
			}
			for _, p := range posns {
				file, line, ok := splitPosn(p)
				caught[m] = caught[m] || ok && filepath.Base(file) == filepath.Base(m.file) && m.first <= line && line <= m.last
			}
		}
		for _, f := range r.failures {
			if strings.HasPrefix(f, m.pkg+":") || strings.HasPrefix(f, m.pkg+" ") {
				bad[m] = f
			}
		}
	}
	return caught, bad, nil
}
