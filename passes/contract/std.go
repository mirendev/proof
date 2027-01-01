package contract

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// stdEntry is the contract of a standard library function, which the passes
// take on trust. Ensures are Go expressions over the function's parameter and
// named result names. An unnamed result is res, or res0, res1, ... when there
// are several.
type stdEntry struct {
	effects Effect
	ensures []string
}

// Index's res+len(substr) <= len(s) relates three values, which difference
// constraints can't state, so the table says res < len(s) unless substr is
// empty.

// search is what a function that only reads its arguments promises.
const search = NoBlock | NoPanic | NoWrite | Terminates

var stdTable = map[string]stdEntry{
	"strings.Index":         {search | NoAlloc, []string{"res == -1 || 0 <= res && res <= len(s)", "res == -1 || len(substr) == 0 || res < len(s)"}},
	"strings.LastIndex":     {search | NoAlloc, []string{"res == -1 || 0 <= res && res <= len(s)", "res == -1 || len(substr) == 0 || res < len(s)"}},
	"strings.IndexByte":     {search | NoAlloc, []string{"res == -1 || 0 <= res && res < len(s)"}},
	"strings.LastIndexByte": {search | NoAlloc, []string{"res == -1 || 0 <= res && res < len(s)"}},
	"strings.IndexRune":     {search | NoAlloc, []string{"res == -1 || 0 <= res && res < len(s)"}},
	"strings.IndexAny":      {search | NoAlloc, []string{"res == -1 || 0 <= res && res < len(s)"}},
	"strings.LastIndexAny":  {search | NoAlloc, []string{"res == -1 || 0 <= res && res < len(s)"}},
	"strings.HasPrefix":     {search | NoAlloc, []string{"!res || len(prefix) <= len(s)"}},
	"strings.HasSuffix":     {search | NoAlloc, []string{"!res || len(suffix) <= len(s)"}},
	"strings.Cut":           {search | NoAlloc, []string{"len(before) <= len(s) && len(after) <= len(s)"}},
	"strings.CutPrefix":     {search | NoAlloc, []string{"len(after) <= len(s)"}},
	"strings.CutSuffix":     {search | NoAlloc, []string{"len(before) <= len(s)"}},
	"strings.TrimPrefix":    {search | NoAlloc, []string{"len(res) <= len(s)"}},
	"strings.TrimSuffix":    {search | NoAlloc, []string{"len(res) <= len(s)"}},
	"strings.TrimSpace":     {search | NoAlloc, []string{"len(res) <= len(s)"}},
	"strings.Trim":          {search | NoAlloc, []string{"len(res) <= len(s)"}},
	"strings.TrimLeft":      {search | NoAlloc, []string{"len(res) <= len(s)"}},
	"strings.TrimRight":     {search | NoAlloc, []string{"len(res) <= len(s)"}},
	"strings.ToLower":       {search, nil},
	"strings.ToUpper":       {search, nil},
	"strings.Split":         {search, []string{"len(sep) == 0 || 1 <= len(res)"}},
	"strings.SplitN":        {search, nil},
	"strings.Fields":        {search, nil},
	"strings.Join":          {NoBlock | NoWrite | Terminates, nil},
	"strings.ReplaceAll":    {search, nil},
	"strings.Count":         {search, []string{"0 <= res && res <= len(s)+1"}},
	"strings.Compare":       {search | NoAlloc, []string{"-1 <= res && res <= 1"}},
	"strings.Contains":      {search | NoAlloc, nil},
	"strings.ContainsRune":  {search | NoAlloc, nil},
	"strings.ContainsAny":   {search | NoAlloc, nil},
	"strings.EqualFold":     {search | NoAlloc, nil},

	"bytes.Index":         {search, []string{"res == -1 || 0 <= res && res <= len(s)", "res == -1 || len(sep) == 0 || res < len(s)"}},
	"bytes.LastIndex":     {search, []string{"res == -1 || 0 <= res && res <= len(s)", "res == -1 || len(sep) == 0 || res < len(s)"}},
	"bytes.IndexByte":     {search, []string{"res == -1 || 0 <= res && res < len(b)"}},
	"bytes.LastIndexByte": {search, []string{"res == -1 || 0 <= res && res < len(s)"}},
	"bytes.HasPrefix":     {search | NoAlloc, []string{"!res || len(prefix) <= len(s)"}},
	"bytes.HasSuffix":     {search | NoAlloc, []string{"!res || len(suffix) <= len(s)"}},
	"bytes.Cut":           {search | NoAlloc, []string{"len(before) <= len(s) && len(after) <= len(s)"}},
	"bytes.CutPrefix":     {search | NoAlloc, []string{"len(after) <= len(s)"}},
	"bytes.CutSuffix":     {search | NoAlloc, []string{"len(before) <= len(s)"}},
	"bytes.TrimPrefix":    {search | NoAlloc, []string{"len(res) <= len(s)"}},
	"bytes.TrimSuffix":    {search | NoAlloc, []string{"len(res) <= len(s)"}},
	"bytes.TrimSpace":     {search | NoAlloc, []string{"len(res) <= len(s)"}},
	"bytes.Compare":       {search | NoAlloc, []string{"-1 <= res && res <= 1"}},
	"bytes.Equal":         {search | NoAlloc, nil},
	"bytes.Contains":      {search | NoAlloc, nil},
	"bytes.IndexRune":     {search | NoAlloc, []string{"res == -1 || 0 <= res && res < len(s)"}},
	"bytes.IndexAny":      {search | NoAlloc, []string{"res == -1 || 0 <= res && res < len(s)"}},
	"bytes.LastIndexAny":  {search | NoAlloc, []string{"res == -1 || 0 <= res && res < len(s)"}},
	"bytes.ContainsRune":  {search | NoAlloc, nil},
	"bytes.ContainsAny":   {search | NoAlloc, nil},

	"path.Ext":          {search | NoAlloc, []string{"len(res) <= len(path)"}},
	"path/filepath.Ext": {search | NoAlloc, []string{"len(res) <= len(path)"}},
	"path.Clean":        {search, nil},

	"unicode.IsControl": {search | NoAlloc, nil},
	"unicode.IsDigit":   {search | NoAlloc, nil},
	"unicode.IsGraphic": {search | NoAlloc, nil},
	"unicode.IsLetter":  {search | NoAlloc, nil},
	"unicode.IsLower":   {search | NoAlloc, nil},
	"unicode.IsMark":    {search | NoAlloc, nil},
	"unicode.IsNumber":  {search | NoAlloc, nil},
	"unicode.IsPrint":   {search | NoAlloc, nil},
	"unicode.IsPunct":   {search | NoAlloc, nil},
	"unicode.IsSpace":   {search | NoAlloc, nil},
	"unicode.IsSymbol":  {search | NoAlloc, nil},
	"unicode.IsUpper":   {search | NoAlloc, nil},
	"unicode.ToLower":   {search | NoAlloc, nil},
	"unicode.ToUpper":   {search | NoAlloc, nil},
	"unicode.ToTitle":   {search | NoAlloc, nil},

	"hash/maphash.Bytes":  {search | NoAlloc, nil},
	"hash/maphash.String": {search | NoAlloc, nil},

	"math.Float32bits":     {search | NoAlloc, nil},
	"math.Float64bits":     {search | NoAlloc, nil},
	"math.Float32frombits": {search | NoAlloc, nil},
	"math.Float64frombits": {search | NoAlloc, nil},
	"math.IsNaN":           {search | NoAlloc, nil},
	"math.IsInf":           {search | NoAlloc, nil},
	"math.Round":           {search | NoAlloc, nil},
	"math.Abs":             {search | NoAlloc, nil},
	"math.Floor":           {search | NoAlloc, nil},
	"math.Ceil":            {search | NoAlloc, nil},
	"math.Trunc":           {search | NoAlloc, nil},

	"time.Unix":                    {search | NoAlloc, nil},
	"time.UnixMilli":               {search | NoAlloc, nil},
	"time.UnixMicro":               {search | NoAlloc, nil},
	"(time.Duration).Nanoseconds":  {search | NoAlloc, nil},
	"(time.Duration).Microseconds": {search | NoAlloc, nil},
	"(time.Duration).Milliseconds": {search | NoAlloc, nil},
	"(time.Duration).Seconds":      {search | NoAlloc, nil},
	"(time.Duration).Minutes":      {search | NoAlloc, nil},
	"(time.Duration).Hours":        {search | NoAlloc, nil},
	"(time.Duration).Abs":          {search | NoAlloc, nil},
	"(time.Duration).String":       {search, nil},
	"(time.Time).IsZero":           {search | NoAlloc, nil},
	"(time.Time).UTC":              {search | NoAlloc, nil},
	"(time.Time).Before":           {search | NoAlloc, nil},
	"(time.Time).After":            {search | NoAlloc, nil},
	"(time.Time).Equal":            {search | NoAlloc, nil},
	"(time.Time).Add":              {search | NoAlloc, nil},
	"(time.Time).Sub":              {search | NoAlloc, nil},
	"(time.Time).Unix":             {search | NoAlloc, nil},
	"(time.Time).UnixMilli":        {search | NoAlloc, nil},
	"(time.Time).UnixMicro":        {search | NoAlloc, nil},
	"(time.Time).UnixNano":         {search | NoAlloc, nil},

	"strconv.Atoi":        {search, nil},
	"strconv.Itoa":        {search, nil},
	"strconv.ParseInt":    {search, nil},
	"strconv.ParseUint":   {search, nil},
	"strconv.ParseFloat":  {search, nil},
	"strconv.ParseBool":   {search, nil},
	"strconv.FormatBool":  {search | NoAlloc, nil},
	"strconv.FormatFloat": {search, nil},
	"strconv.FormatInt":   {NoBlock | NoWrite | Terminates, nil},
	"strconv.FormatUint":  {NoBlock | NoWrite | Terminates, nil},
	"strconv.AppendInt":   {NoBlock | Terminates, nil},
	"strconv.AppendUint":  {NoBlock | Terminates, nil},

	// These never return nil, which lets err != nil || ... hold where
	// code returns one.
	"errors.New": {search, []string{"res != nil"}},
	"fmt.Errorf": {0, []string{"err != nil"}},

	"encoding/hex.DecodeString":   {search, nil},
	"encoding/hex.EncodeToString": {search, nil},
	"crypto/sha256.Sum256":        {search | NoAlloc, nil},
	"net.ParseIP":                 {search, nil},
	"(net.IP).IsLoopback":         {search | NoAlloc, nil},

	"(encoding/binary.bigEndian).Uint16":          {search | NoAlloc, nil},
	"(encoding/binary.bigEndian).Uint32":          {search | NoAlloc, nil},
	"(encoding/binary.bigEndian).Uint64":          {search | NoAlloc, nil},
	"(encoding/binary.littleEndian).Uint16":       {search | NoAlloc, nil},
	"(encoding/binary.littleEndian).Uint32":       {search | NoAlloc, nil},
	"(encoding/binary.littleEndian).Uint64":       {search | NoAlloc, nil},
	"(encoding/binary.bigEndian).PutUint16":       {NoBlock | NoPanic | Terminates | NoAlloc, nil},
	"(encoding/binary.bigEndian).PutUint32":       {NoBlock | NoPanic | Terminates | NoAlloc, nil},
	"(encoding/binary.bigEndian).PutUint64":       {NoBlock | NoPanic | Terminates | NoAlloc, nil},
	"(encoding/binary.littleEndian).PutUint16":    {NoBlock | NoPanic | Terminates | NoAlloc, nil},
	"(encoding/binary.littleEndian).PutUint32":    {NoBlock | NoPanic | Terminates | NoAlloc, nil},
	"(encoding/binary.littleEndian).PutUint64":    {NoBlock | NoPanic | Terminates | NoAlloc, nil},
	"encoding/binary.AppendUvarint":               {NoBlock | NoPanic | Terminates, nil},
	"encoding/binary.AppendVarint":                {NoBlock | NoPanic | Terminates, nil},
	"(encoding/binary.bigEndian).AppendUint16":    {NoBlock | NoPanic | Terminates, []string{"len(res) == len(b)+2"}},
	"(encoding/binary.bigEndian).AppendUint32":    {NoBlock | NoPanic | Terminates, []string{"len(res) == len(b)+4"}},
	"(encoding/binary.bigEndian).AppendUint64":    {NoBlock | NoPanic | Terminates, []string{"len(res) == len(b)+8"}},
	"(encoding/binary.littleEndian).AppendUint16": {NoBlock | NoPanic | Terminates, []string{"len(res) == len(b)+2"}},
	"(encoding/binary.littleEndian).AppendUint32": {NoBlock | NoPanic | Terminates, []string{"len(res) == len(b)+4"}},
	"(encoding/binary.littleEndian).AppendUint64": {NoBlock | NoPanic | Terminates, []string{"len(res) == len(b)+8"}},

	"unicode/utf8.RuneLen":                {search, []string{"-1 <= res && res <= 4"}},
	"unicode/utf8.DecodeRuneInString":     {search, []string{"0 <= size && size <= 4 && size <= len(s)", "len(s) == 0 || 1 <= size"}},
	"unicode/utf8.DecodeRune":             {search, []string{"0 <= size && size <= 4 && size <= len(p)", "len(p) == 0 || 1 <= size"}},
	"unicode/utf8.DecodeLastRuneInString": {search, []string{"0 <= size && size <= 4 && size <= len(s)", "len(s) == 0 || 1 <= size"}},
	"unicode/utf8.DecodeLastRune":         {search, []string{"0 <= size && size <= 4 && size <= len(p)", "len(p) == 0 || 1 <= size"}},
	"unicode/utf8.RuneCountInString":      {search, []string{"0 <= n && n <= len(s)"}},
	"unicode/utf8.RuneCount":              {search, []string{"0 <= res && res <= len(p)"}},
	"unicode/utf8.ValidString":            {search, nil},

	// The funcs passed can do anything, so these promise values only.
	"slices.IndexFunc":    {0, []string{"res == -1 || 0 <= res && res < len(s)"}},
	"slices.BinarySearch": {0, []string{"0 <= res0 && res0 <= len(x)"}},
	// SortFunc keeps these only when cmp does too, and the ones that
	// compare elements with == keep NoPanic only when that can't panic;
	// see StdCompares.
	"slices.SortFunc": {NoBlock | NoPanic | Terminates, nil},
	"slices.Compact":  {NoBlock | NoPanic | Terminates | NoAlloc, nil},
	"slices.Contains": {search | NoAlloc, nil},
	"slices.Index":    {search | NoAlloc, []string{"res == -1 || 0 <= res && res < len(s)"}},
	"slices.Equal":    {search | NoAlloc, nil},
	"maps.Equal":      {search | NoAlloc, nil},
}

// stdCompares lists generic functions in stdTable that compare the elements
// of their first argument, a slice or the values of a map, with ==, which
// panics on interfaces holding values of an uncomparable type. Their NoPanic
// holds only for element types without interfaces. A map's keys are already
// hashed, so looking them up again can't panic.
var stdCompares = map[string]bool{
	"slices.Compact":  true,
	"slices.Contains": true,
	"slices.Index":    true,
	"slices.Equal":    true,
	"maps.Equal":      true,
}

// StdCompares reports whether fn is in the table of functions that compare
// the elements or map values of their first argument with ==.
func StdCompares(fn *types.Func) bool {
	return stdCompares[fn.Origin().FullName()]
}

// stdRequires lists, for standard library functions that stdTable gives
// NoPanic, what must hold for that: a call where these don't hold panics, so
// NoPanic code must prove them before the call. They are Go expressions over
// the parameter names, as Ensures are.
var stdRequires = map[string][]string{
	"(encoding/binary.bigEndian).Uint16":       {"len(b) >= 2"},
	"(encoding/binary.bigEndian).Uint32":       {"len(b) >= 4"},
	"(encoding/binary.bigEndian).Uint64":       {"len(b) >= 8"},
	"(encoding/binary.littleEndian).Uint16":    {"len(b) >= 2"},
	"(encoding/binary.littleEndian).Uint32":    {"len(b) >= 4"},
	"(encoding/binary.littleEndian).Uint64":    {"len(b) >= 8"},
	"(encoding/binary.bigEndian).PutUint16":    {"len(b) >= 2"},
	"(encoding/binary.bigEndian).PutUint32":    {"len(b) >= 4"},
	"(encoding/binary.bigEndian).PutUint64":    {"len(b) >= 8"},
	"(encoding/binary.littleEndian).PutUint16": {"len(b) >= 2"},
	"(encoding/binary.littleEndian).PutUint32": {"len(b) >= 4"},
	"(encoding/binary.littleEndian).PutUint64": {"len(b) >= 8"},
}

// stdScoped lists standard library functions whose func parameters, named
// here, are called only during the call and never kept, so closures passed to
// them keep their caller's locks. Each name must be a parameter of func type.
// When stdTable gives such a function effects, a call keeps them only when
// the functions passed to these parameters keep them too.
var stdScoped = map[string][]string{
	"sort.Slice":         {"less"},
	"sort.SliceStable":   {"less"},
	"sort.SliceIsSorted": {"less"},
	"sort.Search":        {"f"},

	"slices.IndexFunc":        {"f"},
	"slices.ContainsFunc":     {"f"},
	"slices.SortFunc":         {"cmp"},
	"slices.SortStableFunc":   {"cmp"},
	"slices.IsSortedFunc":     {"cmp"},
	"slices.BinarySearchFunc": {"cmp"},
	"slices.DeleteFunc":       {"del"},
	"slices.EqualFunc":        {"eq"},
	"slices.CompactFunc":      {"eq"},
	"slices.MaxFunc":          {"cmp"},
	"slices.MinFunc":          {"cmp"},
	"maps.DeleteFunc":         {"del"},
	"maps.EqualFunc":          {"eq"},

	"strings.IndexFunc":     {"f"},
	"strings.LastIndexFunc": {"f"},
	"strings.ContainsFunc":  {"f"},
	"strings.TrimFunc":      {"f"},
	"strings.TrimLeftFunc":  {"f"},
	"strings.TrimRightFunc": {"f"},
	"strings.FieldsFunc":    {"f"},
	"strings.Map":           {"mapping"},
	"bytes.IndexFunc":       {"f"},
	"bytes.LastIndexFunc":   {"f"},
	"bytes.ContainsFunc":    {"f"},
	"bytes.TrimFunc":        {"f"},
	"bytes.FieldsFunc":      {"f"},
	"bytes.Map":             {"mapping"},

	"path/filepath.Walk":    {"fn"},
	"path/filepath.WalkDir": {"fn"},
	"io/fs.WalkDir":         {"fn"},
	"(*sync.Once).Do":       {"f"},
}

// stdIterators lists functions that return an iterator over their argument
// that only reads it, with what the function itself keeps: it only builds the
// iterator. Calling the iterator never blocks, panics, writes or takes a
// lock, and it ends after at most one call to yield per element. yield runs
// only during the call, as a Scoped parameter does.
var stdIterators = map[string]Effect{
	"maps.All":        search,
	"maps.Keys":       search,
	"maps.Values":     search,
	"slices.All":      search,
	"slices.Values":   search,
	"slices.Backward": search,
	"slices.Chunk":    search &^ NoPanic, // panics if n < 1
}

// iteratorEffects is what calling an iterator from stdIterators keeps, apart
// from what its yield does.
const iteratorEffects = NoBlock | NoPanic | NoWrite | Terminates

// IsStdIterator reports whether fn is in the standard library table of
// functions that return an iterator that only reads.
func IsStdIterator(fn *types.Func) bool {
	_, ok := stdIterators[fn.Origin().FullName()]
	return ok
}

// StdIterator reports whether v is an iterator returned by a function in the
// table, and returns that function and what calling the iterator keeps,
// apart from its yield.
func StdIterator(v ssa.Value) (*types.Func, Effect, bool) {
	for {
		ct, ok := v.(*ssa.ChangeType)
		if !ok {
			break
		}
		v = ct.X
	}
	call, ok := v.(*ssa.Call)
	if !ok || call.Call.IsInvoke() {
		return nil, 0, false
	}
	callee := call.Call.StaticCallee()
	if callee == nil {
		return nil, 0, false
	}
	fn, ok := callee.Object().(*types.Func)
	if !ok || !IsStdIterator(fn) {
		return nil, 0, false
	}
	return fn.Origin(), iteratorEffects, true
}

// StdContract returns the contract that the standard library tables trust fn
// to meet: its Ensures, the Requires that its NoPanic needs, and its Scoped
// parameters, or nil when they list none. Parameters count the receiver as 0,
// as other contracts do.
func StdContract(fn *types.Func, sizes types.Sizes) (*Contract, error) {
	fn = fn.Origin()
	ensures, err := StdEnsures(fn, sizes)
	if err != nil {
		return nil, err
	}
	requires, err := stdPreds(fn, sizes, stdRequires[fn.FullName()])
	if err != nil {
		return nil, err
	}
	c := &Contract{Ensures: ensures, Requires: requires}
	if names := stdScoped[fn.FullName()]; len(names) > 0 {
		sig := fn.Type().(*types.Signature)
		offset := 0
		if sig.Recv() != nil {
			offset = 1
		}
		c.Funcs = map[int]Effect{}
		for _, name := range names {
			found := false
			for i := range sig.Params().Len() {
				p := sig.Params().At(i)
				if _, isFunc := p.Type().Underlying().(*types.Signature); p.Name() == name && isFunc {
					c.Funcs[i+offset] = Scoped
					found = true
				}
			}
			if !found {
				return nil, fmt.Errorf("%s has no func parameter %s", fn.FullName(), name)
			}
		}
	}
	if len(c.Ensures) == 0 && len(c.Requires) == 0 && len(c.Funcs) == 0 {
		return nil, nil
	}
	return c, nil
}

// StdEffects returns the effects that the standard library table trusts fn to
// have.
func StdEffects(fn *types.Func) Effect {
	name := fn.Origin().FullName()
	return stdTable[name].effects | stdIterators[name]
}

// StdEnsures returns the Ensures that the standard library table trusts fn to
// meet, compiled against its signature, or nil when it lists none.
func StdEnsures(fn *types.Func, sizes types.Sizes) ([]Pred, error) {
	fn = fn.Origin()
	return stdPreds(fn, sizes, stdTable[fn.FullName()].ensures)
}

// stdPreds compiles predicates about fn's parameters and results, written as
// Go expressions over their names.
func stdPreds(fn *types.Func, sizes types.Sizes, srcs []string) ([]Pred, error) {
	if len(srcs) == 0 {
		return nil, nil
	}
	sig := fn.Type().(*types.Signature)
	offset := 0
	if sig.Recv() != nil {
		offset = 1 // the receiver is parameter 0
	}
	pkg := types.NewPackage("std/"+fn.Pkg().Path(), "std")
	slots := map[*types.Var]Slot{}
	declare := func(name string, t types.Type, s Slot) {
		v := types.NewVar(token.NoPos, pkg, name, t)
		pkg.Scope().Insert(v)
		slots[v] = s
	}
	for i := range sig.Params().Len() {
		p := sig.Params().At(i)
		declare(p.Name(), p.Type(), Slot{Index: i + offset})
	}
	for i := range sig.Results().Len() {
		r := sig.Results().At(i)
		name := r.Name()
		switch {
		case name != "":
		case sig.Results().Len() == 1:
			name = "res"
		default:
			name = fmt.Sprintf("res%d", i)
		}
		declare(name, r.Type(), Slot{Result: true, Index: i})
	}
	var preds []Pred
	for _, src := range srcs {
		fset := token.NewFileSet()
		expr, err := parser.ParseExprFrom(fset, "", src, 0)
		if err != nil {
			return nil, err
		}
		info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Uses: map[*ast.Ident]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{}}
		if err := types.CheckExpr(fset, pkg, token.NoPos, expr, info); err != nil {
			return nil, fmt.Errorf("%s: %v", fn.FullName(), err)
		}
		p, err := compile(info, sizes, expr, func(v *types.Var) (Slot, bool) {
			s, ok := slots[v]
			return s, ok
		}, nil)
		if err != nil {
			return nil, fmt.Errorf("%s: %v", fn.FullName(), err)
		}
		p.Src = strings.TrimSpace(src)
		preds = append(preds, p)
	}
	return preds, nil
}

// stdKeepsValues lists the generic standard library functions and types that
// only compare, copy and move values of their type arguments, so instantiating
// them with a refined type makes no value that skips its Where.
var stdKeepsValues = map[string]bool{
	"cmp.Compare": true, "cmp.Less": true,
	"maps.All": true, "maps.Clone": true, "maps.Collect": true, "maps.Copy": true, "maps.Keys": true, "maps.Values": true,
	"slices.All": true, "slices.Backward": true, "slices.BinarySearch": true, "slices.BinarySearchFunc": true,
	"slices.Clone": true, "slices.Collect": true, "slices.Compact": true, "slices.Contains": true, "slices.ContainsFunc": true,
	"slices.Delete": true, "slices.Equal": true, "slices.Index": true, "slices.IndexFunc": true, "slices.Insert": true,
	"slices.IsSorted": true, "slices.Max": true, "slices.MaxFunc": true, "slices.Min": true, "slices.MinFunc": true,
	"slices.Reverse": true, "slices.Sort": true, "slices.SortFunc": true, "slices.SortStableFunc": true,
	"slices.Sorted": true, "slices.Values": true,
	"iter.Seq": true, "iter.Seq2": true, "sync/atomic.Pointer": true,
}

// KeepsValues reports whether obj, a generic function or type, is in the
// standard library table of generics that only move their type arguments'
// values.
func KeepsValues(obj types.Object) bool {
	if obj.Pkg() == nil {
		return false
	}
	return stdKeepsValues[obj.Pkg().Path()+"."+obj.Name()]
}
