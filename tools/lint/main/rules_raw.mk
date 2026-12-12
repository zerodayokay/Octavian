// Why: Enforces the `raw-across-collect` rule forbidding raw heap words (`Value` or cage index) from surviving across collecting calls.
// What: `HeapCapTypes`, `RawWordSources`, `RawLocal`, `BlockExits`, `QueryHeapSignatures`, `CollectValueResults`, `CheckRawAcrossCollectFile`, and `CheckRawAcrossCollectWorkspace`.
// How: Resolves collecting callees (`mut Heap`, `mut NoScript`, `mut Env`, or heap allocators) via `mk query sig --member` and flags locals assigned raw values before a collecting call and read after it.

import std.json

// Capabilities whose `mut` borrow lets the callee allocate or collect: roots.Heap, roots.NoScript, which
// `Heap.NoScript(mut self)` reborrows from a `mut Heap` (engine/heap/roots/roots.mk), and runtime.Env, through which
// a call allocates, runs script, or reaches a native (`engine/exec/runtime/env.mk`), plus the allocators
// `StrHeap`, `ObjectHeap`, and `OldAllocator`, since allocation is
// a potential GC collection point.
const HeapCapTypes: [6]str = ["Heap", "NoScript", "Env", "StrHeap", "ObjectHeap", "OldAllocator"]

// Calls whose result is a raw word decoded from the heap: a RefValue's word, a Ref's cage index, and the cage
// accessors that load value slots and ref fields (oct_heap.cage, oct_heap.trusted, oct_object.cell).
const RawWordSources: [7]str = ["Word", "Index", "LoadValueSlot", "CellLoadValue", "LoadRef32", "CellLoadRef32", "LoadInlineSlot"]

// One raw-word local of the function being walked: the line of the first call since it was set that may collect
// (0: none), and the depth of the block that call is in.
struct RawLocal {
    name: str
    stale_line: int
    stale_depth: int
}

// How the open blocks of the function being walked end, by depth (the depth of the lines inside the block, the
// function's body being 1): ExitReturns once a `return` or `fail` line at the block's own depth is seen,
// ExitEscapes once a `break` or `continue` inside it is, which wins. Deeper blocks are not tracked. Every branch
// is a block of its own, including each `match` arm,
// so a `return` at a block's depth ends that branch only.
struct BlockExits {
    kind: [64]u8
}

const ExitReturns: u8 = 1
const ExitEscapes: u8 = 2

// TakesMutHeap returns true if a signature fragment holds a `mut` HeapCapTypes parameter (any qualifier).
TakesMutHeap(code: str): bool {
    bs := code.AsBytes()
    var pos := 0
    for {
        hit := FindCodeWord(code, "mut", pos)
        if hit < 0 {
            return false
        }
        pos = hit + 3
        var i := pos
        for i < bs.Len() && IsSpace(bs[i]) {
            i += 1
        }
        var id := IdentStartingAt(code, i)
        if i + id.Len() < bs.Len() && bs[i + id.Len()] == ByteDot {
            id = IdentStartingAt(code, i + id.Len() + 1)
        }
        if ListHas(&HeapCapTypes, id) {
            return true
        }
    }
}

// The parameter list and the result type of a one-line signature as `mk query sig` spells it
// (`export Heap.Grow(mut self, n: u64): OutOfMemory!void`); both "" when it has no parameter list.
SigParts(sig: str): (params: str, result: str) from sig {
    bs := sig.AsBytes()
    open := FindByteFrom(sig, ByteLParen, 0)
    if open < 0 {
        return (params: "", result: "")
    }
    var depth := 0
    for i in open..bs.Len() {
        if bs[i] == ByteLParen {
            depth += 1
        } else if bs[i] == ByteRParen {
            depth -= 1
            if depth == 0 {
                rest := sig[i + 1..bs.Len()]
                result := if HasPrefix(rest, ": ") { TrimSpace(rest[2..rest.Len()]) } else { "" }
                return (params: sig[open + 1..i], result: result)
            }
        }
    }
    return (params: "", result: "")
}

// ReturnsRawValue returns true if a result type is a `Value` (after any error set), as the declaration spells it.
ReturnsRawValue(result: str): bool {
    bang := FindByteFrom(result, ByteBang, 0)
    return result.Len() > 0 && IsRawValueType(if bang >= 0 { result[bang + 1..result.Len()] } else { result })
}

// IsTestPath returns true if the last element of a member-relative path (`file`, or a `gen` line's
// `file:line:col`) names a test file, as oct_lint's own scan classifies files.
IsTestPath(path: str): bool {
    bs := path.AsBytes()
    var start := bs.Len()
    for start > 0 && bs[start - 1] != ByteSlash {
        start -= 1
    }
    return HasPrefix(path[start..bs.Len()], "tests_")
}

// StrField returns entry field `key` as a string, "" when it is missing or not a string.
StrField(entry: &json.DomValue, key: str): str from entry {
    v := entry.Get(key) else {
        return ""
    }
    return v.Str() else { "" }
}

// AddHeapSigsJson adds one `mk query sig --member <m> --json` listing's collecting callees to `sigs`: every function
// and method outside test files whose parameters take a `mut` HeapCapTypes capability, and every `mut self` method
// of those types, each with its member, module and type. Generated functions (Ray's arms) are in the listing. False,
// which the caller reports, when the text is not a complete listing of version 1 or it or an entry lacks a field
// this reads, so a listing whose form changed is never read as one with no callees.
AddHeapSigsJson(a: &Arena into sigs, text: str into a, sigs: mut HeapSigs): OutOfMemory!bool {
    doc := json.ParseDom(a, text) else {
        return false
    }
    fns := doc.Get("functions") else {
        return false
    }
    if !IsCompleteListing(&doc) {
        return false
    }
    member := try DupStr(a, StrField(&doc, "member"))
    if member.Len() == 0 {
        return false
    }
    match fns {
        .Array(items) {
            arr := items.Items()
            for i in 0..arr.Len() {
                entry := &arr[i]
                if IsTestPath(StrField(entry, "file")) || IsTestPath(StrField(entry, "gen")) {
                    continue
                }
                // `name` is `F` or `Type.Method`; `sig` may start with `extern`.
                name := StrField(entry, "name")
                sig := StrField(entry, "sig")
                module := StrField(entry, "module")
                if name.Len() == 0 || module.Len() == 0 || FindByteFrom(sig, ByteLParen, 0) < 0 {
                    return false
                }
                dot := FindByteFrom(name, ByteDot, 0)
                owner := if dot >= 0 { name[0..dot] } else { "" }
                params := SigParts(sig).params
                if (ListHas(&HeapCapTypes, owner) && FindCodeSub(params, "mut self", 0) >= 0) || TakesMutHeap(params) {
                    has_self := FindCodeWord(params, "self", 0) >= 0
                    c := Callee(member: member, module: try DupStr(a, module), owner: try DupStr(a, owner), has_self: has_self, collects: true, returns_value: false, next: -1)
                    try AddCallee(sigs, try DupStr(a, name[dot + 1..name.Len()]), c)
                }
            }
            return true
        }
        _ {
            return false
        }
    }
}

// IsCompleteListing returns true if a parsed `mk query sig --member --json` document is version 1 (whose fields this
// rule reads; a field removed or changed in meaning raises it, doc/tools.md 5.3@634b9d2d) and lists every function.
IsCompleteListing(doc: &json.DomValue): bool {
    version := doc.Get("version") else {
        return false
    }
    complete := doc.Get("complete") else {
        return false
    }
    v := version.Int() else {
        return false
    }
    match complete {
        .Bool(b) {
            return v == 1 && *b
        }
        _ {
            return false
        }
    }
}

// QueryHeapSignatures reads the heap members' signatures with one `mk query sig --member <m> --json` run per
// member, run once before the rules (`sig_listings.mk`); a run that fails or lists less than
// the whole member is a finding.
QueryHeapSignatures(
    a: &Arena into findings,
    layout: &WorkspaceLayout,
    heap_members: &Set[str],
    listings: &SigListings,
    findings: mut List[Finding],
): OutOfMemory!HeapSigs from a *listings into a {
    var sigs := NewHeapSigs(a)
    ms := layout.members.Items()
    for mi in 0..ms.Len() {
        m := &ms[mi]
        if !heap_members.Has(&m.name) {
            continue
        }
        run := listings.runs.Get(&m.name) else {
            msg := try a.Fmt("mk query sig --member {n} was not run", (n: m.name))
            try AddFinding(a, findings, "raw-across-collect", m.dir, 1, msg)
            continue
        }
        try ReportListingFailure(a, run, "raw-across-collect", findings)
        if text := run.text {
            if !(try AddHeapSigsJson(a, text, mut sigs)) {
                msg := try a.Fmt("mk query sig --member {n} gave no complete listing of version 1", (n: m.name))
                try AddFinding(a, findings, "raw-across-collect", m.dir, 1, msg)
            }
        }
    }
    return sigs
}

// CollectValueResults adds every function and method `sf` declares whose result is a `Value` to `sigs`.
// Note: `mk query sig` expands type aliases (`word.Value` as `u64`), so the listing alone cannot
// tell a raw word from an integer; the results are read from the declarations, which misses generated functions.
CollectValueResults(sf: &SourceFile, sigs: mut HeapSigs): OutOfMemory!void *sf into sigs {
    if sf.is_test {
        return
    }
    text := sf.text
    var pos := 0
    var depth := 0
    var sig := DeclName("")
    var sig_open := 0
    for pos < text.Len() {
        end := LineEnd(text, pos)
        code := TrimSpace(StripLineComment(LineAt(text, pos, end)))
        pos = end + 1
        if depth == 0 && sig_open == 0 {
            sig = DeclName(code)
            sig_open = if sig.name.Len() > 0 { 1 } else { 0 }
        }
        if sig_open > 0 {
            sig_open += CountParens(code)
            // The line where the parameters close holds the result type, even when a `requires` clause follows it.
            if sig_open <= 1 {
                if ReturnsRawValue(ClosingResult(code)) {
                    // A method's `self` may be on a later line: any method is taken as callable on a receiver.
                    c := Callee(member: sf.member, module: sf.mod_dir, owner: sig.owner, has_self: sig.owner.Len() > 0, collects: false, returns_value: true, next: -1)
                    try AddCallee(sigs, sig.name, c)
                }
                sig_open = 0
            }
        }
        depth += CountBraces(code)
        if depth < 0 {
            depth = 0
        }
    }
}

// ClosingResult returns the result type on the line where a signature's parameters close: a one-line signature's,
// after its parameter list, or a multi-line one's `): T` line, whose own parentheses belong to the result or a
// contract (`): fn(x: u32): Value`); "" when there is none.
ClosingResult(code: str): str from code {
    if !HasPrefix(code, ")") {
        return SigParts(code).result
    }
    if !HasPrefix(code, "): ") {
        return ""
    }
    return TrimSpace(code[3..code.Len()])
}

// IsRawValueType returns true if the type text `ty` (trimmed, up to the end of its line) starts with a raw value
// word type: `Value`, bare or with one qualifier, optional or not, and not a generic's argument (`Local[word.Value]`
// is a rooted handle).
IsRawValueType(ty: str): bool {
    bs := ty.AsBytes()
    var start := 0
    if bs.Len() > 0 && bs[0] == ByteQuestion {
        start = 1
    }
    var end := start
    for end < bs.Len() && (IsIdentByte(bs[end]) || bs[end] == ByteDot) {
        end += 1
    }
    if end < bs.Len() && bs[end] == ByteLBracket {
        return false
    }
    dot := FindByteFrom(ty[start..end], ByteDot, 0)
    return ty[start + dot + 1..end] == "Value"
}

// IsRawWordRhs returns true if an initializer calls a source of raw words: RawWordSources, or a function the
// workspace declares as returning a `Value`.
IsRawWordRhs(rhs: str, sigs: &HeapSigs, caller: &CallerFile): bool {
    for src in RawWordSources {
        hit := FindCodeWord(rhs, src, 0)
        if hit >= 0 {
            after := SkipBrackets(rhs, hit + src.Len())
            if after < rhs.Len() && rhs.AsBytes()[after] == ByteLParen {
                return true
            }
        }
    }
    return ResolveCalls(rhs, sigs, caller).returns_value
}

// PassesHeap returns true if `code` hands capability `h` to a call as a whole argument (`F(h)`, `F(x, mut h)`,
// `F(mut *h)`), not as a shared borrow (`&h`, `&*h`).
PassesHeap(code: str, h: str): bool {
    bs := code.AsBytes()
    var pos := 0
    for {
        hit := FindLocalWord(code, h, pos)
        if hit < 0 {
            return false
        }
        pos = hit + 1
        var l := hit - 1
        for l >= 0 && IsSpace(bs[l]) {
            l -= 1
        }
        if l >= 0 && bs[l] == ByteStar {
            l -= 1
            for l >= 0 && IsSpace(bs[l]) {
                l -= 1
            }
        }
        if l >= 2 && IdentEndingAt(code, l + 1) == "mut" {
            l -= 3
            for l >= 0 && IsSpace(bs[l]) {
                l -= 1
            }
        }
        var r := hit + h.Len()
        for r < bs.Len() && IsSpace(bs[r]) {
            r += 1
        }
        if l >= 0 && (bs[l] == ByteLParen || bs[l] == ByteComma) && r < bs.Len() && (bs[r] == ByteRParen || bs[r] == ByteComma) {
            return true
        }
    }
}

// ParamAt returns the parameter name before the `:` at `i` and the type text from after it, or "" if `i` is not
// a parameter's colon.
ParamAt(code: str, i: int): (name: str, ty: str) from code {
    bs := code.AsBytes()
    if bs[i] != ByteColon || (i + 1 < bs.Len() && bs[i + 1] == ByteEq) {
        return (name: "", ty: "")
    }
    return (name: IdentEndingAt(code, i), ty: TrimSpace(code[i + 1..bs.Len()]))
}

// PushHeapParams adds the parameters of a signature fragment that are a `mut` HeapCapTypes capability.
PushHeapParams(code: str into heaps, heaps: mut List[str]): OutOfMemory!void {
    for i in 0..code.Len() {
        p := ParamAt(code, i)
        if p.name.Len() > 0 && HasPrefix(p.ty, "mut ") && TakesMutHeap(p.ty[0..FirstParamEnd(p.ty)]) {
            try heaps.Push(p.name)
        }
    }
}

// FirstParamEnd returns the end of the first parameter's type in `ty` (its `,` or `)`, or ty.Len()).
FirstParamEnd(ty: str): int {
    bs := ty.AsBytes()
    for k in 0..bs.Len() {
        if bs[k] == ByteComma || bs[k] == ByteRParen {
            return k
        }
    }
    return bs.Len()
}

// PushRawParams adds the parameters of a signature fragment whose type is a raw value word.
PushRawParams(code: str into locals, locals: mut List[RawLocal]): OutOfMemory!void {
    for i in 0..code.Len() {
        p := ParamAt(code, i)
        if p.name.Len() > 0 && IsRawValueType(p.ty) {
            try locals.Push(RawLocal(name: p.name, stale_line: 0, stale_depth: 0))
        }
    }
}

// Assignment split of one statement: its target local, whether it declares it, its declared type and its value.
struct Assign {
    target: str
    declares: bool
    ty: str
    rhs: str
}

// SplitAssign parses `x := v`, `var x := v`, `var x: T = v` and `x = v`; target is "" for anything else.
SplitAssign(code: str): Assign from code {
    var s := code
    declares := HasPrefix(s, "var ")
    if declares {
        s = TrimSpace(s[4..s.Len()])
    }
    name := IdentStartingAt(s, 0)
    if name.Len() == 0 {
        return Assign(target: "", declares: false, ty: "", rhs: "")
    }
    rest := TrimSpace(s[name.Len()..s.Len()])
    if HasPrefix(rest, ":=") {
        return Assign(target: name, declares: true, ty: "", rhs: TrimSpace(rest[2..rest.Len()]))
    }
    if HasPrefix(rest, ":") {
        eq := FindByteFrom(rest, ByteEq, 0)
        ty := if eq > 0 { TrimSpace(rest[1..eq]) } else { TrimSpace(rest[1..rest.Len()]) }
        rhs := if eq > 0 { TrimSpace(rest[eq + 1..rest.Len()]) } else { "" }
        return Assign(target: name, declares: declares, ty: ty, rhs: rhs)
    }
    if HasPrefix(rest, "=") && !HasPrefix(rest, "==") {
        return Assign(target: name, declares: false, ty: "", rhs: TrimSpace(rest[1..rest.Len()]))
    }
    return Assign(target: "", declares: false, ty: "", rhs: "")
}

// IsRawAcrossExempt returns true for modules exempted from `raw-across-collect`: `oct_heap` perimeter
// and the generated arms of oct_exec.ray_gen and oct_checking.dispatch_gen.
IsRawAcrossExempt(sf: &SourceFile): bool {
    return sf.is_test || (sf.member == "oct_heap" && sf.is_perimeter) || (sf.member == "oct_exec" && sf.mod_dir == "ray_gen") || (sf.member == "oct_checking" && sf.mod_dir == "dispatch")
}

// ReadsLocal returns true if `code` reads local `name`: a whole word not after a `.`, and not a named argument's
// label (`Pair(a: x)` reads `x`, not `a`).
ReadsLocal(code: str, name: str): bool {
    bs := code.AsBytes()
    var pos := 0
    for {
        hit := FindLocalWord(code, name, pos)
        if hit < 0 {
            return false
        }
        pos = hit + name.Len()
        var r := pos
        for r < bs.Len() && IsSpace(bs[r]) {
            r += 1
        }
        if r >= bs.Len() || bs[r] != ByteColon || (r + 1 < bs.Len() && bs[r + 1] == ByteEq) {
            return true
        }
    }
}

// BlockExits.Note records how a body line at `depth` may end its blocks.
BlockExits.Note(mut self, code: str, depth: int) {
    if depth >= self.kind.Len() {
        return
    }
    word := IdentStartingAt(code, 0)
    if word == "break" || word == "continue" {
        for k in 0..depth + 1 {
            self.kind[k] = ExitEscapes
        }
    } else if (word == "return" || word == "fail") && self.kind[depth] != ExitEscapes {
        self.kind[depth] = ExitReturns
    }
}

// BlockExits.Open forgets the ends of the blocks a line opened, from depth `from` (exclusive) to `to`.
BlockExits.Open(mut self, from: int, to: int) {
    var k := from + 1
    for k <= to && k < self.kind.Len() {
        self.kind[k] = 0
        k += 1
    }
}

// BlockExits.Close ends the block at `depth` (a line starting with `}`): a call inside a block that returns reaches
// no line after it, so the locals it made stale are not; any other block's calls now belong to the enclosing one.
BlockExits.Close(mut self, depth: int, locals: mut List[RawLocal]) {
    returns := depth < self.kind.Len() && self.kind[depth] == ExitReturns
    for i in 0..locals.Len() {
        if locals[i].stale_line > 0 && locals[i].stale_depth >= depth {
            if returns {
                locals[i].stale_line = 0
            } else {
                locals[i].stale_depth = depth - 1
            }
        }
    }
    self.Open(depth - 1, depth)
}

// RawBodyLine applies one body line at `depth` to the function's raw locals: a read of a stale local is a finding,
// a call that may collect makes every local that is not yet stale stale, and an assignment sets its target again.
RawBodyLine(
    a: &Arena into findings,
    sf: &SourceFile,
    ln: int,
    depth: int,
    code: str into locals,
    sigs: &HeapSigs,
    caller: &CallerFile,
    heaps: []str,
    locals: mut List[RawLocal],
    findings: mut List[Finding],
): OutOfMemory!void {
    asg := SplitAssign(code)
    reads := if asg.target.Len() > 0 { asg.rhs } else { code }
    for i in 0..locals.Len() {
        if locals[i].stale_line > 0 && ReadsLocal(reads, locals[i].name) {
            msg := try a.Fmt("CS38: raw value word `{v}` is set before the call that may collect (takes `mut Heap` or `mut Env`) on line {l} and read after it; root it or read it again", (v: locals[i].name, l: locals[i].stale_line))
            try AddFinding(a, findings, "raw-across-collect", sf.rel_path, ln, msg)
            locals[i].stale_line = 0
        }
    }
    var collects := ResolveCalls(code, sigs, caller).collects
    for h in heaps {
        collects = collects || PassesHeap(code, h)
    }
    if collects {
        for i in 0..locals.Len() {
            if locals[i].stale_line == 0 {
                locals[i].stale_line = ln
                locals[i].stale_depth = depth
            }
        }
    }
    if asg.target.Len() == 0 {
        return
    }
    for i in 0..locals.Len() {
        if locals[i].name == asg.target {
            locals[i].stale_line = 0
            return
        }
    }
    if asg.declares && (IsRawValueType(asg.ty) || IsRawWordRhs(asg.rhs, sigs, caller)) {
        try locals.Push(RawLocal(name: asg.target, stale_line: 0, stale_depth: 0))
    }
}

// Checks `raw-across-collect` over one file given workspace signatures and the file's imports.
CheckRawAcrossCollectFile(
    a: &Arena into findings,
    sf: &SourceFile,
    imports: []FileImport,
    sigs: &HeapSigs,
    findings: mut List[Finding],
): OutOfMemory!void *sf into a, *imports into a {
    if IsRawAcrossExempt(sf) {
        return
    }
    var locals := List[RawLocal].New(a)
    var heaps := List[str].New(a)
    var caller := CallerFile(member: sf.member, mod_dir: sf.mod_dir, imports: imports, owner: "", params: List[TypedParam].New(a))
    var exits := BlockExits(kind: [0; 64])
    text := sf.text
    var pos := 0
    var ln := 0
    var depth := 0
    var in_test := false
    var in_fn := false
    var sig_open := 0
    var quote_base := -1
    for pos < text.Len() {
        end := LineEnd(text, pos)
        code := TrimSpace(StripLineComment(LineAt(text, pos, end)))
        pos = end + 1
        ln += 1
        if code.Len() == 0 {
            continue
        }
        if depth == 0 && sig_open == 0 {
            if IsTestBlockStart(code) {
                in_test = true
                in_fn = false
            } else if DeclName(code).name.Len() > 0 {
                in_fn = true
                locals.Clear()
                heaps.Clear()
                caller.Enter(DeclName(code).owner)
                exits.Open(0, exits.kind.Len())
                sig_open = 1
            }
        }
        // A quote body emits generated code and is checked separately rather than as host statements.
        if quote_base < 0 && FindCodeSub(code, "quote {", 0) >= 0 {
            quote_base = depth
        }
        if sig_open > 0 {
            try PushRawParams(code, mut locals)
            try PushHeapParams(code, mut heaps)
            try PushTypedParams(code, mut caller.params)
            sig_open += CountParens(code)
            if sig_open <= 1 {
                sig_open = 0
            }
        } else if in_fn && !in_test && quote_base < 0 && depth > 0 {
            // After a closing `}` the line runs in the enclosing block (`} else if F(mut *h) {`).
            var line_depth := depth
            if HasPrefix(code, "}") {
                exits.Close(depth, mut locals)
                line_depth = depth - 1
            }
            try RawBodyLine(a, sf, ln, line_depth, code, sigs, &caller, heaps.Items(), mut locals, findings)
            exits.Note(code, line_depth)
        }
        in_body := depth > 0
        opened_from := depth
        depth += CountBraces(code)
        exits.Open(opened_from, depth)
        if depth <= 0 {
            depth = 0
            if in_body {
                in_fn = false
                in_test = false
            }
        }
        if quote_base >= 0 && depth <= quote_base {
            quote_base = -1
        }
    }
}

// HeapMembers returns oct_heap and every member whose dependencies reach it: only their files can name a `Heap`,
// so only their declarations and calls are the rule's (a tool's `proc.Run` is not oct_exec.ray's `Run`).
HeapMembers(a: &Arena, layout: &WorkspaceLayout): OutOfMemory!Set[str] from a *layout into a {
    var out := Set[str].New(a)
    _ = try out.Add("oct_heap")
    ms := layout.members.Items()
    var changed := true
    for changed {
        changed = false
        for mi in 0..ms.Len() {
            m := &ms[mi]
            if !out.Has(&m.name) && AnyIn(&out, m.deps.Items()) {
                _ = try out.Add(m.name)
                changed = true
            }
        }
    }
    return out
}

// AnyIn returns true if `set` holds one of `names`.
AnyIn(set: &Set[str], names: []str): bool {
    for n in names {
        if set.Has(&n) {
            return true
        }
    }
    return false
}

// Checks `raw-across-collect` over the workspace, running each heap member's signature listing directly.
CheckRawAcrossCollectWorkspace(
    a: &Arena into findings,
    io: Io,
    root: str,
    mk_exe: str,
    layout: &WorkspaceLayout,
    files: []SourceFile,
    findings: mut List[Finding],
): OutOfMemory!void *files into a, *files into findings, *layout into a {
    heap_members := try HeapMembers(a, layout)
    listings := try FetchListings(a, io, mk_exe, root, layout, &heap_members)
    try CheckRawAcrossCollectShared(a, layout, &heap_members, files, &listings, findings)
}

// Checks `raw-across-collect` over `heap_members` using pre-fetched signature listings.
// and `Value` results (their declarations) first, then their files.
CheckRawAcrossCollectShared(
    a: &Arena into findings,
    layout: &WorkspaceLayout,
    heap_members: &Set[str],
    files: []SourceFile,
    listings: &SigListings,
    findings: mut List[Finding],
): OutOfMemory!void *files into a, *files into findings, *layout into a, *listings into a, *listings into findings {
    var sigs := try QueryHeapSignatures(a, layout, heap_members, listings, findings)
    try CheckRawAcrossCollectMembers(a, layout, heap_members, files, mut sigs, findings)
}

// Checks `raw-across-collect` over the files of the heap members given their resolved callees.
// first, then each file.
CheckRawAcrossCollectMembers(
    a: &Arena into findings,
    layout: &WorkspaceLayout,
    heap_members: &Set[str],
    files: []SourceFile,
    sigs: mut HeapSigs,
    findings: mut List[Finding],
): OutOfMemory!void *files into a, *files into findings, *files into sigs {
    for sf in files {
        if heap_members.Has(&sf.member) {
            try CollectValueResults(&sf, sigs)
        }
    }
    for sf in files {
        if heap_members.Has(&sf.member) {
            imports := try ParseFileImports(a, layout, &sf)
            try CheckRawAcrossCollectFile(a, &sf, imports.Items(), &*sigs, findings)
        }
    }
}
