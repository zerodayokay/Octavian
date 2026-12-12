// Why: Implements the `shared-mem`, `fn-from-addr`, `filter-budget`, `glint-emitters`, and `fuzz-surfaces` lint rules.
// What: `SharedMemAllowedPath`, rule name constants, `ParseSharedMemAllowed`, `CheckSharedMemFile`, `CheckFnFromAddrFile`, `CheckFilterBudgetFile`, `CheckGlintEmittersFile`, and `CheckFuzzSurfacesWorkspace`.
// How: Enforces shared-memory isolation, `raw.FnFromAddr` perimeter confinement, 8 KiB non-allocating fault-filter budgets, Glint emitter hygiene, and active fuzz target surface invariants.

import std.fs
import std.json
import std.proc

const SharedMemAllowedPath: str = "tools/lint/shared-mem-allowed.txt"
const SharedMemRule: str = "shared-mem"
const FilterBudgetRule: str = "filter-budget"
const FnFromAddrRule: str = "fn-from-addr"
const GlintEmittersRule: str = "glint-emitters"
const FuzzSurfacesRule: str = "fuzz-surfaces"

const FilterBudgetMaxStackBytes: i64 = 8192

const SharedMemForbiddenRaw: [5]str = ["raw.Read", "raw.Write", "raw.Copy", "raw.Move", "raw.Fill"]
const SharedMemForbiddenAtomic: [9]str = [
    "Atomic[u16",
    "Atomic[u32",
    "Atomic[u64",
    "Atomic[i16",
    "Atomic[i32",
    "Atomic[i64",
    "atomic.Fence",
    "FenceOrd",
    "extern ",
]

const FnFromAddrAllowedModules: [6]str = [
    "oct_jit.rt",
    "oct_platform.vm",
    "oct_platform.native",
    "oct_platform.windows",
    "oct_platform.linux",
    "oct_capi.capi",
]

const FilterForbiddenWords: [8]str = ["ClaimLock", "Arena", "Heap", "Blocking", "StdErrHandle", "Io", "Sleep", "Panic"]
const FilterForbiddenSubs: [6]str = [".Lock(", "List[", "Map[", "Set[", ".Alloc(", "Wait("]
const GlintReservedRegs: [5]str = ["Gpr.Rsp", "Gpr.Rbp", "Gpr.R14", "Gpr.R15", "Gpr.Rbx"]
const FuzzForbiddenSubs: [5]str = ["fs.", "net.", "proc.", "os.", ".Must("]

// ---- Rule 1: `shared-mem` ----

// ParseSharedMemAllowed parses `tools/lint/shared-mem-allowed.txt` (`<member>.<module>.<Fn> | <reason>`).
ParseSharedMemAllowed(a: &Arena into findings, text: str, findings: mut List[Finding]): OutOfMemory!List[str] from a {
    var allowed := List[str].New(a)
    lines := try SplitLines(a, text)
    var ln := 0
    for raw in lines.Items() {
        ln += 1
        line := TrimSpace(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        pipe := FindByteFrom(line, BytePipe, 0)
        if pipe <= 0 {
            try AddFinding(a, findings, SharedMemRule, SharedMemAllowedPath, ln, "CS47: expected `<member>.<module>.<Function> | <reason>`")
            continue
        }
        key := TrimSpace(line[0..pipe])
        reason := TrimSpace(line[pipe + 1..line.Len()])
        if key.Len() == 0 || reason.Len() == 0 {
            try AddFinding(a, findings, SharedMemRule, SharedMemAllowedPath, ln, "CS47: empty function key or reason in shared-mem-allowed.txt")
            continue
        }
        try allowed.Push(try DupStr(a, key))
    }
    return allowed
}

// CheckSharedMemFile enforces `SharedBytes` encapsulation inside `oct_heap.shared_mem` and blocks raw bypasses outside it.
CheckSharedMemFile(a: &Arena into findings, sf: &SourceFile, allowed: []str, findings: mut List[Finding]): OutOfMemory!void {
    if sf.is_test || sf.is_stub {
        return
    }
    norm_mod := NormalizeModDir(sf.member, sf.mod_dir)
    in_shared_mem := sf.member == "oct_heap" && norm_mod == "shared_mem"
    // `oct_checking.corrupt` reads `Cage.DataBase()` solely for checking-only guard verification and geometry digests.
    in_data_base_allowed := in_shared_mem || (sf.member == "oct_heap" && norm_mod == "cage") || (sf.member == "oct_jit" && norm_mod == "rt") || (sf.member == "oct_checking" && norm_mod == "corrupt")
    text := sf.text
    var pos := 0
    var ln := 0
    var depth := 0
    var in_test := false
    var cur_fn := ""
    for pos < text.Len() {
        end := LineEnd(text, pos)
        code := TrimSpace(StripLineComment(LineAt(text, pos, end)))
        pos = end + 1
        ln += 1
        if code.Len() == 0 {
            continue
        }
        if depth == 0 {
            if IsTestBlockStart(code) {
                in_test = true
                cur_fn = ""
            } else {
                d := DeclName(code)
                if d.name.Len() > 0 {
                    in_test = false
                    cur_fn = if d.owner.Len() > 0 { try a.Fmt("{o}.{n}", (o: d.owner, n: d.name)) } else { d.name }
                }
            }
        }
        if !in_test {
            if in_shared_mem {
                for needle in SharedMemForbiddenRaw {
                    if FindCodeSub(code, needle, 0) >= 0 {
                        msg := try a.Fmt("CS47/A31: forbidden raw memory access `{n}` in oct_heap.shared_mem; use std.atomic.SharedBytes", (n: needle))
                        try AddFinding(a, findings, SharedMemRule, sf.rel_path, ln, msg)
                    }
                }
                for needle in SharedMemForbiddenAtomic {
                    if FindCodeSub(code, needle, 0) >= 0 {
                        msg := try a.Fmt("CS47/A31: forbidden multi-width atomic/fence/extern `{n}` in oct_heap.shared_mem", (n: needle))
                        try AddFinding(a, findings, SharedMemRule, sf.rel_path, ln, msg)
                    }
                }
                has_gated := FindCodeWord(code, "unsafe", 0) >= 0 ||
                    FindCodeSub(code, "raw.FromAddr", 0) >= 0 ||
                    FindCodeSub(code, "raw.Slice", 0) >= 0 ||
                    FindCodeSub(code, "Atomic[", 0) >= 0
                if has_gated {
                    fn_key := try a.Fmt("oct_heap.shared_mem.{f}", (f: cur_fn))
                    if cur_fn.Len() == 0 || !ListHas(allowed, fn_key) {
                        msg := try a.Fmt("CS47/A31: raw/unsafe/Atomic access in `{f}` is not listed in tools/lint/shared-mem-allowed.txt", (f: cur_fn))
                        try AddFinding(a, findings, SharedMemRule, sf.rel_path, ln, msg)
                    }
                }
            } else {
                if FindCodeSub(code, "SharedBytes.FromAtomic", 0) >= 0 {
                    try AddFinding(a, findings, SharedMemRule, sf.rel_path, ln, "CS47/A31: SharedBytes.FromAtomic is allowed only inside oct_heap.shared_mem")
                }
                if !in_data_base_allowed && FindCodeSub(code, ".DataBase(", 0) >= 0 {
                    try AddFinding(a, findings, SharedMemRule, sf.rel_path, ln, "CS47/A31: direct Cage.DataBase() access outside oct_heap.shared_mem; use oct_heap.shared_mem accessors")
                }
            }
        }
        depth += CountBraces(code)
        if depth <= 0 {
            depth = 0
            in_test = false
            cur_fn = ""
        }
    }
}

// ---- Rule 2: `fn-from-addr` ----

IsFnFromAddrAllowed(sf: &SourceFile): bool {
    for allowed in FnFromAddrAllowedModules {
        if IsModuleEntry(allowed, sf.member, sf.mod_dir) {
            return true
        }
    }
    return false
}

// CheckFnFromAddrFile enforces `raw.FnFromAddr` (and `FromAddr[fn`) confinement to the four approved perimeter modules.
CheckFnFromAddrFile(a: &Arena into findings, sf: &SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    if IsFnFromAddrAllowed(sf) || sf.is_stub {
        return
    }
    if !Contains(sf.text, "FnFromAddr") && !Contains(sf.text, "FromAddr[fn") {
        return
    }
    code := try CodeOnly(a, sf.text)
    bs := code.AsBytes()
    var at := FindSub(code, "FnFromAddr", 0)
    for at >= 0 {
        if IsWordAt(bs, at, 10, true) {
            try AddFinding(a, findings, FnFromAddrRule, sf.rel_path, LineOf(bs, at), "CS45: `raw.FnFromAddr` is allowed only in oct_jit.rt, oct_platform.vm, oct_platform.native, and oct_capi.capi")
        }
        at = FindSub(code, "FnFromAddr", at + 10)
    }
    var fa := FindSub(code, "FromAddr[fn", 0)
    for fa >= 0 {
        if IsWordAt(bs, fa, 8, true) {
            try AddFinding(a, findings, FnFromAddrRule, sf.rel_path, LineOf(bs, fa), "CS45: function-pointer `FromAddr[fn...]` synthesis is allowed only in oct_jit.rt, oct_platform.vm, oct_platform.native, and oct_capi.capi")
        }
        fa = FindSub(code, "FromAddr[fn", fa + 11)
    }
}

// ---- Rule 3: `filter-budget` ----

struct FileFnBody {
    name: str
    full_name: str
    owner: str
    sig_line: int
    sig: str
    body_start: int
    body_end: int
}

// CollectTopLevelFns extracts top-level function/method ranges from `lines` (skipping `test` blocks).
CollectTopLevelFns(a: &Arena, lines: []str): OutOfMemory!List[FileFnBody] from a, lines *lines into a {
    var out := List[FileFnBody].New(a)
    var depth := 0
    var in_test := false
    var active := false
    var cur_name := ""
    var cur_full := ""
    var cur_owner := ""
    var cur_sig_line := 0
    var cur_sig := ""
    var cur_body_start := 0
    for idx in 0..lines.Len() {
        code := TrimSpace(StripLineComment(lines[idx]))
        if code.Len() == 0 {
            continue
        }
        if depth == 0 && !active {
            if IsTestBlockStart(code) {
                in_test = true
            } else {
                d := DeclName(code)
                if d.name.Len() > 0 {
                    in_test = false
                    active = true
                    cur_name = d.name
                    cur_owner = d.owner
                    cur_full = if d.owner.Len() > 0 { try a.Fmt("{o}.{n}", (o: d.owner, n: d.name)) } else { d.name }
                    cur_sig_line = idx + 1
                    cur_sig = code
                    cur_body_start = idx
                }
            }
        }
        prev_depth := depth
        depth += CountBraces(code)
        if active && prev_depth == 0 && depth > 0 {
            cur_body_start = idx
        }
        if depth <= 0 {
            depth = 0
            if active && prev_depth > 0 {
                try out.Push(FileFnBody(
                    name: cur_name,
                    full_name: cur_full,
                    owner: cur_owner,
                    sig_line: cur_sig_line,
                    sig: cur_sig,
                    body_start: cur_body_start,
                    body_end: idx,
                ))
                active = false
            }
            in_test = false
        }
    }
    return out
}

// FindRegisteredFaultFilter finds `<fn>` in `AddFaultFilter(<fn>)` inside `text`, or "" if absent.
FindRegisteredFaultFilter(text: str): str from text {
    var pos := 0
    for pos < text.Len() {
        end := LineEnd(text, pos)
        code := TrimSpace(StripLineComment(LineAt(text, pos, end)))
        pos = end + 1
        hit := FindCodeSub(code, "AddFaultFilter(", 0)
        if hit >= 0 {
            arg := TrimSpace(code[hit + 15..code.Len()])
            name := IdentStartingAt(arg, 0)
            if name.Len() > 0 {
                return name
            }
        }
    }
    return ""
}

// CheckFilterBudgetFile statically verifies the non-allocating, non-locking 8 KiB budget on fault filters and helpers.
CheckFilterBudgetFile(a: &Arena into findings, sf: &SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    if sf.is_test || sf.is_stub || sf.member != "oct_platform" || NormalizeModDir(sf.member, sf.mod_dir) != "fault" {
        return
    }
    filter_name := FindRegisteredFaultFilter(sf.text)
    if filter_name.Len() == 0 {
        return
    }
    lines := try SplitLines(a, sf.text)
    ls := lines.Items()
    fns := try CollectTopLevelFns(a, ls)
    fn_items := fns.Items()
    var root_idx := -1
    for i in 0..fn_items.Len() {
        if fn_items[i].full_name == filter_name || fn_items[i].name == filter_name {
            root_idx = i
            break
        }
    }
    if root_idx < 0 {
        msg := try a.Fmt("CS46: AddFaultFilter registers `{f}`, but no such function is defined in {p}", (f: filter_name, p: sf.rel_path))
        try AddFinding(a, findings, FilterBudgetRule, sf.rel_path, 1, msg)
        return
    }
    // Compute transitive in-file call closure from `root_idx`.
    reachable := try a.Slice[bool](fn_items.Len())
    for i in 0..fn_items.Len() {
        reachable[i] = false
    }
    reachable[root_idx] = true
    var changed := true
    for changed {
        changed = false
        for i in 0..fn_items.Len() {
            if !reachable[i] {
                continue
            }
            f := &fn_items[i]
            for li in f.body_start..f.body_end + 1 {
                code := TrimSpace(StripLineComment(ls[li]))
                if li == f.body_start {
                    lb := FindByteFrom(code, ByteLBrace, 0)
                    if lb < 0 {
                        continue
                    }
                }
                for j in 0..fn_items.Len() {
                    target := &fn_items[j]
                    called := (target.owner.Len() == 0 && FindCodeSub(code, try a.Fmt("{n}(", (n: target.name)), 0) >= 0) ||
                        (target.owner.Len() > 0 && (FindCodeSub(code, try a.Fmt(".{n}(", (n: target.name)), 0) >= 0 || FindCodeSub(code, try a.Fmt("{o}(", (o: target.owner)), 0) >= 0))
                    if called && !reachable[j] {
                        reachable[j] = true
                        changed = true
                    }
                }
            }
        }
    }
    // Audit every function reachable from the fault filter for forbidden locks, allocations, or blocking calls.
    for i in 0..fn_items.Len() {
        if !reachable[i] {
            continue
        }
        f := &fn_items[i]
        for li in f.body_start..f.body_end + 1 {
            code := TrimSpace(StripLineComment(ls[li]))
            if code.Len() == 0 {
                continue
            }
            for w in FilterForbiddenWords {
                if FindCodeWord(code, w, 0) >= 0 {
                    msg := try a.Fmt("CS46/A20: fault filter helper `{f}` references forbidden `{w}` (no locks/allocs/Io/panics in fault filter)", (f: f.full_name, w: w))
                    try AddFinding(a, findings, FilterBudgetRule, sf.rel_path, li + 1, msg)
                }
            }
            for sub in FilterForbiddenSubs {
                if FindCodeSub(code, sub, 0) >= 0 {
                    msg := try a.Fmt("CS46/A20: fault filter helper `{f}` uses forbidden `{s}` (no locks/allocs/blocking in fault filter)", (f: f.full_name, s: sub))
                    try AddFinding(a, findings, FilterBudgetRule, sf.rel_path, li + 1, msg)
                }
            }
        }
    }
}

// ParseLeadingInt parses a non-negative integer at the start of `s`, returning none when none is present.
ParseLeadingInt(s: str): ?i64 {
    bs := s.AsBytes()
    if bs.Len() == 0 || !IsDigit(bs[0]) {
        return none
    }
    var v: i64 = 0
    for i in 0..bs.Len() {
        if !IsDigit(bs[i]) {
            break
        }
        v = v * 10 + i64(bs[i] - ByteZero)
    }
    return some(v)
}

// CheckFilterBudgetJson validates `mk query allocs` and `mk query stack` JSON outputs for the registered fault filter.
CheckFilterBudgetJson(
    a: &Arena into findings,
    rel_path: str,
    filter_name: str,
    allocs_json: str into a,
    stack_json: str into a,
    findings: mut List[Finding],
): OutOfMemory!void {
    adoc := json.ParseDom(a, allocs_json) else {
        try AddFinding(a, findings, FilterBudgetRule, rel_path, 1, "CS46: failed to parse mk query allocs JSON for fault filter")
        return
    }
    afound := if fv := adoc.Get("found") {
        match fv {
            .Bool(b) { *b }
            _ { false }
        }
    } else { false }
    if !afound {
        msg := try a.Fmt("CS46: mk query allocs did not find fault filter `{f}`", (f: filter_name))
        try AddFinding(a, findings, FilterBudgetRule, rel_path, 1, msg)
    } else if ans := adoc.Get("answer") {
        var alloc_clean := false
        match ans {
            .Array(items) {
                arr := items.Items()
                if arr.Len() > 0 {
                    first := arr[0].Str() else { "" }
                    alloc_clean = HasPrefix(first, "none:")
                }
            }
            _ {}
        }
        if !alloc_clean {
            msg := try a.Fmt("CS46: mk query allocs reports allocation reachable from fault filter `{f}`", (f: filter_name))
            try AddFinding(a, findings, FilterBudgetRule, rel_path, 1, msg)
        }
    }

    sdoc := json.ParseDom(a, stack_json) else {
        try AddFinding(a, findings, FilterBudgetRule, rel_path, 1, "CS46: failed to parse mk query stack JSON for fault filter")
        return
    }
    sfound := if fv := sdoc.Get("found") {
        match fv {
            .Bool(b) { *b }
            _ { false }
        }
    } else { false }
    if !sfound {
        msg := try a.Fmt("CS46: mk query stack did not find fault filter `{f}`", (f: filter_name))
        try AddFinding(a, findings, FilterBudgetRule, rel_path, 1, msg)
        return
    }
    var bounded := false
    var over_budget := false
    if ans := sdoc.Get("answer") {
        match ans {
            .Array(items) {
                arr := items.Items()
                if arr.Len() > 0 {
                    first := arr[0].Str() else { "" }
                    bounded = HasPrefix(first, "bounded:")
                }
                for idx in 0..arr.Len() {
                    line := arr[idx].Str() else { continue }
                    bpos := FindSub(line, " bytes", 0)
                    if bpos > 0 {
                        var start := bpos
                        for start > 0 && IsDigit(line.AsBytes()[start - 1]) {
                            start -= 1
                        }
                        if n := ParseLeadingInt(line[start..bpos]) {
                            if n > FilterBudgetMaxStackBytes {
                                over_budget = true
                            }
                        }
                    }
                }
            }
            _ {}
        }
    }
    if !bounded {
        msg := try a.Fmt("CS46: mk query stack reports unbounded stack (recursion or indirect call) for fault filter `{f}`", (f: filter_name))
        try AddFinding(a, findings, FilterBudgetRule, rel_path, 1, msg)
    }
    if over_budget {
        msg := try a.Fmt("CS46: mk query stack exceeds 8 KiB stack budget for fault filter `{f}`", (f: filter_name))
        try AddFinding(a, findings, FilterBudgetRule, rel_path, 1, msg)
    }
}

// RunFaultFilterQuery runs `mk query <query> --root <root>/engine/platform fault.<fn> --json`.
RunFaultFilterQuery(
    a: &Arena into findings,
    io: Io,
    mk_exe: str,
    query: str,
    root: str,
    rel_path: str,
    filter_name: str,
    findings: mut List[Finding],
): OutOfMemory!?str from a {
    plat_dir := try JoinPath(a, root, "engine/platform")
    subject := try a.Fmt("fault.{f}", (f: filter_name))
    args := [mk_exe, "query", query, "--root", plat_dir, subject, "--json"]
    res := proc.Run(a, io, &args, b"", 4_194_304) else {
        msg := try a.Fmt("CS46: failed to run mk query {q} {s}", (q: query, s: subject))
        try AddFinding(a, findings, FilterBudgetRule, rel_path, 1, msg)
        return none
    }
    if res.code != 0 {
        msg := try a.Fmt("CS46: mk query {q} {s} exited with {c}", (q: query, s: subject, c: res.code))
        try AddFinding(a, findings, FilterBudgetRule, rel_path, 1, msg)
        return none
    }
    text := str.From(res.stdout) else {
        msg := try a.Fmt("CS46: mk query {q} {s} printed invalid UTF-8", (q: query, s: subject))
        try AddFinding(a, findings, FilterBudgetRule, rel_path, 1, msg)
        return none
    }
    return some(text)
}

// CheckFilterBudgetWorkspace runs `mk query allocs` and `mk query stack` on the fault filter registered in `oct_platform.fault`.
CheckFilterBudgetWorkspace(
    a: &Arena into findings,
    io: Io,
    root: str,
    mk_exe: str,
    files: []SourceFile,
    findings: mut List[Finding],
): OutOfMemory!void {
    for sf in files {
        if sf.is_test || sf.is_stub || sf.member != "oct_platform" || NormalizeModDir(sf.member, sf.mod_dir) != "fault" {
            continue
        }
        filter_name := FindRegisteredFaultFilter(sf.text)
        if filter_name.Len() == 0 {
            continue
        }
        allocs_json := try RunFaultFilterQuery(a, io, mk_exe, "allocs", root, sf.rel_path, filter_name, findings) else { continue }
        stack_json := try RunFaultFilterQuery(a, io, mk_exe, "stack", root, sf.rel_path, filter_name, findings) else { continue }
        try CheckFilterBudgetJson(a, sf.rel_path, filter_name, allocs_json, stack_json, findings)
    }
}

// ---- Rule 4: `glint-emitters` ----

// CheckGlintEmittersFile enforces macro-layer, register, defer, and bounds hygiene on `oct_jit.glint` and `oct_jit.glint_gen`.
CheckGlintEmittersFile(a: &Arena into findings, sf: &SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    if sf.is_test || sf.is_stub || sf.member != "oct_jit" {
        return
    }
    norm_mod := NormalizeModDir(sf.member, sf.mod_dir)
    if norm_mod != "glint" && norm_mod != "glint_gen" {
        return
    }
    code_all := try CodeOnly(a, sf.text)
    lines := try SplitLines(a, code_all)
    ls := lines.Items()
    // Module-level checks: no direct `masm_x64` import; in `glint`, no direct `rt.Generic*` calls.
    for idx in 0..ls.Len() {
        code := TrimSpace(ls[idx])
        if code.Len() == 0 {
            continue
        }
        if HasPrefix(code, "import ") && FindCodeWord(code, "masm_x64", 0) >= 0 {
            try AddFinding(a, findings, GlintEmittersRule, sf.rel_path, idx + 1, "J20: oct_jit.glint/glint_gen must emit via masm.Glint, never import masm_x64 directly")
        }
        if norm_mod == "glint" && FindCodeSub(code, "rt.Generic", 0) >= 0 {
            try AddFinding(a, findings, GlintEmittersRule, sf.rel_path, idx + 1, "J20: oct_jit.glint must not reference rt.Generic* directly; route via generated emitters or masm.Glint.CallGeneric")
        }
    }
    if norm_mod != "glint" {
        return
    }
    // Per-emitter hygiene checks on functions taking `mut masm.Glint`.
    fns := try CollectTopLevelFns(a, ls)
    for f in fns.Items() {
        if FindCodeSub(f.sig, "mut masm.Glint", 0) < 0 {
            continue
        }
        var has_defer := false
        var has_bind := false
        var saw_obj_guard := false
        var saw_kind_guard := false
        for li in f.body_start..f.body_end + 1 {
            line := TrimSpace(ls[li])
            if line.Len() == 0 {
                continue
            }
            for reg in GlintReservedRegs {
                if FindCodeSub(line, reg, 0) >= 0 {
                    msg := try a.Fmt("J20: Glint emitter `{f}` touches reserved VM/frame register `{r}` directly", (f: f.full_name, r: reg))
                    try AddFinding(a, findings, GlintEmittersRule, sf.rel_path, li + 1, msg)
                }
            }
            if FindCodeSub(line, ".Defer(", 0) >= 0 {
                has_defer = true
            }
            if FindCodeSub(line, ".Bind(", 0) >= 0 {
                has_bind = true
            }
            if FindCodeSub(line, "GuardObjectCagePtr(", 0) >= 0 {
                saw_obj_guard = true
            }
            if FindCodeSub(line, "GuardElements", 0) >= 0 || FindCodeSub(line, "GuardTyped", 0) >= 0 {
                saw_kind_guard = true
            }
            is_mem_op := FindCodeSub(line, ".LoadElement", 0) >= 0 ||
                FindCodeSub(line, ".StoreElement", 0) >= 0 ||
                FindCodeSub(line, ".LoadTypedArray(", 0) >= 0 ||
                FindCodeSub(line, ".StoreTypedArray(", 0) >= 0
            if is_mem_op && (!saw_obj_guard || !saw_kind_guard) {
                msg := try a.Fmt("J20: Glint emitter `{f}` emits element/typed-array memory op without prior object+kind/bounds guard", (f: f.full_name))
                try AddFinding(a, findings, GlintEmittersRule, sf.rel_path, li + 1, msg)
            }
        }
        if has_defer && !has_bind {
            msg := try a.Fmt("J20: Glint emitter `{f}` calls Defer() without matching Bind() for resume label", (f: f.full_name))
            try AddFinding(a, findings, GlintEmittersRule, sf.rel_path, f.sig_line, msg)
        }
    }
}

// ---- Rule 5: `fuzz-surfaces` ----

// DirHasNonHiddenFile returns true if directory `dir` exists and contains at least one non-hidden file.
DirHasNonHiddenFile(a: &Arena, io: Io, dir: str): OutOfMemory!bool {
    var d := fs.Dir.Open(io, dir) else { return false }
    defer d.Close()
    for {
        ent_opt := d.Next(a, io) else { return false }
        ent := ent_opt else { return false }
        name := ent.name.Str() else { continue }
        if !ent.is_dir && name.Len() > 0 && !HasPrefix(name, ".") {
            return true
        }
    }
}

// FindFuzzCallArg extracts `<fn>` from `testing.Fuzz(<fn>)` on a line, or "" if none.
FindFuzzCallArg(code: str): str from code {
    hit := FindCodeSub(code, "testing.Fuzz(", 0)
    if hit < 0 {
        return ""
    }
    rest := TrimSpace(code[hit + 13..code.Len()])
    return IdentStartingAt(rest, 0)
}

// CheckFuzzEntryFn audits a fuzz target entry function `fn_name` in `(member, norm_mod)` for G1 hygiene:
// must exist, take no `Io`/`System`, and call no host I/O (`fs.`/`net.`/`proc.`/`os.`) or unchecked `.Must(`.
CheckFuzzEntryFn(
    a: &Arena into findings,
    member: str,
    norm_mod: str,
    fn_name: str,
    call_file: str,
    call_line: int,
    files: []SourceFile,
    findings: mut List[Finding],
): OutOfMemory!void {
    for sf in files {
        if sf.member != member || NormalizeModDir(sf.member, sf.mod_dir) != norm_mod {
            continue
        }
        lines := try SplitLines(a, sf.text)
        ls := lines.Items()
        fns := try CollectTopLevelFns(a, ls)
        for f in fns.Items() {
            if f.name != fn_name && f.full_name != fn_name {
                continue
            }
            if FindCodeWord(f.sig, "Io", 0) >= 0 || FindCodeWord(f.sig, "System", 0) >= 0 {
                msg := try a.Fmt("CS50/G1: fuzz entry `{f}` must not take Io or System", (f: fn_name))
                try AddFinding(a, findings, FuzzSurfacesRule, sf.rel_path, f.sig_line, msg)
            }
            for li in f.body_start..f.body_end + 1 {
                code := TrimSpace(StripLineComment(ls[li]))
                if code.Len() == 0 {
                    continue
                }
                if FindCodeWord(code, "Io", 0) >= 0 {
                    msg := try a.Fmt("CS50/G1: fuzz entry `{f}` references Io", (f: fn_name))
                    try AddFinding(a, findings, FuzzSurfacesRule, sf.rel_path, li + 1, msg)
                }
                for sub in FuzzForbiddenSubs {
                    if FindCodeSub(code, sub, 0) >= 0 {
                        msg := try a.Fmt("CS50/G1: fuzz entry `{f}` uses forbidden `{s}` (no host I/O or unchecked `.Must()`)", (f: fn_name, s: sub))
                        try AddFinding(a, findings, FuzzSurfacesRule, sf.rel_path, li + 1, msg)
                    }
                }
            }
            return
        }
    }
    msg := try a.Fmt("CS50/G1: testing.Fuzz({f}) names no function `{f}` in module {m}.{d}", (f: fn_name, m: member, d: norm_mod))
    try AddFinding(a, findings, FuzzSurfacesRule, call_file, call_line, msg)
}

// CheckFuzzTargetsText checks every `active` target row in `tools/fuzz/targets.txt` against `files` and disk corpora.
CheckFuzzTargetsText(
    a: &Arena into findings,
    io: Io,
    root: str,
    targets_text: str,
    files: []SourceFile,
    findings: mut List[Finding],
): OutOfMemory!void {
    lines := try SplitLines(a, targets_text)
    var ln := 0
    for raw in lines.Items() {
        ln += 1
        line := TrimSpace(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        // Split 9 pipe-delimited columns: target | member_dir | module | fuzz_fn | test_name | corpus_dir | milestone | task | status
        var cols: [9]str = [""; 9]
        var col := 0
        var start := 0
        for col < 8 {
            p := FindByteFrom(line, BytePipe, start)
            if p < 0 {
                break
            }
            cols[col] = TrimSpace(line[start..p])
            start = p + 1
            col += 1
        }
        if col < 8 {
            continue
        }
        cols[8] = TrimSpace(line[start..line.Len()])
        if cols[8] != "active" {
            continue
        }
        target := cols[0]
        member_dir := cols[1]
        mod_dir := cols[2]
        fuzz_fn := cols[3]
        test_name := cols[4]
        corpus_dir := cols[5]
        want_call := try a.Fmt("testing.Fuzz({f})", (f: fuzz_fn))
        want_test := try a.Fmt("test \"{t}\"", (t: test_name))
        var has_fuzz_test := false
        for sf in files {
            if sf.member_dir == member_dir && NormalizeModDir(sf.member, sf.mod_dir) == mod_dir && sf.is_test {
                if Contains(sf.text, want_call) && Contains(sf.text, want_test) {
                    has_fuzz_test = true
                    break
                }
            }
        }
        if !has_fuzz_test {
            msg := try a.Fmt("CS50/G1: active fuzz target `{t}` lacks `test \"{tn}\" {{ testing.Fuzz({f}) }}` in {md}/{mod}/tests_*.mk", (t: target, tn: test_name, f: fuzz_fn, md: member_dir, mod: mod_dir))
            try AddFinding(a, findings, FuzzSurfacesRule, "tools/fuzz/targets.txt", ln, msg)
        }
        full_corpus := try JoinPath(a, root, corpus_dir)
        if !(try DirHasNonHiddenFile(a, io, full_corpus)) {
            msg := try a.Fmt("CS50/G1: active fuzz target `{t}` corpus `{c}` is missing or empty", (t: target, c: corpus_dir))
            try AddFinding(a, findings, FuzzSurfacesRule, "tools/fuzz/targets.txt", ln, msg)
        }
    }
}

// CheckFuzzSurfacesWorkspace verifies active fuzz targets, corpora, and `Io`/`.Must`-free entry points.
CheckFuzzSurfacesWorkspace(
    a: &Arena into findings,
    io: Io,
    root: str,
    files: []SourceFile,
    findings: mut List[Finding],
): OutOfMemory!void {
    targets_text := try ReadRootText(a, io, root, "tools/fuzz/targets.txt")
    if targets_text.Len() > 0 {
        try CheckFuzzTargetsText(a, io, root, targets_text, files, findings)
    }
    var checked := Set[str].New(a)
    for sf in files {
        if sf.is_stub || !Contains(sf.text, "testing.Fuzz(") {
            continue
        }
        norm_mod := NormalizeModDir(sf.member, sf.mod_dir)
        var pos := 0
        var ln := 0
        for pos < sf.text.Len() {
            end := LineEnd(sf.text, pos)
            code := TrimSpace(StripLineComment(LineAt(sf.text, pos, end)))
            pos = end + 1
            ln += 1
            fn_name := FindFuzzCallArg(code)
            if fn_name.Len() == 0 {
                continue
            }
            key := try a.Fmt("{m}.{d}.{f}", (m: sf.member, d: norm_mod, f: fn_name))
            if !checked.Has(&key) {
                _ = try checked.Add(key)
                try CheckFuzzEntryFn(a, sf.member, norm_mod, fn_name, sf.rel_path, ln, files, findings)
            }
        }
    }
}
