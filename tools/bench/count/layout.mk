// Why: Measures the code-layout footprint of a hot interpreter fast path and checks whether slow-path helpers remain out of line.
// What: `PathLayout`, `SymbolUse`, `WalkPath`, `ParsePdbPublic`, `CountCallsTo`, `FormatLayout`, and `Layout`.
// How: Runs BFS from `entry` to a dispatch jump (or loop `head` when non-zero) over disassembled instructions, computing instruction count, touched byte span, taken branches, and PDB public call sites.

import std.math

/// The fast path from one entry and how it is laid out.
export struct PathLayout {
    /// Instructions on the path, the dispatch jump included; 0 when no call-free path reaches a dispatch.
    export insns: int
    /// Bytes from the lowest instruction on the path to the end of the highest: the code the path touches.
    export span_bytes: u64
    /// Branches the path follows rather than falls through (unconditional jumps and taken conditional ones),
    /// the dispatch jump excluded.
    export taken: int
}

/// One slow-path function asked about by name: whether the image has it as a function (out of line) and the
/// calls to it in the range. A name the image lacks was inlined (or is dead).
export struct SymbolUse {
    export name: str
    export present: bool
    export calls: int
}

// The size of instruction `i`: to the next one, or to `stop` for the last.
InsnSize(insns: []Insn, i: int, stop: u64): u64 {
    next := if i + 1 < insns.Len() { insns[i + 1].addr } else { stop }
    return next -% insns[i].addr
}

// The successors of instruction `u` on a call-free path: (fall-through index, taken index), -1 for none.
Successors(insns: []Insn, u: int): (fall: int, jump: int) {
    insn := &insns[u]
    m := insn.mnemonic
    if IsCall(m) || IsRet(m) || IsTrap(m) {
        return (fall: -1, jump: -1)
    }
    var jump := -1
    if IsUncondJmp(m) || IsCondJmp(m) {
        if tgt := ParseBranchTarget(insn.operands) {
            jump = FindInsnIndex(insns, tgt)
        }
    }
    if IsUncondJmp(m) {
        return (fall: -1, jump: jump)
    }
    fall := if u + 1 < insns.Len() { u + 1 } else { -1 }
    return (fall: fall, jump: jump)
}

/// WalkPath finds the shortest call-free path from the instruction at `entry` to a dispatch (a T handler's indirect
/// jump or a jump leaving `[start, stop)`; or, when `head` is not 0, the instruction at `head`, an S arm's return
/// to its loop, not counted) and lays it out. O(n^2) in the range's instructions (FindInsnIndex per branch), fine
/// for one handler or one loop.
export WalkPath(a: &Arena, insns: []Insn, entry: u64, head: u64, start: u64, stop: u64): OutOfMemory!PathLayout {
    none_found := PathLayout(insns: 0, span_bytes: 0, taken: 0)
    n := insns.Len()
    first := FindInsnIndex(insns, entry)
    if first < 0 {
        return none_found
    }
    var prev := try a.Slice[int](n)
    var q := try a.Slice[int](n)
    for i in 0..n {
        prev[i] = -2
    }
    prev[first] = -1
    q[0] = first
    var qh := 0
    var qt := 1
    var last := -1
    for qh < qt {
        u := q[qh]
        qh += 1
        if head != 0 && insns[u].addr == head && u != first {
            last = prev[u]
            break
        }
        if head == 0 && IsDispatchJump(&insns[u], start, stop) {
            last = u
            break
        }
        s := Successors(insns, u)
        for v in [s.fall, s.jump] {
            if v >= 0 && prev[v] == -2 {
                prev[v] = u
                q[qt] = v
                qt += 1
            }
        }
    }
    if last < 0 {
        return none_found
    }
    return PathOf(insns, prev[..], last, stop)
}

// The layout of the path ending at `last`, walked back through `prev`.
PathOf(insns: []Insn, prev: []int, last: int, stop: u64): PathLayout {
    var count := 0
    var taken := 0
    var lo := insns[last].addr
    var hi := insns[last].addr +% InsnSize(insns, last, stop)
    var v := last
    for v >= 0 {
        count += 1
        lo = math.Min(lo, insns[v].addr)
        hi = math.Max(hi, insns[v].addr +% InsnSize(insns, v, stop))
        u := prev[v]
        // A branch is taken when the path follows its jump rather than its fall-through.
        if u >= 0 {
            s := Successors(insns, u)
            if v == s.jump && v != s.fall {
                taken += 1
            }
        }
        v = u
    }
    return PathLayout(insns: count, span_bytes: hi -% lo, taken: taken)
}

/// ParsePdbPublic finds the function public `name` in `llvm-pdbutil dump -publics` text (`` `name` `` then
/// `flags = function, addr = <seg>:<off>`, decimal); its segment and offset.
export ParsePdbPublic(a: &Arena, text: str, name: str): OutOfMemory!?(seg: u64, off: u64) {
    want := try a.Fmt("`{n}`", (n: name))
    lines := try SplitLines(a, text)
    ls := lines.Items()
    for i in 0..ls.Len() - 1 {
        if !HasSuffix(TrimSpace(ls[i]), want) {
            continue
        }
        info := ls[i + 1]
        apos := FindSub(info, "addr = ", 0)
        if apos < 0 || !Contains(info, "function") {
            continue
        }
        part := TrimSpace(info[apos + 7..info.Len()])
        colon := FindSub(part, ":", 0)
        if colon <= 0 {
            continue
        }
        seg := ParseDecU64(part[0..colon]) else { continue }
        off := ParseDecU64(part[colon + 1..part.Len()]) else { continue }
        return some((seg: seg, off: off))
    }
    return none
}

/// CountCallsTo counts the direct calls in `insns` whose target is `addr`.
export CountCallsTo(insns: []Insn, addr: u64): int {
    var calls := 0
    for i in 0..insns.Len() {
        if IsCall(insns[i].mnemonic) {
            if tgt := ParseBranchTarget(insns[i].operands) {
                if tgt == addr {
                    calls += 1
                }
            }
        }
    }
    return calls
}

/// FormatLayout renders a path's layout and the symbols' uses as `oct_bench layout` prints them.
export FormatLayout(a: &Arena, entry: u64, p: &PathLayout, uses: []SymbolUse): OutOfMemory!str from a {
    e_hex := try FormatHexU64(a, entry)
    var out := try a.Fmt("entry: {e}\nfast_path_insns: {n}\nfast_path_span_bytes: {s}\ntaken_branches: {t}\n", (e: e_hex, n: p.insns, s: p.span_bytes, t: p.taken))
    for u in uses {
        state := if u.present { "out of line" } else { "inlined or absent" }
        out = try a.Fmt("{prev}symbol {n}: {st}, {c} calls in range\n", (prev: out, n: u.name, st: state, c: u.calls))
    }
    return out
}

/// Layout disassembles `[start, stop)` of `exe_path`, walks the fast path from `entry` (`head` as WalkPath says),
/// and resolves each of `syms` in the PDB's publics; the report text, or none when a tool fails.
export Layout(a: &Arena, sys: &System, exe_path: str, pdb_path: str, start: u64, stop: u64, entry: u64, head: u64, syms: []str): OutOfMemory!?str from a {
    s_flag := try a.Fmt("--start-address={h}", (h: try FormatHexU64(a, start)))
    e_flag := try a.Fmt("--stop-address={h}", (h: try FormatHexU64(a, stop)))
    d_args := ["-d", s_flag, e_flag, exe_path]
    disasm := (try RunLlvmTool(a, sys, "llvm-objdump", d_args[..])) else { return none }
    insns := try ParseObjdumpDisasm(a, disasm)
    path := try WalkPath(a, insns.Items(), entry, head, start, stop)
    var uses := List[SymbolUse].New(a)
    if syms.Len() > 0 {
        p_args := ["-p", exe_path]
        p_out := (try RunLlvmTool(a, sys, "llvm-objdump", p_args[..])) else { return none }
        base := (try ParseImageBase(a, p_out)) else { return none }
        pub_args := ["dump", "-publics", pdb_path]
        pubs := (try RunLlvmTool(a, sys, "llvm-pdbutil", pub_args[..])) else { return none }
        sec_args := ["dump", "-section-headers", pdb_path]
        secs := (try RunLlvmTool(a, sys, "llvm-pdbutil", sec_args[..])) else { return none }
        for name in syms {
            var use := SymbolUse(name: try DupStr(a, name), present: false, calls: 0)
            if at := try ParsePdbPublic(a, pubs, name) {
                if va := try ParseSectionVA(a, secs, at.seg) {
                    use.present = true
                    use.calls = CountCallsTo(insns.Items(), base +% va +% at.off)
                }
            }
            try uses.Push(use)
        }
    }
    return some(try FormatLayout(a, entry, &path, uses.Items()))
}
