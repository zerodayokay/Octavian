// What analysis records for the search (13 9.2): a leading `^`, the literal prefix every match starts with, and a
// byte every match contains. Each is read off the tree's mandatory spine: sequences, groups without modifiers, and
// quantifiers with min >= 1. Both engines use them.

import oct_front.prism.regexp

/// The longest prefix recorded, in bytes: enough to skip quickly, short enough to compare cheaply.
const MaxPrefix: int = 64

Analyze(a: &Arena, t: &Tree, root: u32, flags: regexp.RegexFlags): OutOfMemory!Analysis from a {
    var units := List[u32].New(a)
    if !flags.ignore_case {
        _ = try PrefixUnits(t, root, mut units)
    }
    return Analysis(
        anchored_start: !flags.multiline && BeginsAnchored(t, root),
        prefix: try EncodePrefix(a, units.Items(), flags.IsUnicode()),
        required: Required(t, root, flags.ignore_case),
    )
}

/// True when every match of node `i` starts with `^` (without `m`, so at unit 0).
BeginsAnchored(t: &Tree, i: u32): bool {
    n := t.nodes[Cast[int](i)]
    return match n.kind {
        .AnchorStart { true }
        .Sequence { n.aux_b > 0 && BeginsAnchored(t, t.Child(n, 0)) }
        .Disjunction { AllAnchored(t, n) }
        .CaptureGroup { BeginsAnchored(t, n.aux_a) }
        .NonCaptureGroup { !IsModifierGroup(n) && BeginsAnchored(t, n.val) }
        _ { false }
    }
}

AllAnchored(t: &Tree, n: regexp.RegNode): bool {
    for k in 0..n.aux_b {
        if !BeginsAnchored(t, t.Child(n, k)) {
            return false
        }
    }
    return true
}

/// Appends the literal units every match of node `i` starts with; true when the whole node is literal, so what
/// follows it extends the prefix.
PrefixUnits(t: &Tree, i: u32, out: mut List[u32]): OutOfMemory!bool {
    if out.Len() >= MaxPrefix {
        return false
    }
    n := t.nodes[Cast[int](i)]
    match n.kind {
        .Literal {
            try out.Push(n.val)
            return true
        }
        .Sequence {
            for k in 0..n.aux_b {
                if !try PrefixUnits(t, t.Child(n, k), out) {
                    return false
                }
            }
            return true
        }
        .CaptureGroup {
            return try PrefixUnits(t, n.aux_a, out)
        }
        .NonCaptureGroup {
            return !IsModifierGroup(n) && try PrefixUnits(t, n.val, out)
        }
        _ {
            return false
        }
    }
}

/// The prefix units as WTF-8 bytes, up to the first unit that is not a whole code point: a lone surrogate unit can
/// match half of a pair, which no byte search finds. Without `u` a pair's two units join into its code point.
EncodePrefix(a: &Arena, units: []u32, unicode: bool): OutOfMemory![]u8 from a {
    var out := List[u8].New(a)
    var k := 0
    for k < units.Len() && out.Len() < MaxPrefix {
        var cp := units[k]
        k += 1
        if !unicode && cp >= 0xD800 && cp <= 0xDBFF && k < units.Len() && units[k] >= 0xDC00 && units[k] <= 0xDFFF {
            cp = 0x10000 + ((cp - 0xD800) << 10) + (units[k] - 0xDC00)
            k += 1
        } else if cp >= 0xD800 && cp <= 0xDFFF {
            break
        }
        try PushUtf8(mut out, cp)
    }
    return out.Done()[..]
}

PushUtf8(out: mut List[u8], cp: u32): OutOfMemory!void {
    if cp < 0x80 {
        try out.Push(Trunc[u8](cp))
    } else if cp < 0x800 {
        try out.Push(Trunc[u8](0xC0 | (cp >> 6)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else if cp < 0x10000 {
        try out.Push(Trunc[u8](0xE0 | (cp >> 12)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else {
        try out.Push(Trunc[u8](0xF0 | (cp >> 18)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 12) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    }
}

/// Ranks ASCII bytes by inverse frequency in typical JS/text subjects so `Required` picks the most selective
/// mandatory-spine literal (e.g. `@` beats `.` in email patterns, while `/` ties `:` so the rightmost `/` wins in URLs).
ByteRarity(b: u8): u8 {
    // Whitespace and very common English letters.
    if b == 0x20 || b == 0x65 || b == 0x74 || b == 0x61 || b == 0x6F || b == 0x69 || b == 0x6E || b == 0x73 || b == 0x72 {
        return 1
    }
    // Remaining lowercase letters.
    if b >= 0x61 && b <= 0x7A {
        return 2
    }
    // Digits and uppercase letters.
    if (b >= 0x30 && b <= 0x39) || (b >= 0x41 && b <= 0x5A) {
        return 3
    }
    // Common path/separator punctuation (`.`, `-`, `_`, `,`).
    if b == 0x2E || b == 0x2D || b == 0x5F || b == 0x2C {
        return 4
    }
    // Structured punctuation (`/`, `:`, `;`, `?`, `=`, `&`, `+`, , `[`, `]`, `"`, `'`).
    if b == 0x2F || b == 0x3A || b == 0x3B || b == 0x3F || b == 0x3D || b == 0x26 || b == 0x2B ||
        b == 0x28 || b == 0x29 || b == 0x5B || b == 0x5D || b == 0x22 || b == 0x27 {
        return 5
    }
    // Rare symbols (`@`, `#`, `$`, `%`, `^`, `*`, `~`, ` , `{`, `}`, `|`, `\`, `<`, `>`, `!`, control chars).
    return 6
}

/// An ASCII byte every match of node `i` contains, picking the rarest byte on its mandatory spine (ties broken in favor
/// of the rightmost literal so failing searches are decided quickly), or none. With `icase` letters are skipped.
Required(t: &Tree, i: u32, icase: bool): ?u8 {
    n := t.nodes[Cast[int](i)]
    return match n.kind {
        .Literal { if n.val < 0x80 && !(icase && IsAsciiLetter(n.val)) { some(Trunc[u8](n.val)) } else { none } }
        .Sequence { BestRequired(t, n, icase) }
        .CaptureGroup { Required(t, n.aux_a, icase) }
        .NonCaptureGroup { if IsModifierGroup(n) { none } else { Required(t, n.val, icase) } }
        .Quantifier { if n.aux_a > 0 { Required(t, n.val, icase) } else { none } }
        _ { none }
    }
}

BestRequired(t: &Tree, n: regexp.RegNode, icase: bool): ?u8 {
    var best: ?u8 = none
    var best_rank: u8 = 0
    var k := n.aux_b
    for k > 0 {
        k -= 1
        if b := Required(t, t.Child(n, k), icase) {
            r := ByteRarity(b)
            if r > best_rank {
                best = some(b)
                best_rank = r
                if r == 6 {
                    return best
                }
            }
        }
    }
    return best
}

/// Computes the required mandatory-spine ASCII byte directly from parsed pattern `p` without compiling bytecode.
export RequiredByte(p: &regexp.ParsedPattern): ?u8 {
    t := Tree(nodes: p.nodes, children: p.children)
    return Required(&t, p.root, p.flags.ignore_case)
}

IsAsciiLetter(c: u32): bool {
    return (c | 0x20) >= 0x61 && (c | 0x20) <= 0x7A
}

/// Kind of bytecode-derived SIMD/bitmap prefilter extracted for `jit/rx` .
export enum PrefilterKind: u8 {
    /// No specialized prefilter beyond `Program.analysis` (`anchored_start` / `prefix` / `required`).
    None
    /// `<pure-ASCII char-class>{min,} <ASCII anchor_byte>` (e.g. email local-part + `@`):
    /// SIMD-scan for `anchor_byte`, then reverse-scan the leading class bitmap to jump to the exact earliest start.
    AnchorLeadClass
    /// `<bounded pure-ASCII prefix DAG [min_before..max_before]> <ASCII literal>` (e.g. `(?:https?|ftp)://`):
    /// SIMD-scan for `lit[rare_off]`, verify `lit`, and jump straight to `[pos - max_before .. pos - min_before]`
    /// filtered by `first_ascii`.
    AnchorLit
    /// Non-empty pure-ASCII first-byte bitmap (`ascii_lo`, `ascii_hi`) when `prefix` is empty.
    FirstAscii
}

/// Bytecode-derived prefilter plan for `jit/rx` (computed without altering `struct Analysis`).
export struct PrefilterPlan {
    export kind: PrefilterKind
    /// Leading class 128-bit ASCII bitmap (`AnchorLeadClass`) or first-byte ASCII bitmap (`AnchorLit` / `FirstAscii`).
    export ascii_lo: u64
    export ascii_hi: u64
    /// True when `(ascii_lo, ascii_hi)` is a sound pure-ASCII first-byte filter (`AnchorLit` / `FirstAscii`).
    export has_first_ascii: bool
    /// Single ASCII anchor byte for `AnchorLeadClass`.
    export anchor_byte: u8
    /// Minimum leading repetitions (`AnchorLeadClass`) or minimum prefix bytes before `lit` (`AnchorLit`).
    export min_before: u32
    /// Maximum prefix bytes before `lit` (`AnchorLit`, `>= min_before`, `<= 64`).
    export max_before: u32
    /// Offset and byte length of `AnchorLit` literal in `Program.bytes`.
    export lit_start: u32
    export lit_len: u32
    /// Offset within `lit` of the rarest byte to SIMD-scan for (`0 <= rare_off < lit_len`).
    export rare_off: u32
    /// True for `AnchorLeadClass` when failing at the back-scanned start guarantees no later start before `anchor_pos`
    /// can match using this anchor (no `OpBackref`, no `OpLook`, unbounded class, `anchor_byte` disjoint from class).
    export skip_on_fail: bool
    /// True when `jit/rx` can skip forward rescanning of the leading prefix/anchor and jump straight to `anchor_after_pc` .
    export direct_jump: bool
    /// Target VM PC after the verified anchor (`direct_jump == true`).
    export anchor_after_pc: u32
    /// Number of anchor bytes already consumed past `anchor_pos` for `AnchorLeadClass` (`1` for `OpChar`/1-byte `OpString`, `0` for multi-byte `OpString`).
    export anchor_advance: u32
    /// Capture slots written at match-start (`start_byte << 1`) before the anchor (`pre_saves[0..pre_save_count]`).
    export pre_saves: [4]u32
    export pre_save_count: u8
    /// Capture slots written at `anchor_pos << 1` after the leading class (`AnchorLeadClass`, `post_saves[0..post_save_count]`).
    export post_saves: [4]u32
    export post_save_count: u8
    /// Deduplicated pure-ASCII prefix literal branches for `AnchorLit` direct jump, sorted descending by length (`alt_count <= 4`).
    export alt_bytes: [4][16]u8
    export alt_lens: [4]u8
    export alt_count: u8
}

EmptyPrefilterPlan(): PrefilterPlan {
    return PrefilterPlan(
        kind: PrefilterKind.None,
        ascii_lo: 0,
        ascii_hi: 0,
        has_first_ascii: false,
        anchor_byte: 0,
        min_before: 0,
        max_before: 0,
        lit_start: 0,
        lit_len: 0,
        rare_off: 0,
        skip_on_fail: false,
        direct_jump: false,
        anchor_after_pc: 0,
        anchor_advance: 0,
        pre_saves: [0; 4],
        pre_save_count: 0,
        post_saves: [0; 4],
        post_save_count: 0,
        alt_bytes: [[0; 16]; 4],
        alt_lens: [0; 4],
        alt_count: 0,
    )
}

/// Walks pure `OpSave`/`OpJmp` hops from `pc0` up to 8 steps until landing on `target_pc`, recording up to 4 save slots.
CollectSavePath(p: &Program, pc0: u32, target_pc: u32, saves: mut []u32): (count: u8, ok: bool) {
    n := p.insts.Len()
    var pc := pc0
    var cnt: u8 = 0
    for _ in 0..9 {
        if pc == target_pc {
            return (count: cnt, ok: true)
        }
        if Cast[int](pc) >= n {
            return (count: 0, ok: false)
        }
        ins := p.insts[Cast[int](pc)]
        if ins.op == OpSave {
            if int(cnt) >= saves.Len() {
                return (count: 0, ok: false)
            }
            saves[int(cnt)] = ins.x
            cnt +%= 1
            pc = ins.y
            continue
        }
        if ins.op == OpJmp {
            pc = ins.x
            continue
        }
        return (count: 0, ok: false)
    }
    return (count: 0, ok: false)
}

/// Follows `OpSave` and `OpJmp` hops from `pc0` up to 8 steps, returning the landing instruction index or `none`.
SkipMetaOps(p: &Program, pc0: u32): ?u32 {
    n := p.insts.Len()
    var pc := pc0
    for _ in 0..8 {
        if Cast[int](pc) >= n {
            return none
        }
        ins := p.insts[Cast[int](pc)]
        if ins.op == OpSave {
            pc = ins.y
            continue
        }
        if ins.op == OpJmp {
            pc = ins.x
            continue
        }
        return some(pc)
    }
    return none
}

/// Checks if slice `p.bytes[start .. start + len]` is non-empty and pure ASCII (`< 0x80`).
IsPureAsciiLit(p: &Program, start: u32, len: u32): bool {
    if len == 0 || len > 32 {
        return false
    }
    s := Cast[int](start)
    e := s + Cast[int](len)
    if s < 0 || e > p.bytes.Len() {
        return false
    }
    for i in s..e {
        if p.bytes[i] >= 0x80 {
            return false
        }
    }
    return true
}

/// Picks the offset within pure-ASCII literal `lit` of its rarest byte (ties prefer leftmost, e.g. `:` in `"://"`).
PickRarestLitOff(lit: []u8): u32 {
    var best_off: u32 = 0
    var best_rank: u8 = 0
    for i in 0..lit.Len() {
        r := ByteRarity(lit[i])
        if r > best_rank {
            best_rank = r
            best_off = Trunc[u32](Cast[u64](i))
            if r == 6 {
                return best_off
            }
        }
    }
    return best_off
}

/// Attempts to extract `PrefilterKind.AnchorLeadClass` from `p` (e.g. `([a-zA-Z0-9._%+-]+)@...`).
TryAnchorLeadClass(p: &Program): ?PrefilterPlan {
    star_pc := SkipMetaOps(p, p.start) else { return none }
    ins := p.insts[Cast[int](star_pc)]
    if ins.op != OpStar {
        return none
    }
    info := Cast[int](ins.x)
    if info < 0 || info + 5 > p.pool.Len() {
        return none
    }
    if p.pool[info + 0] != u32(OpSet) {
        return none
    }
    set_idx := p.pool[info + 1]
    min_cnt := p.pool[info + 2]
    unbounded := p.pool[info + 4]
    if min_cnt == 0 || min_cnt > 64 || unbounded == 0 || Cast[int](set_idx) >= p.sets.Len() {
        return none
    }
    st := p.sets[Cast[int](set_idx)]
    // Pure ASCII class only so backwards byte scanning never crosses a multi-byte UTF-8 sequence.
    if st.len != 0 || (st.ascii_lo == 0 && st.ascii_hi == 0) {
        return none
    }
    next_pc := SkipMetaOps(p, ins.y) else { return none }
    nins := p.insts[Cast[int](next_pc)]
    var anchor: u8 = 0
    var anchor_after: u32 = next_pc
    var anchor_adv: u32 = 0
    if nins.op == OpChar && nins.x < 128 {
        anchor = Trunc[u8](nins.x)
        anchor_after = nins.y
        anchor_adv = 1
    } else if nins.op == OpString && nins.z > 0 && Cast[int](nins.x) < p.bytes.Len() && p.bytes[Cast[int](nins.x)] < 128 {
        anchor = p.bytes[Cast[int](nins.x)]
        if nins.z == 1 {
            anchor_after = nins.y
            anchor_adv = 1
        }
    } else {
        return none
    }
    if p.InSet(set_idx, u32(anchor)) {
        return none
    }
    var has_backref_or_look := false
    for pi in p.insts {
        if pi.op == OpBackref || pi.op == OpLook || pi.op == OpLookEnd {
            has_backref_or_look = true
            break
        }
    }
    var pre_saves: [4]u32 = [0; 4]
    var post_saves: [4]u32 = [0; 4]
    pre_r := CollectSavePath(p, p.start, star_pc, mut pre_saves[..])
    post_r := CollectSavePath(p, ins.y, next_pc, mut post_saves[..])
    can_direct := pre_r.ok && post_r.ok && Cast[int](anchor_after) < p.insts.Len()
    var plan := EmptyPrefilterPlan()
    plan.kind = PrefilterKind.AnchorLeadClass
    plan.ascii_lo = st.ascii_lo
    plan.ascii_hi = st.ascii_hi
    plan.has_first_ascii = true
    plan.anchor_byte = anchor
    plan.min_before = min_cnt
    plan.skip_on_fail = !has_backref_or_look
    if can_direct {
        plan.direct_jump = true
        plan.anchor_after_pc = anchor_after
        plan.anchor_advance = anchor_adv
        plan.pre_saves = pre_saves
        plan.pre_save_count = pre_r.count
        plan.post_saves = post_saves
        plan.post_save_count = post_r.count
    }
    return some(plan)
}

/// Computes a sound pure-ASCII first-byte bitmap over all paths from `p.start` (bounded DFS, zero alloc).
/// Returns `(lo, hi, ok)` where `ok == true` iff every match MUST begin with an ASCII byte in `(lo, hi)`.
ComputeFirstAscii(p: &Program): (lo: u64, hi: u64, ok: bool) {
    n := p.insts.Len()
    var stack: [32]u32 = [0; 32]
    var visited: [32]u32 = [0; 32]
    var vlen := 0
    var top := 1
    stack[0] = p.start
    var lo: u64 = 0
    var hi: u64 = 0
    var steps := 0
    for top > 0 {
        if steps >= 64 {
            return (lo: 0, hi: 0, ok: false)
        }
        steps += 1
        top -= 1
        pc := stack[top]
        if Cast[int](pc) >= n {
            return (lo: 0, hi: 0, ok: false)
        }
        var seen := false
        for i in 0..vlen {
            if visited[i] == pc {
                seen = true
                break
            }
        }
        if seen {
            continue
        }
        if vlen < 32 {
            visited[vlen] = pc
            vlen += 1
        }
        ins := p.insts[Cast[int](pc)]
        if ins.op == OpSave || ins.op == OpReset || ins.op == OpCntInit || ins.op == OpMark || ins.op == OpAssert {
            if top >= 32 {
                return (lo: 0, hi: 0, ok: false)
            }
            stack[top] = ins.y
            top += 1
        } else if ins.op == OpJmp {
            if top >= 32 {
                return (lo: 0, hi: 0, ok: false)
            }
            stack[top] = ins.x
            top += 1
        } else if ins.op == OpSplit {
            if top + 2 > 32 {
                return (lo: 0, hi: 0, ok: false)
            }
            stack[top] = ins.y
            stack[top + 1] = ins.x
            top += 2
        } else if ins.op == OpChar {
            if ins.x >= 128 {
                return (lo: 0, hi: 0, ok: false)
            }
            if ins.x < 64 {
                lo = lo | (u64(1) << u64(ins.x))
            } else {
                hi = hi | (u64(1) << u64(ins.x - 64))
            }
        } else if ins.op == OpString {
            if ins.z == 0 || Cast[int](ins.x) >= p.bytes.Len() {
                return (lo: 0, hi: 0, ok: false)
            }
            b0 := p.bytes[Cast[int](ins.x)]
            if b0 >= 0x80 {
                return (lo: 0, hi: 0, ok: false)
            }
            if b0 < 64 {
                lo = lo | (u64(1) << u64(b0))
            } else {
                hi = hi | (u64(1) << u64(b0 - 64))
            }
        } else if ins.op == OpSet {
            if Cast[int](ins.x) >= p.sets.Len() {
                return (lo: 0, hi: 0, ok: false)
            }
            st := p.sets[Cast[int](ins.x)]
            if st.len != 0 {
                return (lo: 0, hi: 0, ok: false)
            }
            lo = lo | st.ascii_lo
            hi = hi | st.ascii_hi
        } else if ins.op == OpStar {
            info := Cast[int](ins.x)
            if info < 0 || info + 5 > p.pool.Len() {
                return (lo: 0, hi: 0, ok: false)
            }
            sop := p.pool[info + 0]
            val := p.pool[info + 1]
            min_cnt := p.pool[info + 2]
            if sop == u32(OpChar) {
                if val >= 128 {
                    return (lo: 0, hi: 0, ok: false)
                }
                if val < 64 {
                    lo = lo | (u64(1) << u64(val))
                } else {
                    hi = hi | (u64(1) << u64(val - 64))
                }
            } else if sop == u32(OpSet) {
                if Cast[int](val) >= p.sets.Len() {
                    return (lo: 0, hi: 0, ok: false)
                }
                st := p.sets[Cast[int](val)]
                if st.len != 0 {
                    return (lo: 0, hi: 0, ok: false)
                }
                lo = lo | st.ascii_lo
                hi = hi | st.ascii_hi
            } else {
                return (lo: 0, hi: 0, ok: false)
            }
            if min_cnt == 0 {
                if top >= 32 {
                    return (lo: 0, hi: 0, ok: false)
                }
                stack[top] = ins.y
                top += 1
            }
        } else if ins.op == OpFail {
            // Dead branch does not add characters.
        } else {
            return (lo: 0, hi: 0, ok: false)
        }
    }
    // Reject empty or full-ASCII (128 bits all set gives zero filtering value).
    full := lo == 0xFFFF_FFFF_FFFF_FFFF && hi == 0xFFFF_FFFF_FFFF_FFFF
    if (lo == 0 && hi == 0) || full {
        return (lo: 0, hi: 0, ok: false)
    }
    return (lo: lo, hi: hi, ok: true)
}

struct DagNode {
    pc: u32
    min_len: u32
    max_len: u32
}

InsertDagNode(nodes: mut []DagNode, count: mut int, pc: u32, min_len: u32, max_len: u32): bool {
    if max_len > 64 {
        return false
    }
    for i in 0..*count {
        if nodes[i].pc == pc {
            if min_len < nodes[i].min_len {
                nodes[i].min_len = min_len
            }
            if max_len > nodes[i].max_len {
                nodes[i].max_len = max_len
            }
            return true
        }
    }
    if *count >= nodes.Len() {
        return false
    }
    nodes[*count] = DagNode(pc: pc, min_len: min_len, max_len: max_len)
    *count += 1
    return true
}

/// True when `lit` appears as a substring of `pfx ++ lit` starting at any offset `0 <= k < pfx.Len`.
/// Rejecting overlapping prefixes guarantees no later anchor `r10' > r10` can yield an earlier match start .
LitOccursBeforeAnchor(pfx: []u8, lit: []u8): bool {
    plen := pfx.Len()
    llen := lit.Len()
    for start in 0..plen {
        var matched := true
        for j in 0..llen {
            pos := start + j
            b := if pos < plen { pfx[pos] } else { lit[pos - plen] }
            if b != lit[j] {
                matched = false
                break
            }
        }
        if matched {
            return true
        }
    }
    return false
}

struct LitPathState {
    pc: u32
    buf: [16]u8
    len: u8
}

/// Attempts to enumerate a finite set (`1..=4`) of pure-ASCII literal prefix strings (`1..=16` bytes each)
/// reaching `join_pc` from `p.start` with zero backreferences/lookarounds, zero mid-DAG `OpSave`, and zero
/// anchor overlap (`LitOccursBeforeAnchor`). Deduplicates and sorts strictly descending by length (leftmost match first).
TryCollectAnchorLitDirect(p: &Program, join_pc: u32, lit: []u8, plan: mut PrefilterPlan): bool {
    for pi in p.insts {
        if pi.op == OpBackref || pi.op == OpLook || pi.op == OpLookEnd {
            return false
        }
    }
    n := p.insts.Len()
    // Collect `OpSave`/`OpJmp` strictly before the first consuming/branching op.
    var pre_saves: [4]u32 = [0; 4]
    var pre_cnt: u8 = 0
    var entry_pc := p.start
    var entry_ok := false
    for _ in 0..9 {
        if Cast[int](entry_pc) >= n {
            return false
        }
        ins := p.insts[Cast[int](entry_pc)]
        if ins.op == OpSave {
            if int(pre_cnt) >= 4 {
                return false
            }
            pre_saves[int(pre_cnt)] = ins.x
            pre_cnt +%= 1
            entry_pc = ins.y
            continue
        }
        if ins.op == OpJmp {
            entry_pc = ins.x
            continue
        }
        entry_ok = true
        break
    }
    if !entry_ok || entry_pc == join_pc {
        return false
    }

    var work: [16]LitPathState = [LitPathState(pc: 0, buf: [0; 16], len: 0); 16]
    var top := 1
    work[0] = LitPathState(pc: entry_pc, buf: [0; 16], len: 0)
    var alts: [4][16]u8 = [[0; 16]; 4]
    var alt_lens: [4]u8 = [0; 4]
    var alt_cnt := 0
    var steps := 0
    for top > 0 {
        if steps >= 48 {
            return false
        }
        steps += 1
        top -= 1
        cur := work[top]
        if cur.pc == join_pc {
            if cur.len == 0 {
                return false
            }
            var dup := false
            for i in 0..alt_cnt {
                if alt_lens[i] == cur.len {
                    var eq := true
                    for k in 0..int(cur.len) {
                        if alts[i][k] != cur.buf[k] {
                            eq = false
                            break
                        }
                    }
                    if eq {
                        dup = true
                        break
                    }
                }
            }
            if !dup {
                if alt_cnt >= 4 {
                    return false
                }
                if LitOccursBeforeAnchor(cur.buf[0..int(cur.len)], lit) {
                    return false
                }
                alts[alt_cnt] = cur.buf
                alt_lens[alt_cnt] = cur.len
                alt_cnt += 1
            }
            continue
        }
        if Cast[int](cur.pc) >= n {
            return false
        }
        ins := p.insts[Cast[int](cur.pc)]
        if ins.op == OpJmp {
            if ins.x <= cur.pc || top >= 16 {
                return false
            }
            var nxt := cur
            nxt.pc = ins.x
            work[top] = nxt
            top += 1
        } else if ins.op == OpSplit {
            if ins.x <= cur.pc || ins.y <= cur.pc || top + 2 > 16 {
                return false
            }
            var b2 := cur
            b2.pc = ins.y
            var b1 := cur
            b1.pc = ins.x
            work[top] = b2
            work[top + 1] = b1
            top += 2
        } else if ins.op == OpChar {
            if ins.x >= 128 || ins.y <= cur.pc || int(cur.len) >= 16 || top >= 16 {
                return false
            }
            var nxt := cur
            nxt.buf[int(nxt.len)] = Trunc[u8](ins.x)
            nxt.len +%= 1
            nxt.pc = ins.y
            work[top] = nxt
            top += 1
        } else if ins.op == OpString {
            if !IsPureAsciiLit(p, ins.x, ins.z) || ins.y <= cur.pc || int(cur.len) + Cast[int](ins.z) > 16 || top >= 16 {
                return false
            }
            var nxt := cur
            for k in 0..Cast[int](ins.z) {
                nxt.buf[int(nxt.len)] = p.bytes[Cast[int](ins.x) + k]
                nxt.len +%= 1
            }
            nxt.pc = ins.y
            work[top] = nxt
            top += 1
        } else if ins.op == OpStar {
            // Bounded pure-ASCII `OpChar` repetition (e.g. `s?` in `(?:https?|ftp)://` compiles to `OpStar(OpChar('s'), 0..1)`).
            info := Cast[int](ins.x)
            if info < 0 || info + 5 > p.pool.Len() || ins.y <= cur.pc {
                return false
            }
            sop := p.pool[info + 0]
            val := p.pool[info + 1]
            min_cnt := p.pool[info + 2]
            max_cnt := p.pool[info + 3]
            unbounded := p.pool[info + 4]
            if unbounded != 0 || sop != u32(OpChar) || val >= 128 || max_cnt < min_cnt || (max_cnt - min_cnt) > 3 {
                return false
            }
            if int(cur.len) + Cast[int](max_cnt) > 16 {
                return false
            }
            variants := Cast[int](max_cnt - min_cnt) + 1
            if top + variants > 16 {
                return false
            }
            var rep := min_cnt
            for rep <= max_cnt {
                var nxt := cur
                for _ in 0..Cast[int](rep) {
                    nxt.buf[int(nxt.len)] = Trunc[u8](val)
                    nxt.len +%= 1
                }
                nxt.pc = ins.y
                work[top] = nxt
                top += 1
                rep += 1
            }
        } else {
            return false
        }
    }
    if alt_cnt == 0 {
        return false
    }
    // Sort descending by length (longer prefix = earlier leftmost match start at the same anchor position).
    for i in 0..alt_cnt {
        for j in i + 1..alt_cnt {
            if alt_lens[j] > alt_lens[i] {
                tmp_b := alts[i]
                tmp_l := alt_lens[i]
                alts[i] = alts[j]
                alt_lens[i] = alt_lens[j]
                alts[j] = tmp_b
                alt_lens[j] = tmp_l
            }
        }
    }
    after_pc := p.insts[Cast[int](join_pc)].y
    if Cast[int](after_pc) >= n {
        return false
    }
    plan.direct_jump = true
    plan.anchor_after_pc = after_pc
    plan.pre_saves = pre_saves
    plan.pre_save_count = pre_cnt
    plan.alt_bytes = alts
    plan.alt_lens = alt_lens
    plan.alt_count = Trunc[u8](alt_cnt)
    return true
}

/// Topological min-pc frontier merger detecting a strict post-dominator ASCII literal (`OpString` len >= 2)
/// reachable by EVERY path from `p.start` through a bounded pure-ASCII DAG (e.g. `(?:https?|ftp)://`).
TryAnchorLit(p: &Program, first: (lo: u64, hi: u64, ok: bool)): ?PrefilterPlan {
    n := p.insts.Len()
    var nodes: [16]DagNode = [DagNode(pc: 0, min_len: 0, max_len: 0); 16]
    var count := 1
    nodes[0] = DagNode(pc: p.start, min_len: 0, max_len: 0)
    for _ in 0..48 {
        if count == 0 {
            return none
        }
        // Check topological convergence: frontier of size 1 with min_len >= 1 at a multi-byte pure-ASCII OpString!
        if count == 1 && nodes[0].min_len >= 1 {
            pc0 := nodes[0].pc
            if Cast[int](pc0) < n {
                ins0 := p.insts[Cast[int](pc0)]
                if ins0.op == OpString && ins0.z >= 2 && IsPureAsciiLit(p, ins0.x, ins0.z) {
                    s := Cast[int](ins0.x)
                    e := s + Cast[int](ins0.z)
                    lit := p.bytes[s..e]
                    rare := PickRarestLitOff(lit)
                    var plan := EmptyPrefilterPlan()
                    plan.kind = PrefilterKind.AnchorLit
                    plan.ascii_lo = if first.ok { first.lo } else { 0 }
                    plan.ascii_hi = if first.ok { first.hi } else { 0 }
                    plan.has_first_ascii = first.ok
                    plan.min_before = nodes[0].min_len
                    plan.max_before = nodes[0].max_len
                    plan.lit_start = ins0.x
                    plan.lit_len = ins0.z
                    plan.rare_off = rare
                    _ = TryCollectAnchorLitDirect(p, pc0, lit, mut plan)
                    return some(plan)
                }
            }
        }
        // Pop the minimum `pc` from the frontier so forward-only DAG branches converge cleanly in topological order.
        var min_i := 0
        for i in 1..count {
            if nodes[i].pc < nodes[min_i].pc {
                min_i = i
            }
        }
        cur := nodes[min_i]
        count -= 1
        nodes[min_i] = nodes[count]
        if Cast[int](cur.pc) >= n {
            return none
        }
        ins := p.insts[Cast[int](cur.pc)]
        if ins.op == OpSave {
            if ins.y <= cur.pc || !InsertDagNode(mut nodes[..], mut count, ins.y, cur.min_len, cur.max_len) {
                return none
            }
        } else if ins.op == OpJmp {
            if ins.x <= cur.pc || !InsertDagNode(mut nodes[..], mut count, ins.x, cur.min_len, cur.max_len) {
                return none
            }
        } else if ins.op == OpSplit {
            if ins.x <= cur.pc || ins.y <= cur.pc {
                return none
            }
            if !InsertDagNode(mut nodes[..], mut count, ins.x, cur.min_len, cur.max_len) ||
                !InsertDagNode(mut nodes[..], mut count, ins.y, cur.min_len, cur.max_len) {
                return none
            }
        } else if ins.op == OpChar {
            if ins.x >= 128 || ins.y <= cur.pc {
                return none
            }
            if !InsertDagNode(mut nodes[..], mut count, ins.y, cur.min_len +% 1, cur.max_len +% 1) {
                return none
            }
        } else if ins.op == OpString {
            if !IsPureAsciiLit(p, ins.x, ins.z) || ins.y <= cur.pc {
                return none
            }
            if !InsertDagNode(mut nodes[..], mut count, ins.y, cur.min_len +% ins.z, cur.max_len +% ins.z) {
                return none
            }
        } else if ins.op == OpSet {
            if Cast[int](ins.x) >= p.sets.Len() || p.sets[Cast[int](ins.x)].len != 0 || ins.y <= cur.pc {
                return none
            }
            if !InsertDagNode(mut nodes[..], mut count, ins.y, cur.min_len +% 1, cur.max_len +% 1) {
                return none
            }
        } else if ins.op == OpStar {
            info := Cast[int](ins.x)
            if info < 0 || info + 5 > p.pool.Len() || ins.y <= cur.pc {
                return none
            }
            sop := p.pool[info + 0]
            val := p.pool[info + 1]
            min_cnt := p.pool[info + 2]
            max_cnt := p.pool[info + 3]
            unbounded := p.pool[info + 4]
            if unbounded != 0 || max_cnt > 32 {
                return none
            }
            if sop == u32(OpChar) {
                if val >= 128 {
                    return none
                }
            } else if sop == u32(OpSet) {
                if Cast[int](val) >= p.sets.Len() || p.sets[Cast[int](val)].len != 0 {
                    return none
                }
            } else {
                return none
            }
            if !InsertDagNode(mut nodes[..], mut count, ins.y, cur.min_len +% min_cnt, cur.max_len +% max_cnt) {
                return none
            }
        } else {
            return none
        }
    }
    return none
}

/// Extracts the strongest sound SIMD/bitmap prefilter plan directly from compiled bytecode `p` .
export AnalyzeProgramPrefilter(p: &Program): PrefilterPlan {
    if p.analysis.anchored_start || p.analysis.prefix.Len() > 0 || p.insts.Len() == 0 {
        return EmptyPrefilterPlan()
    }
    if plan := TryAnchorLeadClass(p) {
        return plan
    }
    first := ComputeFirstAscii(p)
    if plan := TryAnchorLit(p, first) {
        return plan
    }
    if first.ok {
        var plan := EmptyPrefilterPlan()
        plan.kind = PrefilterKind.FirstAscii
        plan.ascii_lo = first.lo
        plan.ascii_hi = first.hi
        plan.has_first_ascii = true
        return plan
    }
    return EmptyPrefilterPlan()
}
