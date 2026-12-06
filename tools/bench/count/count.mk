// Why: Computes static x86-64 instruction counts, fast-path lengths, stack-access counts, and call-site setup costs over disassembled PDB functions and address ranges.
// What: `Layer`, `Insn`, `CallSite`, `CountReport`, `AddrRange`, `ParseHexU64`, `ParseHexRange`, `ParseObjdumpDisasm`, `AnalyzeDisasm`, `CountFunction`, `CountRange`, and `FormatReport`.
// How: Resolves symbol ranges via `llvm-pdbutil`, disassembles with `llvm-objdump -d`, runs BFS to find the shortest call-free path to a dispatch jump, and classifies prologue/stack/argument-setup instructions.

import std.fs
import std.proc

const ByteTab: u8 = 9
const ByteLf: u8 = 10
const ByteCr: u8 = 13
const ByteSpace: u8 = 32
const ByteHash: u8 = 35
const ByteDollar: u8 = 36
const BytePercent: u8 = 37
const ByteLParen: u8 = 40
const ByteRParen: u8 = 41
const ByteStar: u8 = 42
const ByteComma: u8 = 44
const ByteDot: u8 = 46
const ByteZero: u8 = 48
const ByteNine: u8 = 57
const ByteColon: u8 = 58
const ByteUpperA: u8 = 65
const ByteUpperF: u8 = 70
const ByteBacktick: u8 = 96
const ByteLowerA: u8 = 97
const ByteLowerF: u8 = 102
const ByteLowerX: u8 = 120

/// Layer witness kept for workspace dependency checks.
export Layer(): int {
    return 1
}

/// One disassembled x86-64 instruction parsed from `llvm-objdump -d`.
export struct Insn {
    export addr: u64
    export mnemonic: str
    export operands: str
}

/// Per-call-site argument setup cost.
export struct CallSite {
    export addr: u64
    export setup_insns: int
}

/// Static instruction count summary for a function or address range.
export struct CountReport {
    export label: str
    export start_addr: u64
    export stop_addr: u64
    export total_insns: int
    export has_fast_path: bool
    export fast_path_insns: int
    export stack_total: int
    export stack_rsp: int
    export stack_rbp: int
    export frame_bytes: int
    export call_sites: List[CallSite]
}

/// Resolved virtual address range `[start, stop)` from PDB symbol & PE headers.
export struct AddrRange {
    export start: u64
    export stop: u64
}

IsSpace(b: u8): bool {
    return b == ByteSpace || b == ByteTab || b == ByteCr
}

IsHexDigit(b: u8): bool {
    return (b >= ByteZero && b <= ByteNine) || (b >= ByteLowerA && b <= ByteLowerF) || (b >= ByteUpperA && b <= ByteUpperF)
}

HexVal(b: u8): u64 {
    if b >= ByteZero && b <= ByteNine {
        return u64(b - ByteZero)
    }
    if b >= ByteLowerA && b <= ByteLowerF {
        return u64(b - ByteLowerA) + 10
    }
    return u64(b - ByteUpperA) + 10
}

TrimSpace(s: str): str from s {
    bs := s.AsBytes()
    var lo := 0
    var hi := bs.Len()
    for lo < hi && IsSpace(bs[lo]) {
        lo += 1
    }
    for hi > lo && IsSpace(bs[hi - 1]) {
        hi -= 1
    }
    return s[lo..hi]
}

HasPrefix(s: str, prefix: str): bool {
    sb := s.AsBytes()
    pb := prefix.AsBytes()
    if sb.Len() < pb.Len() {
        return false
    }
    for i in 0..pb.Len() {
        if sb[i] != pb[i] {
            return false
        }
    }
    return true
}

HasSuffix(s: str, suffix: str): bool {
    sb := s.AsBytes()
    pb := suffix.AsBytes()
    if sb.Len() < pb.Len() {
        return false
    }
    off := sb.Len() - pb.Len()
    for i in 0..pb.Len() {
        if sb[off + i] != pb[i] {
            return false
        }
    }
    return true
}

FindSub(s: str, needle: str, start: int): int {
    sb := s.AsBytes()
    nb := needle.AsBytes()
    if nb.Len() == 0 {
        return start
    }
    if start < 0 || sb.Len() < nb.Len() || start > sb.Len() - nb.Len() {
        return -1
    }
    limit := sb.Len() - nb.Len() + 1
    var i := start
    for i < limit {
        var ok := true
        for j in 0..nb.Len() {
            if sb[i + j] != nb[j] {
                ok = false
                break
            }
        }
        if ok {
            return i
        }
        i += 1
    }
    return -1
}

Contains(s: str, needle: str): bool {
    return FindSub(s, needle, 0) >= 0
}

DupStr(a: &Arena, s: str): OutOfMemory!str from a {
    return try a.Fmt("{s}", (s: s))
}

SplitLines(a: &Arena, text: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    bs := text.AsBytes()
    var pos := 0
    for pos < bs.Len() {
        var end := pos
        for end < bs.Len() && bs[end] != ByteLf {
            end += 1
        }
        line_end := if end > pos && bs[end - 1] == ByteCr { end - 1 } else { end }
        try out.Push(try DupStr(a, text[pos..line_end]))
        pos = if end < bs.Len() { end + 1 } else { bs.Len() }
    }
    return out
}

/// ParseHexU64 parses an unsigned hexadecimal integer (with optional `0x`/`0X` prefix).
export ParseHexU64(s: str): ?u64 {
    var t := TrimSpace(s)
    if HasPrefix(t, "0x") || HasPrefix(t, "0X") {
        t = t[2..t.Len()]
    }
    bs := t.AsBytes()
    if bs.Len() == 0 {
        return none
    }
    var v: u64 = 0
    for b in bs {
        if !IsHexDigit(b) {
            return none
        }
        v = (v << 4) | HexVal(b)
    }
    return some(v)
}

/// ParseDecU64 parses an unsigned decimal integer.
export ParseDecU64(s: str): ?u64 {
    t := TrimSpace(s)
    bs := t.AsBytes()
    if bs.Len() == 0 {
        return none
    }
    var v: u64 = 0
    for b in bs {
        if b < ByteZero || b > ByteNine {
            return none
        }
        v = v *% 10 +% u64(b - ByteZero)
    }
    return some(v)
}

/// ParseHexRange parses `<start>..<stop>` (e.g. `0x140001000..0x140001046`) for switch jump-table arms.
export ParseHexRange(s: str): ?AddrRange {
    dots := FindSub(s, "..", 0)
    if dots <= 0 {
        return none
    }
    lo := ParseHexU64(s[0..dots]) else { return none }
    hi := ParseHexU64(s[dots + 2..s.Len()]) else { return none }
    if hi <= lo {
        return none
    }
    return some(AddrRange(start: lo, stop: hi))
}

/// FormatHexU64 formats a u64 as lowercase `0x...`.
export FormatHexU64(a: &Arena, v: u64): OutOfMemory!str from a {
    hex_chars := "0123456789abcdef"
    if v == 0 {
        return try DupStr(a, "0x0")
    }
    var buf: [18]u8 = [0; 18]
    var x := v
    var n := 0
    for x > 0 && n < 16 {
        d := Cast[int](x & 15)
        buf[n] = hex_chars.AsBytes()[d]
        x = x >> 4
        n += 1
    }
    var out: [18]u8 = [0; 18]
    out[0] = ByteZero
    out[1] = ByteLowerX
    for i in 0..n {
        out[2 + i] = buf[n - 1 - i]
    }
    s := str.From(out[0..2 + n]) else { return try DupStr(a, "0x0") }
    return try DupStr(a, s)
}

/// ParseImageBase parses `ImageBase <hex>` from `llvm-objdump -p` output.
export ParseImageBase(a: &Arena, text: str): OutOfMemory!?u64 {
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimSpace(raw)
        if HasPrefix(line, "ImageBase") {
            rest := TrimSpace(line[9..line.Len()])
            if v := ParseHexU64(rest) {
                return some(v)
            }
        }
    }
    return none
}

/// ParseSectionVA parses `llvm-pdbutil dump -section-headers` and returns the VirtualAddress for 1-based `seg`.
export ParseSectionVA(a: &Arena, text: str, seg: u64): OutOfMemory!?u64 {
    lines := try SplitLines(a, text)
    var cur_seg: u64 = 0
    for raw in lines.Items() {
        line := TrimSpace(raw)
        if HasPrefix(line, "SECTION HEADER #") {
            num_s := TrimSpace(line[16..line.Len()])
            cur_seg = ParseDecU64(num_s) else { 0 }
            continue
        }
        if cur_seg == seg && HasSuffix(line, "virtual address") {
            bs := line.AsBytes()
            var end := 0
            for end < bs.Len() && !IsSpace(bs[end]) {
                end += 1
            }
            if va := ParseHexU64(line[0..end]) {
                return some(va)
            }
        }
    }
    return none
}

struct PdbSym {
    seg: u64
    off: u64
    size: u64
}

// ParsePdbProcRange finds `fn_name` in `llvm-pdbutil dump -symbols` (exact match first, then `::fn_name` suffix, then substring).
// Note: llvm-pdbutil prints `addr = seg:off` and `code size = N` in DECIMAL.
ParsePdbProcRange(a: &Arena, text: str, fn_name: str): OutOfMemory!?PdbSym {
    lines := try SplitLines(a, text)
    ls := lines.Items()
    suffix := try a.Fmt("::{f}", (f: fn_name))
    var best_rank := 99
    var best := PdbSym(seg: 0, off: 0, size: 0)
    for i in 0..ls.Len() {
        line := ls[i]
        if !Contains(line, "S_GPROC32") && !Contains(line, "S_LPROC32") {
            continue
        }
        bt1 := FindSub(line, "`", 0)
        if bt1 < 0 {
            continue
        }
        bt2 := FindSub(line, "`", bt1 + 1)
        if bt2 <= bt1 + 1 {
            continue
        }
        sym_name := line[bt1 + 1..bt2]
        var rank := 99
        if sym_name == fn_name {
            rank = 0
        } else if HasSuffix(sym_name, suffix) {
            rank = 1
        } else if Contains(sym_name, fn_name) {
            rank = 2
        }
        if rank >= best_rank {
            continue
        }
        if i + 1 >= ls.Len() {
            continue
        }
        info := ls[i + 1]
        apos := FindSub(info, "addr = ", 0)
        spos := FindSub(info, "code size = ", 0)
        if apos < 0 || spos < 0 {
            continue
        }
        addr_part := info[apos + 7..info.Len()]
        colon := FindSub(addr_part, ":", 0)
        comma := FindSub(addr_part, ",", 0)
        if colon <= 0 || comma <= colon {
            continue
        }
        seg := ParseDecU64(addr_part[0..colon]) else { continue }
        off := ParseDecU64(addr_part[colon + 1..comma]) else { continue }
        sz_part := TrimSpace(info[spos + 12..info.Len()])
        var sz_end := 0
        sbs := sz_part.AsBytes()
        for sz_end < sbs.Len() && sbs[sz_end] >= ByteZero && sbs[sz_end] <= ByteNine {
            sz_end += 1
        }
        sz := ParseDecU64(sz_part[0..sz_end]) else { continue }
        if sz == 0 {
            continue
        }
        best_rank = rank
        best = PdbSym(seg: seg, off: off, size: sz)
        if rank == 0 {
            break
        }
    }
    if best_rank == 99 {
        return none
    }
    return some(best)
}

/// ParseObjdumpDisasm parses `llvm-objdump -d` output into a list of instructions.
export ParseObjdumpDisasm(a: &Arena, text: str): OutOfMemory!List[Insn] from a {
    var out := List[Insn].New(a)
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimSpace(raw)
        if Contains(line, "file format") {
            continue
        }
        colon := FindSub(line, ":", 0)
        if colon <= 0 {
            continue
        }
        addr := ParseHexU64(line[0..colon]) else { continue }
        // After colon: space + hex bytes, then a tab, then mnemonic [tab operands].
        after_colon := line[colon + 1..line.Len()]
        if after_colon.Len() < 2 || after_colon.AsBytes()[0] != ByteSpace {
            continue
        }
        t1 := FindSub(after_colon, "\t", 0)
        if t1 < 0 {
            continue
        }
        var rest := TrimSpace(after_colon[t1 + 1..after_colon.Len()])
        if rest.Len() == 0 {
            continue
        }
        // Strip trailing `# ...` comment.
        hash := FindSub(rest, "#", 0)
        if hash >= 0 {
            rest = TrimSpace(rest[0..hash])
        }
        // Split mnemonic and operands at first whitespace.
        bs := rest.AsBytes()
        var sp := 0
        for sp < bs.Len() && !IsSpace(bs[sp]) {
            sp += 1
        }
        mnem := try DupStr(a, rest[0..sp])
        ops := try DupStr(a, TrimSpace(rest[sp..rest.Len()]))
        try out.Push(Insn(addr: addr, mnemonic: mnem, operands: ops))
    }
    return out
}

IsCall(m: str): bool {
    return m == "call" || m == "callq"
}

IsRet(m: str): bool {
    return m == "ret" || m == "retq"
}

IsUncondJmp(m: str): bool {
    return m == "jmp" || m == "jmpq"
}

IsCondJmp(m: str): bool {
    if !HasPrefix(m, "j") {
        return false
    }
    return !IsUncondJmp(m)
}

IsTrap(m: str): bool {
    return m == "int3" || m == "ud2"
}

IsLea(m: str): bool {
    return HasPrefix(m, "lea")
}

// ParseBranchTarget extracts the hex target address from an operand like `0x14000102c <.text+0x2c>`.
ParseBranchTarget(ops: str): ?u64 {
    t := TrimSpace(ops)
    if t.Len() == 0 || t.AsBytes()[0] == ByteStar {
        return none
    }
    bs := t.AsBytes()
    var end := 0
    for end < bs.Len() && !IsSpace(bs[end]) {
        end += 1
    }
    return ParseHexU64(t[0..end])
}

// IsDispatchJump returns true for indirect `jmp *...` or an unconditional `jmp` leaving `[start, stop)`.
IsDispatchJump(insn: &Insn, start: u64, stop: u64): bool {
    if !IsUncondJmp(insn.mnemonic) {
        return false
    }
    if Contains(insn.operands, "*") {
        return true
    }
    if tgt := ParseBranchTarget(insn.operands) {
        return tgt < start || tgt >= stop
    }
    return false
}

// FindInsnIndex returns the index of the instruction with address `addr`, or -1.
FindInsnIndex(insns: []Insn, addr: u64): int {
    for i in 0..insns.Len() {
        if insns[i].addr == addr {
            return i
        }
    }
    return -1
}

// IsNonWritingMnemonic returns true for comparison/test/stack-push/nop instructions that do not write their final operand.
IsNonWritingMnemonic(m: str): bool {
    return HasPrefix(m, "cmp") || HasPrefix(m, "test") || HasPrefix(m, "push") || HasPrefix(m, "pop") || HasPrefix(m, "ucomis") || HasPrefix(m, "comis") || HasPrefix(m, "bt") || HasPrefix(m, "nop") || HasPrefix(m, "prefetch")
}

// WritesArgReg returns true if the instruction's destination operand writes a Win64/SysV argument register or stack arg slot.
WritesArgReg(insn: &Insn): bool {
    if IsNonWritingMnemonic(insn.mnemonic) {
        return false
    }
    ops := insn.operands
    // In AT&T syntax, the destination operand is the last comma-separated operand (outside parentheses).
    bs := ops.AsBytes()
    var pdepth := 0
    var last_comma := -1
    for i in 0..bs.Len() {
        if bs[i] == ByteLParen {
            pdepth += 1
        } else if bs[i] == ByteRParen {
            pdepth -= 1
        } else if bs[i] == ByteComma && pdepth == 0 {
            last_comma = i
        }
    }
    dst := if last_comma >= 0 { TrimSpace(ops[last_comma + 1..ops.Len()]) } else { TrimSpace(ops) }
    if dst == "%rcx" || dst == "%ecx" || dst == "%cx" || dst == "%cl" {
        return true
    }
    if dst == "%rdx" || dst == "%edx" || dst == "%dx" || dst == "%dl" {
        return true
    }
    if dst == "%r8" || dst == "%r8d" || dst == "%r8w" || dst == "%r8b" {
        return true
    }
    if dst == "%r9" || dst == "%r9d" || dst == "%r9w" || dst == "%r9b" {
        return true
    }
    if dst == "%rdi" || dst == "%edi" || dst == "%di" || dst == "%dil" || dst == "%rsi" || dst == "%esi" || dst == "%si" || dst == "%sil" {
        return true
    }
    if dst == "%xmm0" || dst == "%xmm1" || dst == "%xmm2" || dst == "%xmm3" || dst == "%xmm4" || dst == "%xmm5" || dst == "%xmm6" || dst == "%xmm7" {
        return true
    }
    if Contains(dst, "(%rsp)") {
        return true
    }
    return false
}

// HasFramePointer returns true if the prologue establishes `%rbp` as the frame pointer from `%rsp`.
HasFramePointer(insns: []Insn): bool {
    for insn in insns {
        m := insn.mnemonic
        if IsCondJmp(m) || IsUncondJmp(m) || IsCall(m) || IsRet(m) || IsTrap(m) {
            break
        }
        if m == "enter" || m == "enterq" {
            return true
        }
        if (m == "mov" || m == "movq") && Contains(insn.operands, "%rsp") && HasSuffix(insn.operands, "%rbp") {
            return true
        }
        if IsLea(m) && Contains(insn.operands, "(%rsp") && HasSuffix(insn.operands, "%rbp") {
            return true
        }
    }
    return false
}

// HasMemBaseReg returns true if `ops` contains a memory operand `(...)` addressed off `reg` (e.g. `%rsp` or `%rbp`).
HasMemBaseReg(ops: str, reg: str): bool {
    bs := ops.AsBytes()
    rb := reg.AsBytes()
    var in_paren := false
    var i := 0
    for i < bs.Len() {
        b := bs[i]
        if b == ByteLParen {
            in_paren = true
            i += 1
            continue
        }
        if b == ByteRParen {
            in_paren = false
            i += 1
            continue
        }
        if in_paren && i + rb.Len() <= bs.Len() {
            var matched := true
            for j in 0..rb.Len() {
                if bs[i + j] != rb[j] {
                    matched = false
                    break
                }
            }
            if matched {
                after_ok := i + rb.Len() == bs.Len() || bs[i + rb.Len()] == ByteRParen || bs[i + rb.Len()] == ByteComma
                if after_ok {
                    return true
                }
            }
        }
        i += 1
    }
    return false
}

// ComputeFrameBytes reads prologue pushes and `sub $N, %rsp` before the first branch, call, or ret.
ComputeFrameBytes(insns: []Insn): int {
    var bytes := 0
    for insn in insns {
        m := insn.mnemonic
        if IsCondJmp(m) || IsUncondJmp(m) || IsCall(m) || IsRet(m) || IsTrap(m) {
            break
        }
        if m == "push" || m == "pushq" {
            bytes += 8
            continue
        }
        if (m == "sub" || m == "subq") && HasSuffix(insn.operands, "%rsp") {
            comma := FindSub(insn.operands, ",", 0)
            if comma > 0 {
                imm := TrimSpace(insn.operands[0..comma])
                if HasPrefix(imm, "$") {
                    imm_val := imm[1..imm.Len()]
                    if HasPrefix(imm_val, "0x") || HasPrefix(imm_val, "0X") {
                        if v := ParseHexU64(imm_val) {
                            bytes += Cast[int](v)
                        }
                    } else {
                        if v := ParseDecU64(imm_val) {
                            bytes += Cast[int](v)
                        }
                    }
                }
            }
        }
    }
    return bytes
}

// ComputeFastPath computes the shortest call-free fast-path instruction count.
ComputeFastPath(a: &Arena, insns: []Insn, start: u64, stop: u64): OutOfMemory!int {
    n := insns.Len()
    if n == 0 {
        return 0
    }
    var has_dispatch := false
    for i in 0..n {
        if IsDispatchJump(&insns[i], start, stop) {
            has_dispatch = true
            break
        }
    }
    if !has_dispatch {
        // Range with no dispatch jump: entry to first jmp, ret, or call on not-taken path (inclusive).
        var cnt := 0
        for i in 0..n {
            cnt += 1
            m := insns[i].mnemonic
            if IsUncondJmp(m) || IsRet(m) || IsCall(m) || IsTrap(m) {
                break
            }
        }
        return cnt
    }
    // BFS shortest call-free path from index 0 to any dispatch jump.
    var dist := try a.Slice[int](n)
    var q := try a.Slice[int](n)
    for i in 0..n {
        dist[i] = -1
    }
    dist[0] = 1
    q[0] = 0
    var head := 0
    var tail := 1
    for head < tail {
        u := q[head]
        head += 1
        d := dist[u]
        insn := &insns[u]
        if IsDispatchJump(insn, start, stop) {
            return d
        }
        m := insn.mnemonic
        if IsCall(m) || IsRet(m) || IsTrap(m) {
            continue
        }
        if IsUncondJmp(m) {
            if tgt := ParseBranchTarget(insn.operands) {
                v := FindInsnIndex(insns, tgt)
                if v >= 0 && dist[v] < 0 {
                    dist[v] = d + 1
                    q[tail] = v
                    tail += 1
                }
            }
            continue
        }
        // Fall-through edge (for normal insns and conditional branches).
        if u + 1 < n && dist[u + 1] < 0 {
            dist[u + 1] = d + 1
            q[tail] = u + 1
            tail += 1
        }
        // Taken edge for conditional branches.
        if IsCondJmp(m) {
            if tgt := ParseBranchTarget(insn.operands) {
                v := FindInsnIndex(insns, tgt)
                if v >= 0 && dist[v] < 0 {
                    dist[v] = d + 1
                    q[tail] = v
                    tail += 1
                }
            }
        }
    }
    // Handler has a dispatch jump, but no call-free path reaches any dispatch jump.
    return -1
}

/// AnalyzeDisasm computes all static instruction metrics from parsed disassembly instructions.
export AnalyzeDisasm(
    a: &Arena,
    label: str,
    start_addr: u64,
    stop_addr: u64,
    insns: []Insn,
): OutOfMemory!CountReport from a {
    n := insns.Len()
    has_fp := HasFramePointer(insns)
    var stack_rsp := 0
    var stack_rbp := 0
    for i in 0..n {
        insn := &insns[i]
        if !IsLea(insn.mnemonic) {
            if HasMemBaseReg(insn.operands, "%rsp") {
                stack_rsp += 1
            }
            if has_fp && HasMemBaseReg(insn.operands, "%rbp") {
                stack_rbp += 1
            }
        }
    }
    frame_bytes := ComputeFrameBytes(insns)
    raw_fast_path := try ComputeFastPath(a, insns, start_addr, stop_addr)
    has_fast_path := raw_fast_path >= 0
    fast_path := if has_fast_path { raw_fast_path } else { 0 }

    // Mark basic-block leaders (targets of internal branches) for call-site setup scans.
    var is_leader := try a.Slice[bool](if n > 0 { n } else { 1 })
    for i in 0..n {
        is_leader[i] = false
    }
    for i in 0..n {
        if IsCondJmp(insns[i].mnemonic) || IsUncondJmp(insns[i].mnemonic) {
            if tgt := ParseBranchTarget(insns[i].operands) {
                idx := FindInsnIndex(insns, tgt)
                if idx >= 0 {
                    is_leader[idx] = true
                }
            }
        }
    }

    var call_sites := List[CallSite].New(a)
    for i in 0..n {
        if !IsCall(insns[i].mnemonic) {
            continue
        }
        var first_arg := i
        var k := i - 1
        for k >= 0 {
            m := insns[k].mnemonic
            if IsCondJmp(m) || IsUncondJmp(m) || IsCall(m) || IsRet(m) || IsTrap(m) {
                break
            }
            if WritesArgReg(&insns[k]) {
                first_arg = k
            }
            if is_leader[k] {
                break
            }
            k -= 1
        }
        try call_sites.Push(CallSite(addr: insns[i].addr, setup_insns: i - first_arg + 1))
    }

    return CountReport(
        label: try DupStr(a, label),
        start_addr: start_addr,
        stop_addr: stop_addr,
        total_insns: n,
        has_fast_path: has_fast_path,
        fast_path_insns: fast_path,
        stack_total: stack_rsp + stack_rbp,
        stack_rsp: stack_rsp,
        stack_rbp: stack_rbp,
        frame_bytes: frame_bytes,
        call_sites: call_sites,
    )
}

/// ResolveLlvmTool resolves `llvm-objdump` / `llvm-pdbutil` via `MK_LLVM` env var first,
/// then bare tool name on `PATH`, falling back to `C:\Program Files\LLVM\bin`.
export ResolveLlvmTool(a: &Arena, sys: &System, tool_name: str): OutOfMemory!str from a {
    if mk_llvm := sys.Env("MK_LLVM") {
        var dir := TrimSpace(mk_llvm)
        for dir.Len() > 0 && (HasSuffix(dir, "\\") || HasSuffix(dir, "/")) {
            dir = dir[0..dir.Len() - 1]
        }
        if dir.Len() > 0 {
            cand_exe := try a.Fmt("{d}\\{t}.exe", (d: dir, t: tool_name))
            var ok_exe := true
            _ = fs.Stat(sys.io, cand_exe) else { ok_exe = false }
            if ok_exe {
                return cand_exe
            }
            cand_plain := try a.Fmt("{d}/{t}", (d: dir, t: tool_name))
            var ok_plain := true
            _ = fs.Stat(sys.io, cand_plain) else { ok_plain = false }
            if ok_plain {
                return cand_plain
            }
        }
    }
    return try DupStr(a, tool_name)
}

// RunLlvmTool runs tool_name via MK_LLVM / PATH, falling back to C:\Program Files\LLVM\bin if NotFound.
RunLlvmTool(a: &Arena, sys: &System, tool_name: str, extra_args: []str): OutOfMemory!?str from a {
    primary := try ResolveLlvmTool(a, sys, tool_name)
    var argv := List[str].New(a)
    try argv.Push(primary)
    for arg in extra_args {
        try argv.Push(try DupStr(a, arg))
    }
    res := proc.Run(a, sys.io, argv.Items(), b"", 67_108_864) else {
        // Fallback to C:\Program Files\LLVM\bin\<tool>.exe
        fb := try a.Fmt("C:\\Program Files\\LLVM\\bin\\{t}.exe", (t: tool_name))
        var argv2 := List[str].New(a)
        try argv2.Push(fb)
        for arg in extra_args {
            try argv2.Push(try DupStr(a, arg))
        }
        res2 := proc.Run(a, sys.io, argv2.Items(), b"", 67_108_864) else { return none }
        if res2.code != 0 {
            return none
        }
        s2 := str.From(res2.stdout) else { return none }
        return some(try DupStr(a, s2))
    }
    if res.code != 0 {
        return none
    }
    s := str.From(res.stdout) else { return none }
    return some(try DupStr(a, s))
}

/// DefaultPdbPath replaces `.exe`/`.dll` suffix with `.pdb`, or appends `.pdb`.
export DefaultPdbPath(a: &Arena, exe_path: str): OutOfMemory!str from a {
    if HasSuffix(exe_path, ".exe") || HasSuffix(exe_path, ".dll") {
        return try a.Fmt("{base}.pdb", (base: exe_path[0..exe_path.Len() - 4]))
    }
    return try a.Fmt("{p}.pdb", (p: exe_path))
}

/// CountFunction resolves `fn_name` in `pdb_path` + `exe_path`, disassembles its range, and returns the CountReport.
export CountFunction(a: &Arena, sys: &System, exe_path: str, pdb_path: str, fn_name: str): OutOfMemory!?CountReport from a {
    p_args := ["-p", exe_path]
    p_out := (try RunLlvmTool(a, sys, "llvm-objdump", p_args[..])) else { return none }
    img_base := (try ParseImageBase(a, p_out)) else { return none }

    sym_args := ["dump", "-symbols", pdb_path]
    sym_out := (try RunLlvmTool(a, sys, "llvm-pdbutil", sym_args[..])) else { return none }
    psym := (try ParsePdbProcRange(a, sym_out, fn_name)) else { return none }

    sec_args := ["dump", "-section-headers", pdb_path]
    sec_out := (try RunLlvmTool(a, sys, "llvm-pdbutil", sec_args[..])) else { return none }
    sec_va := (try ParseSectionVA(a, sec_out, psym.seg)) else { return none }

    start_addr := img_base +% sec_va +% psym.off
    stop_addr := start_addr +% psym.size
    return try CountRange(a, sys, exe_path, fn_name, start_addr, stop_addr)
}

/// CountRange disassembles `[start_addr, stop_addr)` of `exe_path` and returns the CountReport.
export CountRange(a: &Arena, sys: &System, exe_path: str, label: str, start_addr: u64, stop_addr: u64): OutOfMemory!?CountReport from a {
    s_hex := try FormatHexU64(a, start_addr)
    e_hex := try FormatHexU64(a, stop_addr)
    s_flag := try a.Fmt("--start-address={h}", (h: s_hex))
    e_flag := try a.Fmt("--stop-address={h}", (h: e_hex))
    d_args := ["-d", s_flag, e_flag, exe_path]
    disasm := (try RunLlvmTool(a, sys, "llvm-objdump", d_args[..])) else { return none }
    insns := try ParseObjdumpDisasm(a, disasm)
    return some(try AnalyzeDisasm(a, label, start_addr, stop_addr, insns.Items()))
}

/// FormatReport renders a CountReport in human-readable text.
export FormatReport(a: &Arena, r: &CountReport): OutOfMemory!str from a {
    s_hex := try FormatHexU64(a, r.start_addr)
    e_hex := try FormatHexU64(a, r.stop_addr)
    fp_line := if r.has_fast_path {
        try a.Fmt("{n}", (n: r.fast_path_insns))
    } else {
        try DupStr(a, "none (no call-free path to dispatch)")
    }
    var out := try a.Fmt(
        "symbol: {lbl}\nrange: {s}..{e}\ntotal_insns: {tot}\nfast_path_insns: {fp}\nstack_mem_ops: {st} (rsp: {sr}, rbp: {sb})\nframe_bytes: {fb}\ncall_sites: {nc}\n",
        (lbl: r.label, s: s_hex, e: e_hex, tot: r.total_insns, fp: fp_line, st: r.stack_total, sr: r.stack_rsp, sb: r.stack_rbp, fb: r.frame_bytes, nc: r.call_sites.Items().Len()),
    )
    for cs in r.call_sites.Items() {
        c_hex := try FormatHexU64(a, cs.addr)
        out = try a.Fmt("{prev}  call {ca}: {n} setup_insns\n", (prev: out, ca: c_hex, n: cs.setup_insns))
    }
    return out
}
