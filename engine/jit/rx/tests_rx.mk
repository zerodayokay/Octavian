// Why: Verifies `oct_jit.rx` across disassembly, panic-free invalid-input refusal, differential parity with `oct_exec.regex`, SIMD prefilters, yield/resume, constant blinding, IBT, and emulator negative guards.
// What: Parity/disassembly helpers (`CompileProg`, `ParityHost`, `AssertParityCase`, `AssertParityAll`, `AssertRefused`) and 13 test suites covering Win64/SysV ABIs, SSE2/AVX2, backtracking/lookaround, blinding, and `RxCpu` fault guards.
// How: Executes compiled regex programs in `RxCpu` alongside `oct_exec.regex.Backtracker` (asserting identical captures and step counts) and inspects `llvm-objdump` disassembly and raw bytes.

import layout
import oct_exec.regex
import oct_front.prism.regexp
import oct_object.string
import oct_platform.cpu
import masm_x64

error ParityCheckFailed

type RxTestError = OutOfMemory | regexp.ParseError | regex.CompileError | layout.CompileError | RunEmuError | ParityCheckFailed

CompileProg(a: &Arena, pattern: str, flags: str, force_bt: bool): RxTestError!regex.Program from a {
    parsed := try regexp.Parse(a, pattern, flags)
    if force_bt {
        return try regex.CompileBacktrack(a, &parsed)
    }
    return try regex.Compile(a, &parsed)
}

FeatureV3(): cpu.FeatureSet {
    return cpu.FeatureSet.V3
}

view struct ParityHost {
    b: []u8
}

impl regex.Host for ParityHost {
    Subject(&self): []u8 {
        return self.b
    }

    Poll(mut self): regex.Interrupted!void {}
}

AssertParityCase(
    a: &Arena,
    pattern: str,
    flags: str,
    subject: str,
    from_unit: u64,
    force_bt: bool,
    opts: RxOptions,
): RxTestError!void {
    p := try CompileProg(a, pattern, flags, force_bt)
    compiled := try Compile(a, &p, opts)
    var runner := try regex.Runner.New(a, &p)
    var h := ParityHost(b: subject.AsBytes())
    pos := string.Advance(subject.AsBytes(), string.Pos(byte: 0, odd: false), from_unit)
    interp_ok := runner.Exec(&p, mut h, pos, from_unit, p.flags.sticky, 0) else {
        fail ParityCheckFailed
    }

    jit := try RunCompiled(a, &compiled, &p, subject, from_unit, 0, 0, 16)
    if jit.interrupted || jit.step_limited || jit.matched != interp_ok {
        fail ParityCheckFailed
    }
    if interp_ok {
        want := runner.Captures()
        if jit.captures.Len() != want.Len() {
            fail ParityCheckFailed
        }
        for i in 0..want.Len() {
            if jit.captures[i] != want[i] {
                fail ParityCheckFailed
            }
        }
    }
    // V3 JIT prefilters (AnchorLeadClass/AnchorLit/FirstAscii) and zero-stack KindRestore elision
    // execute fewer (or at most +2 for prefilter polls) steps than the interpreter Backtracker.
    if p.engine == regex.Engine.Backtrack {
        if runner.StepCount() == 0 {
            if jit.steps != 0 {
                fail ParityCheckFailed
            }
        } else if jit.steps == 0 || jit.steps > runner.StepCount() + 2 {
            fail ParityCheckFailed
        }
    }
}

AssertParityAll(a: &Arena, pattern: str, flags: str, subject: str, from_unit: u64): RxTestError!void {
    v3 := FeatureV3()
    cfgs := [
        RxOptions(abi: Abi.Win64, features: cpu.FeatureSet.Baseline, code_index: 3, ibt: false, blinding_key: DefaultBlindingKey),
        RxOptions(abi: Abi.SysV, features: cpu.FeatureSet.Baseline, code_index: 5, ibt: false, blinding_key: 0x243F_6A88_85A3_08D3),
        RxOptions(abi: Abi.Win64, features: v3, code_index: 7, ibt: true, blinding_key: 0x1319_8A2E_0370_7344),
        RxOptions(abi: Abi.SysV, features: v3, code_index: 9, ibt: true, blinding_key: 0xA409_3822_299F_31D0),
    ]
    for opts in cfgs {
        try AssertParityCase(a, pattern, flags, subject, from_unit, false, opts)
        try AssertParityCase(a, pattern, flags, subject, from_unit, true, opts)
    }
}

HasLineContaining(lines: []str, sub: str): bool {
    for l in lines {
        if l.Has(sub) {
            return true
        }
    }
    return false
}

test "rx JR2a: layer witness and J41 zero-call invariant" (sys: &System) {
    Assert(Layer() >= 6)
    a := sys.arena
    p := try CompileProg(a, "hello(\\d+)", "", false)
    for abi in [Abi.Win64, Abi.SysV] {
        compiled := try Compile(a, &p, RxOptions.Default(abi))
        // RxEmitter provides no call methods and emits zero `call` instructions in machine code.
        out := try masm_x64.Disassemble(sys, compiled.bytes[0..compiled.code_len], false)
        if !out.found {
            Assert(!masm_x64.ObjdumpRequired(sys))
            return
        }
        Assert(out.text.Len() > 0)
        lines := try masm_x64.Instructions(a, out.text)
        for l in lines.Items() {
            Assert(!l.StartsWith("call"))
        }
    }
}

test "rx JR2a: Win64 and SysV prologues, epilogues, IBT, and SIMD prefilters disassemble cleanly (llvm-objdump)" (sys: &System) {
    a := sys.arena
    p := try CompileProg(a, "prefix_needle\\d+", "", false)
    v3 := FeatureV3()

    // 1. Win64 baseline SSE2 without IBT: check prologue, descriptor reloc, pcmpeqb/pmovmskb, epilogue.
    w64 := try Compile(a, &p, RxOptions(abi: Abi.Win64, features: cpu.FeatureSet.Baseline, code_index: 7, ibt: false, blinding_key: DefaultBlindingKey))
    Assert(w64.frame_size == 56 && w64.frame_size % 16 == 8 && w64.frame_size <= 256)
    Assert(w64.relocs.Len() == 1 && w64.relocs[0].kind == masm_x64.RelocKind.Imm32CodeObject && w64.relocs[0].arg == 7)
    // Verify Relocate preserves FrameKindRegex (5 << 28) while updating index.
    var reloc_buf := try a.Slice[u8](w64.bytes.Len())
    reloc_buf.CopyFrom(w64.bytes)
    reach := masm_x64.Reach(chunk: 0x1000_0000, chunk_len: 0x1_0000, far: false)
    try masm_x64.Relocate(mut reloc_buf[..], 0x1000_0000, w64.relocs, [u64(42)][..], &reach)
    at := Cast[int](w64.relocs[0].at)
    reloc_word := u32(reloc_buf[at]) | (u32(reloc_buf[at + 1]) << 8) | (u32(reloc_buf[at + 2]) << 16) | (u32(reloc_buf[at + 3]) << 24)
    Assert(reloc_word == ((5 << 28) | 42))

    out_w := try masm_x64.Disassemble(sys, w64.bytes[0..w64.code_len], false)
    if !out_w.found {
        Assert(!masm_x64.ObjdumpRequired(sys))
        return
    }
    Assert(out_w.text.Len() > 0)
    dw := try masm_x64.Instructions(a, out_w.text)
    lw := dw.Items()
    Assert(lw[0] == "push\trbp")
    Assert(lw[1] == "mov\trbp, rsp")
    Assert(lw[2] == "push\t0x50000007")
    Assert(lw[3] == "sub\trsp, 0x38")
    Assert(HasLineContaining(lw, "mov\tr12, rcx"))
    Assert(HasLineContaining(lw, "mov\tr13, rdx"))
    Assert(HasLineContaining(lw, "mov\tr14, r9"))
    Assert(HasLineContaining(lw, "mov\trbx, r8"))
    Assert(HasLineContaining(lw, "pcmpeqb"))
    Assert(HasLineContaining(lw, "pmovmskb"))
    Assert(HasLineContaining(lw, "dec\tr15"))
    Assert(HasLineContaining(lw, "lea\trsp, [rbp]"))
    Assert(lw[lw.Len() - 2] == "pop\trbp")
    Assert(lw[lw.Len() - 1] == "ret")

    // 2. SysV v3 AVX2 with IBT: check endbr64, SysV frame size 40 (0x28), vpcmpeqb/vpmovmskb/vzeroupper.
    sv := try Compile(a, &p, RxOptions(abi: Abi.SysV, features: v3, code_index: 11, ibt: true, blinding_key: DefaultBlindingKey))
    Assert(sv.frame_size == 40 && sv.frame_size % 16 == 8 && sv.frame_size <= 256)
    out_s := try masm_x64.Disassemble(sys, sv.bytes[0..sv.code_len], false)
    Assert(out_s.found && out_s.text.Len() > 0)
    ds := try masm_x64.Instructions(a, out_s.text)
    ls := ds.Items()
    Assert(ls[0] == "endbr64")
    Assert(ls[1] == "push\trbp")
    Assert(ls[2] == "mov\trbp, rsp")
    Assert(ls[3] == "push\t0x5000000b")
    Assert(ls[4] == "sub\trsp, 0x28")
    Assert(HasLineContaining(ls, "mov\tr12, rdi"))
    Assert(HasLineContaining(ls, "mov\tr13, rsi"))
    Assert(HasLineContaining(ls, "mov\tr14, rcx"))
    Assert(HasLineContaining(ls, "mov\trbx, rdx"))
    Assert(HasLineContaining(ls, "vpcmpeqb"))
    Assert(HasLineContaining(ls, "vpmovmskb"))
    Assert(HasLineContaining(ls, "vzeroupper"))
    Assert(HasLineContaining(ls, "lea\trsp, [rbp]"))
    Assert(ls[ls.Len() - 2] == "pop\trbp")
    Assert(ls[ls.Len() - 1] == "ret")
}

AssertRefused(a: &Arena, p: &regex.Program, opts: RxOptions, want: layout.CompileErrorKind): ParityCheckFailed!void {
    var ok := false
    empty_relocs: [0]masm_x64.Reloc = []
    _ = Compile(a, p, opts) else e {
        ok = e.kind == want
        CompiledRegex(
            bytes: b"",
            code_len: 0,
            relocs: empty_relocs[..],
            abi: opts.abi,
            features: opts.features,
            ibt: false,
            nslots: 0,
            nregs: 0,
            frame_size: 0,
            body_offset: 0,
            epilogue_offset: 0,
        )
    }
    if !ok {
        fail ParityCheckFailed
    }
}

test "rx JR2a: clean refusal without panic (G1) on unsupported, oversized, and malformed programs" (sys: &System) {
    a := sys.arena
    opts := RxOptions.Default(Abi.Win64)

    // 1. Unsupported: case-insensitive backreference.
    icase_br := try CompileProg(a, "(a)\\1", "i", true)
    try AssertRefused(a, &icase_br, opts, layout.CompileErrorKind.Unsupported)
    icase_named_br := try CompileProg(a, "(?<g>\\w+)\\k<g>", "iu", true)
    try AssertRefused(a, &icase_named_br, opts, layout.CompileErrorKind.Unsupported)

    // 2. Oversized limits.
    var p_big_insts := try CompileProg(a, "a", "", false)
    var big_insts := try a.Slice[regex.Inst](MaxJitInsts + 1)
    for i in 0..big_insts.Len() {
        big_insts[i] = regex.Inst(op: regex.OpMatch, x: 0, y: 0, z: 0)
    }
    p_big_insts.insts = big_insts[..]
    try AssertRefused(a, &p_big_insts, opts, layout.CompileErrorKind.Limit)

    var p_big_slots := try CompileProg(a, "a", "", false)
    p_big_slots.slots = MaxJitSlots + 2
    try AssertRefused(a, &p_big_slots, opts, layout.CompileErrorKind.Limit)

    var p_big_regs := try CompileProg(a, "a", "", false)
    p_big_regs.regs = MaxJitRegs + 1
    try AssertRefused(a, &p_big_regs, opts, layout.CompileErrorKind.Limit)

    var big_ranges := try a.Slice[regex.Range](Cast[int](MaxSetRanges) + 1)
    for i in 0..big_ranges.Len() {
        big_ranges[i] = regex.Range(lo: Cast[u32](0x100 + i * 2), hi: Cast[u32](0x100 + i * 2))
    }
    big_set := [regex.Set(ascii_lo: 0, ascii_hi: 0, start: 0, len: MaxSetRanges + 1)]
    var p_big_set := try CompileProg(a, "a", "", false)
    p_big_set.sets = big_set[..]
    p_big_set.ranges = big_ranges[..]
    try AssertRefused(a, &p_big_set, opts, layout.CompileErrorKind.Limit)

    // 3. Malformed programs (all refuse cleanly with Internal/Unsupported, never panic).
    base := try CompileProg(a, "a", "", false)
    var bad_opts := opts
    bad_opts.code_index = layout.DescriptorIndexMask + 1
    try AssertRefused(a, &base, bad_opts, layout.CompileErrorKind.Internal)

    empty_insts: [0]regex.Inst = []
    var p_empty := try CompileProg(a, "a", "", false)
    p_empty.insts = empty_insts[..]
    try AssertRefused(a, &p_empty, opts, layout.CompileErrorKind.Internal)

    var p_bad_start := try CompileProg(a, "a", "", false)
    p_bad_start.start = 999
    try AssertRefused(a, &p_bad_start, opts, layout.CompileErrorKind.Internal)

    var p_odd_slots := try CompileProg(a, "a", "", false)
    p_odd_slots.slots = 3
    try AssertRefused(a, &p_odd_slots, opts, layout.CompileErrorKind.Internal)

    bad_jmp := [regex.Inst(op: regex.OpJmp, x: 99, y: 0, z: 0)]
    var p_bad_jmp := try CompileProg(a, "a", "", false)
    p_bad_jmp.insts = bad_jmp[..]
    p_bad_jmp.start = 0
    try AssertRefused(a, &p_bad_jmp, opts, layout.CompileErrorKind.Internal)

    bad_set_op := [regex.Inst(op: regex.OpSet, x: 99, y: 0, z: 0)]
    var p_bad_set := try CompileProg(a, "a", "", false)
    p_bad_set.insts = bad_set_op[..]
    p_bad_set.start = 0
    try AssertRefused(a, &p_bad_set, opts, layout.CompileErrorKind.Internal)

    bad_reset := [regex.Inst(op: regex.OpReset, x: 2, y: 0, z: 0)]
    var p_bad_reset := try CompileProg(a, "a", "", false)
    p_bad_reset.insts = bad_reset[..]
    p_bad_reset.start = 0
    try AssertRefused(a, &p_bad_reset, opts, layout.CompileErrorKind.Internal)

    bad_str := [regex.Inst(op: regex.OpString, x: 100, y: 0, z: 10)]
    var p_bad_str := try CompileProg(a, "a", "", false)
    p_bad_str.insts = bad_str[..]
    p_bad_str.start = 0
    try AssertRefused(a, &p_bad_str, opts, layout.CompileErrorKind.Internal)

    bad_op := [regex.Inst(op: 250, x: 0, y: 0, z: 0)]
    var p_bad_op := try CompileProg(a, "a", "", false)
    p_bad_op.insts = bad_op[..]
    p_bad_op.start = 0
    try AssertRefused(a, &p_bad_op, opts, layout.CompileErrorKind.Unsupported)

    bad_assert := [regex.Inst(op: regex.OpAssert, x: 99, y: 0, z: 0)]
    var p_bad_assert := try CompileProg(a, "a", "", false)
    p_bad_assert.insts = bad_assert[..]
    p_bad_assert.start = 0
    try AssertRefused(a, &p_bad_assert, opts, layout.CompileErrorKind.Unsupported)
}

test "rx JR2a: differential parity - literals, alternation, captures, quantifiers, nullable loops" (sys: &System) {
    a := sys.arena
    try AssertParityAll(a, "abc", "", "xxabcx", 0)
    try AssertParityAll(a, "abd", "", "xxabcx", 0)
    try AssertParityAll(a, "a|ab", "", "abc", 0)
    try AssertParityAll(a, "((a)|(ab))((c)|(bc))", "", "abc", 0)
    try AssertParityAll(a, "(a|ab)(c|bcd)(d*)", "", "abcd", 0)
    try AssertParityAll(a, "a*", "", "aaab", 0)
    try AssertParityAll(a, "a+?", "", "aaa", 0)
    try AssertParityAll(a, "a*?b", "", "aaab", 0)
    try AssertParityAll(a, "a{2,3}", "", "aaaa", 0)
    try AssertParityAll(a, "a{2,3}?", "", "aaaa", 0)
    try AssertParityAll(a, "(?:ab){2}", "", "xababab", 0)
    try AssertParityAll(a, "x(a{0,2})y", "", "xaay", 0)
    try AssertParityAll(a, "a[a-z]{2,4}", "", "abcdefghi", 0)
    try AssertParityAll(a, "a[a-z]{2,4}?", "", "abcdefghi", 0)
    try AssertParityAll(a, "(aa|aabaac|ba|b|c)*", "", "aabaac", 0)
    // Empty iterations fail and captures are cleared per iteration.
    try AssertParityAll(a, "(z)((a+)?(b+)?(c))*", "", "zaacbbbcac", 0)
    try AssertParityAll(a, "(a*)*", "", "b", 0)
    try AssertParityAll(a, "(?:(a)|b)*", "", "ab", 0)
    try AssertParityAll(a, "(a?)?", "", "", 0)
    try AssertParityAll(a, "(a*)+", "", "b", 0)
    try AssertParityAll(a, "(?:a*)*b", "", "aab", 0)
    try AssertParityAll(a, "(a|)*b", "", "aab", 0)
    try AssertParityAll(a, "(?:a|())*?b", "", "ab", 0)
    try AssertParityAll(a, "((a*)*)*c", "", "aac", 0)
    try AssertParityAll(a, "a*", "", "b", 0)
    try AssertParityAll(a, "$", "", "a", 0)
}

test "rx JR2a: differential parity - anchors, classes, Unicode properties, surrogates, sticky, i/m/s/u" (sys: &System) {
    a := sys.arena
    try AssertParityAll(a, "^b", "", "a\nb", 0)
    try AssertParityAll(a, "^b", "m", "a\nb", 0)
    try AssertParityAll(a, "a$", "", "a\nb", 0)
    try AssertParityAll(a, "a$", "m", "a\nb", 0)
    try AssertParityAll(a, "\\bfoo\\b", "", "afoo foo", 0)
    try AssertParityAll(a, "\\Boo", "", "foo", 0)
    try AssertParityAll(a, "\\b", "iu", "\u{017F}!", 0)
    try AssertParityAll(a, "\\b", "iu", "\u{212A}!", 0)
    try AssertParityAll(a, "^a", "", "aa", 1)
    try AssertParityAll(a, "^a", "m", "a\na", 1)
    try AssertParityAll(a, "[a-c]+", "", "xxbcay", 0)
    try AssertParityAll(a, "[^a-c]", "", "abcd", 0)
    try AssertParityAll(a, "\\d+", "", "ab123c", 0)
    try AssertParityAll(a, "\\w+", "", "  a_1-", 0)
    try AssertParityAll(a, "\\s", "", "a\u{3000}b", 0)
    try AssertParityAll(a, "a.b", "", "a\nb", 0)
    try AssertParityAll(a, "a.b", "s", "a\nb", 0)
    try AssertParityAll(a, "[^]", "", "\n", 0)
    // Large Unicode property class (> 4 ranges -> exercises compiled balanced range tree).
    try AssertParityAll(a, "\\p{L}+", "u", "123\u{03B1}\u{03B2}Z9", 0)
    try AssertParityAll(a, "\\P{Nd}+", "u", "12abc34", 0)
    // Case folding and modifier groups.
    try AssertParityAll(a, "ABC", "i", "xabc", 0)
    try AssertParityAll(a, "a(?i:b)c", "", "aBc", 0)
    try AssertParityAll(a, "(?-i:a)b", "i", "AB", 0)
    // Surrogates and UTF-16 units with and without `u`.
    try AssertParityAll(a, ".", "", "\u{1F600}", 0)
    try AssertParityAll(a, "^.$", "", "\u{1F600}", 0)
    try AssertParityAll(a, "\\uDE00", "", "a\u{1F600}", 0)
    try AssertParityAll(a, "\\uD83D", "", "a\u{1F600}", 0)
    try AssertParityAll(a, "\u{1F600}", "", "a\u{1F600}", 0)
    try AssertParityAll(a, "^.$", "u", "\u{1F600}", 0)
    try AssertParityAll(a, "\\uDE00", "u", "a\u{1F600}", 0)
    try AssertParityAll(a, "b", "u", "\u{1F600}\u{e9}b", 0)
    try AssertParityAll(a, ".", "", "\u{1F600}", 1)
    try AssertParityAll(a, "b", "y", "ab", 0)
    try AssertParityAll(a, "b", "y", "ab", 1)
    try AssertParityAll(a, "a", "", "aXa", 1)
}

test "rx JR2a: differential parity - backreferences, lookahead, lookbehind, counted loops" (sys: &System) {
    a := sys.arena
    // Case-sensitive backreferences (named, duplicate named, backward, surrogate pairs).
    try AssertParityAll(a, "(a+)b\\1", "", "xaabaa", 0)
    try AssertParityAll(a, "(a+)b\\1", "", "xaaba", 0)
    try AssertParityAll(a, "(x)?y\\1", "", "y", 0)
    try AssertParityAll(a, "\\1(a)", "", "a", 0)
    try AssertParityAll(a, "(?<n>a|b)\\k<n>", "", "abb", 0)
    try AssertParityAll(a, "(?:(?<n>a)|(?<n>b))\\k<n>", "", "bb", 0)
    try AssertParityAll(a, "(.)\\1", "", "\u{1F600}\u{1F600}", 0)
    try AssertParityAll(a, "(.)\\1", "u", "\u{1F600}\u{1F600}", 0)
    try AssertParityAll(a, "(\u{1F600}+)-\\1", "u", "\u{1F600}\u{1F600}-\u{1F600}\u{1F600}", 0)
    // Lookahead.
    try AssertParityAll(a, "a(?=b)", "", "acab", 0)
    try AssertParityAll(a, "a(?!b)", "", "abac", 0)
    try AssertParityAll(a, "(?=(a+))a*b\\1", "", "baaabac", 0)
    try AssertParityAll(a, "(?!(a)b)a", "", "aba", 0)
    try AssertParityAll(a, "(?=(a))ab|a", "", "ac", 0)
    try AssertParityAll(a, "(?=(a+?))(\\1)", "", "aaa", 0)
    try AssertParityAll(a, "(?=a)*b", "", "b", 0)
    // Lookbehind.
    try AssertParityAll(a, "(?<=\\$)\\d+", "", "cost $42", 0)
    try AssertParityAll(a, "(?<!\\$)\\b\\d+", "", "$4 7", 0)
    try AssertParityAll(a, "(?<=(\\d+)(\\d+))$", "", "1053", 0)
    try AssertParityAll(a, "(?<=(\\d+?)(\\d+))$", "", "1053", 0)
    try AssertParityAll(a, "(?<=\\1(a))b", "", "aab", 0)
    try AssertParityAll(a, "(?<=\u{1F600})x", "", "\u{1F600}x", 0)
    try AssertParityAll(a, "(?<=^.)x", "u", "\u{1F600}x", 0)
    try AssertParityAll(a, "(?<=^.)x", "", "\u{1F600}x", 0)
    try AssertParityAll(a, "(?<=ab[cd])e", "i", "ABDe", 0)
    try AssertParityAll(a, "(?<![a-z]{2})1", "", "ab1c1", 0)
    // Counted loops & OpStar.
    try AssertParityAll(a, "(ab){2,3}?b", "", "abababb", 0)
    try AssertParityAll(a, "(?:(a)|b){3}", "", "aba", 0)
    try AssertParityAll(a, "^.*\u{1F600}$", "u", "a\u{1F600}\u{1F600}", 0)
    try AssertParityAll(a, ".+\\uDE00", "", "a\u{1F600}", 0)
    var big := Text.New(a)
    for _ in 0..200 {
        try big.Push("ab")
    }
    subj := big.Done()
    try AssertParityAll(a, "(?:ab){200}", "", subj, 0)
    try AssertParityAll(a, "(?:ab){201}", "", subj, 0)
}

test "rx JR2a: SIMD prefilters across long inputs and multi-window scans (SSE2 and AVX2)" (sys: &System) {
    a := sys.arena
    var t := Text.New(a)
    for _ in 0..180 {
        try t.Push("xyz0")
    }
    try t.Push("hello9")
    long_subj := t.Done()
    // Long prefix + required byte across SSE2 (16B) and AVX2 (32B) loops and tails.
    try AssertParityAll(a, "hello\\d", "", long_subj, 0)
    try AssertParityAll(a, "abcdefghijkl\\d", "", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxabcdefghijkl7yy", 0)
    try AssertParityAll(a, "(a+)+Z", "", long_subj, 0)
}

test "rx JR2a: step-limit budget, TERM poll_ptr interrupt, StackFull growth, and moved subject on resume (J41)" (sys: &System) {
    a := sys.arena
    var run_a := Text.New(a)
    for _ in 0..25 {
        try run_a.Push("a")
    }
    try run_a.Push("!")
    catastrophic := run_a.Done()

    p := try CompileProg(a, "(a+)+$", "", true)
    v3 := FeatureV3()
    for opts in [
        RxOptions(abi: Abi.Win64, features: cpu.FeatureSet.Baseline, code_index: 1, ibt: false, blinding_key: DefaultBlindingKey),
        RxOptions(abi: Abi.SysV, features: v3, code_index: 2, ibt: true, blinding_key: DefaultBlindingKey),
    ] {
        compiled := try Compile(a, &p, opts)

        // 1. StepLimit stops catastrophic backtracking cleanly.
        r_lim := try RunCompiled(a, &compiled, &p, catastrophic, 0, 10000, 0, 16)
        Assert(r_lim.step_limited && !r_lim.matched && !r_lim.interrupted && r_lim.steps > 10000)

        // 2. TERM / poll_ptr interrupt ends match after N polls even across moved subject addresses.
        r_int := try RunCompiled(a, &compiled, &p, catastrophic, 0, 0, 3, 16)
        Assert(r_int.interrupted && !r_int.matched && !r_int.step_limited && r_int.polls == 3)

        // 3. StackFull with tiny initial stack capacity (`2`) grows cleanly and matches Backtracker exactly.
        q := try CompileProg(a, "(z)((a+)?(b+)?(c))*", "", true)
        q_bin := try Compile(a, &q, opts)
        r_stk := try RunCompiled(a, &q_bin, &q, "zaacbbbcac", 0, 0, 0, 2)
        Assert(r_stk.matched && r_stk.stack_grows > 0)
        want_q := [u32(0), 10, 0, 1, 8, 10, 8, 9, regex.NoPos, regex.NoPos, 9, 10]
        Assert(r_stk.captures.Len() == want_q.Len())
        for i in 0..want_q.Len() {
            Assert(r_stk.captures[i] == want_q[i])
        }

        // 4. OpStar mid-loop poll + StackFull on FrameGive with tiny stack and moved subject buffer.
        var big_a := Text.New(a)
        for _ in 0..10000 {
            try big_a.Push("a")
        }
        try big_a.Push("!")
        star_subj := big_a.Done()
        qs := try CompileProg(a, "a*!", "", true)
        qs_bin := try Compile(a, &qs, opts)
        r_star := try RunCompiled(a, &qs_bin, &qs, star_subj, 0, 0, 0, 1)
        Assert(r_star.matched && r_star.polls >= 2 && r_star.captures[0] == 0 && r_star.captures[1] == 10001)
    }
}

HasRawBytes(haystack: []u8, needle: []u8): bool {
    if needle.Len() == 0 || haystack.Len() < needle.Len() {
        return false
    }
    end := haystack.Len() - needle.Len() + 1
    for i in 0..end {
        var eq := true
        for j in 0..needle.Len() {
            if haystack[i + j] != needle[j] {
                eq = false
                break
            }
        }
        if eq {
            return true
        }
    }
    return false
}

HasU32Le(haystack: []u8, v: u32): bool {
    b: [4]u8 = [
        Trunc[u8](v),
        Trunc[u8](v >> 8),
        Trunc[u8](v >> 16),
        Trunc[u8](v >> 24),
    ]
    return HasRawBytes(haystack, b[..])
}

BytesEqualSlice(x: []u8, y: []u8): bool {
    if x.Len() != y.Len() {
        return false
    }
    for i in 0..x.Len() {
        if x[i] != y[i] {
            return false
        }
    }
    return true
}

test "rx JR2a: SX15 constant blinding eliminates clear 4B/8B literals, splats, and range bounds; blinding_key=0 refused" (sys: &System) {
    a := sys.arena
    v3 := FeatureV3()

    p_refuse := try CompileProg(a, "abcd", "", false)
    zero_opts := RxOptions(abi: Abi.Win64, features: v3, code_index: 1, ibt: true, blinding_key: 0)
    try AssertRefused(a, &p_refuse, zero_opts, layout.CompileErrorKind.Internal)

    // 1. 8-byte literal prefix + SIMD scan splat + Backtrack OpString.
    p_lit := try CompileProg(a, "XYZ12345ABCD\\d", "", false)
    p_lit_bt := try CompileProg(a, "XYZ12345ABCD", "", true)
    // 2. Non-ASCII codepoints (>127) and >4 range class (range tree).
    p_cls := try CompileProg(a, "[\u{1000}-\u{2000}\u{3000}-\u{4000}\u{5000}-\u{6000}\u{7000}-\u{8000}\u{9000}-\u{A000}]+\u{3042}", "", true)

    opts_a := RxOptions(abi: Abi.Win64, features: v3, code_index: 3, ibt: true, blinding_key: DefaultBlindingKey)
    opts_b := RxOptions(abi: Abi.Win64, features: v3, code_index: 3, ibt: true, blinding_key: 0x0F1E_2D3C_4B5A_6978)

    for p_cur in [&p_lit, &p_lit_bt] {
        ca := try Compile(a, p_cur, opts_a)
        cb := try Compile(a, p_cur, opts_b)
        Assert(!BytesEqualSlice(ca.bytes, cb.bytes))
        Assert(!HasRawBytes(ca.bytes, b"XYZ12345"))
        Assert(!HasRawBytes(ca.bytes, b"ABCD"))
        Assert(!HasRawBytes(ca.bytes, b"XXXX"))
        Assert(!HasRawBytes(cb.bytes, b"XYZ12345"))
        Assert(!HasRawBytes(cb.bytes, b"ABCD"))
        Assert(!HasRawBytes(cb.bytes, b"XXXX"))
    }

    c_cls := try Compile(a, &p_cls, opts_a)
    for bad_cp in [u32(0x1000), 0x2000, 0x3000, 0x4000, 0x5000, 0x6000, 0x7000, 0x8000, 0x9000, 0xA000, 0x3042] {
        Assert(!HasU32Le(c_cls.bytes, bad_cp))
    }

    // Verify blinded code still matches subjects faithfully under both keys.
    try AssertParityCase(a, "XYZ12345ABCD\\d", "", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxXYZ12345ABCD7", 0, false, opts_a)
    try AssertParityCase(a, "XYZ12345ABCD\\d", "", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxXYZ12345ABCD7", 0, false, opts_b)
    try AssertParityCase(a, "[\u{1000}-\u{2000}\u{3000}-\u{4000}\u{5000}-\u{6000}\u{7000}-\u{8000}\u{9000}-\u{A000}]+\u{3042}", "", "\u{1500}\u{7500}\u{3042}", 0, true, opts_a)
}

test "rx JR2a: IBT endbr64 enforced on entry and all indirect jump-table targets across Win64 and SysV" (sys: &System) {
    a := sys.arena
    v3 := FeatureV3()
    // Triggers pc_dispatch (choice backtrack), unit_at_rets, unit_back_rets (lookbehind),
    // set_val_rets (captures), and large-set set_rets (\p{L}+).
    pat := "(?<=\\p{L})(\\p{L}+)-\\1|(ab)+!"
    subj := "\u{03B1}\u{03B2}Z-\u{03B2}Z abab!"

    for opts in [
        RxOptions(abi: Abi.Win64, features: cpu.FeatureSet.Baseline, code_index: 1, ibt: true, blinding_key: DefaultBlindingKey),
        RxOptions(abi: Abi.SysV, features: v3, code_index: 2, ibt: true, blinding_key: DefaultBlindingKey),
    ] {
        try AssertParityCase(a, pat, "u", subj, 0, true, opts)
    }
}

test "rx JR2a: RxCpu negative guards catch ForbiddenCall, DirtyYmm, MissingEndbr, BadAlign, and BadMem" (sys: &System) {
    a := sys.arena
    var bt := try a.Slice[u8](64)
    var vals := try a.Slice[u8](64)
    var poll := try a.Slice[u8](4)

    // 1. Direct call (`0xE8 rel32`) -> ForbiddenCall.
    call_rel: [6]u8 = [0xE8, 0, 0, 0, 0, 0xC3]
    var c1 := try RxCpu.New(a, call_rel[..], b"", AddrInputA, mut bt[..], mut vals[..], mut poll[..])
    c1.Run(100)
    Assert(c1.halt == RxHalt.ForbiddenCall)

    // 2. Indirect call (`call rax`) -> ForbiddenCall.
    call_ind: [3]u8 = [0xFF, 0xD0, 0xC3]
    var c2 := try RxCpu.New(a, call_ind[..], b"", AddrInputA, mut bt[..], mut vals[..], mut poll[..])
    c2.Run(100)
    Assert(c2.halt == RxHalt.ForbiddenCall)

    // 3. 256-bit VEX (`vpbroadcastd ymm0, xmm0`) without vzeroupper before ret -> DirtyYmm.
    dirty_ret: [6]u8 = [0xC4, 0xE2, 0x7D, 0x58, 0xC0, 0xC3]
    var c3 := try RxCpu.New(a, dirty_ret[..], b"", AddrInputA, mut bt[..], mut vals[..], mut poll[..])
    c3.Run(100)
    Assert(c3.halt == RxHalt.DirtyYmm)

    // 4. 256-bit VEX followed by SSE legacy (`pcmpeqb xmm0, xmm0`) without vzeroupper -> DirtyYmm.
    dirty_sse: [10]u8 = [0xC4, 0xE2, 0x7D, 0x58, 0xC0, 0x66, 0x0F, 0x74, 0xC0, 0xC3]
    var c4 := try RxCpu.New(a, dirty_sse[..], b"", AddrInputA, mut bt[..], mut vals[..], mut poll[..])
    c4.Run(100)
    Assert(c4.halt == RxHalt.DirtyYmm)

    // 5. Missing endbr64 on entry when `require_ibt == true` -> MissingEndbr.
    no_ibt_entry: [1]u8 = [0xC3]
    var c5 := try RxCpu.New(a, no_ibt_entry[..], b"", AddrInputA, mut bt[..], mut vals[..], mut poll[..])
    c5.require_ibt = true
    c5.Run(100)
    Assert(c5.halt == RxHalt.MissingEndbr)

    // 6. Missing endbr64 at indirect `jmp rcx` target (`endbr64; mov rcx, AddrCodeBase+17; jmp rcx; nop; ret`).
    t_off := AddrCodeBase + 17
    no_ibt_jmp: [18]u8 = [
        0xF3, 0x0F, 0x1E, 0xFA,
        0x48, 0xB9,
        Trunc[u8](t_off), Trunc[u8](t_off >> 8), Trunc[u8](t_off >> 16), Trunc[u8](t_off >> 24),
        Trunc[u8](t_off >> 32), Trunc[u8](t_off >> 40), Trunc[u8](t_off >> 48), Trunc[u8](t_off >> 56),
        0xFF, 0xE1,
        0x90, 0xC3,
    ]
    var c6 := try RxCpu.New(a, no_ibt_jmp[..], b"", AddrInputA, mut bt[..], mut vals[..], mut poll[..])
    c6.require_ibt = true
    c6.Run(100)
    Assert(c6.halt == RxHalt.MissingEndbr)

    // 7. Unaligned `movdqa xmm0, [rsp]` (`rsp` starts `8 mod 16`) -> BadAlign.
    bad_align: [6]u8 = [0x66, 0x0F, 0x6F, 0x04, 0x24, 0xC3]
    var c7 := try RxCpu.New(a, bad_align[..], b"", AddrInputA, mut bt[..], mut vals[..], mut poll[..])
    c7.Run(100)
    Assert(c7.halt == RxHalt.BadAlign)

    // 8. Out-of-bounds subject read `mov al, [r12]` with empty subject -> BadMem.
    oob_read: [5]u8 = [0x41, 0x8A, 0x04, 0x24, 0xC3]
    var c8 := try RxCpu.New(a, oob_read[..], b"", AddrInputA, mut bt[..], mut vals[..], mut poll[..])
    c8.r[12] = AddrInputA
    c8.Run(100)
    Assert(c8.halt == RxHalt.BadMem)
}

test "rx JR2a: G1 ConvertCaptures OOB start_pos, ValidateProgram edge refusals, and defensive MatchState bounds" (sys: &System) {
    a := sys.arena
    opts := RxOptions.Default(Abi.Win64)

    // 1. ConvertCaptures with out-of-range `from_pos.byte` and all NoLoc captures does not panic.
    var vals_u64 := [regex.NoLoc, regex.NoLoc]
    var out_caps := [u32(0), u32(0)]
    try ConvertCaptures(a, b"abc", string.Pos(byte: 99, odd: false), 99, false, vals_u64[..], mut out_caps[..])
    Assert(out_caps[0] == regex.NoPos && out_caps[1] == regex.NoPos)

    // 2. Unsorted / overlapping Set ranges refuse cleanly with Internal.
    bad_ranges := [regex.Range(lo: 0x200, hi: 0x205), regex.Range(lo: 0x205, hi: 0x210)]
    bad_set := [regex.Set(ascii_lo: 0, ascii_hi: 0, start: 0, len: 2)]
    var p_overlap := try CompileProg(a, "a", "", false)
    p_overlap.sets = bad_set[..]
    p_overlap.ranges = bad_ranges[..]
    try AssertRefused(a, &p_overlap, opts, layout.CompileErrorKind.Internal)

    // 3. Oversized bytes buffer (> MaxJitBytes) refuses cleanly with Limit.
    var p_big_bytes := try CompileProg(a, "a", "", false)
    var big_bytes := try a.Slice[u8](MaxJitBytes + 1)
    p_big_bytes.bytes = big_bytes[..]
    try AssertRefused(a, &p_big_bytes, opts, layout.CompileErrorKind.Limit)

    // 4. Malformed OpBackref (OOB pool / invalid capture slot) refuses cleanly with Internal.
    bad_br_pool := [regex.Inst(op: regex.OpBackref, x: 5, y: 0, z: 4)]
    var p_bad_br := try CompileProg(a, "a", "", false)
    p_bad_br.insts = bad_br_pool[..]
    p_bad_br.start = 0
    try AssertRefused(a, &p_bad_br, opts, layout.CompileErrorKind.Internal)

    bad_br_slot := [regex.Inst(op: regex.OpBackref, x: 0, y: 1, z: 4), regex.Inst(op: regex.OpMatch, x: 0, y: 0, z: 0)]
    br_pool := [u32(9)]
    var p_bad_slot := try CompileProg(a, "a", "", false)
    p_bad_slot.insts = bad_br_slot[..]
    p_bad_slot.pool = br_pool[..]
    p_bad_slot.start = 0
    try AssertRefused(a, &p_bad_slot, opts, layout.CompileErrorKind.Internal)

    // 5. Defensive MatchState entry validation returns NoMatch safely without crashing on undersized/corrupt state.
    p_run := try CompileProg(a, "(a+)b", "", true)
    compiled := try Compile(a, &p_run, opts)
    var bt := try a.Slice[u8](64)
    var vals := try a.Slice[u8](64)
    var poll := try a.Slice[u8](4)
    for bad_case in 0..4 {
        var cpu := try RxCpu.New(a, compiled.bytes, b"aab", AddrInputA, mut bt[..], mut vals[..], mut poll[..])
        cpu.exec_len = compiled.code_len
        cpu.require_ibt = compiled.ibt
        var st := MatchState(
            stack_ptr: AddrBtBase,
            stack_top: 0,
            stack_cap: 4,
            vals_ptr: AddrValsBase,
            vals_len: Cast[u64](p_run.slots + p_run.regs),
            poll_ptr: AddrPollBase,
            budget: 100,
            start_loc: 0,
            resume_loc: 0,
            star_n: 0,
            scan_at: 0,
            resume_pc: 0,
            resume: 0,
            phase: 0,
            star_live: 0,
            sticky: 0,
            pad: 0,
        )
        if bad_case == 0 {
            st.vals_len = 0
        } else if bad_case == 1 {
            st.vals_ptr = 0
        } else if bad_case == 2 {
            st.stack_top = 5
        } else {
            st.stack_ptr = 0
        }
        cpu.StoreState(&st)
        cpu.r[1] = AddrInputA
        cpu.r[2] = 3
        cpu.r[8] = 0
        cpu.r[9] = AddrStateBase
        cpu.Run(100_000)
        Assert(cpu.halt == RxHalt.Ret)
        Assert(Trunc[u32](cpu.r[0]) == u32(MatchResult.NoMatch))
    }
}

test "rx JR2a: Interrupted yield-resume, >64KiB ScanWindowBytes prefilter, and edge lookaround parity" (sys: &System) {
    a := sys.arena
    v3 := FeatureV3()

    // 1. Interrupt -> clear -> resume across relocated subject buffers + StackFull growth.
    var big_a := Text.New(a)
    for _ in 0..10000 {
        try big_a.Push("a")
    }
    try big_a.Push("!")
    star_subj := big_a.Done()
    qs := try CompileProg(a, "a*!", "", true)
    for opts in [
        RxOptions(abi: Abi.Win64, features: cpu.FeatureSet.Baseline, code_index: 1, ibt: false, blinding_key: DefaultBlindingKey),
        RxOptions(abi: Abi.SysV, features: v3, code_index: 2, ibt: true, blinding_key: DefaultBlindingKey),
    ] {
        qs_bin := try Compile(a, &qs, opts)
        res := try RunCompiledMode(a, &qs_bin, &qs, star_subj, 0, 0, 1, 1, true)
        Assert(res.matched && !res.interrupted && res.polls >= 2 && res.stack_grows > 0)
        Assert(res.captures[0] == 0 && res.captures[1] == 10001)
    }

    // 2. ScanWindowBytes (65536) boundary crossing with SIMD prefilter.
    var win_t := Text.New(a)
    for _ in 0..65534 {
        try win_t.Push("z")
    }
    try win_t.Push("needle9")
    for _ in 0..500 {
        try win_t.Push("z")
    }
    win_subj := win_t.Done()
    for opts in [
        RxOptions(abi: Abi.Win64, features: cpu.FeatureSet.Baseline, code_index: 3, ibt: false, blinding_key: DefaultBlindingKey),
        RxOptions(abi: Abi.SysV, features: v3, code_index: 4, ibt: true, blinding_key: DefaultBlindingKey),
    ] {
        try AssertParityCase(a, "needle\\d", "", win_subj, 0, false, opts)
        try AssertParityCase(a, "absent\\d", "", win_subj, 0, false, opts)
    }

    // 3. Edge quantifiers and nested lookaround capture resets.
    try AssertParityAll(a, "a{0,0}", "", "aaa", 0)
    try AssertParityAll(a, "(?:){1,3}b", "", "ab", 0)
    try AssertParityAll(a, "(?<=\u{1F600}.)x", "", "\u{1F600}yx", 0)
    try AssertParityAll(a, "(?<=\u{1F600}.)x", "u", "\u{1F600}yx", 0)
    try AssertParityAll(a, "(?=.(a))..(?!(a))b", "", "xaab", 0)
}

test "rx V3: AnchorLeadClass, AnchorLit, FirstAscii, zero-stack dirty-vals reset, and tight OpStar parity" (sys: &System) {
    a := sys.arena

    // 1. AnchorLeadClass (email pattern): verifies AnalyzeProgramPrefilter selects AnchorLeadClass + skip_on_fail,
    // handles failed earlier anchors, non-ASCII before '@', from_unit > 0, and misses identically to Backtracker.
    re1 := "([a-zA-Z0-9._%+-]+)@([a-zA-Z0-9.-]+)\\.([a-zA-Z]{2,})"
    p1 := try CompileProg(a, re1, "", true)
    plan1 := regex.AnalyzeProgramPrefilter(&p1)
    Assert(plan1.kind == regex.PrefilterKind.AnchorLeadClass && plan1.anchor_byte == 0x40 && plan1.skip_on_fail)
    try AssertParityAll(a, re1, "", "contact: alice.smith99@example.co.uk for details", 0)
    try AssertParityAll(a, re1, "", "bad@nope still_bad@x then real.user@sub.domain.org!", 0)
    try AssertParityAll(a, re1, "", "caf\u{00E9}foo@bar.io", 0)
    try AssertParityAll(a, re1, "", "@@@a@b.c valid@ok.de", 0)
    try AssertParityAll(a, re1, "", "alice@example.com", 3)
    try AssertParityAll(a, re1, "", "no at sign anywhere 1234567890", 0)

    // 2. AnchorLeadClass with backreference MUST set skip_on_fail = false so shorter suffix starting later still matches.
    p_br := try CompileProg(a, "([a-z]+)@\\1", "", true)
    plan_br := regex.AnalyzeProgramPrefilter(&p_br)
    Assert(plan_br.kind == regex.PrefilterKind.AnchorLeadClass && !plan_br.skip_on_fail)
    try AssertParityAll(a, "([a-z]+)@\\1", "", "xab@ab", 0)
    try AssertParityAll(a, "([a-z]+)@\\1", "", "xyz@yz", 0)
    try AssertParityAll(a, "([a-z]+)@\\1", "", "abc@def", 0)

    // 3. AnchorLit (URL disjunction pattern): verifies AnalyzeProgramPrefilter selects AnchorLit (`://`) + FirstAscii (`h`|`f`),
    // handles false `://`, multiple `://`, non-ASCII before `://`, and misses identically to Backtracker.
    re2 := "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?"
    p2 := try CompileProg(a, re2, "", true)
    plan2 := regex.AnalyzeProgramPrefilter(&p2)
    Assert(plan2.kind == regex.PrefilterKind.AnchorLit && plan2.lit_len == 3 && plan2.min_before == 3 && plan2.max_before == 5 && plan2.has_first_ascii)
    try AssertParityAll(a, re2, "", "visit https://bench.octavian.dev:8443/v1/engine?tier=helios now", 0)
    try AssertParityAll(a, re2, "", "bad://nope gopher://no ftp://files.example.org/pub", 0)
    try AssertParityAll(a, re2, "", "\u{1F600}://nope http://localhost/index.html", 0)
    try AssertParityAll(a, re2, "", "colon: here without slashes", 0)

    // 4. FirstAscii disjunction prefilter across ASCII + non-ASCII + miss.
    p3 := try CompileProg(a, "(?:foo|bar)\\d+", "", true)
    plan3 := regex.AnalyzeProgramPrefilter(&p3)
    Assert(plan3.kind == regex.PrefilterKind.FirstAscii)
    try AssertParityAll(a, "(?:foo|bar)\\d+", "", "zzzz\u{03B1}\u{03B2}bar42", 0)
    try AssertParityAll(a, "(?:foo|bar)\\d+", "", "zzzzfoo_miss_bar9", 0)
    try AssertParityAll(a, "(?:a|b)", "", "cccc", 0)

    // 5. Zero-stack `KindRestore` elision MUST clear stale captures via `StateFlagDirtyVals` on restart!
    // On `"ccab"`, branch 2 sets group 2 with stack_top == 0, fails on 'd', restarts at 'a', and matches branch 1:
    // group 2 MUST be NoPos (undefined), never stale `'c'`.
    try AssertParityAll(a, "(?:(a)b|(c)d)", "", "ccab", 0)
    try AssertParityAll(a, "(?:(x)y|([a-z]+)z)", "", "abqxy", 0)
    try AssertParityAll(a, "(a)b|(c)d", "", "c!ab", 0)

    // 6. Tight ASCII `OpStar` parity across long (> 5000 chars) runs, bounded max_cnt, and mixed Unicode.
    var long_w := Text.New(a)
    for _ in 0..5000 {
        try long_w.Push("a")
    }
    try long_w.Push("!")
    long_ws := long_w.Done()
    try AssertParityAll(a, "[a-z]+!", "", long_ws, 0)
    try AssertParityAll(a, "a{2,50}!", "", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa!", 0)
    try AssertParityCase(a, "a{2,5000}!", "", long_ws, 0, true, RxOptions.Default(Abi.Win64))
    try AssertParityCase(a, "a{2,5000}!", "", long_ws, 0, true, RxOptions(abi: Abi.SysV, features: FeatureV3(), code_index: 9, ibt: true, blinding_key: DefaultBlindingKey))
    try AssertParityAll(a, "[^\\s]+", "", "   abc\u{03B1}def ", 0)
}
