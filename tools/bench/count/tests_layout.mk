// Why: Verifies `WalkPath`, `ParsePdbPublic`, and `CountCallsTo` for fast-path span, taken-branch, and out-of-line helper detection.
// What: Three `test` blocks over `THandler` and `SLoop` disassembly fixtures and a `llvm-pdbutil` publics fixture.
// How: Checks both call-free threaded handler paths and loop-head return arms, plus absent symbols and unreachable entries.

// A T handler: entry, a bounds check whose taken side is the cold panic, a jump forward over a cold block, the
// dispatch. Path: 1000, 1003, 1009 (jmp, taken) -> 1020, 1023 (dispatch): 5 instructions, 1 taken branch, span
// 0x1000..0x1026.
const THandler: str = "140001000: 48 39 d1                    \tcmpq\t%rdx, %rcx\n140001003: 0f 86 27 00 00 00           \tjbe\t0x140001030 <.text+0x30>\n140001009: eb 15                       \tjmp\t0x140001020 <.text+0x20>\n14000100b: 90                          \tnop\n140001020: 48 ff c2                    \tincq\t%rdx\n140001023: ff 24 c1                    \tjmpq\t*(%rcx,%rax,8)\n140001026: cc                          \tint3\n140001030: e8 cb 0f 00 00              \tcallq\t0x140002000 <.text+0x1000>\n"

// An S loop: the head at 2000 dispatches; the arm at 2010 jumps to a shared tail at 2030, which returns to the head.
const SLoop: str = "140002000: 0f b6 04 17                 \tmovzbl\t(%rdi,%rdx), %eax\n140002004: ff 24 c1                    \tjmpq\t*(%rcx,%rax,8)\n140002010: 48 8b 06                    \tmovq\t(%rsi), %rax\n140002013: eb 1b                       \tjmp\t0x140002030 <.text+0x30>\n140002030: 48 89 07                    \tmovq\t%rax, (%rdi)\n140002033: 48 83 c2 03                 \taddq\t$0x3, %rdx\n140002037: eb c7                       \tjmp\t0x140002000 <.text+0x0>\n"

test "layout: a T handler's fast path skips the cold panic, counts its taken jump and spans its bytes" (sys: &System) {
    insns := ParseObjdumpDisasm(sys.arena, THandler).Must()
    p := WalkPath(sys.arena, insns.Items(), 0x140001000, 0, 0x140001000, 0x140001035).Must()
    Assert(p.insns == 5)
    Assert(p.taken == 1)
    Assert(p.span_bytes == 0x26)
}

test "layout: an S arm ends at the loop's head (not counted), through its shared tail" (sys: &System) {
    insns := ParseObjdumpDisasm(sys.arena, SLoop).Must()
    p := WalkPath(sys.arena, insns.Items(), 0x140002010, 0x140002000, 0x140002000, 0x140002039).Must()
    // 2010, 2013 (jmp, taken), 2030, 2033, 2037 (the jump back, the dispatch): 5 instructions, 1 taken branch,
    // span 0x2010..0x2039.
    Assert(p.insns == 5)
    Assert(p.taken == 1)
    Assert(p.span_bytes == 0x29)
    // An entry the range does not hold, and a head never reached, give no path.
    Assert(WalkPath(sys.arena, insns.Items(), 0x140002011, 0x140002000, 0x140002000, 0x140002039).Must().insns == 0)
    Assert(WalkPath(sys.arena, insns.Items(), 0x140002030, 0x140002010, 0x140002000, 0x140002039).Must().insns == 0)
}

test "layout: a public's address and the calls to it; a missing name reads as inlined" (sys: &System) {
    a := sys.arena
    pubs := "  5964 | S_PUB32 [size = 44] `mk.oct_base.bits.ReadU64LE`\n           flags = function, addr = 0001:0000\n  6012 | S_PUB32 [size = 40] `mk.std.rt.PanicAt`\n           flags = function, addr = 0001:4096\n"
    at := ParsePdbPublic(a, pubs, "mk.std.rt.PanicAt").Must().Must()
    Assert(at.seg == 1 && at.off == 4096)
    Assert(ParsePdbPublic(a, pubs, "mk.oct_exec.rt.GenericAdd").Must().IsNone())
    insns := ParseObjdumpDisasm(a, THandler).Must()
    Assert(CountCallsTo(insns.Items(), 0x140002000) == 1)
    Assert(CountCallsTo(insns.Items(), 0x140003000) == 0)
    p := WalkPath(a, insns.Items(), 0x140001000, 0, 0x140001000, 0x140001035).Must()
    uses := [SymbolUse(name: "mk.std.rt.PanicAt", present: true, calls: 1), SymbolUse(name: "GenericAdd", present: false, calls: 0)]
    txt := FormatLayout(a, 0x140001000, &p, uses[..]).Must()
    Assert(txt.Has("fast_path_insns: 5\n"))
    Assert(txt.Has("fast_path_span_bytes: 38\n"))
    Assert(txt.Has("taken_branches: 1\n"))
    Assert(txt.Has("symbol mk.std.rt.PanicAt: out of line, 1 calls in range\n"))
    Assert(txt.Has("symbol GenericAdd: inlined or absent, 0 calls in range\n"))
}
