// Why: Verifies x86-64 disassembly parsing, call-free fast-path selection, frame-pointer stack accounting, call-setup filtering, and PDB symbol parsing in `count`.
// What: Five `test` blocks covering `OpLoad`, become-dispatched handlers, call-free vs call-through dispatch paths, `rbp`/`rsp` stack counting, and hex/PDB parsing.
// How: Feeds hand-counted `llvm-objdump` and `llvm-pdbutil` fixtures directly into `AnalyzeDisasm`, `ParseHexRange`, and `ParsePdbProcRange`.

test "OpLoad hand-counted disassembly matches AnalyzeDisasm" (sys: &System) {
    disasm := "140001050: 48 83 ec 28                 \tsubq\t$0x28, %rsp\n140001054: 39 11                       \tcmpl\t%edx, (%rcx)\n140001056: 75 0e                       \tjne\t0x140001066 <.text+0x66>\n140001058: 41 83 e0 03                 \tandl\t$0x3, %r8d\n14000105c: 4a 8b 44 c1 08              \tmovq\t0x8(%rcx,%r8,8), %rax\n140001061: 48 83 c4 28                 \taddq\t$0x28, %rsp\n140001065: c3                          \tretq\n140001066: 44 89 c0                    \tmovl\t%r8d, %eax\n140001069: 83 e0 01                    \tandl\t$0x1, %eax\n14000106c: 4c 8d 0d c5 bf 00 00        \tleaq\t0xbfc5(%rip), %r9       # 0x14000d038\n140001073: 41 ff 14 c1                 \tcallq\t*(%r9,%rax,8)\n140001077: 48 ff c0                    \tincq\t%rax\n14000107a: 48 83 c4 28                 \taddq\t$0x28, %rsp\n14000107e: c3                          \tretq\n"
    insns := ParseObjdumpDisasm(sys.arena, disasm).Must()
    rep := AnalyzeDisasm(sys.arena, "main::OpLoad", 0x140001050, 0x14000107F, insns.Items()).Must()
    Assert(rep.total_insns == 14)
    Assert(rep.has_fast_path)
    Assert(rep.fast_path_insns == 7)
    Assert(rep.stack_total == 0)
    Assert(rep.stack_rsp == 0)
    Assert(rep.stack_rbp == 0)
    Assert(rep.frame_bytes == 40)
    Assert(rep.call_sites.Items().Len() == 1)
    Assert(rep.call_sites.Items()[0].addr == 0x140001073)
    Assert(rep.call_sites.Items()[0].setup_insns == 2)
}

test "H1 become-dispatched handler hand-counted disassembly matches AnalyzeDisasm" (sys: &System) {
    disasm := "140001000: 48 83 ec 28                 \tsubq\t$0x28, %rsp\n140001004: 48 3b 51 08                 \tcmpq\t0x8(%rcx), %rdx\n140001008: 7d 22                       \tjge\t0x14000102c <.text+0x2c>\n14000100a: 73 28                       \tjae\t0x140001034 <.text+0x34>\n14000100c: 48 8b 01                    \tmovq\t(%rcx), %rax\n14000100f: 0f b6 04 10                 \tmovzbl\t(%rax,%rdx), %eax\n140001013: 83 e0 01                    \tandl\t$0x1, %eax\n140001016: 4c 8d 0d e3 bf 00 00        \tleaq\t0xbfe3(%rip), %r9       # 0x14000d000\n14000101d: 48 ff c2                    \tincq\t%rdx\n140001020: 49 83 c0 03                 \taddq\t$0x3, %r8\n140001024: 48 83 c4 28                 \taddq\t$0x28, %rsp\n140001028: 49 ff 24 c1                 \tjmpq\t*(%r9,%rax,8)\n14000102c: 4c 89 c0                    \tmovq\t%r8, %rax\n14000102f: 48 83 c4 28                 \taddq\t$0x28, %rsp\n140001033: c3                          \tretq\n140001034: 48 8d 15 e5 bf 00 00        \tleaq\t0xbfe5(%rip), %rdx      # 0x14000d020\n14000103b: b9 02 00 00 00              \tmovl\t$0x2, %ecx\n140001040: e8 3b 53 00 00              \tcallq\t0x140006380 <.text+0x5380>\n140001045: cc                          \tint3\n"
    insns := ParseObjdumpDisasm(sys.arena, disasm).Must()
    rep := AnalyzeDisasm(sys.arena, "main::H1", 0x140001000, 0x140001046, insns.Items()).Must()
    Assert(rep.total_insns == 19)
    Assert(rep.has_fast_path)
    Assert(rep.fast_path_insns == 12)
    Assert(rep.stack_total == 0)
    Assert(rep.stack_rsp == 0)
    Assert(rep.stack_rbp == 0)
    Assert(rep.frame_bytes == 40)
    Assert(rep.call_sites.Items().Len() == 1)
    Assert(rep.call_sites.Items()[0].addr == 0x140001040)
    Assert(rep.call_sites.Items()[0].setup_insns == 3)
}

test "L-317: call-free fast path beats shorter call-then-dispatch, and call-only handler reports none" (sys: &System) {
    // Shorter path (fall-through) calls helper then dispatches (4 insns); longer taken path has NO call (5 insns).
    disasm_mixed := "140003000: 85 c9                       \ttestl\t%ecx, %ecx\n140003002: 74 0a                       \tje\t0x14000300e\n140003004: e8 00 01 00 00              \tcallq\t0x140003109\n140003009: ff 20                       \tjmpq\t*(%rax)\n14000300e: 48 ff c2                    \tincq\t%rdx\n140003011: 48 ff c2                    \tincq\t%rdx\n140003014: ff 20                       \tjmpq\t*(%rax)\n"
    insns_m := ParseObjdumpDisasm(sys.arena, disasm_mixed).Must()
    rep_m := AnalyzeDisasm(sys.arena, "MixedHandler", 0x140003000, 0x140003016, insns_m.Items()).Must()
    Assert(rep_m.has_fast_path)
    Assert(rep_m.fast_path_insns == 5)

    // Handler where every path to dispatch goes through a call has NO fast path.
    disasm_none := "140003100: 48 89 d1                    \tmovq\t%rdx, %rcx\n140003103: e8 10 00 00 00              \tcallq\t0x140003118\n140003108: ff 20                       \tjmpq\t*(%rax)\n"
    insns_n := ParseObjdumpDisasm(sys.arena, disasm_none).Must()
    rep_n := AnalyzeDisasm(sys.arena, "CallOnlyHandler", 0x140003100, 0x14000310A, insns_n.Items()).Must()
    Assert(!rep_n.has_fast_path)
    txt := FormatReport(sys.arena, &rep_n).Must()
    Assert(Contains(txt, "fast_path_insns: none (no call-free path to dispatch)"))
}

test "L-315 (2): rbp accesses counted only with frame pointer prologue; cmp/test excluded from call setup" (sys: &System) {
    // With frame pointer (`movq %rsp, %rbp`), both rsp and rbp memory ops count (lea excluded).
    disasm_fp := "140002000: 55                          \tpushq\t%rbp\n140002001: 48 89 e5                    \tmovq\t%rsp, %rbp\n140002004: 48 83 ec 20                 \tsubq\t$0x20, %rsp\n140002008: 48 89 4c 24 10              \tmovq\t%rcx, 0x10(%rsp)\n14000200d: 48 8b 45 f8                 \tmovq\t-0x8(%rbp), %rax\n140002011: 48 8d 54 24 08              \tleaq\t0x8(%rsp), %rdx\n140002016: 48 83 c4 20                 \taddq\t$0x20, %rsp\n14000201a: 5d                          \tpopq\t%rbp\n14000201b: c3                          \tretq\n"
    insns_fp := ParseObjdumpDisasm(sys.arena, disasm_fp).Must()
    rep_fp := AnalyzeDisasm(sys.arena, "FrameTest", 0x140002000, 0x14000201C, insns_fp.Items()).Must()
    Assert(rep_fp.total_insns == 9)
    Assert(rep_fp.stack_rsp == 1)
    Assert(rep_fp.stack_rbp == 1)
    Assert(rep_fp.stack_total == 2)
    Assert(rep_fp.frame_bytes == 40)

    // Without frame pointer prologue, `%rbp` is a GP register (not counted as stack access),
    // and `cmpq`/`testl` before `callq` are not counted as argument setup moves.
    disasm_nofp := "140002100: 48 83 ec 28                 \tsubq\t$0x28, %rsp\n140002104: 48 8b 45 08                 \tmovq\t0x8(%rbp), %rax\n140002108: 48 39 c2                    \tcmpq\t%rax, %rdx\n14000210b: b9 01 00 00 00              \tmovl\t$0x1, %ecx\n140002110: e8 00 02 00 00              \tcallq\t0x140002315\n140002115: 48 83 c4 28                 \taddq\t$0x28, %rsp\n140002119: c3                          \tretq\n"
    insns_nf := ParseObjdumpDisasm(sys.arena, disasm_nofp).Must()
    rep_nf := AnalyzeDisasm(sys.arena, "NoFramePtr", 0x140002100, 0x14000211A, insns_nf.Items()).Must()
    Assert(rep_nf.stack_rbp == 0)
    Assert(rep_nf.stack_rsp == 0)
    Assert(rep_nf.call_sites.Items().Len() == 1)
    Assert(rep_nf.call_sites.Items()[0].setup_insns == 2)
}

test "hex range parsing and PDB symbol parsing" (sys: &System) {
    rng := ParseHexRange("0x140001000..0x140001046").Must()
    Assert(rng.start == 0x140001000)
    Assert(rng.stop == 0x140001046)
    bad_none := match ParseHexRange("bad") {
        none { true }
        some(_) { false }
    }
    Assert(bad_none)

    pdb_txt := "      56 | S_LPROC32 [size = 48] `main::H1`\n             parent = 0, end = 284, addr = 0001:0000, code size = 70\n     288 | S_LPROC32 [size = 52] `main::OpLoad`\n             parent = 0, end = 488, addr = 0001:0080, code size = 47\n"
    h1 := ParsePdbProcRange(sys.arena, pdb_txt, "H1").Must().Must()
    Assert(h1.seg == 1 && h1.off == 0 && h1.size == 70)
    op := ParsePdbProcRange(sys.arena, pdb_txt, "OpLoad").Must().Must()
    Assert(op.seg == 1 && op.off == 80 && op.size == 47)
}
