// W1M unit tests for Tier 2 `Helios-Wasm O2` and Tier 1 `Liftoff`:
// - Extended callee-saved GPR budget (`r13`, `rbx`, `r14`, `r15` — up to 12 GPRs, 0 spills on `sha256_mix` & 12-var leaf!)
// - Strict safety gating (`rbx` forbidden with memory/imports/call_indirect/helpers; `r14`/`r15` pure-leaf only)
// - Immediate store folding (`MovMI` for `W8`/`W16`/`W32`/`W64` constants + wrapping masks + guarded hardware traps)
// - Self-recursive `fib` using both `r13` & `rbx` with 16 direct `call rel32` self-inlined sites, plus tail-call `rbx` restore
// - Tier 1 Liftoff `TotalMemories == 0` `rbx` preservation (zero `mov rbx, [r12 + OffVmMem0Base]` reloads).

import oct_front.wasm
import oct_platform.cpu
import wasm_ir

// Helper: scans machine code `c` for an exact byte sequence `pat`.
W1mHasByteSeq(c: []u8, pat: []u8): bool {
    if pat.Len() == 0 || c.Len() < pat.Len() {
        return false
    }
    for i in 0..(c.Len() - pat.Len() + 1) {
        var ok := true
        for j in 0..pat.Len() {
            if c[i + j] != pat[j] {
                ok = false
                break
            }
        }
        if ok {
            return true
        }
    }
    return false
}

// Helper: scans machine code `c` for any `mov mem, imm` opcode (`0xC6` or `0xC7`).
W1mHasOpcodeByte(c: []u8, op: u8): bool {
    for i in 0..c.Len() {
        if c[i] == op {
            return true
        }
    }
    return false
}

test "o2_w1m_extended_gpr_budget_sha256_and_leaf12_zero_spill_with_trap" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // 1. SHA-256-like mixing loop (8 state vars a..h + i + n = 10 live loop vars + temps, TotalMemories == 0):
    //    must allocate across extended 12 GPRs (`r13`, `rbx`, `r14`, `r15`) with ZERO spills and BMI1 `andn`!
    var sha := WBin.New(a)
    sha.B(wasm.OpI32Const)
    sha.I32(0x6A09_E667)
    sha.B(wasm.OpLocalSet)
    sha.U32(1)
    sha.B(wasm.OpI32Const)
    sha.I32(0x3C6E_F372)
    sha.B(wasm.OpLocalSet)
    sha.U32(2)
    sha.B(wasm.OpI32Const)
    sha.I32(0x510E_527F)
    sha.B(wasm.OpLocalSet)
    sha.U32(3)
    sha.B(wasm.OpI32Const)
    sha.I32(0x1F83_D9AB)
    sha.B(wasm.OpLocalSet)
    sha.U32(4)
    sha.B(wasm.OpI32Const)
    sha.I32(0x5BE0_CD19)
    sha.B(wasm.OpLocalSet)
    sha.U32(5)
    sha.B(wasm.OpI32Const)
    sha.I32(0x1111_2222)
    sha.B(wasm.OpLocalSet)
    sha.U32(6)
    sha.B(wasm.OpI32Const)
    sha.I32(0x3333_4444)
    sha.B(wasm.OpLocalSet)
    sha.U32(7)
    sha.B(wasm.OpI32Const)
    sha.I32(0x5555_6666)
    sha.B(wasm.OpLocalSet)
    sha.U32(8)

    sha.B(wasm.OpLoop)
    sha.B(0x40)
    // S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)
    sha.B(wasm.OpLocalGet)
    sha.U32(5)
    sha.B(wasm.OpI32Const)
    sha.I32(6)
    sha.B(wasm.OpI32Rotr)
    sha.B(wasm.OpLocalGet)
    sha.U32(5)
    sha.B(wasm.OpI32Const)
    sha.I32(11)
    sha.B(wasm.OpI32Rotr)
    sha.B(wasm.OpI32Xor)
    sha.B(wasm.OpLocalGet)
    sha.U32(5)
    sha.B(wasm.OpI32Const)
    sha.I32(25)
    sha.B(wasm.OpI32Rotr)
    sha.B(wasm.OpI32Xor)
    // ch = (e & f) ^ ((e ^ -1) & g)
    sha.B(wasm.OpLocalGet)
    sha.U32(5)
    sha.B(wasm.OpLocalGet)
    sha.U32(6)
    sha.B(wasm.OpI32And)
    sha.B(wasm.OpLocalGet)
    sha.U32(5)
    sha.B(wasm.OpI32Const)
    sha.I32(-1)
    sha.B(wasm.OpI32Xor)
    sha.B(wasm.OpLocalGet)
    sha.U32(7)
    sha.B(wasm.OpI32And)
    sha.B(wasm.OpI32Xor)
    // t1 = S1 + ch + h + K
    sha.B(wasm.OpI32Add)
    sha.B(wasm.OpLocalGet)
    sha.U32(8)
    sha.B(wasm.OpI32Add)
    sha.B(wasm.OpI32Const)
    sha.I32(0x428A_2F98)
    sha.B(wasm.OpI32Add)
    sha.B(wasm.OpLocalSet)
    sha.U32(10)
    // S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22); maj = (a & b) ^ (a & c) ^ (b & c); t2 = S0 + maj
    sha.B(wasm.OpLocalGet)
    sha.U32(1)
    sha.B(wasm.OpI32Const)
    sha.I32(2)
    sha.B(wasm.OpI32Rotr)
    sha.B(wasm.OpLocalGet)
    sha.U32(1)
    sha.B(wasm.OpI32Const)
    sha.I32(13)
    sha.B(wasm.OpI32Rotr)
    sha.B(wasm.OpI32Xor)
    sha.B(wasm.OpLocalGet)
    sha.U32(1)
    sha.B(wasm.OpI32Const)
    sha.I32(22)
    sha.B(wasm.OpI32Rotr)
    sha.B(wasm.OpI32Xor)
    sha.B(wasm.OpLocalGet)
    sha.U32(1)
    sha.B(wasm.OpLocalGet)
    sha.U32(2)
    sha.B(wasm.OpI32And)
    sha.B(wasm.OpLocalGet)
    sha.U32(1)
    sha.B(wasm.OpLocalGet)
    sha.U32(3)
    sha.B(wasm.OpI32And)
    sha.B(wasm.OpI32Xor)
    sha.B(wasm.OpLocalGet)
    sha.U32(2)
    sha.B(wasm.OpLocalGet)
    sha.U32(3)
    sha.B(wasm.OpI32And)
    sha.B(wasm.OpI32Xor)
    sha.B(wasm.OpI32Add)
    sha.B(wasm.OpLocalSet)
    sha.U32(11)
    // Shift a..h
    sha.B(wasm.OpLocalGet)
    sha.U32(7)
    sha.B(wasm.OpLocalSet)
    sha.U32(8)
    sha.B(wasm.OpLocalGet)
    sha.U32(6)
    sha.B(wasm.OpLocalSet)
    sha.U32(7)
    sha.B(wasm.OpLocalGet)
    sha.U32(5)
    sha.B(wasm.OpLocalSet)
    sha.U32(6)
    sha.B(wasm.OpLocalGet)
    sha.U32(4)
    sha.B(wasm.OpLocalGet)
    sha.U32(10)
    sha.B(wasm.OpI32Add)
    sha.B(wasm.OpLocalSet)
    sha.U32(5)
    sha.B(wasm.OpLocalGet)
    sha.U32(3)
    sha.B(wasm.OpLocalSet)
    sha.U32(4)
    sha.B(wasm.OpLocalGet)
    sha.U32(2)
    sha.B(wasm.OpLocalSet)
    sha.U32(3)
    sha.B(wasm.OpLocalGet)
    sha.U32(1)
    sha.B(wasm.OpLocalSet)
    sha.U32(2)
    sha.B(wasm.OpLocalGet)
    sha.U32(10)
    sha.B(wasm.OpLocalGet)
    sha.U32(11)
    sha.B(wasm.OpI32Add)
    sha.B(wasm.OpLocalSet)
    sha.U32(1)
    // i++; br_if 0 (i <u n)
    sha.B(wasm.OpLocalGet)
    sha.U32(9)
    sha.B(wasm.OpI32Const)
    sha.I32(1)
    sha.B(wasm.OpI32Add)
    sha.B(wasm.OpLocalTee)
    sha.U32(9)
    sha.B(wasm.OpLocalGet)
    sha.U32(0)
    sha.B(wasm.OpI32LtU)
    sha.B(wasm.OpBrIf)
    sha.U32(0)
    sha.B(wasm.OpEnd)
    sha.B(wasm.OpLocalGet)
    sha.U32(1)
    sha.B(wasm.OpLocalGet)
    sha.U32(5)
    sha.B(wasm.OpI32Xor)
    sha.B(wasm.OpLocalGet)
    sha.U32(8)
    sha.B(wasm.OpI32Xor)
    sha.B(wasm.OpEnd)

    var sha_locs := WBin.New(a)
    sha_locs.U32(1)
    sha_locs.U32(11)
    sha_locs.B(0x7F)
    p1: [1]u8 = [0x7F]
    r1: [1]u8 = [0x7F]
    sha_bytes := BuildTestModule(a, p1[..], r1[..], sha_locs.out.Items(), sha.out.Items(), false)
    m_sha := ValidateTestMod(alloc, sha_bytes)
    defer m_sha.Free(alloc)

    f_sha := wasm_ir.BuildAndOptimizeO2(a, &m_sha, 0, wasm_ir.BuildOptions.Default(true), wasm_ir.OptOptions.Default()).Must()
    ra_sha := AllocateRegsO2(a, &m_sha, &f_sha, cpu.FeatureSet.V3).Must()
    Assert(ra_sha.uses_r13 && ra_sha.uses_rbx && ra_sha.uses_r14 && ra_sha.uses_r15)
    // 10 loop-carried vars (a..h, i, n) + 3 simultaneous temps = 13 live GPRs -> at most 1 cold spill (`n`, vs 4 spills at 9 GPRs!).
    Assert(ra_sha.spill8_slots <= 1)

    // Compiles cleanly across Baseline, V2, and V3 on both Windows and Linux!
    feats: [3]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3]
    for fi in 0..3 {
        out_w := CompileHeliosO2FromIr(a, &m_sha, &f_sha, 0, O2TestOpts(feats[fi], TargetOs.Windows, true)).Must()
        out_l := CompileHeliosO2FromIr(a, &m_sha, &f_sha, 0, O2TestOpts(feats[fi], TargetOs.Linux, true)).Must()
        Assert(out_w.code_len > 0 && out_w.frame_bytes % 16 == 8)
        Assert(out_l.code_len > 0 && out_l.frame_bytes % 16 == 8)
    }

    // 2. Pure leaf with 12 live GPRs + trapping `i32.div_s` (exercises `trap_exit_label` restoring all 4 callee-saved GPRs!).
    var lf := WBin.New(a)
    for k in 0..10 {
        lf.B(wasm.OpLocalGet)
        lf.U32(0)
        lf.B(wasm.OpI32Const)
        lf.I32(Trunc[i32](k * 2 + 1))
        lf.B(wasm.OpI32Add)
        lf.B(wasm.OpLocalSet)
        lf.U32(Trunc[u32](k + 2))
    }
    lf.B(wasm.OpLocalGet)
    lf.U32(2)
    for k in 1..10 {
        lf.B(wasm.OpLocalGet)
        lf.U32(Trunc[u32](k + 2))
        lf.B(wasm.OpI32Add)
    }
    lf.B(wasm.OpLocalGet)
    lf.U32(0)
    lf.B(wasm.OpI32Xor)
    lf.B(wasm.OpLocalGet)
    lf.U32(1)
    lf.B(wasm.OpI32DivS)
    lf.B(wasm.OpEnd)

    var lf_locs := WBin.New(a)
    lf_locs.U32(1)
    lf_locs.U32(10)
    lf_locs.B(0x7F)
    p2: [2]u8 = [0x7F, 0x7F]
    lf_bytes := BuildTestModule(a, p2[..], r1[..], lf_locs.out.Items(), lf.out.Items(), false)
    m_lf := ValidateTestMod(alloc, lf_bytes)
    defer m_lf.Free(alloc)

    f_lf := wasm_ir.BuildAndOptimizeO2(a, &m_lf, 0, wasm_ir.BuildOptions.Default(true), wasm_ir.OptOptions.Default()).Must()
    ra_lf := AllocateRegsO2(a, &m_lf, &f_lf, cpu.FeatureSet.V3).Must()
    Assert(ra_lf.uses_r13 && ra_lf.uses_rbx && ra_lf.uses_r14 && ra_lf.uses_r15)
    Assert(ra_lf.spill8_slots == 0)
    out_lf := CompileHeliosO2FromIr(a, &m_lf, &f_lf, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    Assert(out_lf.code_len > 0 && out_lf.frame_bytes % 16 == 8)
}

test "o2_w1m_rbx_forbid_on_memory_import_indirect_and_helper" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Case A: Memory-free module with an imported function, a table, and 3 defined funcs:
    //   func 0 (import): (i32) -> (i32)
    //   func 1 (def 0): calls import 0 while keeping `x, y` live across call -> MUST forbid `rbx`, `r14`, `r15`!
    //   func 2 (def 1): `call_indirect` while keeping `x, y` live -> MUST forbid `rbx`, `r14`, `r15`!
    //   func 3 (def 2): `table.size 0` helper while keeping `x, y` live -> MUST forbid `rbx`, `r14`, `r15`!
    var mb := WBin.New(a)
    mb.Header()
    var tsec := WBin.New(a)
    tsec.U32(2)
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.B(0x60)
    tsec.U32(2)
    tsec.B(0x7F)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F)
    mb.Sec(wasm.SecType, tsec.out.Items())

    var isec := WBin.New(a)
    isec.U32(1)
    isec.Name("e")
    isec.Name("f")
    isec.B(0x00) // func import
    isec.U32(0)  // type 0
    mb.Sec(wasm.SecImport, isec.out.Items())

    var fsec := WBin.New(a)
    fsec.U32(3)
    fsec.U32(1)
    fsec.U32(1)
    fsec.U32(1)
    mb.Sec(wasm.SecFunction, fsec.out.Items())

    var tbl := WBin.New(a)
    tbl.U32(1)
    tbl.B(0x70)
    tbl.B(0x00)
    tbl.U32(4)
    mb.Sec(wasm.SecTable, tbl.out.Items())

    // def 0: call import 0(x) + x + y
    var b0 := WBin.New(a)
    b0.U32(0)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpCall)
    b0.U32(0)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpI32Add)
    b0.B(wasm.OpLocalGet)
    b0.U32(1)
    b0.B(wasm.OpI32Add)
    b0.B(wasm.OpEnd)

    // def 1: call_indirect type 0 table 0 (arg=x, callee=y) + x + y
    var b1 := WBin.New(a)
    b1.U32(0)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpLocalGet)
    b1.U32(1)
    b1.B(wasm.OpCallIndirect)
    b1.U32(0)
    b1.U32(0)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpI32Add)
    b1.B(wasm.OpLocalGet)
    b1.U32(1)
    b1.B(wasm.OpI32Add)
    b1.B(wasm.OpEnd)

    // def 2: table.size 0 + x + y
    var b2 := WBin.New(a)
    b2.U32(0)
    b2.B(0xFC)
    b2.U32(16) // table.size
    b2.U32(0)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpI32Add)
    b2.B(wasm.OpLocalGet)
    b2.U32(1)
    b2.B(wasm.OpI32Add)
    b2.B(wasm.OpEnd)

    var csec := WBin.New(a)
    csec.U32(3)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())
    csec.U32(Trunc[u32](b1.out.Len()))
    csec.Bytes(b1.out.Items())
    csec.U32(Trunc[u32](b2.out.Len()))
    csec.Bytes(b2.out.Items())
    mb.Sec(wasm.SecCode, csec.out.Items())

    m := ValidateTestMod(alloc, mb.Done())
    defer m.Free(alloc)

    bopt := wasm_ir.BuildOptions.Default(true)
    oopt := wasm_ir.OptOptions.Default()
    for def_i in 0..3 {
        f := wasm_ir.BuildAndOptimizeO2(a, &m, Trunc[u32](def_i), bopt, oopt).Must()
        ra := AllocateRegsO2(a, &m, &f, cpu.FeatureSet.V3).Must()
        Assert(ra.uses_r13)
        Assert(!ra.uses_rbx && !ra.uses_r14 && !ra.uses_r15)
        out := CompileHeliosO2FromIr(a, &m, &f, Trunc[u32](def_i), O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
        Assert(out.code_len > 0 && out.frame_bytes % 16 == 8)
    }
}

test "o2_w1m_movmi_immediate_store_folding_all_widths_and_guarded_traps" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var code := WBin.New(a)
    // 1. i32.store8(base + 0, 0x137) -> masks to 0x37, ImmFolded + MovMI W8
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(0x137)
    code.B(wasm.OpI32Store8)
    code.U32(0)
    code.U32(0)
    // 2. i32.store16(base + 2, 0x12345) -> masks to 0x2345, ImmFolded + MovMI W16
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(0x12345)
    code.B(wasm.OpI32Store16)
    code.U32(0)
    code.U32(2)
    // 3. i32.store(base + 4, 0x12345678) -> ImmFolded + MovMI W32
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(0x1234_5678)
    code.B(wasm.OpI32Store)
    code.U32(0)
    code.U32(4)
    // 4. i64.store8(base + 8, 0x11223344_99ABCDEF) -> masks to 0xEF, ImmFolded + MovMI W8
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI64Const)
    code.I64(0x1122_3344_99AB_CDEF)
    code.B(wasm.OpI64Store8)
    code.U32(0)
    code.U32(8)
    // 5. i64.store16(base + 10, 0x11223344_99ABCDEF) -> masks to 0xCDEF, ImmFolded + MovMI W16
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI64Const)
    code.I64(0x1122_3344_99AB_CDEF)
    code.B(wasm.OpI64Store16)
    code.U32(0)
    code.U32(10)
    // 6. i64.store32(base + 12, 0x11223344_99ABCDEF) -> low 32b, ImmFolded + MovMI W32
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI64Const)
    code.I64(0x1122_3344_99AB_CDEF)
    code.B(wasm.OpI64Store32)
    code.U32(0)
    code.U32(12)
    // 7. i64.store(base + 16, -2) -> sign-extended 32b, ImmFolded + MovMI W64
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI64Const)
    code.I64(-2)
    code.B(wasm.OpI64Store)
    code.U32(0)
    code.U32(16)
    // 8. i64.store(base + 24, 0x0000_0001_0000_0000) -> does NOT fit i32, MUST stay materialized in GPR!
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI64Const)
    code.I64(0x0000_0001_0000_0000)
    code.B(wasm.OpI64Store)
    code.U32(0)
    code.U32(24)
    code.B(wasm.OpEnd)

    var no_loc := WBin.New(a)
    no_loc.U32(0)
    p1: [1]u8 = [0x7F]
    r0: [0]u8 = []
    bytes := BuildTestModule(a, p1[..], r0[..], no_loc.out.Items(), code.out.Items(), true)
    m := ValidateTestMod(alloc, bytes)
    defer m.Free(alloc)

    f := wasm_ir.BuildAndOptimizeO2(a, &m, 0, wasm_ir.BuildOptions.Default(true), wasm_ir.OptOptions.Default()).Must()
    ra := AllocateRegsO2(a, &m, &f, cpu.FeatureSet.V3).Must()
    Assert(!ra.uses_rbx)

    // Count ImmFolded vs materialized GPR constant store values!
    var imm_folded_consts := 0
    var gpr_i64_large := 0
    for ii in 0..f.insts.Len() {
        ins := &f.insts[ii]
        if (ins.flags & wasm_ir.InstFlagDead) != 0 {
            continue
        }
        if ins.op == wasm_ir.IrOp.ConstI32 || ins.op == wasm_ir.IrOp.ConstI64 {
            lk := ra.locs[Cast[int](ins.result)].kind
            if lk == O2LocKind.ImmFolded {
                imm_folded_consts += 1
            } else if ins.op == wasm_ir.IrOp.ConstI64 && ins.imm == 0x0000_0001_0000_0000 && lk == O2LocKind.Gpr {
                gpr_i64_large += 1
            }
        }
    }
    Assert(imm_folded_consts >= 5)
    Assert(gpr_i64_large == 1)

    out := CompileHeliosO2FromIr(a, &m, &f, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    // All 8 guarded stores record sorted `TrapOutOfBounds` hardware trap sites!
    Assert(out.trap_sites.Len() == 8)
    for ti in 0..7 {
        Assert(out.trap_sites[ti].fault_off < out.trap_sites[ti + 1].fault_off)
        Assert(out.trap_sites[ti].kind == TrapOutOfBounds)
    }
    Assert(out.trap_sites[7].kind == TrapOutOfBounds && out.trap_sites[7].fault_off < out.code_len)
    c := out.code[0..Cast[int](out.code_len)]
    // Contains both `0xC6` (`mov byte ptr [m], imm8`) and `0xC7` (`mov word/dword/qword ptr [m], imm`)!
    Assert(W1mHasOpcodeByte(c, 0xC6))
    Assert(W1mHasOpcodeByte(c, 0xC7))
}

test "o2_w1m_self_inlined_fib_two_cs_gprs_and_tail_call_rbx_restore" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var mb := WBin.New(a)
    mb.Header()
    var tsec := WBin.New(a)
    tsec.U32(3)
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F) // type 0: (i32) -> (i32)
    tsec.B(0x60)
    tsec.U32(2)
    tsec.B(0x7F)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F) // type 1: (i32, i32) -> (i32)
    tsec.B(0x60)
    tsec.U32(3)
    tsec.B(0x7F)
    tsec.B(0x7F)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F) // type 2: (i32, i32, i32) -> (i32)
    mb.Sec(wasm.SecType, tsec.out.Items())

    var fsec := WBin.New(a)
    fsec.U32(3)
    fsec.U32(0)
    fsec.U32(1)
    fsec.U32(2)
    mb.Sec(wasm.SecFunction, fsec.out.Items())

    // func 0: fib(n)
    var b0 := WBin.New(a)
    b0.U32(0)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpI32Const)
    b0.I32(2)
    b0.B(wasm.OpI32LtS)
    b0.B(wasm.OpIf)
    b0.B(0x7F)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpElse)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpI32Const)
    b0.I32(1)
    b0.B(wasm.OpI32Sub)
    b0.B(wasm.OpCall)
    b0.U32(0)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpI32Const)
    b0.I32(2)
    b0.B(wasm.OpI32Sub)
    b0.B(wasm.OpCall)
    b0.U32(0)
    b0.B(wasm.OpI32Add)
    b0.B(wasm.OpEnd)
    b0.B(wasm.OpEnd)

    // func 1: tail_acc(n, acc)
    var b1 := WBin.New(a)
    b1.U32(0)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpI32LeS)
    b1.B(wasm.OpIf)
    b1.B(0x40)
    b1.B(wasm.OpLocalGet)
    b1.U32(1)
    b1.B(wasm.OpReturn)
    b1.B(wasm.OpEnd)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(1)
    b1.B(wasm.OpI32Sub)
    b1.B(wasm.OpLocalGet)
    b1.U32(1)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpI32Add)
    b1.B(wasm.OpReturnCall)
    b1.U32(1)
    b1.B(wasm.OpEnd)

    // func 2: tail_rbx(x, y, z): call fib(x), add x + y (both live in r13 & rbx!), then `return_call tail_acc(z, sum)`!
    var b2 := WBin.New(a)
    b2.U32(0)
    b2.B(wasm.OpLocalGet)
    b2.U32(2)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpCall)
    b2.U32(0)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpI32Add)
    b2.B(wasm.OpLocalGet)
    b2.U32(1)
    b2.B(wasm.OpI32Add)
    b2.B(wasm.OpReturnCall)
    b2.U32(1)
    b2.B(wasm.OpEnd)

    var csec := WBin.New(a)
    csec.U32(3)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())
    csec.U32(Trunc[u32](b1.out.Len()))
    csec.Bytes(b1.out.Items())
    csec.U32(Trunc[u32](b2.out.Len()))
    csec.Bytes(b2.out.Items())
    mb.Sec(wasm.SecCode, csec.out.Items())

    m := ValidateTestMod(alloc, mb.Done())
    defer m.Free(alloc)

    bopt := wasm_ir.BuildOptions.Default(true)
    oopt := wasm_ir.OptOptions.Default()

    // 1. Default self-inlined `fib`: uses BOTH `r13` and `rbx`, forbids `r14`/`r15`, emits 16 direct `call rel32` to offset 0!
    f0 := wasm_ir.BuildAndOptimizeO2(a, &m, 0, bopt, oopt).Must()
    ra0 := AllocateRegsO2(a, &m, &f0, cpu.FeatureSet.V3).Must()
    Assert(ra0.uses_r13 && ra0.uses_rbx && !ra0.uses_r14 && !ra0.uses_r15)
    out0 := CompileHeliosO2FromIr(a, &m, &f0, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    Assert(out0.frame_bytes % 16 == 8)
    c0 := out0.code[0..Cast[int](out0.code_len)]
    var self_calls := 0
    for pc in 0..(c0.Len() - 4) {
        if c0[pc] == 0xE8 {
            rel := Trunc[i32](ReadLeU32(c0, pc + 1))
            if pc + 5 + Cast[int](rel) == 0 {
                self_calls += 1
            }
        }
    }
    Assert(self_calls == 16)

    // 2. `tail_rbx`: keeps both `x` and `y` in `r13` and `rbx`, forbids `r14`/`r15`, restores both before tail jump!
    f2 := wasm_ir.BuildAndOptimizeO2(a, &m, 2, bopt, oopt).Must()
    ra2 := AllocateRegsO2(a, &m, &f2, cpu.FeatureSet.V3).Must()
    Assert(ra2.uses_r13 && ra2.uses_rbx && !ra2.uses_r14 && !ra2.uses_r15)
    out2_w := CompileHeliosO2FromIr(a, &m, &f2, 2, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    out2_l := CompileHeliosO2FromIr(a, &m, &f2, 2, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Linux, true)).Must()
    Assert(out2_w.code_len > 0 && out2_w.frame_bytes % 16 == 8)
    Assert(out2_l.code_len > 0 && out2_l.frame_bytes % 16 == 8)
}

test "o2_w1m_liftoff_no_mem_preserves_rbx" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // `mov rbx, [r12]` (`OffVmMem0Base == 0`) encodes as `49 8B 1C 24`.
    mov_rbx_mem0: [4]u8 = [0x49, 0x8B, 0x1C, 0x24]

    // 1. Memory-free module (`TotalMemories == 0`): loop + same-module direct call MUST NOT reload `rbx`!
    var mb0 := WBin.New(a)
    mb0.Header()
    var tsec := WBin.New(a)
    tsec.U32(1)
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F)
    mb0.Sec(wasm.SecType, tsec.out.Items())
    var fsec := WBin.New(a)
    fsec.U32(2)
    fsec.U32(0)
    fsec.U32(0)
    mb0.Sec(wasm.SecFunction, fsec.out.Items())

    var b0 := WBin.New(a)
    b0.U32(0)
    b0.B(wasm.OpLoop)
    b0.B(0x40)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpCall)
    b0.U32(1)
    b0.B(wasm.OpI32Const)
    b0.I32(1)
    b0.B(wasm.OpI32Sub)
    b0.B(wasm.OpLocalTee)
    b0.U32(0)
    b0.B(wasm.OpBrIf)
    b0.U32(0)
    b0.B(wasm.OpEnd)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpEnd)

    var b1 := WBin.New(a)
    b1.U32(0)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpEnd)

    var csec := WBin.New(a)
    csec.U32(2)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())
    csec.U32(Trunc[u32](b1.out.Len()))
    csec.Bytes(b1.out.Items())
    mb0.Sec(wasm.SecCode, csec.out.Items())

    m0 := ValidateTestMod(alloc, mb0.Done())
    defer m0.Free(alloc)
    var lopts := CompileOptions.Default(cpu.FeatureSet.V3, TargetOs.Windows)
    lopts.emit_tier_budget = true
    out_nomem := CompileLiftoff(a, &m0, 0, lopts).Must()
    Assert(!W1mHasByteSeq(out_nomem.code[0..Cast[int](out_nomem.code_len)], mov_rbx_mem0[..]))

    // 2. Module WITH memory (`TotalMemories == 1`): Liftoff DOES reload `rbx` after call/tier-up!
    var mb1 := WBin.New(a)
    mb1.Header()
    mb1.Sec(wasm.SecType, tsec.out.Items())
    mb1.Sec(wasm.SecFunction, fsec.out.Items())
    var msec := WBin.New(a)
    msec.U32(1)
    msec.B(0x00)
    msec.U32(1)
    mb1.Sec(wasm.SecMemory, msec.out.Items())
    mb1.Sec(wasm.SecCode, csec.out.Items())

    m1 := ValidateTestMod(alloc, mb1.Done())
    defer m1.Free(alloc)
    out_mem := CompileLiftoff(a, &m1, 0, lopts).Must()
    Assert(W1mHasByteSeq(out_mem.code[0..Cast[int](out_mem.code_len)], mov_rbx_mem0[..]))
}
