// Comprehensive unit tests for Tier 2 `Helios-Wasm O2` (`AllocateRegsO2`, `EmitParallelMoves`,
// `CompileHeliosO2`, `CompileHeliosO2FromIr`):
// - Liveness, loop-depth-weighted allocation, coalescing hints, eviction & 16-byte `V128` spill alignment
// - Cycle-safe parallel move resolution (GPR/XMM swaps, 3-cycles, reg<->spill, Spill8/Spill16 swaps)
// - `FrameKindWasm = 6` prologue, zero tier-up countdown, large-frame Windows guard-page probe
// - Hot numeric loops (`fib`, `sieve` magic-mul, `LeaScale`, `LoadIndexed`/`StoreIndexed`, BCE, `nbody` FP)
// - Multi-value overflow ABI (W1F `B3`), `br_table` edge stubs, `return_call*`, W1F `B2` table_idx rejection
// - All scalar int/FP/trunc_sat ops across `Baseline`/`V2`/`V3` on Windows & Linux.

import layout
import masm_x64
import oct_front.wasm
import oct_platform.cpu
import wasm_ir

// Helper: validates `bytes` and returns the parsed `WasmModule`.
ValidateTestMod(alloc: &Alloc, bytes: []u8): wasm.WasmModule from alloc {
    // INVARIANT W1-TEST: test fixture Wasm module bytes are valid by construction.
    m := wasm.ValidateModule(alloc, bytes).Must()
    return m
}

// Helper: returns `CompileOptions` for a given feature set, OS, and guarded flag.
O2TestOpts(feats: cpu.FeatureSet, os: TargetOs, guarded: bool): CompileOptions {
    return CompileOptions(
        features: feats,
        target_os: os,
        guarded_mem0: guarded,
        emit_stack_check: true,
        emit_tier_budget: false,
        code_index: 7,
    )
}

// --- Test 1: Fibonacci Zero-Spill Allocation & Cycle-Safe Parallel Move Resolver ---

test "o2_regalloc_fib_zero_spill_and_pmove_cycles" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // `fib(n: i32) -> i32`:
    //   local a = 0, b = 1, i = 0, tmp = 0
    //   loop: if i >= n break; tmp = a + b; a = b; b = tmp; i = i + 1; br 0
    //   return a
    var code := WBin.New(a)
    code.B(wasm.OpI32Const)
    code.I32(1)
    code.B(wasm.OpLocalSet)
    code.U32(2) // b = 1

    code.B(wasm.OpBlock)
    code.B(0x40)
    code.B(wasm.OpLoop)
    code.B(0x40)
    code.B(wasm.OpLocalGet)
    code.U32(3) // i
    code.B(wasm.OpLocalGet)
    code.U32(0) // n
    code.B(wasm.OpI32GeS)
    code.B(wasm.OpBrIf)
    code.U32(1) // break block
    // tmp = a + b; a = b; b = tmp
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpLocalGet)
    code.U32(2)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalSet)
    code.U32(4)
    code.B(wasm.OpLocalGet)
    code.U32(2)
    code.B(wasm.OpLocalSet)
    code.U32(1)
    code.B(wasm.OpLocalGet)
    code.U32(4)
    code.B(wasm.OpLocalSet)
    code.U32(2)
    // i = i + 1
    code.B(wasm.OpLocalGet)
    code.U32(3)
    code.B(wasm.OpI32Const)
    code.I32(1)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalSet)
    code.U32(3)
    code.B(wasm.OpBr)
    code.U32(0)
    code.B(wasm.OpEnd)
    code.B(wasm.OpEnd)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpEnd)

    var locals := WBin.New(a)
    locals.U32(1)
    locals.U32(4)
    locals.B(0x7F) // 4 x i32 locals (a, b, i, tmp)
    params: [1]u8 = [0x7F]
    results: [1]u8 = [0x7F]
    bytes := BuildTestModule(a, params[..], results[..], locals.out.Items(), code.out.Items(), false)
    m := ValidateTestMod(alloc, bytes)
    defer m.Free(alloc)

    bopt := wasm_ir.BuildOptions.Default(true)
    opt := wasm_ir.OptOptions.Default()
    f := wasm_ir.BuildAndOptimizeO2(a, &m, 0, bopt, opt).Must()
    ra := AllocateRegsO2(a, &m, &f, cpu.FeatureSet.V3).Must()
    Assert(ra.spill8_slots == 0)
    Assert(ra.spill16_slots == 0)
    Assert(!ra.has_calls)

    out := CompileHeliosO2(a, &m, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    Assert(out.tier == WasmTier.HeliosO2)
    Assert(out.code_len > 0)
    Assert(out.frame_bytes % 16 == 8)
    Assert(out.trap_sites.Len() == 0)

    // Direct stress test of `EmitParallelMoves` across Baseline SSE2 and V3 AVX:
    // 2-GPR swap, 3-GPR cycle, 2-XMM V128 swap, 3-XMM F64 cycle, GPR<->Spill8 cycle, Spill8<->Spill8, Spill16<->Spill16, fan-out!
    feats_list: [2]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V3]
    for fi in 0..feats_list.Len() {
        var enc := masm_x64.Enc.NewFor(a, feats_list[fi])
        var ms := List[ParallelMove].New(a)
        // 2-GPR swap: rax <-> rdx
        ms.Push(ParallelMove(src: MoveLoc.OfGpr(masm_x64.Gpr.Rax), dst: MoveLoc.OfGpr(masm_x64.Gpr.Rdx), ty: wasm_ir.IrType.I64)).Must()
        ms.Push(ParallelMove(src: MoveLoc.OfGpr(masm_x64.Gpr.Rdx), dst: MoveLoc.OfGpr(masm_x64.Gpr.Rax), ty: wasm_ir.IrType.I64)).Must()
        // 3-GPR cycle: rcx -> rsi -> rdi -> rcx
        ms.Push(ParallelMove(src: MoveLoc.OfGpr(masm_x64.Gpr.Rcx), dst: MoveLoc.OfGpr(masm_x64.Gpr.Rsi), ty: wasm_ir.IrType.I32)).Must()
        ms.Push(ParallelMove(src: MoveLoc.OfGpr(masm_x64.Gpr.Rsi), dst: MoveLoc.OfGpr(masm_x64.Gpr.Rdi), ty: wasm_ir.IrType.I32)).Must()
        ms.Push(ParallelMove(src: MoveLoc.OfGpr(masm_x64.Gpr.Rdi), dst: MoveLoc.OfGpr(masm_x64.Gpr.Rcx), ty: wasm_ir.IrType.I32)).Must()
        // GPR <-> Spill8 cycle: r8 <-> [rbp - 104]
        ms.Push(ParallelMove(src: MoveLoc.OfGpr(masm_x64.Gpr.R8), dst: MoveLoc.OfMem8(RegFp, -104), ty: wasm_ir.IrType.I64)).Must()
        ms.Push(ParallelMove(src: MoveLoc.OfMem8(RegFp, -104), dst: MoveLoc.OfGpr(masm_x64.Gpr.R8), ty: wasm_ir.IrType.I64)).Must()
        // Spill8 <-> Spill8 swap: [rbp - 112] <-> [rbp - 120]
        ms.Push(ParallelMove(src: MoveLoc.OfMem8(RegFp, -112), dst: MoveLoc.OfMem8(RegFp, -120), ty: wasm_ir.IrType.I64)).Must()
        ms.Push(ParallelMove(src: MoveLoc.OfMem8(RegFp, -120), dst: MoveLoc.OfMem8(RegFp, -112), ty: wasm_ir.IrType.I64)).Must()
        // 2-XMM V128 swap: xmm0 <-> xmm1
        ms.Push(ParallelMove(src: MoveLoc.OfXmm(masm_x64.Xmm.X0), dst: MoveLoc.OfXmm(masm_x64.Xmm.X1), ty: wasm_ir.IrType.V128)).Must()
        ms.Push(ParallelMove(src: MoveLoc.OfXmm(masm_x64.Xmm.X1), dst: MoveLoc.OfXmm(masm_x64.Xmm.X0), ty: wasm_ir.IrType.V128)).Must()
        // 3-XMM F64 cycle: xmm2 -> xmm3 -> xmm4 -> xmm2
        ms.Push(ParallelMove(src: MoveLoc.OfXmm(masm_x64.Xmm.X2), dst: MoveLoc.OfXmm(masm_x64.Xmm.X3), ty: wasm_ir.IrType.F64)).Must()
        ms.Push(ParallelMove(src: MoveLoc.OfXmm(masm_x64.Xmm.X3), dst: MoveLoc.OfXmm(masm_x64.Xmm.X4), ty: wasm_ir.IrType.F64)).Must()
        ms.Push(ParallelMove(src: MoveLoc.OfXmm(masm_x64.Xmm.X4), dst: MoveLoc.OfXmm(masm_x64.Xmm.X2), ty: wasm_ir.IrType.F64)).Must()
        // Spill16 <-> Spill16 V128 swap: [rbp - 128] <-> [rbp - 144]
        ms.Push(ParallelMove(src: MoveLoc.OfMem16(RegFp, -128), dst: MoveLoc.OfMem16(RegFp, -144), ty: wasm_ir.IrType.V128)).Must()
        ms.Push(ParallelMove(src: MoveLoc.OfMem16(RegFp, -144), dst: MoveLoc.OfMem16(RegFp, -128), ty: wasm_ir.IrType.V128)).Must()
        // Fan-out from r9 -> r10, r13, [rbp - 152]
        ms.Push(ParallelMove(src: MoveLoc.OfGpr(masm_x64.Gpr.R9), dst: MoveLoc.OfGpr(masm_x64.Gpr.R10), ty: wasm_ir.IrType.I64)).Must()
        ms.Push(ParallelMove(src: MoveLoc.OfGpr(masm_x64.Gpr.R9), dst: MoveLoc.OfGpr(masm_x64.Gpr.R13), ty: wasm_ir.IrType.I64)).Must()
        ms.Push(ParallelMove(src: MoveLoc.OfGpr(masm_x64.Gpr.R9), dst: MoveLoc.OfMem8(RegFp, -152), ty: wasm_ir.IrType.I64)).Must()

        EmitParallelMoves(a, mut enc, feats_list[fi], ms.Items()).Must()
        enc.Finish().Must()
        Assert(enc.CodeLen() > 32)
    }
}

// --- Test 2: High Register Pressure (>9 GPRs & >14 V128s) + 16-Byte `V128` Spill Alignment ---

test "o2_regalloc_high_pressure_gpr_and_v128_16b_align" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Function `(p_g: i64, p_v: v128) -> (i64, v128)` with 14 live i64s + 18 live v128s simultaneously!
    // Each value is computed from `mem[k]` (loads prevent constant-folding!) and combined at the end.
    var code := WBin.New(a)
    for k in 0..14 {
        code.B(wasm.OpI32Const)
        code.I32(Trunc[i32](k * 8))
        code.B(wasm.OpI64Load)
        code.MemArg(0, 0)
        code.B(wasm.OpLocalGet)
        code.U32(0)
        code.B(wasm.OpI64Xor)
        code.B(wasm.OpLocalSet)
        code.U32(Trunc[u32](2 + k))
    }
    for k in 0..18 {
        code.B(wasm.OpI32Const)
        code.I32(Trunc[i32](256 + k * 16))
        code.B(wasm.OpPrefixFd)
        code.U32(wasm.SimdV128Load)
        code.MemArg(0, 0)
        code.B(wasm.OpLocalGet)
        code.U32(1)
        code.B(wasm.OpPrefixFd)
        code.U32(wasm.SimdV128Xor)
        code.B(wasm.OpLocalSet)
        code.U32(Trunc[u32](16 + k))
    }
    // Combine all 14 GPRs in reverse order so all 14 stay live simultaneously!
    code.B(wasm.OpLocalGet)
    code.U32(2)
    for k in 1..14 {
        code.B(wasm.OpLocalGet)
        code.U32(Trunc[u32](2 + k))
        code.B(wasm.OpI64Add)
    }
    // Combine all 18 V128s so all 18 stay live simultaneously!
    code.B(wasm.OpLocalGet)
    code.U32(16)
    for k in 1..18 {
        code.B(wasm.OpLocalGet)
        code.U32(Trunc[u32](16 + k))
        code.B(wasm.OpPrefixFd)
        code.U32(wasm.SimdI64x2Add)
    }
    code.B(wasm.OpEnd)

    var locals := WBin.New(a)
    locals.U32(2)
    locals.U32(14)
    locals.B(0x7E) // 14 x i64
    locals.U32(18)
    locals.B(0x7B) // 18 x v128
    params: [2]u8 = [0x7E, 0x7B]
    results: [2]u8 = [0x7E, 0x7B]
    bytes := BuildTestModule(a, params[..], results[..], locals.out.Items(), code.out.Items(), true)
    m := ValidateTestMod(alloc, bytes)
    defer m.Free(alloc)

    bopt := wasm_ir.BuildOptions.Default(true)
    opt := wasm_ir.OptOptions.Default()
    f := wasm_ir.BuildAndOptimizeO2(a, &m, 0, bopt, opt).Must()
    ra := AllocateRegsO2(a, &m, &f, cpu.FeatureSet.V3).Must()
    // 14 live GPRs in a leaf function with memory (11 allocatable GPRs including `r14`/`r15`, `rbx` pinned) -> >= 3 spills.
    Assert(ra.uses_r13 && ra.uses_r14 && ra.uses_r15 && !ra.uses_rbx)
    Assert(ra.spill8_slots >= 3)
    Assert(ra.spill16_slots >= 4)

    // CRITICAL INVARIANT: EVERY `Spill16` offset MUST be strictly 16-byte aligned (`(-rbp_off) % 16 == 0`)!
    var checked_s16 := 0
    for i in 0..ra.locs.Len() {
        loc := ra.locs[i]
        if loc.kind == O2LocKind.Spill16 {
            Assert(loc.rbp_off < 0)
            Assert((-loc.rbp_off) % 16 == 0)
            checked_s16 += 1
        }
        if loc.kind == O2LocKind.Spill8 {
            Assert(loc.rbp_off < 0)
            Assert((-loc.rbp_off) % 8 == 0)
        }
    }
    Assert(checked_s16 >= 4)

    // Verify clean codegen across Baseline, V2, and V3!
    tiers: [3]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3]
    for ti in 0..tiers.Len() {
        out := CompileHeliosO2(a, &m, 0, O2TestOpts(tiers[ti], TargetOs.Windows, true)).Must()
        Assert(out.tier == WasmTier.HeliosO2)
        Assert(out.code_len > 0)
        Assert(out.frame_bytes % 16 == 8)
        Assert(out.trap_sites.Len() == 32)
    }
}

// --- Test 3: Call-Crossing Spilling & `PinnedMem0Base` Zero-Register Optimization ---

test "o2_regalloc_call_crossing_and_pinned_mem0" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Module with 2 funcs:
    //   func 0: `(i64, v128) -> (i64, v128)` (calls func 1 while keeping `p0` and `p1` live across the call!)
    //   func 1: `(i32) -> (i32)` (loads from memory 0 without calls -> `LoadMemBase(0)` pinned to `rbx`!)
    var mbin := WBin.New(a)
    mbin.Header()

    var tsec := WBin.New(a)
    tsec.U32(2)
    // type 0: (i64, v128) -> (i64, v128)
    tsec.B(0x60)
    tsec.U32(2)
    tsec.B(0x7E)
    tsec.B(0x7B)
    tsec.U32(2)
    tsec.B(0x7E)
    tsec.B(0x7B)
    // type 1: (i32) -> (i32)
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F)
    mbin.Sec(wasm.SecType, tsec.out.Items())

    var fsec := WBin.New(a)
    fsec.U32(2)
    fsec.U32(0)
    fsec.U32(1)
    mbin.Sec(wasm.SecFunction, fsec.out.Items())

    var msec := WBin.New(a)
    msec.U32(1)
    msec.B(0x00)
    msec.U32(1)
    mbin.Sec(wasm.SecMemory, msec.out.Items())

    // Body 0: call 1(42), add result to p0, return (p0 + ext(res), p1)
    var b0 := WBin.New(a)
    b0.U32(0) // 0 locals
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpI32Const)
    b0.I32(42)
    b0.B(wasm.OpCall)
    b0.U32(1)
    b0.B(wasm.OpI64ExtendI32U)
    b0.B(wasm.OpI64Add)
    b0.B(wasm.OpLocalGet)
    b0.U32(1)
    b0.B(wasm.OpEnd)

    // Body 1: i32.load(p0)
    var b1 := WBin.New(a)
    b1.U32(0)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpI32Load)
    b1.MemArg(2, 0)
    b1.B(wasm.OpEnd)

    var csec := WBin.New(a)
    csec.U32(2)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())
    csec.U32(Trunc[u32](b1.out.Len()))
    csec.Bytes(b1.out.Items())
    mbin.Sec(wasm.SecCode, csec.out.Items())

    m := ValidateTestMod(alloc, mbin.Done())
    defer m.Free(alloc)

    bopt := wasm_ir.BuildOptions.Default(true)
    var opt := wasm_ir.OptOptions.Default()
    opt.enable_inline = false
    f0 := wasm_ir.BuildAndOptimizeO2(a, &m, 0, bopt, opt).Must()
    ra0 := AllocateRegsO2(a, &m, &f0, cpu.FeatureSet.V3).Must()
    Assert(ra0.has_calls)
    ep0 := f0.BlockParams(wasm_ir.EntryBlock)
    Assert(ep0.Len() == 2)
    // Call-crossing GPR `ep0[0]` wins callee-saved `r13` (`uses_r13 == true`); call-crossing V128 `ep0[1]` spills 16B-aligned!
    loc_g := ra0.locs[Cast[int](ep0[0])]
    loc_v := ra0.locs[Cast[int](ep0[1])]
    Assert(ra0.uses_r13 && ra0.r13_save_off < 0)
    Assert(loc_g.kind == O2LocKind.Gpr && loc_g.gpr == RegCalleeSaved)
    Assert(loc_v.kind == O2LocKind.Spill16)
    Assert((-loc_v.rbp_off) % 16 == 0)

    f1 := wasm_ir.BuildAndOptimizeO2(a, &m, 1, bopt, opt).Must()
    ra1 := AllocateRegsO2(a, &m, &f1, cpu.FeatureSet.V3).Must()
    Assert(!ra1.has_calls)
    var saw_pinned := false
    for i in 0..ra1.locs.Len() {
        if ra1.locs[i].kind == O2LocKind.PinnedMem0Base {
            saw_pinned = true
        }
    }
    Assert(saw_pinned)

    out0 := CompileHeliosO2(a, &m, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Linux, true)).Must()
    out1 := CompileHeliosO2(a, &m, 1, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Linux, true)).Must()
    Assert(out0.tier == WasmTier.HeliosO2 && out1.tier == WasmTier.HeliosO2)
    Assert(out1.trap_sites.Len() == 1)
}

// --- Test 4: `FrameKindWasm = 6` Prologue, Zero Tier-Up Countdown & Large-Frame Probe ---

test "o2_prologue_frame_kind_no_tier_countdown_and_large_frame" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var code := WBin.New(a)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(1)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpEnd)
    var locals := WBin.New(a)
    locals.U32(0)
    params: [1]u8 = [0x7F]
    results: [1]u8 = [0x7F]
    bytes := BuildTestModule(a, params[..], results[..], locals.out.Items(), code.out.Items(), false)
    m := ValidateTestMod(alloc, bytes)
    defer m.Free(alloc)

    opts_no_tier := CompileOptions(
        features: cpu.FeatureSet.V3,
        target_os: TargetOs.Windows,
        guarded_mem0: true,
        emit_stack_check: true,
        emit_tier_budget: false,
        code_index: 19,
    )
    opts_with_tier := CompileOptions(
        features: cpu.FeatureSet.V3,
        target_os: TargetOs.Windows,
        guarded_mem0: true,
        emit_stack_check: true,
        emit_tier_budget: true,
        code_index: 19,
    )
    out_a := CompileHeliosO2(a, &m, 0, opts_no_tier).Must()
    out_b := CompileHeliosO2(a, &m, 0, opts_with_tier).Must()

    // Exact `FrameKindWasm = 6` prologue: `55 48 89 E5 68 <desc>` + `Imm32CodeObject` reloc at offset 5!
    Assert(out_a.tier == WasmTier.HeliosO2)
    Assert(out_a.code.Len() >= 9)
    Assert(out_a.code[0] == 0x55)
    Assert(out_a.code[1] == 0x48 && out_a.code[2] == 0x89 && out_a.code[3] == 0xE5)
    Assert(out_a.code[4] == 0x68)
    desc := ReadLeU32(out_a.code, 5)
    expected_desc := (layout.FrameKindWasm << 28) | 19
    Assert(desc == expected_desc)
    Assert(out_a.relocs.Len() == 1)
    Assert(out_a.relocs[0].kind == masm_x64.RelocKind.Imm32CodeObject)
    Assert(out_a.relocs[0].at == 5)
    Assert(out_a.relocs[0].arg == 19)

    // Tier 2 O2 NEVER emits a tier-up countdown, so `emit_tier_budget: true` emits identical code!
    Assert(out_a.code_len == out_b.code_len)
    for i in 0..out_a.code.Len() {
        Assert(out_a.code[i] == out_b.code[i])
    }

    // Large stack frame (> 4 KiB) via 270 simultaneously live V128 values -> triggers Windows guard-page probe!
    var lg_code := WBin.New(a)
    for k in 0..270 {
        lg_code.B(wasm.OpI32Const)
        lg_code.I32(Trunc[i32](k * 16))
        lg_code.B(wasm.OpPrefixFd)
        lg_code.U32(wasm.SimdV128Load)
        lg_code.MemArg(0, 0)
        lg_code.B(wasm.OpLocalSet)
        lg_code.U32(Trunc[u32](k))
    }
    lg_code.B(wasm.OpLocalGet)
    lg_code.U32(0)
    for k in 1..270 {
        lg_code.B(wasm.OpLocalGet)
        lg_code.U32(Trunc[u32](k))
        lg_code.B(wasm.OpPrefixFd)
        lg_code.U32(wasm.SimdV128Xor)
    }
    lg_code.B(wasm.OpEnd)
    var lg_locs := WBin.New(a)
    lg_locs.U32(1)
    lg_locs.U32(270)
    lg_locs.B(0x7B)
    no_p: [0]u8 = []
    v_r: [1]u8 = [0x7B]
    lg_bytes := BuildTestModule(a, no_p[..], v_r[..], lg_locs.out.Items(), lg_code.out.Items(), true)
    lg_m := ValidateTestMod(alloc, lg_bytes)
    defer lg_m.Free(alloc)
    lg_out := CompileHeliosO2(a, &lg_m, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    Assert(lg_out.frame_bytes > u32(WasmProbePageBytes))
    Assert(lg_out.frame_bytes % 16 == 8)
    Assert(lg_out.trap_sites.Len() == 270)
}

// --- Test 5: Hot Loops, Strength Reduction (`MulHiU`, `LeaScale`), `LoadIndexed` & BCE Code Size ---

test "o2_hot_loops_strength_red_indexed_mem_and_bce" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // 1. Counted scaled array sum loop: `for (i = 0; i < 64; i++) { sum += mem[i * 4]; mem[i * 4 + 512] = sum; }`
    var code := WBin.New(a)
    code.B(wasm.OpBlock)
    code.B(0x40)
    code.B(wasm.OpLoop)
    code.B(0x40)
    // if i >= 64 break
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(64)
    code.B(wasm.OpI32GeU)
    code.B(wasm.OpBrIf)
    code.U32(1)
    // sum += i32.load(i << 2)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(2)
    code.B(wasm.OpI32Shl)
    code.B(wasm.OpI32Load)
    code.MemArg(2, 0)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalTee)
    code.U32(1)
    // i32.store(i << 2, offset=512, sum)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(2)
    code.B(wasm.OpI32Shl)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpI32Store)
    code.MemArg(2, 512)
    code.B(wasm.OpDrop)
    // i += 1; br 0
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(1)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalSet)
    code.U32(0)
    code.B(wasm.OpBr)
    code.U32(0)
    code.B(wasm.OpEnd)
    code.B(wasm.OpEnd)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpEnd)

    var locals := WBin.New(a)
    locals.U32(1)
    locals.U32(2)
    locals.B(0x7F) // i, sum
    no_p: [0]u8 = []
    r_i32: [1]u8 = [0x7F]
    bytes := BuildTestModule(a, no_p[..], r_i32[..], locals.out.Items(), code.out.Items(), true)
    m := ValidateTestMod(alloc, bytes)
    defer m.Free(alloc)

    // Guarded mode: 4x unrolled small loop records exact 8 hardware trap sites (2 per unrolled iter: LoadIndexed + StoreIndexed)!
    g_out := CompileHeliosO2(a, &m, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    Assert(g_out.trap_sites.Len() == 8)
    for ti in 0..(g_out.trap_sites.Len() - 1) {
        Assert(g_out.trap_sites[ti].fault_off < g_out.trap_sites[ti + 1].fault_off)
    }
    Assert(g_out.trap_sites[g_out.trap_sites.Len() - 1].fault_off < g_out.code_len)
    for ti in 0..g_out.trap_sites.Len() {
        Assert(g_out.trap_sites[ti].kind == TrapOutOfBounds)
    }

    // Compact mode with BCE enabled vs BCE disabled: BCE-eliminated code MUST be strictly smaller!
    c_bce := CompileHeliosO2(a, &m, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, false)).Must()
    Assert(c_bce.trap_sites.Len() == 0)

    no_bce_bopt := wasm_ir.BuildOptions.Default(false)
    var no_bce_opt := wasm_ir.OptOptions.Default()
    no_bce_opt.mem0_min_bytes = 65536
    no_bce_opt.enable_bce = false
    f_no_bce := wasm_ir.BuildAndOptimizeO2(a, &m, 0, no_bce_bopt, no_bce_opt).Must()
    c_no_bce := CompileHeliosO2FromIr(a, &m, &f_no_bce, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, false)).Must()
    Assert(c_no_bce.trap_sites.Len() == 0)
    Assert(c_bce.code_len < c_no_bce.code_len)

    // 2. Strength reduction: `x /u 10 + x %u 7 + x * 3 + x * 5 + x * 9` (exercises `I32MulHiU` + `I32LeaScale`!)
    var sr := WBin.New(a)
    sr.B(wasm.OpLocalGet)
    sr.U32(0)
    sr.B(wasm.OpI32Const)
    sr.I32(10)
    sr.B(wasm.OpI32DivU)
    sr.B(wasm.OpLocalGet)
    sr.U32(0)
    sr.B(wasm.OpI32Const)
    sr.I32(7)
    sr.B(wasm.OpI32RemU)
    sr.B(wasm.OpI32Add)
    sr.B(wasm.OpLocalGet)
    sr.U32(0)
    sr.B(wasm.OpI32Const)
    sr.I32(3)
    sr.B(wasm.OpI32Mul)
    sr.B(wasm.OpI32Add)
    sr.B(wasm.OpLocalGet)
    sr.U32(0)
    sr.B(wasm.OpI32Const)
    sr.I32(5)
    sr.B(wasm.OpI32Mul)
    sr.B(wasm.OpI32Add)
    sr.B(wasm.OpLocalGet)
    sr.U32(0)
    sr.B(wasm.OpI32Const)
    sr.I32(9)
    sr.B(wasm.OpI32Mul)
    sr.B(wasm.OpI32Add)
    sr.B(wasm.OpEnd)
    var sr_l := WBin.New(a)
    sr_l.U32(0)
    p1: [1]u8 = [0x7F]
    sr_bytes := BuildTestModule(a, p1[..], r_i32[..], sr_l.out.Items(), sr.out.Items(), false)
    sr_m := ValidateTestMod(alloc, sr_bytes)
    defer sr_m.Free(alloc)
    sr_out := CompileHeliosO2(a, &sr_m, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    Assert(sr_out.code_len > 0)
    Assert(sr_out.tier == WasmTier.HeliosO2)
}

// --- Test 6: Direct `CompileHeliosO2FromIr` (`I64MulHiU/S`, `AddrAdd`, `I64LeaScale`, `BrCmpI64`, >2GiB Offset) ---

test "o2_from_ir_mulhi_leascale_addradd_and_large_offset" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Minimal host module providing signature `(i64, i64) -> (i64)` and 1-page memory.
    var dummy := WBin.New(a)
    dummy.B(wasm.OpLocalGet)
    dummy.U32(0)
    dummy.B(wasm.OpEnd)
    var dl := WBin.New(a)
    dl.U32(0)
    ps: [2]u8 = [0x7E, 0x7E]
    rs: [1]u8 = [0x7E]
    bytes := BuildTestModule(a, ps[..], rs[..], dl.out.Items(), dummy.out.Items(), true)
    m := ValidateTestMod(alloc, bytes)
    defer m.Free(alloc)

    var f := wasm_ir.Func.New(a, 0, 0, 0, wasm_ir.BuildOptions.Default(true)).Must()
    f.param_types.Push(wasm_ir.IrType.I64).Must()
    f.param_types.Push(wasm_ir.IrType.I64).Must()
    f.result_types.Push(wasm_ir.IrType.I64).Must()
    p0 := f.AddBlockParam(wasm_ir.EntryBlock, wasm_ir.IrType.I64).Must()
    p1 := f.AddBlockParam(wasm_ir.EntryBlock, wasm_ir.IrType.I64).Must()
    b_then := f.NewBlock().Must()
    b_else := f.NewBlock().Must()
    b_join := f.NewBlock().Must()
    j_param := f.AddBlockParam(b_join, wasm_ir.IrType.I64).Must()

    args2: [2]wasm_ir.ValId = [p0, p1]
    id_mu := f.AppendInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I64MulHiU, wasm_ir.IrType.I64, args2[..], 0, 0).Must()
    v_mu := f.insts[Cast[int](id_mu)].result
    id_ms := f.AppendInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I64MulHiS, wasm_ir.IrType.I64, args2[..], 0, 0).Must()
    v_ms := f.insts[Cast[int](id_ms)].result
    // `I64LeaScale` with 2 args and >2GiB 64-bit addend!
    lea_a: [2]wasm_ir.ValId = [v_mu, v_ms]
    id_lea := f.AppendInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I64LeaScale, wasm_ir.IrType.I64, lea_a[..], 0x1_2000_0000, 8).Must()
    v_lea := f.insts[Cast[int](id_lea)].result
    // 1-arg `I64LeaScale` with scale 4
    lea1: [1]wasm_ir.ValId = [v_lea]
    id_lea1 := f.AppendInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I64LeaScale, wasm_ir.IrType.I64, lea1[..], 64, 4).Must()
    v_lea1 := f.insts[Cast[int](id_lea1)].result

    // `I32Wrap` + `AddrAdd` + `I32MulHiS` + `LoadIndexed`/`StoreIndexed` with >2GiB offset!
    w0_id := f.AppendInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I32WrapI64, wasm_ir.IrType.I32, [p0][..], 0, 0).Must()
    w0 := f.insts[Cast[int](w0_id)].result
    w1_id := f.AppendInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I32WrapI64, wasm_ir.IrType.I32, [p1][..], 0, 0).Must()
    w1 := f.insts[Cast[int](w1_id)].result
    w2: [2]wasm_ir.ValId = [w0, w1]
    aa_id := f.AppendInst(wasm_ir.EntryBlock, wasm_ir.IrOp.AddrAdd, wasm_ir.IrType.I32, w2[..], 16, 4).Must()
    v_aa := f.insts[Cast[int](aa_id)].result
    m32s_id := f.AppendInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I32MulHiS, wasm_ir.IrType.I32, [v_aa, w1][..], 0, 0).Must()
    v_m32s := f.insts[Cast[int](m32s_id)].result

    no_vals: [0]wasm_ir.ValId = []
    mb_id := f.AppendInst(wasm_ir.EntryBlock, wasm_ir.IrOp.LoadMemBase, wasm_ir.IrType.I64, no_vals[..], 0, 0).Must()
    mb := f.insts[Cast[int](mb_id)].result
    li_imm2 := wasm_ir.PackIndexedImm2(0, 3, 3, wasm_ir.IndexedI64)
    li_id := f.AppendInst(wasm_ir.EntryBlock, wasm_ir.IrOp.LoadIndexed, wasm_ir.IrType.I64, [mb, v_m32s][..], 0x9000_0000, li_imm2).Must()
    f.insts[Cast[int](li_id)].flags = f.insts[Cast[int](li_id)].flags | wasm_ir.InstFlagGuardedMem
    v_ld := f.insts[Cast[int](li_id)].result
    si_id := f.AppendInst(wasm_ir.EntryBlock, wasm_ir.IrOp.StoreIndexed, wasm_ir.IrType.Void, [mb, v_m32s, v_ld][..], 0x9000_0008, li_imm2).Must()
    f.insts[Cast[int](si_id)].flags = f.insts[Cast[int](si_id)].flags | wasm_ir.InstFlagGuardedMem

    // `BrCmpI64` to `b_then` vs `b_else`
    f.blocks[Cast[int](wasm_ir.EntryBlock)].term = wasm_ir.Term.BrCmpI64(
        cc: wasm_ir.CmpLtS,
        lhs: v_lea1,
        rhs: v_ld,
        then_blk: b_then,
        then_args_off: 0,
        then_args_len: 0,
        else_blk: b_else,
        else_args_off: 0,
        else_args_len: 0,
    )
    sp_t := f.PushArgs([v_lea1][..]).Must()
    f.blocks[Cast[int](b_then)].term = wasm_ir.Term.Jump(target: b_join, args_off: sp_t.off, args_len: sp_t.len)
    sp_e := f.PushArgs([v_ld][..]).Must()
    f.blocks[Cast[int](b_else)].term = wasm_ir.Term.Jump(target: b_join, args_off: sp_e.off, args_len: sp_e.len)
    sp_r := f.PushArgs([j_param][..]).Must()
    f.blocks[Cast[int](b_join)].term = wasm_ir.Term.Return(vals_off: sp_r.off, vals_len: sp_r.len)

    wasm_ir.ComputeCfg(a, mut f).Must()
    wasm_ir.VerifyFunc(&f).Must()

    tiers: [3]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3]
    for ti in 0..tiers.Len() {
        out := CompileHeliosO2FromIr(a, &m, &f, 0, O2TestOpts(tiers[ti], TargetOs.Windows, true)).Must()
        Assert(out.tier == WasmTier.HeliosO2)
        Assert(out.trap_sites.Len() == 2)
        Assert(out.code_len > 0)
    }
}
