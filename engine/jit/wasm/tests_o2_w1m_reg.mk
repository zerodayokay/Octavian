// W1M adversarial review regression tests (`B1` & `B2`):
// - `B1`: callee-saved GPR migration (`r13`/`rbx` -> caller-saved `0..7`) must never reuse a slot
//   whose previously-expired interval overlapped `[vic.start, vic.end]` (`gpr_last_end[s] < vic.start`)
// - `B2`: `I32Andn`/`I64Andn` self-identity `(x ^ -1) & x -> 0` and non-BMI1 `EmitIntAndnOp`
//   alias safety under `Baseline`/`V2` for both `a == b` and `dst == b`.

import oct_front.wasm
import oct_platform.cpu
import wasm_ir

test "o2_w1m_b1_migration_no_overlap_with_expired_gpr" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Build a memory-free 2-function module (`allow_rbx == true`, slots `r13` and `rbx` are callee-saved):
    //   func 0 (p: i32) -> i32:
    //     Defines `x = p + 1` (takes caller-saved slot), `y1..y6 = p + 2..7` (fill remaining caller-saved slots
    //     alongside `p`), and `vic1 = p + 8`, `vic2 = p + 9` (spill into callee-saved `r13` & `rbx`!).
    //     Then `iv = x ^ 100` expires `x` while `vic1`/`vic2` are still live, and `iv` crosses `call func 1`!
    //     `AllocateRegsO2` MUST NOT migrate `vic1`/`vic2` into `x`'s just-expired slot (overlapping `[vic.start, x.end]`).
    var mb := WBin.New(a)
    mb.Header()
    var tsec := WBin.New(a)
    tsec.U32(1)
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F)
    mb.Sec(wasm.SecType, tsec.out.Items())
    var fsec := WBin.New(a)
    fsec.U32(2)
    fsec.U32(0)
    fsec.U32(0)
    mb.Sec(wasm.SecFunction, fsec.out.Items())

    // func 0 locals: 1=x, 2..7=y1..y6, 8=vic1, 9=vic2, 10=iv (10 i32 locals)
    var b0 := WBin.New(a)
    b0.U32(1)
    b0.U32(10)
    b0.B(0x7F)
    for k in 1..10 {
        b0.B(wasm.OpLocalGet)
        b0.U32(0)
        b0.B(wasm.OpI32Const)
        b0.I32(Trunc[i32](k))
        b0.B(wasm.OpI32Add)
        b0.B(wasm.OpLocalSet)
        b0.U32(Trunc[u32](k))
    }
    // `iv = x ^ 100` (last use of `x`, expires `x` before `iv` starts).
    b0.B(wasm.OpLocalGet)
    b0.U32(1)
    b0.B(wasm.OpI32Const)
    b0.I32(100)
    b0.B(wasm.OpI32Xor)
    b0.B(wasm.OpLocalSet)
    b0.U32(10)
    // Combine `y1..y6`, `vic1`, `vic2`, `p` as argument to `call func 1` (all die before the call).
    b0.B(wasm.OpLocalGet)
    b0.U32(2)
    for k in 3..10 {
        b0.B(wasm.OpLocalGet)
        b0.U32(Trunc[u32](k))
        b0.B(wasm.OpI32Xor)
    }
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpI32Xor)
    b0.B(wasm.OpCall)
    b0.U32(1)
    // Use `iv` AFTER the call so `iv.crosses_call == true`!
    b0.B(wasm.OpLocalGet)
    b0.U32(10)
    b0.B(wasm.OpI32Add)
    b0.B(wasm.OpEnd)

    var b1 := WBin.New(a)
    b1.U32(0)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(0x55)
    b1.B(wasm.OpI32Xor)
    b1.B(wasm.OpEnd)

    var csec := WBin.New(a)
    csec.U32(2)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())
    csec.U32(Trunc[u32](b1.out.Len()))
    csec.Bytes(b1.out.Items())
    mb.Sec(wasm.SecCode, csec.out.Items())

    m := ValidateTestMod(alloc, mb.Done())
    defer m.Free(alloc)

    bopt := wasm_ir.BuildOptions.Default(true)
    var oopt := wasm_ir.OptOptions.Default()
    oopt.enable_inline = false
    f := wasm_ir.BuildAndOptimizeO2(a, &m, 0, bopt, oopt).Must()
    ft := &m.types[Cast[int](f.type_idx)]
    fn_abi := ComputeFuncAbi(a, ft.params.Items(), ft.results.Items()).Must()
    live := BuildO2Liveness(a, &m, &f, &fn_abi, cpu.FeatureSet.V3).Must()
    ra := AllocateRegsO2(a, &m, &f, cpu.FeatureSet.V3).Must()
    Assert(ra.uses_r13 && ra.uses_rbx)

    // Universal register-allocation soundness check: NO two overlapping GPR intervals may share a physical GPR!
    ivs := live.intervals.Items()
    for i in 0..ivs.Len() {
        a_iv := &ivs[i]
        la := ra.locs[Cast[int](a_iv.val)]
        if la.kind != O2LocKind.Gpr {
            continue
        }
        for j in (i + 1)..ivs.Len() {
            b_iv := &ivs[j]
            lb := ra.locs[Cast[int](b_iv.val)]
            if lb.kind != O2LocKind.Gpr || lb.gpr != la.gpr {
                continue
            }
            overlaps := a_iv.start <= b_iv.end && b_iv.start <= a_iv.end
            Assert(!overlaps)
        }
    }

    out := CompileHeliosO2FromIr(a, &m, &f, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    Assert(out.code_len > 0 && out.frame_bytes % 16 == 8)
}

test "o2_w1m_b2_andn_non_bmi1_self_alias_and_b_alias" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var no_loc := WBin.New(a)
    no_loc.U32(0)
    p1: [1]u8 = [0x7F]
    r1: [1]u8 = [0x7F]

    // 1a. Optimized `(x ^ -1) & x` folds to constant 0 for `i32`!
    var c32 := WBin.New(a)
    c32.B(wasm.OpLocalGet)
    c32.U32(0)
    c32.B(wasm.OpI32Const)
    c32.I32(-1)
    c32.B(wasm.OpI32Xor)
    c32.B(wasm.OpLocalGet)
    c32.U32(0)
    c32.B(wasm.OpI32And)
    c32.B(wasm.OpEnd)
    m32_bytes := BuildTestModule(a, p1[..], r1[..], no_loc.out.Items(), c32.out.Items(), false)
    m32 := ValidateTestMod(alloc, m32_bytes)
    defer m32.Free(alloc)
    f32_opt := wasm_ir.BuildAndOptimizeO2(a, &m32, 0, wasm_ir.BuildOptions.Default(true), wasm_ir.OptOptions.Default()).Must()
    var has_andn32 := false
    var has_zero32 := false
    for ii in 0..f32_opt.insts.Len() {
        ins := &f32_opt.insts[ii]
        if (ins.flags & wasm_ir.InstFlagDead) == 0 {
            if ins.op == wasm_ir.IrOp.I32Andn {
                has_andn32 = true
            } else if ins.op == wasm_ir.IrOp.ConstI32 && ins.imm == 0 {
                has_zero32 = true
            }
        }
    }
    Assert(!has_andn32 && has_zero32)

    // 1b. Optimized `(x ^ -1) & x` folds to constant 0 for `i64`!
    var c64_opt := WBin.New(a)
    c64_opt.B(wasm.OpLocalGet)
    c64_opt.U32(0)
    c64_opt.B(wasm.OpI64Const)
    c64_opt.I64(-1)
    c64_opt.B(wasm.OpI64Xor)
    c64_opt.B(wasm.OpLocalGet)
    c64_opt.U32(0)
    c64_opt.B(wasm.OpI64And)
    c64_opt.B(wasm.OpEnd)
    p1_64: [1]u8 = [0x7E]
    r1_64: [1]u8 = [0x7E]
    m64_bytes := BuildTestModule(a, p1_64[..], r1_64[..], no_loc.out.Items(), c64_opt.out.Items(), false)
    m64 := ValidateTestMod(alloc, m64_bytes)
    defer m64.Free(alloc)
    f64_opt := wasm_ir.BuildAndOptimizeO2(a, &m64, 0, wasm_ir.BuildOptions.Default(true), wasm_ir.OptOptions.Default()).Must()
    var has_andn64 := false
    var has_zero64 := false
    for ii in 0..f64_opt.insts.Len() {
        ins := &f64_opt.insts[ii]
        if (ins.flags & wasm_ir.InstFlagDead) == 0 {
            if ins.op == wasm_ir.IrOp.I64Andn {
                has_andn64 = true
            } else if ins.op == wasm_ir.IrOp.ConstI64 && ins.imm == 0 {
                has_zero64 = true
            }
        }
    }
    Assert(!has_andn64 && has_zero64)

    // 2. Direct unoptimized `CompileHeliosO2FromIr` on `I32Andn(x, x)` and `I64Andn(x, x)` where `x` and `res`
    //    share the exact same GPR (`Rax`) under `FeatureSet.Baseline` and `FeatureSet.V2`!
    //    Must emit `xor eax, eax` (`31 C0`) and NEVER `xor eax, -1` (`83 F0 FF`) + `and eax, eax`!
    no_extra: [0]wasm_ir.IrType = []
    xor_eax_neg1: [3]u8 = [0x83, 0xF0, 0xFF]
    xor_rax_neg1: [4]u8 = [0x48, 0x83, 0xF0, 0xFF]
    xor_eax_eax: [2]u8 = [0x31, 0xC0]
    non_bmi: [2]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2]

    var f_self32 := wasm_ir.Func.New(a, 0, 0, 0, wasm_ir.BuildOptions.Default(true)).Must()
    f_self32.param_types.Push(wasm_ir.IrType.I32).Must()
    f_self32.result_types.Push(wasm_ir.IrType.I32).Must()
    p0_32 := f_self32.AddBlockParam(wasm_ir.EntryBlock, wasm_ir.IrType.I32).Must()
    // `I32Clz(p0)` has no 2-address copy hint -> allocates slot 0 (`Rax`), matching return hint `Rax` on `rv32`!
    clz_args32: [1]wasm_ir.ValId = [p0_32]
    x_id32 := f_self32.AllocInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I32Clz, wasm_ir.IrType.I32, wasm_ir.InstFlagPure, clz_args32[..], 0, 0, no_extra[..]).Must()
    f_self32.LinkInstEnd(wasm_ir.EntryBlock, x_id32)
    xv32 := f_self32.insts[Cast[int](x_id32)].result
    andn_args32: [2]wasm_ir.ValId = [xv32, xv32]
    an_id32 := f_self32.AllocInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I32Andn, wasm_ir.IrType.I32, wasm_ir.InstFlagPure, andn_args32[..], 0, 0, no_extra[..]).Must()
    f_self32.LinkInstEnd(wasm_ir.EntryBlock, an_id32)
    rv32 := f_self32.insts[Cast[int](an_id32)].result
    ret32_arr: [1]wasm_ir.ValId = [rv32]
    r32a := f_self32.PushArgs(ret32_arr[..]).Must()
    f_self32.blocks[0].term = wasm_ir.Term.Return(vals_off: r32a.off, vals_len: r32a.len)
    wasm_ir.ComputeCfg(a, mut f_self32).Must()
    wasm_ir.VerifyFunc(&f_self32).Must()

    ra32 := AllocateRegsO2(a, &m32, &f_self32, cpu.FeatureSet.Baseline).Must()
    Assert(ra32.locs[Cast[int](xv32)].kind == O2LocKind.Gpr && ra32.locs[Cast[int](rv32)].kind == O2LocKind.Gpr)
    Assert(ra32.locs[Cast[int](xv32)].gpr == ra32.locs[Cast[int](rv32)].gpr)
    for fi in 0..2 {
        out32 := CompileHeliosO2FromIr(a, &m32, &f_self32, 0, O2TestOpts(non_bmi[fi], TargetOs.Windows, true)).Must()
        c := out32.code[0..Cast[int](out32.code_len)]
        Assert(!W1mHasByteSeq(c, xor_eax_neg1[..]))
        Assert(W1mHasByteSeq(c, xor_eax_eax[..]))
    }

    var f_self64 := wasm_ir.Func.New(a, 0, 0, 0, wasm_ir.BuildOptions.Default(true)).Must()
    f_self64.param_types.Push(wasm_ir.IrType.I64).Must()
    f_self64.result_types.Push(wasm_ir.IrType.I64).Must()
    p0_64 := f_self64.AddBlockParam(wasm_ir.EntryBlock, wasm_ir.IrType.I64).Must()
    clz_args64: [1]wasm_ir.ValId = [p0_64]
    x_id64 := f_self64.AllocInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I64Clz, wasm_ir.IrType.I64, wasm_ir.InstFlagPure, clz_args64[..], 0, 0, no_extra[..]).Must()
    f_self64.LinkInstEnd(wasm_ir.EntryBlock, x_id64)
    xv64 := f_self64.insts[Cast[int](x_id64)].result
    andn_args64: [2]wasm_ir.ValId = [xv64, xv64]
    an_id64 := f_self64.AllocInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I64Andn, wasm_ir.IrType.I64, wasm_ir.InstFlagPure, andn_args64[..], 0, 0, no_extra[..]).Must()
    f_self64.LinkInstEnd(wasm_ir.EntryBlock, an_id64)
    rv64 := f_self64.insts[Cast[int](an_id64)].result
    ret64_arr: [1]wasm_ir.ValId = [rv64]
    r64a := f_self64.PushArgs(ret64_arr[..]).Must()
    f_self64.blocks[0].term = wasm_ir.Term.Return(vals_off: r64a.off, vals_len: r64a.len)
    wasm_ir.ComputeCfg(a, mut f_self64).Must()
    wasm_ir.VerifyFunc(&f_self64).Must()

    ra64 := AllocateRegsO2(a, &m64, &f_self64, cpu.FeatureSet.Baseline).Must()
    Assert(ra64.locs[Cast[int](xv64)].kind == O2LocKind.Gpr && ra64.locs[Cast[int](rv64)].kind == O2LocKind.Gpr)
    Assert(ra64.locs[Cast[int](xv64)].gpr == ra64.locs[Cast[int](rv64)].gpr)
    for fi in 0..2 {
        out64 := CompileHeliosO2FromIr(a, &m64, &f_self64, 0, O2TestOpts(non_bmi[fi], TargetOs.Windows, true)).Must()
        c := out64.code[0..Cast[int](out64.code_len)]
        Assert(!W1mHasByteSeq(c, xor_rax_neg1[..]))
        Assert(W1mHasByteSeq(c, xor_eax_eax[..]))
    }

    // 3. `I32Andn(a, b)` with `a != b` and `dst == b` (`Rax`) under `Baseline` and `V2`:
    //    must compute `~a` via `r11` (`RegScratch`) so `b` in `Rax` is preserved!
    var c_ab := WBin.New(a)
    c_ab.B(wasm.OpLocalGet)
    c_ab.U32(0)
    c_ab.B(wasm.OpEnd)
    p2: [2]u8 = [0x7F, 0x7F]
    mab_bytes := BuildTestModule(a, p2[..], r1[..], no_loc.out.Items(), c_ab.out.Items(), false)
    mab := ValidateTestMod(alloc, mab_bytes)
    defer mab.Free(alloc)

    var f_ab := wasm_ir.Func.New(a, 0, 0, 0, wasm_ir.BuildOptions.Default(true)).Must()
    f_ab.param_types.Push(wasm_ir.IrType.I32).Must()
    f_ab.param_types.Push(wasm_ir.IrType.I32).Must()
    f_ab.result_types.Push(wasm_ir.IrType.I32).Must()
    pa := f_ab.AddBlockParam(wasm_ir.EntryBlock, wasm_ir.IrType.I32).Must()
    pb := f_ab.AddBlockParam(wasm_ir.EntryBlock, wasm_ir.IrType.I32).Must()
    clz_b_args: [1]wasm_ir.ValId = [pb]
    b_id := f_ab.AllocInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I32Clz, wasm_ir.IrType.I32, wasm_ir.InstFlagPure, clz_b_args[..], 0, 0, no_extra[..]).Must()
    f_ab.LinkInstEnd(wasm_ir.EntryBlock, b_id)
    bv := f_ab.insts[Cast[int](b_id)].result
    ab_args: [2]wasm_ir.ValId = [pa, bv]
    an_ab := f_ab.AllocInst(wasm_ir.EntryBlock, wasm_ir.IrOp.I32Andn, wasm_ir.IrType.I32, wasm_ir.InstFlagPure, ab_args[..], 0, 0, no_extra[..]).Must()
    f_ab.LinkInstEnd(wasm_ir.EntryBlock, an_ab)
    rv_ab := f_ab.insts[Cast[int](an_ab)].result
    ret_ab_arr: [1]wasm_ir.ValId = [rv_ab]
    raba := f_ab.PushArgs(ret_ab_arr[..]).Must()
    f_ab.blocks[0].term = wasm_ir.Term.Return(vals_off: raba.off, vals_len: raba.len)
    wasm_ir.ComputeCfg(a, mut f_ab).Must()
    wasm_ir.VerifyFunc(&f_ab).Must()

    ra_ab := AllocateRegsO2(a, &mab, &f_ab, cpu.FeatureSet.Baseline).Must()
    Assert(ra_ab.locs[Cast[int](bv)].kind == O2LocKind.Gpr && ra_ab.locs[Cast[int](rv_ab)].kind == O2LocKind.Gpr)
    Assert(ra_ab.locs[Cast[int](bv)].gpr == ra_ab.locs[Cast[int](rv_ab)].gpr)
    for fi in 0..2 {
        out_ab := CompileHeliosO2FromIr(a, &mab, &f_ab, 0, O2TestOpts(non_bmi[fi], TargetOs.Windows, true)).Must()
        c := out_ab.code[0..Cast[int](out_ab.code_len)]
        Assert(!W1mHasByteSeq(c, xor_eax_neg1[..]))
    }
}
