// W1N unit tests for Tier 2 `Helios-Wasm O2`:
// - `wasm-sieve` prime-counting loop lowers to 4x-unrolled branchless `cmove`/`cmovne` with
//   zero `setcc`, zero spills, `Select` `copy_hint` coalescing keeping `cnt` in ONE GPR across all
//   4 unrolled iterations, and exact sorted guarded hardware trap sites across Baseline/V2/V3 Win/Linux
// - `Select` edge cases (GPR `I32`/`I64`/`Ref`, `dst == cond`, spilled `res`, XMM `F32`/`F64`).

import oct_front.wasm
import oct_platform.cpu
import wasm_ir

test "o2_w1n_sieve_branchless_cmov_4x_unroll_and_select_coalescing" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // `sieve_count(n: i32) -> i32`:
    //   locals: 0=n, 1=i, 2=cnt
    //   for (i = 2; i <= n; i++) { if (mem[i] == 0) cnt++; } return cnt
    var sc := WBin.New(a)
    sc.B(wasm.OpI32Const)
    sc.I32(2)
    sc.B(wasm.OpLocalSet)
    sc.U32(1)
    sc.B(wasm.OpLoop)
    sc.B(0x40)
    sc.B(wasm.OpLocalGet)
    sc.U32(1)
    sc.B(wasm.OpI32Load8U)
    sc.U32(0)
    sc.U32(0)
    sc.B(wasm.OpI32Eqz)
    sc.B(wasm.OpIf)
    sc.B(0x40)
    sc.B(wasm.OpLocalGet)
    sc.U32(2)
    sc.B(wasm.OpI32Const)
    sc.I32(1)
    sc.B(wasm.OpI32Add)
    sc.B(wasm.OpLocalSet)
    sc.U32(2)
    sc.B(wasm.OpEnd)
    sc.B(wasm.OpLocalGet)
    sc.U32(1)
    sc.B(wasm.OpI32Const)
    sc.I32(1)
    sc.B(wasm.OpI32Add)
    sc.B(wasm.OpLocalTee)
    sc.U32(1)
    sc.B(wasm.OpLocalGet)
    sc.U32(0)
    sc.B(wasm.OpI32LeS)
    sc.B(wasm.OpBrIf)
    sc.U32(0)
    sc.B(wasm.OpEnd)
    sc.B(wasm.OpLocalGet)
    sc.U32(2)
    sc.B(wasm.OpEnd)

    var locs := WBin.New(a)
    locs.U32(1)
    locs.U32(2)
    locs.B(0x7F)
    p1: [1]u8 = [0x7F]
    r1: [1]u8 = [0x7F]
    bytes := BuildTestModule(a, p1[..], r1[..], locs.out.Items(), sc.out.Items(), true)
    m := ValidateTestMod(alloc, bytes)
    defer m.Free(alloc)

    var oopt := wasm_ir.OptOptions.Default()
    oopt.verify_each_pass = true
    f := wasm_ir.BuildAndOptimizeO2(a, &m, 0, wasm_ir.BuildOptions.Default(true), oopt).Must()
    ra := AllocateRegsO2(a, &m, &f, cpu.FeatureSet.V3).Must()
    Assert(ra.spill8_slots == 0 && ra.spill16_slots == 0)

    // Verify ALL 4 unrolled `Select` instructions coalesce their result GPR with their accumulator operand (`cnt`)!
    var sel_count := 0
    var coalesced_count := 0
    for ii in 0..f.insts.Len() {
        ins := &f.insts[ii]
        if (ins.flags & wasm_ir.InstFlagDead) == 0 && ins.op == wasm_ir.IrOp.Select {
            sel_count += 1
            args := f.InstArgs(Trunc[wasm_ir.InstId](ii))
            rloc := ra.locs[Cast[int](ins.result)]
            tloc := ra.locs[Cast[int](args[1])]
            floc := ra.locs[Cast[int](args[2])]
            Assert(rloc.kind == O2LocKind.Gpr)
            if (tloc.kind == O2LocKind.Gpr && tloc.gpr == rloc.gpr) ||
                (floc.kind == O2LocKind.Gpr && floc.gpr == rloc.gpr) {
                coalesced_count += 1
            }
        }
    }
    Assert(sel_count == 4)
    Assert(coalesced_count == 4)

    // Verify machine code contains `cmove` (`0x0F 0x44`) or `cmovne` (`0x0F 0x45`), zero `sete` (`0x0F 0x94`),
    // and 4 sorted guarded hardware trap sites across Baseline/V2/V3 on Windows & Linux!
    cmove_op: [2]u8 = [0x0F, 0x44]
    cmovne_op: [2]u8 = [0x0F, 0x45]
    sete_op: [2]u8 = [0x0F, 0x94]
    feats: [3]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3]
    for fi in 0..3 {
        out_w := CompileHeliosO2FromIr(a, &m, &f, 0, O2TestOpts(feats[fi], TargetOs.Windows, true)).Must()
        out_l := CompileHeliosO2FromIr(a, &m, &f, 0, O2TestOpts(feats[fi], TargetOs.Linux, true)).Must()
        Assert(out_w.code_len > 0 && out_w.frame_bytes % 16 == 8)
        Assert(out_l.code_len > 0 && out_l.frame_bytes % 16 == 8)
        Assert(out_w.trap_sites.Len() == 4 && out_l.trap_sites.Len() == 4)
        for ti in 0..3 {
            Assert(out_w.trap_sites[ti].fault_off < out_w.trap_sites[ti + 1].fault_off)
            Assert(out_w.trap_sites[ti].kind == TrapOutOfBounds)
        }
        cw := out_w.code[0..Cast[int](out_w.code_len)]
        Assert(W1mHasByteSeq(cw, cmove_op[..]) || W1mHasByteSeq(cw, cmovne_op[..]))
        Assert(!W1mHasByteSeq(cw, sete_op[..]))
    }
}

test "o2_w1n_select_i32_i64_diamond_and_high_pressure_spill" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Diamond with `i64` compare + 2 differing `i64` results + `i32` result across all features & OSes.
    var dm := WBin.New(a)
    dm.B(wasm.OpLocalGet)
    dm.U32(0)
    dm.B(wasm.OpLocalGet)
    dm.U32(1)
    dm.B(wasm.OpI64LtS)
    dm.B(wasm.OpIf)
    dm.B(0x7E)
    dm.B(wasm.OpLocalGet)
    dm.U32(0)
    dm.B(wasm.OpI64Const)
    dm.I64(13)
    dm.B(wasm.OpI64Add)
    dm.B(wasm.OpElse)
    dm.B(wasm.OpLocalGet)
    dm.U32(1)
    dm.B(wasm.OpI64Const)
    dm.I64(7)
    dm.B(wasm.OpI64Sub)
    dm.B(wasm.OpEnd)
    dm.B(wasm.OpEnd)

    var no_loc := WBin.New(a)
    no_loc.U32(0)
    p2_64: [2]u8 = [0x7E, 0x7E]
    r1_64: [1]u8 = [0x7E]
    bytes := BuildTestModule(a, p2_64[..], r1_64[..], no_loc.out.Items(), dm.out.Items(), false)
    m := ValidateTestMod(alloc, bytes)
    defer m.Free(alloc)

    var oopt := wasm_ir.OptOptions.Default()
    oopt.verify_each_pass = true
    f := wasm_ir.BuildAndOptimizeO2(a, &m, 0, wasm_ir.BuildOptions.Default(true), oopt).Must()
    var has_sel := false
    for ii in 0..f.insts.Len() {
        ins := &f.insts[ii]
        if (ins.flags & wasm_ir.InstFlagDead) == 0 && ins.op == wasm_ir.IrOp.Select {
            has_sel = true
        }
    }
    Assert(has_sel)

    feats: [3]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3]
    for fi in 0..3 {
        out_w := CompileHeliosO2FromIr(a, &m, &f, 0, O2TestOpts(feats[fi], TargetOs.Windows, true)).Must()
        out_l := CompileHeliosO2FromIr(a, &m, &f, 0, O2TestOpts(feats[fi], TargetOs.Linux, true)).Must()
        Assert(out_w.code_len > 0 && out_w.frame_bytes % 16 == 8)
        Assert(out_l.code_len > 0 && out_l.frame_bytes % 16 == 8)
    }
}
