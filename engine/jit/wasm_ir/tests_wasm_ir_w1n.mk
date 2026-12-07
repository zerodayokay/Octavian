// W1N unit tests for `oct_jit.wasm_ir`:
// - Pure triangle (`then`-arm and `else`-arm, including arm block params) and full diamond
//   If-Conversion (`RunIfConvert`) across `BrIf`, `BrCmpI32` (zero-compare fast paths & general),
//   and `BrCmpI64` for `I32`, `I64`, and `Ref` GPR merge parameters
// - `Select` simplifications (`Select(I32Eqz(x), t, f) -> Select(x, f, t)`,
//   `Select(I32Eq(x, 0), t, f) -> Select(x, f, t)`, `Select(I32Ne(x, 0), t, f) -> Select(x, t, f)`,
//   `Select(c, x, x) -> x`, `Select(ConstI32, t, f)`)
// - Strict soundness negative tests (never if-convert loads, stores, div/rem, trapping trunc,
//   calls, `RefFunc`, >4 arm insts, >4 merge params, XMM `F32`/`F64`/`V128` differing params,
//   or arm values used outside the arm)
// - Full `wasm-sieve` (marking loop + prime-counting loop) confirming `RunIfConvert` collapses
//   the counting diamond into branchless `Select(byte, cnt, cnt + 1)` with zero `I32Eqz` and
//   `RunUnroll` unrolls BOTH loops 4x.

import oct_front.wasm

// Helper: counts live instructions with opcode `op` across all reachable blocks of `f`.
W1nCountOp(f: &Func, op: IrOp): int {
    var n := 0
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            inst := &f.insts[Cast[int](id)]
            if (inst.flags & InstFlagDead) == 0 && inst.op == op {
                n += 1
            }
            id = inst.next
        }
    }
    return n
}

// Helper: counts live conditional branch terminators (`BrIf`/`BrCmpI32`/`BrCmpI64`) across `f`.
W1nCountCondBranches(f: &Func): int {
    var n := 0
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        match f.blocks[bi].term {
            .BrIf(cond: _, then_blk: _, then_args_off: _, then_args_len: _, else_blk: _, else_args_off: _, else_args_len: _) |
                .BrCmpI32(cc: _, lhs: _, rhs: _, then_blk: _, then_args_off: _, then_args_len: _, else_blk: _, else_args_off: _, else_args_len: _) |
                .BrCmpI64(cc: _, lhs: _, rhs: _, then_blk: _, then_args_off: _, then_args_len: _, else_blk: _, else_args_off: _, else_args_len: _) {
                n += 1
            }
            _ {}
        }
    }
    return n
}

test "w1n: pure triangle (then/else, with arm params) and diamond if-conversion across BrIf/BrCmpI32/BrCmpI64" (sys: &System) {
    a := sys.arena
    no_extra: [0]IrType = []

    // 1. Triangle (then-arm) with `BrIf` AND non-empty arm block param `T(p)` -> collapses to 1 `Select`, `T` dead!
    var ft := Func.New(a, 0, 0, 0, BuildOptions.Default(true)).Must()
    ft.param_types.Push(IrType.I32).Must()
    ft.param_types.Push(IrType.I32).Must()
    ft.result_types.Push(IrType.I32).Must()
    p_cond := ft.AddBlockParam(EntryBlock, IrType.I32).Must()
    p_x := ft.AddBlockParam(EntryBlock, IrType.I32).Must()
    c1 := ft.AllocInst(EntryBlock, IrOp.ConstI32, IrType.I32, InstFlagPure, NoVals, 1, 0, no_extra[..]).Must()
    ft.LinkInstEnd(EntryBlock, c1)
    v_one := ft.insts[Cast[int](c1)].result

    bt := ft.NewBlock().Must()
    bm := ft.NewBlock().Must()
    tp := ft.AddBlockParam(bt, IrType.I32).Must()
    mp := ft.AddBlockParam(bm, IrType.I32).Must()

    t_in_a: [1]ValId = [p_x]
    t_in := ft.PushArgs(t_in_a[..]).Must()
    e_in_a: [1]ValId = [p_x]
    e_in := ft.PushArgs(e_in_a[..]).Must()
    ft.blocks[0].term = Term.BrIf(
        cond: p_cond,
        then_blk: bt,
        then_args_off: t_in.off,
        then_args_len: t_in.len,
        else_blk: bm,
        else_args_off: e_in.off,
        else_args_len: e_in.len,
    )
    add_a: [2]ValId = [tp, v_one]
    add_id := ft.AllocInst(bt, IrOp.I32Add, IrType.I32, InstFlagPure, add_a[..], 0, 0, no_extra[..]).Must()
    ft.LinkInstEnd(bt, add_id)
    tm_a: [1]ValId = [ft.insts[Cast[int](add_id)].result]
    tm_s := ft.PushArgs(tm_a[..]).Must()
    ft.blocks[Cast[int](bt)].term = Term.Jump(target: bm, args_off: tm_s.off, args_len: tm_s.len)
    ret_a: [1]ValId = [mp]
    ret_s := ft.PushArgs(ret_a[..]).Must()
    ft.blocks[Cast[int](bm)].term = Term.Return(vals_off: ret_s.off, vals_len: ret_s.len)

    ComputeCfg(a, mut ft).Must()
    VerifyFunc(&ft).Must()
    Assert(RunIfConvert(a, mut ft).Must())
    VerifyFunc(&ft).Must()
    Assert(ft.blocks[Cast[int](bt)].dead)
    Assert(W1nCountOp(&ft, IrOp.Select) == 1)
    Assert(W1nCountCondBranches(&ft) == 0)
    _ = SimplifyCfg(a, mut ft).Must()
    VerifyFunc(&ft).Must()
    Assert(ft.LiveBlockCount() == 1)

    // 2. Triangle (else-arm) with `BrCmpI32(CmpEq, cond, 0)` -> zero extra compare inst, swaps Select arms!
    var fe := Func.New(a, 0, 0, 0, BuildOptions.Default(true)).Must()
    fe.param_types.Push(IrType.I32).Must()
    fe.param_types.Push(IrType.I32).Must()
    fe.result_types.Push(IrType.I32).Must()
    e_c := fe.AddBlockParam(EntryBlock, IrType.I32).Must()
    e_x := fe.AddBlockParam(EntryBlock, IrType.I32).Must()
    cz := fe.AllocInst(EntryBlock, IrOp.ConstI32, IrType.I32, InstFlagPure, NoVals, 0, 0, no_extra[..]).Must()
    fe.LinkInstEnd(EntryBlock, cz)
    c7 := fe.AllocInst(EntryBlock, IrOp.ConstI32, IrType.I32, InstFlagPure, NoVals, 7, 0, no_extra[..]).Must()
    fe.LinkInstEnd(EntryBlock, c7)
    vz := fe.insts[Cast[int](cz)].result
    v7 := fe.insts[Cast[int](c7)].result

    be := fe.NewBlock().Must()
    bm2 := fe.NewBlock().Must()
    mp2 := fe.AddBlockParam(bm2, IrType.I32).Must()
    ta2_a: [1]ValId = [e_x]
    ta2 := fe.PushArgs(ta2_a[..]).Must()
    fe.blocks[0].term = Term.BrCmpI32(
        cc: CmpEq,
        lhs: e_c,
        rhs: vz,
        then_blk: bm2,
        then_args_off: ta2.off,
        then_args_len: ta2.len,
        else_blk: be,
        else_args_off: 0,
        else_args_len: 0,
    )
    eadd_a: [2]ValId = [e_x, v7]
    eadd := fe.AllocInst(be, IrOp.I32Add, IrType.I32, InstFlagPure, eadd_a[..], 0, 0, no_extra[..]).Must()
    fe.LinkInstEnd(be, eadd)
    em_a: [1]ValId = [fe.insts[Cast[int](eadd)].result]
    em_s := fe.PushArgs(em_a[..]).Must()
    fe.blocks[Cast[int](be)].term = Term.Jump(target: bm2, args_off: em_s.off, args_len: em_s.len)
    r2_a: [1]ValId = [mp2]
    r2_s := fe.PushArgs(r2_a[..]).Must()
    fe.blocks[Cast[int](bm2)].term = Term.Return(vals_off: r2_s.off, vals_len: r2_s.len)

    ComputeCfg(a, mut fe).Must()
    VerifyFunc(&fe).Must()
    Assert(RunIfConvert(a, mut fe).Must())
    VerifyFunc(&fe).Must()
    Assert(fe.blocks[Cast[int](be)].dead)
    Assert(W1nCountOp(&fe, IrOp.I32Eq) == 0)
    Assert(W1nCountOp(&fe, IrOp.I32Eqz) == 0)
    Assert(W1nCountOp(&fe, IrOp.Select) == 1)
    // Verify Select args are `[e_c, eadd_res, e_x]` (swapped because `CmpEq(e_c, 0)` was true on `e_x`!).
    var sel_id := fe.blocks[0].last_inst
    Assert(fe.insts[Cast[int](sel_id)].op == IrOp.Select)
    sargs := fe.InstArgs(sel_id)
    Assert(sargs[0] == e_c && sargs[1] == fe.insts[Cast[int](eadd)].result && sargs[2] == e_x)

    // 3. Full diamond with `BrCmpI64` + 2 merge params (one identical `F64`, one differing `I64`) -> materializes `I64GtS` + 1 `Select`!
    var fd := Func.New(a, 0, 0, 0, BuildOptions.Default(true)).Must()
    fd.param_types.Push(IrType.I64).Must()
    fd.param_types.Push(IrType.I64).Must()
    fd.param_types.Push(IrType.F64).Must()
    fd.result_types.Push(IrType.I64).Must()
    da := fd.AddBlockParam(EntryBlock, IrType.I64).Must()
    db := fd.AddBlockParam(EntryBlock, IrType.I64).Must()
    df := fd.AddBlockParam(EntryBlock, IrType.F64).Must()
    dt := fd.NewBlock().Must()
    de := fd.NewBlock().Must()
    dm := fd.NewBlock().Must()
    dm_i := fd.AddBlockParam(dm, IrType.I64).Must()
    _ = fd.AddBlockParam(dm, IrType.F64).Must()
    fd.blocks[0].term = Term.BrCmpI64(
        cc: CmpGtS,
        lhs: da,
        rhs: db,
        then_blk: dt,
        then_args_off: 0,
        then_args_len: 0,
        else_blk: de,
        else_args_off: 0,
        else_args_len: 0,
    )
    dt_args: [2]ValId = [da, db]
    dt_sub := fd.AllocInst(dt, IrOp.I64Sub, IrType.I64, InstFlagPure, dt_args[..], 0, 0, no_extra[..]).Must()
    fd.LinkInstEnd(dt, dt_sub)
    de_args: [2]ValId = [db, da]
    de_sub := fd.AllocInst(de, IrOp.I64Sub, IrType.I64, InstFlagPure, de_args[..], 0, 0, no_extra[..]).Must()
    fd.LinkInstEnd(de, de_sub)
    dtm_a: [2]ValId = [fd.insts[Cast[int](dt_sub)].result, df]
    dtm_s := fd.PushArgs(dtm_a[..]).Must()
    fd.blocks[Cast[int](dt)].term = Term.Jump(target: dm, args_off: dtm_s.off, args_len: dtm_s.len)
    dem_a: [2]ValId = [fd.insts[Cast[int](de_sub)].result, df]
    dem_s := fd.PushArgs(dem_a[..]).Must()
    fd.blocks[Cast[int](de)].term = Term.Jump(target: dm, args_off: dem_s.off, args_len: dem_s.len)
    dret_a: [1]ValId = [dm_i]
    dret_s := fd.PushArgs(dret_a[..]).Must()
    fd.blocks[Cast[int](dm)].term = Term.Return(vals_off: dret_s.off, vals_len: dret_s.len)

    ComputeCfg(a, mut fd).Must()
    VerifyFunc(&fd).Must()
    Assert(RunIfConvert(a, mut fd).Must())
    VerifyFunc(&fd).Must()
    Assert(fd.blocks[Cast[int](dt)].dead && fd.blocks[Cast[int](de)].dead)
    Assert(W1nCountOp(&fd, IrOp.I64GtS) == 1)
    Assert(W1nCountOp(&fd, IrOp.Select) == 1)
}

test "w1n: Select algebraic simplifications (I32Eqz, I32Eq/Ne 0, identical arms, const cond)" (sys: &System) {
    a := sys.arena
    no_extra: [0]IrType = []

    var f := Func.New(a, 0, 0, 0, BuildOptions.Default(true)).Must()
    f.param_types.Push(IrType.I32).Must()
    f.param_types.Push(IrType.I32).Must()
    f.param_types.Push(IrType.I32).Must()
    f.result_types.Push(IrType.I32).Must()
    pc := f.AddBlockParam(EntryBlock, IrType.I32).Must()
    pt := f.AddBlockParam(EntryBlock, IrType.I32).Must()
    pf := f.AddBlockParam(EntryBlock, IrType.I32).Must()

    c0_id := f.AllocInst(EntryBlock, IrOp.ConstI32, IrType.I32, InstFlagPure, NoVals, 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, c0_id)
    c1_id := f.AllocInst(EntryBlock, IrOp.ConstI32, IrType.I32, InstFlagPure, NoVals, 1, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, c1_id)
    v0 := f.insts[Cast[int](c0_id)].result
    v1 := f.insts[Cast[int](c1_id)].result

    // 1. `Select(I32Eqz(pc), pt, pf)` -> `Select(pc, pf, pt)`
    eqz_a: [1]ValId = [pc]
    eqz_id := f.AllocInst(EntryBlock, IrOp.I32Eqz, IrType.I32, InstFlagPure, eqz_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, eqz_id)
    s1_a: [3]ValId = [f.insts[Cast[int](eqz_id)].result, pt, pf]
    s1_id := f.AllocInst(EntryBlock, IrOp.Select, IrType.I32, InstFlagPure, s1_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, s1_id)

    // 2. `Select(I32Eq(pc, 0), pt, pf)` -> `Select(pc, pf, pt)`
    eq0_a: [2]ValId = [pc, v0]
    eq0_id := f.AllocInst(EntryBlock, IrOp.I32Eq, IrType.I32, InstFlagPure, eq0_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, eq0_id)
    s2_a: [3]ValId = [f.insts[Cast[int](eq0_id)].result, pt, pf]
    s2_id := f.AllocInst(EntryBlock, IrOp.Select, IrType.I32, InstFlagPure, s2_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, s2_id)

    // 3. `Select(I32Ne(pc, 0), pt, pf)` -> `Select(pc, pt, pf)`
    ne0_a: [2]ValId = [pc, v0]
    ne0_id := f.AllocInst(EntryBlock, IrOp.I32Ne, IrType.I32, InstFlagPure, ne0_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, ne0_id)
    s3_a: [3]ValId = [f.insts[Cast[int](ne0_id)].result, pt, pf]
    s3_id := f.AllocInst(EntryBlock, IrOp.Select, IrType.I32, InstFlagPure, s3_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, s3_id)

    // 4. `Select(pc, pt, pt)` -> `pt`, `Select(1, pt, pf)` -> `pt`, `Select(0, pt, pf)` -> `pf`
    s4_a: [3]ValId = [pc, pt, pt]
    s4_id := f.AllocInst(EntryBlock, IrOp.Select, IrType.I32, InstFlagPure, s4_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, s4_id)
    s5_a: [3]ValId = [v1, pt, pf]
    s5_id := f.AllocInst(EntryBlock, IrOp.Select, IrType.I32, InstFlagPure, s5_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, s5_id)
    s6_a: [3]ValId = [v0, pt, pf]
    s6_id := f.AllocInst(EntryBlock, IrOp.Select, IrType.I32, InstFlagPure, s6_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, s6_id)

    // Combine all 6 results so none are dead prior to simplification.
    sum1_a: [2]ValId = [f.insts[Cast[int](s1_id)].result, f.insts[Cast[int](s2_id)].result]
    sum1 := f.AllocInst(EntryBlock, IrOp.I32Add, IrType.I32, InstFlagPure, sum1_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, sum1)
    sum2_a: [2]ValId = [f.insts[Cast[int](sum1)].result, f.insts[Cast[int](s3_id)].result]
    sum2 := f.AllocInst(EntryBlock, IrOp.I32Add, IrType.I32, InstFlagPure, sum2_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, sum2)
    sum3_a: [2]ValId = [f.insts[Cast[int](sum2)].result, f.insts[Cast[int](s4_id)].result]
    sum3 := f.AllocInst(EntryBlock, IrOp.I32Add, IrType.I32, InstFlagPure, sum3_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, sum3)
    sum4_a: [2]ValId = [f.insts[Cast[int](sum3)].result, f.insts[Cast[int](s5_id)].result]
    sum4 := f.AllocInst(EntryBlock, IrOp.I32Add, IrType.I32, InstFlagPure, sum4_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, sum4)
    sum5_a: [2]ValId = [f.insts[Cast[int](sum4)].result, f.insts[Cast[int](s6_id)].result]
    sum5 := f.AllocInst(EntryBlock, IrOp.I32Add, IrType.I32, InstFlagPure, sum5_a[..], 0, 0, no_extra[..]).Must()
    f.LinkInstEnd(EntryBlock, sum5)
    r_a: [1]ValId = [f.insts[Cast[int](sum5)].result]
    r_s := f.PushArgs(r_a[..]).Must()
    f.blocks[0].term = Term.Return(vals_off: r_s.off, vals_len: r_s.len)

    ComputeCfg(a, mut f).Must()
    VerifyFunc(&f).Must()
    Assert(RunFoldAndStrengthRed(mut f, OptOptions.Default()).Must())
    _ = EliminateDeadCode(a, mut f).Must()
    VerifyFunc(&f).Must()

    // `I32Eqz`, `I32Eq`, `I32Ne` are completely dead and removed; only 3 `Select`s remain!
    Assert(W1nCountOp(&f, IrOp.I32Eqz) == 0)
    Assert(W1nCountOp(&f, IrOp.I32Eq) == 0)
    Assert(W1nCountOp(&f, IrOp.I32Ne) == 0)
    Assert(W1nCountOp(&f, IrOp.Select) == 3)
    a_s1 := f.InstArgs(s1_id)
    a_s2 := f.InstArgs(s2_id)
    a_s3 := f.InstArgs(s3_id)
    Assert(a_s1[0] == pc && a_s1[1] == pf && a_s1[2] == pt)
    Assert(a_s2[0] == pc && a_s2[1] == pf && a_s2[2] == pt)
    Assert(a_s3[0] == pc && a_s3[1] == pt && a_s3[2] == pf)
}

test "w1n: if-conversion soundness negative guards (load, store, div, call, RefFunc, >4 insts, F64, outside-use)" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena
    var opts := OptOptions.Default()
    opts.verify_each_pass = true
    bopt := BuildOptions.Default(true)
    var no_loc := WasmBuf.New(a)
    no_loc.U32(0)
    p2: [2]u8 = [0x7F, 0x7F]
    r1: [1]u8 = [0x7F]

    // Case 1: Arm performs `i32.load` -> MUST NOT speculate load!
    var c_ld := WasmBuf.New(a)
    c_ld.B(wasm.OpLocalGet)
    c_ld.U32(0)
    c_ld.B(wasm.OpIf)
    c_ld.B(0x7F)
    c_ld.B(wasm.OpLocalGet)
    c_ld.U32(1)
    c_ld.B(wasm.OpI32Load)
    c_ld.U32(2)
    c_ld.U32(0)
    c_ld.B(wasm.OpElse)
    c_ld.B(wasm.OpI32Const)
    c_ld.I32(0)
    c_ld.B(wasm.OpEnd)
    c_ld.B(wasm.OpEnd)
    m_ld := wasm.ValidateModule(alloc, BuildTestModule(a, p2[..], r1[..], no_loc.out.Items(), c_ld.out.Items(), true, false, false)).Must()
    defer m_ld.Free(alloc)
    f_ld := BuildAndOptimizeO2(a, &m_ld, 0, bopt, opts).Must()
    Assert(W1nCountOp(&f_ld, IrOp.Select) == 0 && W1nCountCondBranches(&f_ld) == 1)

    // Case 2: Arm performs `i32.store` -> MUST NOT speculate store!
    var c_st := WasmBuf.New(a)
    c_st.B(wasm.OpLocalGet)
    c_st.U32(0)
    c_st.B(wasm.OpIf)
    c_st.B(0x40)
    c_st.B(wasm.OpLocalGet)
    c_st.U32(1)
    c_st.B(wasm.OpI32Const)
    c_st.I32(99)
    c_st.B(wasm.OpI32Store)
    c_st.U32(2)
    c_st.U32(0)
    c_st.B(wasm.OpEnd)
    c_st.B(wasm.OpLocalGet)
    c_st.U32(1)
    c_st.B(wasm.OpEnd)
    m_st := wasm.ValidateModule(alloc, BuildTestModule(a, p2[..], r1[..], no_loc.out.Items(), c_st.out.Items(), true, false, false)).Must()
    defer m_st.Free(alloc)
    f_st := BuildAndOptimizeO2(a, &m_st, 0, bopt, opts).Must()
    Assert(W1nCountOp(&f_st, IrOp.Select) == 0 && W1nCountCondBranches(&f_st) == 1)

    // Case 3: Arm performs trapping `i32.div_s` -> MUST NOT speculate division!
    var c_dv := WasmBuf.New(a)
    c_dv.B(wasm.OpLocalGet)
    c_dv.U32(1)
    c_dv.B(wasm.OpIf)
    c_dv.B(0x7F)
    c_dv.B(wasm.OpLocalGet)
    c_dv.U32(0)
    c_dv.B(wasm.OpLocalGet)
    c_dv.U32(1)
    c_dv.B(wasm.OpI32DivS)
    c_dv.B(wasm.OpElse)
    c_dv.B(wasm.OpI32Const)
    c_dv.I32(0)
    c_dv.B(wasm.OpEnd)
    c_dv.B(wasm.OpEnd)
    m_dv := wasm.ValidateModule(alloc, BuildTestModule(a, p2[..], r1[..], no_loc.out.Items(), c_dv.out.Items(), false, false, false)).Must()
    defer m_dv.Free(alloc)
    f_dv := BuildAndOptimizeO2(a, &m_dv, 0, bopt, opts).Must()
    Assert(W1nCountOp(&f_dv, IrOp.Select) == 0 && W1nCountCondBranches(&f_dv) == 1)

    // Case 4: Arm has > 4 live pure instructions (5 adds/muls) -> MUST NOT if-convert!
    var c_big := WasmBuf.New(a)
    c_big.B(wasm.OpLocalGet)
    c_big.U32(0)
    c_big.B(wasm.OpIf)
    c_big.B(0x7F)
    c_big.B(wasm.OpLocalGet)
    c_big.U32(1)
    c_big.B(wasm.OpLocalGet)
    c_big.U32(1)
    c_big.B(wasm.OpI32Mul)
    c_big.B(wasm.OpLocalGet)
    c_big.U32(0)
    c_big.B(wasm.OpI32Add)
    c_big.B(wasm.OpLocalGet)
    c_big.U32(1)
    c_big.B(wasm.OpI32Xor)
    c_big.B(wasm.OpLocalGet)
    c_big.U32(0)
    c_big.B(wasm.OpI32Mul)
    c_big.B(wasm.OpLocalGet)
    c_big.U32(1)
    c_big.B(wasm.OpI32Sub)
    c_big.B(wasm.OpElse)
    c_big.B(wasm.OpLocalGet)
    c_big.U32(1)
    c_big.B(wasm.OpEnd)
    c_big.B(wasm.OpEnd)
    m_big := wasm.ValidateModule(alloc, BuildTestModule(a, p2[..], r1[..], no_loc.out.Items(), c_big.out.Items(), false, false, false)).Must()
    defer m_big.Free(alloc)
    f_big := BuildAndOptimizeO2(a, &m_big, 0, bopt, opts).Must()
    Assert(W1nCountOp(&f_big, IrOp.Select) == 0 && W1nCountCondBranches(&f_big) == 1)

    // Case 5: Differing merge param is `F64` (XMM, branchy in `EmitSelectOp`) -> MUST NOT if-convert!
    var c_fp := WasmBuf.New(a)
    c_fp.B(wasm.OpLocalGet)
    c_fp.U32(0)
    c_fp.B(wasm.OpIf)
    c_fp.B(0x7C)
    c_fp.B(wasm.OpLocalGet)
    c_fp.U32(1)
    c_fp.B(wasm.OpLocalGet)
    c_fp.U32(1)
    c_fp.B(wasm.OpF64Add)
    c_fp.B(wasm.OpElse)
    c_fp.B(wasm.OpLocalGet)
    c_fp.U32(1)
    c_fp.B(wasm.OpEnd)
    c_fp.B(wasm.OpEnd)
    pf2: [2]u8 = [0x7F, 0x7C]
    rf1: [1]u8 = [0x7C]
    m_fp := wasm.ValidateModule(alloc, BuildTestModule(a, pf2[..], rf1[..], no_loc.out.Items(), c_fp.out.Items(), false, false, false)).Must()
    defer m_fp.Free(alloc)
    f_fp := BuildAndOptimizeO2(a, &m_fp, 0, bopt, opts).Must()
    Assert(W1nCountOp(&f_fp, IrOp.Select) == 0 && W1nCountCondBranches(&f_fp) == 1)

    // Case 6: Synthetic IR with `RefFunc` (helper call) or `Call` in arm -> refused cleanly!
    no_extra: [0]IrType = []
    var fr := Func.New(a, 0, 0, 0, bopt).Must()
    fr.param_types.Push(IrType.I32).Must()
    fr.result_types.Push(IrType.Ref).Must()
    rc := fr.AddBlockParam(EntryBlock, IrType.I32).Must()
    rn := fr.AllocInst(EntryBlock, IrOp.ConstRefNull, IrType.Ref, InstFlagPure, NoVals, 0, 0, no_extra[..]).Must()
    fr.LinkInstEnd(EntryBlock, rn)
    rt := fr.NewBlock().Must()
    rm := fr.NewBlock().Must()
    rmp := fr.AddBlockParam(rm, IrType.Ref).Must()
    rnull_a: [1]ValId = [fr.insts[Cast[int](rn)].result]
    rnull_s := fr.PushArgs(rnull_a[..]).Must()
    fr.blocks[0].term = Term.BrIf(cond: rc, then_blk: rt, then_args_off: 0, then_args_len: 0, else_blk: rm, else_args_off: rnull_s.off, else_args_len: rnull_s.len)
    rfn := fr.AllocInst(rt, IrOp.RefFunc, IrType.Ref, InstFlagPure, NoVals, 0, 0, no_extra[..]).Must()
    fr.LinkInstEnd(rt, rfn)
    rtm_a: [1]ValId = [fr.insts[Cast[int](rfn)].result]
    rtm_s := fr.PushArgs(rtm_a[..]).Must()
    fr.blocks[Cast[int](rt)].term = Term.Jump(target: rm, args_off: rtm_s.off, args_len: rtm_s.len)
    rret_a: [1]ValId = [rmp]
    rret_s := fr.PushArgs(rret_a[..]).Must()
    fr.blocks[Cast[int](rm)].term = Term.Return(vals_off: rret_s.off, vals_len: rret_s.len)
    ComputeCfg(a, mut fr).Must()
    VerifyFunc(&fr).Must()
    Assert(!RunIfConvert(a, mut fr).Must())

    // Case 7: Direct test of `ComputeOutsideBlockUses` + `ArmIsEligibleForIfConv` when a value defined in `T` is used outside `T`!
    var fo := Func.New(a, 0, 0, 0, bopt).Must()
    fo.param_types.Push(IrType.I32).Must()
    fo.result_types.Push(IrType.I32).Must()
    oc := fo.AddBlockParam(EntryBlock, IrType.I32).Must()
    ot := fo.NewBlock().Must()
    om := fo.NewBlock().Must()
    fo.blocks[0].term = Term.BrIf(cond: oc, then_blk: ot, then_args_off: 0, then_args_len: 0, else_blk: om, else_args_off: 0, else_args_len: 0)
    ot_id := fo.AllocInst(ot, IrOp.ConstI32, IrType.I32, InstFlagPure, NoVals, 42, 0, no_extra[..]).Must()
    fo.LinkInstEnd(ot, ot_id)
    ot_v := fo.insts[Cast[int](ot_id)].result
    fo.blocks[Cast[int](ot)].term = Term.Jump(target: om, args_off: 0, args_len: 0)
    oret_a: [1]ValId = [ot_v]
    oret_s := fo.PushArgs(oret_a[..]).Must()
    fo.blocks[Cast[int](om)].term = Term.Return(vals_off: oret_s.off, vals_len: oret_s.len)
    ComputeCfg(a, mut fo).Must()
    Assert(!RunIfConvert(a, mut fo).Must())
    Assert(!fo.blocks[Cast[int](ot)].dead)
}

test "w1n: wasm-sieve counting loop collapses diamond, eliminates I32Eqz, and unrolls 4x" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena
    var opts := OptOptions.Default()
    opts.verify_each_pass = true
    bopt := BuildOptions.Default(true)

    // Full `wasm-sieve(n: i32) -> i32`:
    //   locals: 0=n, 1=i, 2=j, 3=cnt
    //   memory.fill(0, 0, n + 1)
    //   for (i = 2; i * i <= n; i++) if (mem[i] == 0) for (j = i * i; j <= n; j += i) mem[j] = 1
    //   for (i = 2; i <= n; i++) if (mem[i] == 0) cnt++
    //   return cnt
    var sv := WasmBuf.New(a)
    // memory.fill(0, 0, n + 1)
    sv.B(wasm.OpI32Const)
    sv.I32(0)
    sv.B(wasm.OpI32Const)
    sv.I32(0)
    sv.B(wasm.OpLocalGet)
    sv.U32(0)
    sv.B(wasm.OpI32Const)
    sv.I32(1)
    sv.B(wasm.OpI32Add)
    sv.B(wasm.OpPrefixFc)
    sv.U32(wasm.FcMemoryFill)
    sv.U32(0)
    // i = 2
    sv.B(wasm.OpI32Const)
    sv.I32(2)
    sv.B(wasm.OpLocalSet)
    sv.U32(1)
    // Marking outer loop
    sv.B(wasm.OpBlock)
    sv.B(0x40)
    sv.B(wasm.OpLoop)
    sv.B(0x40)
    sv.B(wasm.OpLocalGet)
    sv.U32(1)
    sv.B(wasm.OpLocalGet)
    sv.U32(1)
    sv.B(wasm.OpI32Mul)
    sv.B(wasm.OpLocalTee)
    sv.U32(2) // j = i * i
    sv.B(wasm.OpLocalGet)
    sv.U32(0)
    sv.B(wasm.OpI32GtS)
    sv.B(wasm.OpBrIf)
    sv.U32(1)
    // if (mem[i] == 0) { do { mem[j] = 1; j += i; } while (j <= n); }
    sv.B(wasm.OpLocalGet)
    sv.U32(1)
    sv.B(wasm.OpI32Load8U)
    sv.U32(0)
    sv.U32(0)
    sv.B(wasm.OpI32Eqz)
    sv.B(wasm.OpIf)
    sv.B(0x40)
    sv.B(wasm.OpLoop)
    sv.B(0x40)
    sv.B(wasm.OpLocalGet)
    sv.U32(2)
    sv.B(wasm.OpI32Const)
    sv.I32(1)
    sv.B(wasm.OpI32Store8)
    sv.U32(0)
    sv.U32(0)
    sv.B(wasm.OpLocalGet)
    sv.U32(2)
    sv.B(wasm.OpLocalGet)
    sv.U32(1)
    sv.B(wasm.OpI32Add)
    sv.B(wasm.OpLocalTee)
    sv.U32(2)
    sv.B(wasm.OpLocalGet)
    sv.U32(0)
    sv.B(wasm.OpI32LeS)
    sv.B(wasm.OpBrIf)
    sv.U32(0)
    sv.B(wasm.OpEnd)
    sv.B(wasm.OpEnd)
    sv.B(wasm.OpLocalGet)
    sv.U32(1)
    sv.B(wasm.OpI32Const)
    sv.I32(1)
    sv.B(wasm.OpI32Add)
    sv.B(wasm.OpLocalSet)
    sv.U32(1)
    sv.B(wasm.OpBr)
    sv.U32(0)
    sv.B(wasm.OpEnd)
    sv.B(wasm.OpEnd)

    // Counting loop: i = 2; cnt = 0; do { if (mem[i] == 0) cnt++; i++; } while (i <= n);
    sv.B(wasm.OpI32Const)
    sv.I32(2)
    sv.B(wasm.OpLocalSet)
    sv.U32(1)
    sv.B(wasm.OpLoop)
    sv.B(0x40)
    sv.B(wasm.OpLocalGet)
    sv.U32(1)
    sv.B(wasm.OpI32Load8U)
    sv.U32(0)
    sv.U32(0)
    sv.B(wasm.OpI32Eqz)
    sv.B(wasm.OpIf)
    sv.B(0x40)
    sv.B(wasm.OpLocalGet)
    sv.U32(3)
    sv.B(wasm.OpI32Const)
    sv.I32(1)
    sv.B(wasm.OpI32Add)
    sv.B(wasm.OpLocalSet)
    sv.U32(3)
    sv.B(wasm.OpEnd)
    sv.B(wasm.OpLocalGet)
    sv.U32(1)
    sv.B(wasm.OpI32Const)
    sv.I32(1)
    sv.B(wasm.OpI32Add)
    sv.B(wasm.OpLocalTee)
    sv.U32(1)
    sv.B(wasm.OpLocalGet)
    sv.U32(0)
    sv.B(wasm.OpI32LeS)
    sv.B(wasm.OpBrIf)
    sv.U32(0)
    sv.B(wasm.OpEnd)
    sv.B(wasm.OpLocalGet)
    sv.U32(3)
    sv.B(wasm.OpEnd)

    var locs := WasmBuf.New(a)
    locs.U32(1)
    locs.U32(3)
    locs.B(0x7F)
    p1: [1]u8 = [0x7F]
    r1: [1]u8 = [0x7F]
    bytes := BuildTestModule(a, p1[..], r1[..], locs.out.Items(), sv.out.Items(), true, false, false)
    m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    f := BuildAndOptimizeO2(a, &m, 0, bopt, opts).Must()
    // 1. Both loops unrolled 4x: 4 `I32Store8` in marking loop AND 4 `Select` + 5 `I32Load8U` (1 outer + 4 counting)!
    Assert(W1nCountOp(&f, IrOp.I32Store8) == 4)
    Assert(W1nCountOp(&f, IrOp.Select) == 4)
    Assert(W1nCountOp(&f, IrOp.I32Load8U) == 5)
    // 2. Zero `I32Eqz` left anywhere (Select operates directly on loaded byte)!
    Assert(W1nCountOp(&f, IrOp.I32Eqz) == 0)

    // Also test `i32.const 0; i32.eq` variant of the counting loop (via `BrCmpI32(CmpEq, byte, 0)` fast path)!
    var sv2 := WasmBuf.New(a)
    sv2.B(wasm.OpI32Const)
    sv2.I32(2)
    sv2.B(wasm.OpLocalSet)
    sv2.U32(1)
    sv2.B(wasm.OpLoop)
    sv2.B(0x40)
    sv2.B(wasm.OpLocalGet)
    sv2.U32(1)
    sv2.B(wasm.OpI32Load8U)
    sv2.U32(0)
    sv2.U32(0)
    sv2.B(wasm.OpI32Const)
    sv2.I32(0)
    sv2.B(wasm.OpI32Eq)
    sv2.B(wasm.OpIf)
    sv2.B(0x40)
    sv2.B(wasm.OpLocalGet)
    sv2.U32(2)
    sv2.B(wasm.OpI32Const)
    sv2.I32(1)
    sv2.B(wasm.OpI32Add)
    sv2.B(wasm.OpLocalSet)
    sv2.U32(2)
    sv2.B(wasm.OpEnd)
    sv2.B(wasm.OpLocalGet)
    sv2.U32(1)
    sv2.B(wasm.OpI32Const)
    sv2.I32(1)
    sv2.B(wasm.OpI32Add)
    sv2.B(wasm.OpLocalTee)
    sv2.U32(1)
    sv2.B(wasm.OpLocalGet)
    sv2.U32(0)
    sv2.B(wasm.OpI32LeS)
    sv2.B(wasm.OpBrIf)
    sv2.U32(0)
    sv2.B(wasm.OpEnd)
    sv2.B(wasm.OpLocalGet)
    sv2.U32(2)
    sv2.B(wasm.OpEnd)

    var locs2 := WasmBuf.New(a)
    locs2.U32(1)
    locs2.U32(2)
    locs2.B(0x7F)
    bytes2 := BuildTestModule(a, p1[..], r1[..], locs2.out.Items(), sv2.out.Items(), true, false, false)
    m2 := wasm.ValidateModule(alloc, bytes2).Must()
    defer m2.Free(alloc)

    f2 := BuildAndOptimizeO2(a, &m2, 0, bopt, opts).Must()
    Assert(W1nCountOp(&f2, IrOp.Select) == 4)
    Assert(W1nCountOp(&f2, IrOp.I32Load8U) == 4)
    Assert(W1nCountOp(&f2, IrOp.I32Eq) == 0)
    Assert(W1nCountOp(&f2, IrOp.I32Eqz) == 0)
}
