// W1M unit tests for `oct_jit.wasm_ir`:
// - Bounded self-recursion inlining (`RunSelfInline`), wrapping add/sub reassociation, and tail/loop guards
// - Exact 2x/4x single-block & two-block loop unrolling (`RunUnroll`), LCSSA exit-param promotion,
//   and sound rejection when an exit block has multiple predecessors with a directly-used loop value
// - `I32Andn` / `I64Andn` constant folding and `(x ^ -1) & y` strength reduction.

import oct_front.wasm

// Helper: counts live instructions with opcode `op` across all reachable blocks of `f`.
W1mCountOp(f: &Func, op: IrOp): int {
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

test "w1m: bounded self-recursion inlining, add/sub reassociation, and tail/loop guards" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var mb := WasmBuf.New(a)
    mb.Header()
    // Type 0: (i32) -> (i32), Type 1: (i32, i32) -> (i32)
    var tsec := WasmBuf.New(a)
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
    mb.Section(wasm.SecType, tsec.out.Items())

    // Func 0: fib(n), Func 1: tail_rec(n, acc), Func 2: loop_rec(n)
    var fsec := WasmBuf.New(a)
    fsec.U32(3)
    fsec.U32(0)
    fsec.U32(1)
    fsec.U32(0)
    mb.Section(wasm.SecFunction, fsec.out.Items())

    // Func 0: `if (n < 2) return n; return fib(n - 1) + fib(n - 2)`
    var b0 := WasmBuf.New(a)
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

    // Func 1: `if (n <= 0) return acc; return_call tail_rec(n - 1, acc + n)` (tail call -> blocked)
    var b1 := WasmBuf.New(a)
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

    // Func 2: loop + self-call -> blocked by `SelfInlineBlocked` (contains loop header).
    var b2 := WasmBuf.New(a)
    b2.U32(0)
    b2.B(wasm.OpLoop)
    b2.B(0x40)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpI32Const)
    b2.I32(1)
    b2.B(wasm.OpI32Sub)
    b2.B(wasm.OpLocalTee)
    b2.U32(0)
    b2.B(wasm.OpI32Const)
    b2.I32(0)
    b2.B(wasm.OpI32GtS)
    b2.B(wasm.OpBrIf)
    b2.U32(0)
    b2.B(wasm.OpEnd)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpI32Const)
    b2.I32(0)
    b2.B(wasm.OpI32GtS)
    b2.B(wasm.OpIf)
    b2.B(0x7F)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpCall)
    b2.U32(2)
    b2.B(wasm.OpElse)
    b2.B(wasm.OpI32Const)
    b2.I32(0)
    b2.B(wasm.OpEnd)
    b2.B(wasm.OpEnd)

    var csec := WasmBuf.New(a)
    csec.U32(3)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())
    csec.U32(Trunc[u32](b1.out.Len()))
    csec.Bytes(b1.out.Items())
    csec.U32(Trunc[u32](b2.out.Len()))
    csec.Bytes(b2.out.Items())
    mb.Section(wasm.SecCode, csec.out.Items())

    var m := wasm.ValidateModule(alloc, mb.out.Items()).Must()
    defer m.Free(alloc)

    bopt := BuildOptions.Default(true)

    // Depth 0: keeps original 2 self-calls.
    var o0 := OptOptions.Default()
    o0.verify_each_pass = true
    o0.max_self_inline_depth = 0
    f_d0 := BuildAndOptimizeO2(a, &m, 0, bopt, o0).Must()
    Assert(W1mCountOp(&f_d0, IrOp.Call) == 2)

    // Depth 1: expands 2 -> 4 self-calls.
    var o1 := OptOptions.Default()
    o1.verify_each_pass = true
    o1.max_self_inline_depth = 1
    f_d1 := BuildAndOptimizeO2(a, &m, 0, bopt, o1).Must()
    Assert(W1mCountOp(&f_d1, IrOp.Call) == 4)

    // Default (depth 3): expands 2 -> 16 self-calls under total cap, and reassociates `(n - c0) - c1 -> n - (c0 + c1)`!
    var odef := OptOptions.Default()
    odef.verify_each_pass = true
    f_def := BuildAndOptimizeO2(a, &m, 0, bopt, odef).Must()
    Assert(W1mCountOp(&f_def, IrOp.Call) == 16)
    Assert(f_def.LiveInstCount() <= odef.max_self_inline_total_insts)
    n_param := f_def.BlockParams(EntryBlock)[0]
    for bi in 0..f_def.blocks.Len() {
        if f_def.blocks[bi].dead {
            continue
        }
        var id := f_def.blocks[bi].first_inst
        for id != NoInst {
            inst := &f_def.insts[Cast[int](id)]
            if (inst.flags & InstFlagDead) == 0 && inst.op == IrOp.I32Sub {
                // Every `I32Sub` in simplified self-inlined `fib` subtracts directly from `n_param` (no chained sub-of-sub!).
                args := f_def.InstArgs(id)
                Assert(args.Len() == 2 && args[0] == n_param)
            }
            id = inst.next
        }
    }

    // Func 1 (tail_rec): never self-inlined; retains 1 ReturnCall.
    f_tail := BuildAndOptimizeO2(a, &m, 1, bopt, odef).Must()
    Assert(W1mCountOp(&f_tail, IrOp.Call) == 0)

    // Func 2 (loop_rec): never self-inlined; retains exactly 1 Call.
    f_loop := BuildAndOptimizeO2(a, &m, 2, bopt, odef).Must()
    Assert(W1mCountOp(&f_loop, IrOp.Call) == 1)
}

test "w1m: 4x loop unrolling, LCSSA promotion, I32Andn/I64Andn folding, and multi-pred exit guard" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // 1. Two-block `fib_iter` loop unrolls 4x and promotes live-out `a` cleanly to exit param.
    var fib_code := WasmBuf.New(a)
    fib_code.B(wasm.OpI32Const)
    fib_code.I32(1)
    fib_code.B(wasm.OpLocalSet)
    fib_code.U32(2) // b = 1
    fib_code.B(wasm.OpBlock)
    fib_code.B(0x40)
    fib_code.B(wasm.OpLoop)
    fib_code.B(0x40)
    fib_code.B(wasm.OpLocalGet)
    fib_code.U32(3)
    fib_code.B(wasm.OpLocalGet)
    fib_code.U32(0)
    fib_code.B(wasm.OpI32GeS)
    fib_code.B(wasm.OpBrIf)
    fib_code.U32(1)
    fib_code.B(wasm.OpLocalGet)
    fib_code.U32(1)
    fib_code.B(wasm.OpLocalGet)
    fib_code.U32(2)
    fib_code.B(wasm.OpI32Add)
    fib_code.B(wasm.OpLocalSet)
    fib_code.U32(4)
    fib_code.B(wasm.OpLocalGet)
    fib_code.U32(2)
    fib_code.B(wasm.OpLocalSet)
    fib_code.U32(1)
    fib_code.B(wasm.OpLocalGet)
    fib_code.U32(4)
    fib_code.B(wasm.OpLocalSet)
    fib_code.U32(2)
    fib_code.B(wasm.OpLocalGet)
    fib_code.U32(3)
    fib_code.B(wasm.OpI32Const)
    fib_code.I32(1)
    fib_code.B(wasm.OpI32Add)
    fib_code.B(wasm.OpLocalSet)
    fib_code.U32(3)
    fib_code.B(wasm.OpBr)
    fib_code.U32(0)
    fib_code.B(wasm.OpEnd)
    fib_code.B(wasm.OpEnd)
    fib_code.B(wasm.OpLocalGet)
    fib_code.U32(1)
    fib_code.B(wasm.OpEnd)

    var fib_locs := WasmBuf.New(a)
    fib_locs.U32(1)
    fib_locs.U32(4)
    fib_locs.B(0x7F)
    p1: [1]u8 = [0x7F]
    r1: [1]u8 = [0x7F]
    fib_bytes := BuildTestModule(a, p1[..], r1[..], fib_locs.out.Items(), fib_code.out.Items(), false, false, false)
    var m_fib := wasm.ValidateModule(alloc, fib_bytes).Must()
    defer m_fib.Free(alloc)

    var opts := OptOptions.Default()
    opts.verify_each_pass = true
    f_fib := BuildAndOptimizeO2(a, &m_fib, 0, BuildOptions.Default(true), opts).Must()
    Assert(W1mCountOp(&f_fib, IrOp.I32Add) >= 8)

    // 2. Single-block `sieve` inner marking loop (`mem[j] = 1; j += step; br_if j < limit`) unrolls 4x!
    var sv := WasmBuf.New(a)
    sv.B(wasm.OpLoop)
    sv.B(0x40)
    sv.B(wasm.OpLocalGet)
    sv.U32(0) // j
    sv.B(wasm.OpI32Const)
    sv.I32(1)
    sv.B(wasm.OpI32Store8)
    sv.U32(0)
    sv.U32(0)
    sv.B(wasm.OpLocalGet)
    sv.U32(0)
    sv.B(wasm.OpLocalGet)
    sv.U32(1) // step
    sv.B(wasm.OpI32Add)
    sv.B(wasm.OpLocalTee)
    sv.U32(0)
    sv.B(wasm.OpLocalGet)
    sv.U32(2) // limit
    sv.B(wasm.OpI32LtU)
    sv.B(wasm.OpBrIf)
    sv.U32(0)
    sv.B(wasm.OpEnd)
    sv.B(wasm.OpLocalGet)
    sv.U32(0)
    sv.B(wasm.OpEnd)

    var no_loc := WasmBuf.New(a)
    no_loc.U32(0)
    p3: [3]u8 = [0x7F, 0x7F, 0x7F]
    sv_bytes := BuildTestModule(a, p3[..], r1[..], no_loc.out.Items(), sv.out.Items(), true, false, false)
    var m_sv := wasm.ValidateModule(alloc, sv_bytes).Must()
    defer m_sv.Free(alloc)
    f_sv := BuildAndOptimizeO2(a, &m_sv, 0, BuildOptions.Default(true), opts).Must()
    Assert(W1mCountOp(&f_sv, IrOp.I32Store8) == 4)

    // 3. `I32Andn` and `I64Andn` strength reduction (`(x ^ -1) & y` and `y & (x ^ -1)`) + constant folding!
    var andn_c := WasmBuf.New(a)
    andn_c.B(wasm.OpLocalGet)
    andn_c.U32(0)
    andn_c.B(wasm.OpI32Const)
    andn_c.I32(-1)
    andn_c.B(wasm.OpI32Xor)
    andn_c.B(wasm.OpLocalGet)
    andn_c.U32(1)
    andn_c.B(wasm.OpI32And) // (~x) & y -> I32Andn(x, y)
    andn_c.B(wasm.OpLocalGet)
    andn_c.U32(0)
    andn_c.B(wasm.OpLocalGet)
    andn_c.U32(1)
    andn_c.B(wasm.OpI32Const)
    andn_c.I32(-1)
    andn_c.B(wasm.OpI32Xor)
    andn_c.B(wasm.OpI32And) // x & (~y) -> I32Andn(y, x)
    andn_c.B(wasm.OpI32Xor)
    andn_c.B(wasm.OpEnd)
    p2: [2]u8 = [0x7F, 0x7F]
    an_bytes := BuildTestModule(a, p2[..], r1[..], no_loc.out.Items(), andn_c.out.Items(), false, false, false)
    var m_an := wasm.ValidateModule(alloc, an_bytes).Must()
    defer m_an.Free(alloc)
    f_an := BuildAndOptimizeO2(a, &m_an, 0, BuildOptions.Default(true), opts).Must()
    Assert(W1mCountOp(&f_an, IrOp.I32Andn) == 2)
    Assert(W1mCountOp(&f_an, IrOp.I32And) == 0)

    // Constant folding of `I64Andn`: `(~0xF0F0_0000_0000_00FF) & 0xFFFF_FFFF_0000_00FF == 0x0F0F_FFFF_0000_0000`.
    no_extra: [0]IrType = []
    var cf := Func.New(a, 0, 0, 0, BuildOptions.Default(true)).Must()
    cf.result_types.Push(IrType.I64).Must()
    c0_id := cf.AllocInst(EntryBlock, IrOp.ConstI64, IrType.I64, InstFlagPure, NoVals, 0xF0F0_0000_0000_00FF, 0, no_extra[..]).Must()
    cf.LinkInstEnd(EntryBlock, c0_id)
    c1_id := cf.AllocInst(EntryBlock, IrOp.ConstI64, IrType.I64, InstFlagPure, NoVals, 0xFFFF_FFFF_0000_00FF, 0, no_extra[..]).Must()
    cf.LinkInstEnd(EntryBlock, c1_id)
    an_args: [2]ValId = [cf.insts[Cast[int](c0_id)].result, cf.insts[Cast[int](c1_id)].result]
    an_id := cf.AllocInst(EntryBlock, IrOp.I64Andn, IrType.I64, InstFlagPure, an_args[..], 0, 0, no_extra[..]).Must()
    cf.LinkInstEnd(EntryBlock, an_id)
    ret_v: [1]ValId = [cf.insts[Cast[int](an_id)].result]
    ra := cf.PushArgs(ret_v[..]).Must()
    cf.blocks[0].term = Term.Return(vals_off: ra.off, vals_len: ra.len)
    ComputeCfg(a, mut cf).Must()
    VerifyFunc(&cf).Must()
    Assert(TryConstantFold(mut cf, an_id))
    Assert(cf.insts[Cast[int](an_id)].op == IrOp.ConstI64)
    Assert(cf.insts[Cast[int](an_id)].imm == 0x0F0F_FFFF_0000_0000)

    // 4. Explicit SSA safety test: loop `L` defines `v` used directly in `exit_blk`, where `exit_blk` itself
    //    is a loop header (`preds.Len() == 2`: `L` and `exit_blk`). `L` dominates `exit_blk` (valid SSA!),
    //    but `exit_blk` has >1 predecessor so `RunUnroll` MUST refuse unrolling `L` cleanly!
    var gf := Func.New(a, 0, 0, 0, BuildOptions.Default(true)).Must()
    gf.param_types.Push(IrType.I32).Must()
    gf.result_types.Push(IrType.I32).Must()
    n_v := gf.AddBlockParam(EntryBlock, IrType.I32).Must()
    c_zero := gf.AllocInst(EntryBlock, IrOp.ConstI32, IrType.I32, InstFlagPure, NoVals, 0, 0, no_extra[..]).Must()
    gf.LinkInstEnd(EntryBlock, c_zero)
    c_one := gf.AllocInst(EntryBlock, IrOp.ConstI32, IrType.I32, InstFlagPure, NoVals, 1, 0, no_extra[..]).Must()
    gf.LinkInstEnd(EntryBlock, c_one)
    zero_v := gf.insts[Cast[int](c_zero)].result
    one_v := gf.insts[Cast[int](c_one)].result

    b_l := gf.NewBlock().Must()
    b_exit := gf.NewBlock().Must()
    b_done := gf.NewBlock().Must()

    l_i := gf.AddBlockParam(b_l, IrType.I32).Must()
    e_k := gf.AddBlockParam(b_exit, IrType.I32).Must()

    // Entry -> L(0)
    e_args: [1]ValId = [zero_v]
    ea := gf.PushArgs(e_args[..]).Must()
    gf.blocks[0].term = Term.Jump(target: b_l, args_off: ea.off, args_len: ea.len)

    // L(i): next_i = i + 1; if (next_i <s n) -> L(next_i) else -> exit(0)
    add_args: [2]ValId = [l_i, one_v]
    l_add := gf.AllocInst(b_l, IrOp.I32Add, IrType.I32, InstFlagPure, add_args[..], 0, 0, no_extra[..]).Must()
    gf.LinkInstEnd(b_l, l_add)
    next_i := gf.insts[Cast[int](l_add)].result
    lt_args: [1]ValId = [next_i]
    lta := gf.PushArgs(lt_args[..]).Must()
    le_args: [1]ValId = [zero_v]
    lea := gf.PushArgs(le_args[..]).Must()
    gf.blocks[Cast[int](b_l)].term = Term.BrCmpI32(
        cc: CmpLtS,
        lhs: next_i,
        rhs: n_v,
        then_blk: b_l,
        then_args_off: lta.off,
        then_args_len: lta.len,
        else_blk: b_exit,
        else_args_off: lea.off,
        else_args_len: lea.len,
    )

    // exit(k): uses `next_i` directly from `L`! `k2 = k + next_i`; if (k2 <s n) -> exit(k2) else -> done
    ex_add_args: [2]ValId = [e_k, next_i]
    ex_add := gf.AllocInst(b_exit, IrOp.I32Add, IrType.I32, InstFlagPure, ex_add_args[..], 0, 0, no_extra[..]).Must()
    gf.LinkInstEnd(b_exit, ex_add)
    k2 := gf.insts[Cast[int](ex_add)].result
    ex_back: [1]ValId = [k2]
    eba := gf.PushArgs(ex_back[..]).Must()
    gf.blocks[Cast[int](b_exit)].term = Term.BrCmpI32(
        cc: CmpLtS,
        lhs: k2,
        rhs: n_v,
        then_blk: b_exit,
        then_args_off: eba.off,
        then_args_len: eba.len,
        else_blk: b_done,
        else_args_off: 0,
        else_args_len: 0,
    )
    // done: return k2 (well-dominated because `b_exit` is sole predecessor of `b_done`)
    done_ret: [1]ValId = [k2]
    dra := gf.PushArgs(done_ret[..]).Must()
    gf.blocks[Cast[int](b_done)].term = Term.Return(vals_off: dra.off, vals_len: dra.len)

    ComputeCfg(a, mut gf).Must()
    VerifyFunc(&gf).Must()
    // `b_l` MUST NOT be unrolled (its live-out `next_i` is directly used in multi-pred `b_exit`),
    // while `b_exit` CAN safely unroll (`b_done` has 1 pred) and full IR MUST pass `VerifyFunc`!
    before_l_insts := gf.blocks[Cast[int](b_l)].inst_count
    _ = RunUnroll(a, mut gf).Must()
    ComputeCfg(a, mut gf).Must()
    VerifyFunc(&gf).Must()
    Assert(gf.blocks[Cast[int](b_l)].inst_count == before_l_insts)
    // `b_l` still branches directly back to `b_l` (not unrolled into clone chain).
    match gf.blocks[Cast[int](b_l)].term {
        .BrCmpI32(cc: _, lhs: _, rhs: _, then_blk, then_args_off: _, then_args_len: _, else_blk: _, else_args_off: _, else_args_len: _) {
            Assert(then_blk == b_l)
        }
        _ { Assert(false) }
    }
}
