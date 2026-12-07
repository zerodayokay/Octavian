// Adversarial edge-case tests for `oct_jit.wasm_ir`: bulk memory/table/ref/SIMD-lane
// lowering, dead non-exiting blocks, float folding edges, nested LICM + grow barriers,
// ADCE loop-cycle stripping, BCE trap precision, and multi-value/SIMD callee inlining.

import oct_front.wasm

test "wasm_ir bulk memory, bulk table, ref ops, typed select, and SIMD lane memory ops" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var mb := WasmBuf.New(a)
    mb.Header()
    // Type 0: (i32) -> (i32)
    var tsec := WasmBuf.New(a)
    tsec.U32(1)
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F)
    mb.Section(wasm.SecType, tsec.out.Items())

    var fsec := WasmBuf.New(a)
    fsec.U32(1)
    fsec.U32(0)
    mb.Section(wasm.SecFunction, fsec.out.Items())

    // Table 0: funcref min 4
    var tbl := WasmBuf.New(a)
    tbl.U32(1)
    tbl.B(0x70)
    tbl.B(0x00)
    tbl.U32(4)
    mb.Section(wasm.SecTable, tbl.out.Items())

    // Memory 0: min 1
    var mem := WasmBuf.New(a)
    mem.U32(1)
    mem.B(0x00)
    mem.U32(1)
    mb.Section(wasm.SecMemory, mem.out.Items())

    // Elem segment 0 (passive funcref declaring func 0)
    var elem := WasmBuf.New(a)
    elem.U32(1)
    elem.B(0x01) // passive elemkind=0x00 funcidx*
    elem.B(0x00)
    elem.U32(1)
    elem.U32(0)
    mb.Section(wasm.SecElement, elem.out.Items())

    // DataCount = 1 (required for memory.init / data.drop)
    var dc := WasmBuf.New(a)
    dc.U32(1)
    mb.Section(wasm.SecDataCount, dc.out.Items())

    var body := WasmBuf.New(a)
    // 1 v128 local (local 1)
    body.B(0x01)
    body.B(0x01)
    body.B(0x7B)
    // memory.fill(0, 0xAA, 16), memory.copy(16, 0, 16), memory.init(0, 0, 4), data.drop(0)
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpI32Const)
    body.I32(0xAA)
    body.B(wasm.OpI32Const)
    body.I32(16)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcMemoryFill)
    body.B(0x00)
    body.B(wasm.OpI32Const)
    body.I32(16)
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpI32Const)
    body.I32(16)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcMemoryCopy)
    body.B(0x00)
    body.B(0x00)
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpI32Const)
    body.I32(4)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcMemoryInit)
    body.U32(0)
    body.B(0x00)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcDataDrop)
    body.U32(0)
    // table.init, elem.drop, table.copy, table.fill, table.grow, table.set, table.get, ref.null, ref.func, select t*, ref.is_null
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpI32Const)
    body.I32(1)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcTableInit)
    body.U32(0)
    body.U32(0)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcElemDrop)
    body.U32(0)
    body.B(wasm.OpI32Const)
    body.I32(1)
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpI32Const)
    body.I32(1)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcTableCopy)
    body.U32(0)
    body.U32(0)
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpRefNull)
    body.B(0x70)
    body.B(wasm.OpI32Const)
    body.I32(2)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcTableFill)
    body.U32(0)
    body.B(wasm.OpRefFunc)
    body.U32(0)
    body.B(wasm.OpI32Const)
    body.I32(1)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcTableGrow)
    body.U32(0)
    body.B(wasm.OpDrop)
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpRefFunc)
    body.U32(0)
    body.B(wasm.OpTableSet)
    body.U32(0)
    // SIMD load8_splat + load32_lane + store64_lane + load32_zero
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpPrefixFd)
    body.U32(wasm.SimdV128Load8Splat)
    body.U32(0)
    body.U32(0)
    body.B(wasm.OpLocalSet)
    body.U32(1)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpLocalGet)
    body.U32(1)
    body.B(wasm.OpPrefixFd)
    body.U32(wasm.SimdV128Load32Lane)
    body.U32(2)
    body.U32(4)
    body.B(2)
    body.B(wasm.OpLocalTee)
    body.U32(1)
    body.B(wasm.OpDrop)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpLocalGet)
    body.U32(1)
    body.B(wasm.OpPrefixFd)
    body.U32(wasm.SimdV128Store64Lane)
    body.U32(3)
    body.U32(8)
    body.B(1)
    // select [funcref] (table.get 0, ref.null funcref, local 0) -> ref.is_null
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpTableGet)
    body.U32(0)
    body.B(wasm.OpRefNull)
    body.B(0x70)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpSelectTyped)
    body.U32(1)
    body.B(0x70)
    body.B(wasm.OpRefIsNull)
    body.B(wasm.OpEnd)

    var csec := WasmBuf.New(a)
    csec.U32(1)
    csec.U32(Trunc[u32](body.out.Len()))
    csec.Bytes(body.out.Items())
    mb.Section(wasm.SecCode, csec.out.Items())

    // Passive data segment 0 (4 bytes)
    var dsec := WasmBuf.New(a)
    dsec.U32(1)
    dsec.B(0x01)
    dsec.U32(4)
    dsec.B(1)
    dsec.B(2)
    dsec.B(3)
    dsec.B(4)
    mb.Section(wasm.SecData, dsec.out.Items())

    var m := wasm.ValidateModule(alloc, mb.Done()).Must()
    defer m.Free(alloc)

    f := BuildFunc(a, &m, 0, BuildOptions.Default(false)).Must()
    VerifyFunc(&f).Must()
    Assert(CountOp(&f, IrOp.MemoryFill) == 1)
    Assert(CountOp(&f, IrOp.MemoryCopy) == 1)
    Assert(CountOp(&f, IrOp.MemoryInit) == 1)
    Assert(CountOp(&f, IrOp.DataDrop) == 1)
    Assert(CountOp(&f, IrOp.TableInit) == 1)
    Assert(CountOp(&f, IrOp.ElemDrop) == 1)
    Assert(CountOp(&f, IrOp.TableCopy) == 1)
    Assert(CountOp(&f, IrOp.TableFill) == 1)
    Assert(CountOp(&f, IrOp.TableGrow) == 1)
    Assert(CountOp(&f, IrOp.TableSet) == 1)
    Assert(CountOp(&f, IrOp.TableGet) == 1)
    Assert(CountOp(&f, IrOp.RefIsNull) == 1)
    Assert(CountOp(&f, IrOp.Select) == 1)
    Assert(CountOp(&f, IrOp.SimdLoadSplat) == 1)
    Assert(CountOp(&f, IrOp.SimdLoadLane) == 1)
    Assert(CountOp(&f, IrOp.SimdStoreLane) == 1)
}

test "wasm_ir dead non-exiting block inside if-then still lowers reachable else cleanly" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // if (p0) { block (result i32) { unreachable } i32.const 1; i32.add } else { i32.const 42 }
    var code := WasmBuf.New(a)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpIf)
    code.B(0x7F)
    code.B(wasm.OpBlock)
    code.B(0x7F)
    code.B(wasm.OpUnreachable)
    code.B(wasm.OpEnd)
    code.B(wasm.OpI32Const)
    code.I32(1)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpElse)
    code.B(wasm.OpI32Const)
    code.I32(42)
    code.B(wasm.OpEnd)
    code.B(wasm.OpEnd)

    p1: [1]u8 = [0x7F]
    r1: [1]u8 = [0x7F]
    nl: [1]u8 = [0x00]
    bytes := BuildTestModule(a, p1[..], r1[..], nl[..], code.out.Items(), false, false, false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    f := BuildFunc(a, &m, 0, BuildOptions.Default(true)).Must()
    VerifyFunc(&f).Must()
    // Dead `i32.add` after non-exiting block was skipped cleanly!
    Assert(CountOp(&f, IrOp.I32Add) == 0)
}

test "opt: float constant folding edge cases (-0.0, round-to-even, trunc_sat) and NaN-safe Eqz" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // f64.min(-0.0, +0.0) -> -0.0 (bits 0x8000_0000_0000_0000)
    var code1 := WasmBuf.New(a)
    code1.B(wasm.OpF64Const)
    code1.F64Bits(0x8000_0000_0000_0000)
    code1.B(wasm.OpF64Const)
    code1.F64Bits(0)
    code1.B(wasm.OpF64Min)
    code1.B(wasm.OpEnd)

    no_p: [0]u8 = []
    r_f64: [1]u8 = [0x7C]
    nl: [1]u8 = [0x00]
    b1 := BuildTestModule(a, no_p[..], r_f64[..], nl[..], code1.out.Items(), false, false, false)
    var m1 := wasm.ValidateModule(alloc, b1).Must()
    defer m1.Free(alloc)

    var opts := OptOptions.Default()
    opts.verify_each_pass = true
    f1 := BuildAndOptimizeO2(a, &m1, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f1).Must()
    Assert(CountOp(&f1, IrOp.F64Min) == 0)
    Assert(f1.insts[Cast[int](f1.blocks[0].first_inst)].imm == 0x8000_0000_0000_0000)

    // f64.nearest(2.5) == 2.0 (roundTiesToEven) -> bits 0x4000_0000_0000_0000
    var code2 := WasmBuf.New(a)
    code2.B(wasm.OpF64Const)
    code2.F64Bits(0x4004_0000_0000_0000) // 2.5
    code2.B(wasm.OpF64Nearest)
    code2.B(wasm.OpEnd)
    b2 := BuildTestModule(a, no_p[..], r_f64[..], nl[..], code2.out.Items(), false, false, false)
    var m2 := wasm.ValidateModule(alloc, b2).Must()
    defer m2.Free(alloc)
    f2 := BuildAndOptimizeO2(a, &m2, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f2).Must()
    Assert(CountOp(&f2, IrOp.F64Nearest) == 0)
    Assert(f2.insts[Cast[int](f2.blocks[0].first_inst)].imm == 0x4000_0000_0000_0000)

    // `i32.eqz(f64.lt(a, b))` MUST NOT be inverted to `f64.ge(a, b)` because NaN breaks inversion!
    var code3 := WasmBuf.New(a)
    code3.B(wasm.OpLocalGet)
    code3.U32(0)
    code3.B(wasm.OpLocalGet)
    code3.U32(1)
    code3.B(wasm.OpF64Lt)
    code3.B(wasm.OpI32Eqz)
    code3.B(wasm.OpEnd)
    p_f64x2: [2]u8 = [0x7C, 0x7C]
    r_i32: [1]u8 = [0x7F]
    b3 := BuildTestModule(a, p_f64x2[..], r_i32[..], nl[..], code3.out.Items(), false, false, false)
    var m3 := wasm.ValidateModule(alloc, b3).Must()
    defer m3.Free(alloc)
    f3 := BuildAndOptimizeO2(a, &m3, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f3).Must()
    Assert(CountOp(&f3, IrOp.F64Lt) == 1)
    Assert(CountOp(&f3, IrOp.I32Eqz) == 1)
    Assert(CountOp(&f3, IrOp.F64Ge) == 0)
}

test "opt: nested loop LICM hoists to depth 0, loop MemoryGrow blocks GVN/LICM, and ADCE strips dead loop param cycle" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // 1. Nested loop with invariant `a * b` inside inner loop AND dead loop-carried local `dead_c += 7`!
    // params: (n: i32, a: i32, b: i32); locals: (i: i32, j: i32, sum: i32, dead_c: i32)
    var code1 := WasmBuf.New(a)
    code1.B(wasm.OpLoop)
    code1.B(0x40)
    code1.B(wasm.OpI32Const)
    code1.I32(0)
    code1.B(wasm.OpLocalSet)
    code1.U32(4) // j = 0
    code1.B(wasm.OpLoop)
    code1.B(0x40)
    // sum += (a * b)
    code1.B(wasm.OpLocalGet)
    code1.U32(5)
    code1.B(wasm.OpLocalGet)
    code1.U32(1)
    code1.B(wasm.OpLocalGet)
    code1.U32(2)
    code1.B(wasm.OpI32Mul)
    code1.B(wasm.OpI32Add)
    code1.B(wasm.OpLocalSet)
    code1.U32(5)
    // dead_c += 7 (unused loop-carried cycle -> ADCE MUST kill both param and add!)
    code1.B(wasm.OpLocalGet)
    code1.U32(6)
    code1.B(wasm.OpI32Const)
    code1.I32(7)
    code1.B(wasm.OpI32Add)
    code1.B(wasm.OpLocalSet)
    code1.U32(6)
    // j += 1; br_if inner (j <u n)
    code1.B(wasm.OpLocalGet)
    code1.U32(4)
    code1.B(wasm.OpI32Const)
    code1.I32(1)
    code1.B(wasm.OpI32Add)
    code1.B(wasm.OpLocalTee)
    code1.U32(4)
    code1.B(wasm.OpLocalGet)
    code1.U32(0)
    code1.B(wasm.OpI32LtU)
    code1.B(wasm.OpBrIf)
    code1.U32(0)
    code1.B(wasm.OpEnd)
    // i += 1; br_if outer (i <u n)
    code1.B(wasm.OpLocalGet)
    code1.U32(3)
    code1.B(wasm.OpI32Const)
    code1.I32(1)
    code1.B(wasm.OpI32Add)
    code1.B(wasm.OpLocalTee)
    code1.U32(3)
    code1.B(wasm.OpLocalGet)
    code1.U32(0)
    code1.B(wasm.OpI32LtU)
    code1.B(wasm.OpBrIf)
    code1.U32(0)
    code1.B(wasm.OpEnd)
    code1.B(wasm.OpLocalGet)
    code1.U32(5)
    code1.B(wasm.OpEnd)

    p3: [3]u8 = [0x7F, 0x7F, 0x7F]
    r1: [1]u8 = [0x7F]
    l4: [3]u8 = [0x01, 0x04, 0x7F]
    b1 := BuildTestModule(a, p3[..], r1[..], l4[..], code1.out.Items(), false, false, false)
    var m1 := wasm.ValidateModule(alloc, b1).Must()
    defer m1.Free(alloc)

    var opts := OptOptions.Default()
    opts.verify_each_pass = true
    f1 := BuildAndOptimizeO2(a, &m1, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f1).Must()

    // `a * b` hoisted out of BOTH nested loops to `loop_depth == 0`!
    var mul_depth: u16 = 99
    var saw_const_7 := false
    for bi in 0..f1.blocks.Len() {
        if f1.blocks[bi].dead {
            continue
        }
        var id := f1.blocks[bi].first_inst
        for id != NoInst {
            op := f1.insts[Cast[int](id)].op
            if op == IrOp.I32Mul {
                mul_depth = f1.blocks[bi].loop_depth
            }
            if op == IrOp.ConstI32 && f1.insts[Cast[int](id)].imm == 7 {
                saw_const_7 = true
            }
            id = f1.insts[Cast[int](id)].next
        }
    }
    Assert(mul_depth == 0)
    // Dead loop-carried cycle `dead_c += 7` completely eliminated by ADCE!
    Assert(!saw_const_7)

    // 2. Loop containing `memory.grow` MUST NOT hoist `LoadMemBase` or CSE it with pre-loop `LoadMemBase`!
    var code2 := WasmBuf.New(a)
    // Pre-loop load (establishes pre-loop LoadMemBase)
    code2.B(wasm.OpI32Const)
    code2.I32(0)
    code2.B(wasm.OpI32Load)
    code2.U32(2)
    code2.U32(0)
    code2.B(wasm.OpLocalSet)
    code2.U32(1)
    code2.B(wasm.OpLoop)
    code2.B(0x40)
    // In-loop load (must reload LoadMemBase every iteration because loop calls memory.grow!)
    code2.B(wasm.OpLocalGet)
    code2.U32(1)
    code2.B(wasm.OpI32Const)
    code2.I32(0)
    code2.B(wasm.OpI32Load)
    code2.U32(2)
    code2.U32(0)
    code2.B(wasm.OpI32Add)
    code2.B(wasm.OpLocalSet)
    code2.U32(1)
    code2.B(wasm.OpI32Const)
    code2.I32(1)
    code2.B(wasm.OpMemoryGrow)
    code2.B(0x00)
    code2.B(wasm.OpDrop)
    code2.B(wasm.OpLocalGet)
    code2.U32(0)
    code2.B(wasm.OpI32Const)
    code2.I32(1)
    code2.B(wasm.OpI32Sub)
    code2.B(wasm.OpLocalTee)
    code2.U32(0)
    code2.B(wasm.OpBrIf)
    code2.U32(0)
    code2.B(wasm.OpEnd)
    code2.B(wasm.OpLocalGet)
    code2.U32(1)
    code2.B(wasm.OpEnd)

    p1: [1]u8 = [0x7F]
    l1: [3]u8 = [0x01, 0x01, 0x7F]
    b2 := BuildTestModule(a, p1[..], r1[..], l1[..], code2.out.Items(), true, false, false)
    var m2 := wasm.ValidateModule(alloc, b2).Must()
    defer m2.Free(alloc)
    f2 := BuildAndOptimizeO2(a, &m2, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f2).Must()

    // Must keep a `LoadMemBase` INSIDE the loop (`loop_depth >= 1`)!
    var base_in_grow_loop := 0
    for bi in 0..f2.blocks.Len() {
        if !f2.blocks[bi].dead && f2.blocks[bi].loop_depth > 0 {
            base_in_grow_loop += CountOpInBlock(&f2, Trunc[BlockId](bi), IrOp.LoadMemBase)
        }
    }
    Assert(base_in_grow_loop == 1)
}

test "opt: pure-loop BCE hoists check to preheader while store-loop BCE preserves trap precision" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Pure-load loop: `for (i = 0; i < 20000; i += 1) acc += i32.load(i << 2)`
    // Max byte = 19999*4 + 4 = 80000 > mem0_min_bytes (65536), so cannot drop,
    // MUST hoist single BoundsCheck(79996) to preheader -> 0 BoundsCheck inside loop!
    var code_pure := WasmBuf.New(a)
    code_pure.B(wasm.OpBlock)
    code_pure.B(0x40)
    code_pure.B(wasm.OpLoop)
    code_pure.B(0x40)
    code_pure.B(wasm.OpLocalGet)
    code_pure.U32(0)
    code_pure.B(wasm.OpI32Const)
    code_pure.I32(20_000)
    code_pure.B(wasm.OpI32GeU)
    code_pure.B(wasm.OpBrIf)
    code_pure.U32(1)
    code_pure.B(wasm.OpLocalGet)
    code_pure.U32(1)
    code_pure.B(wasm.OpLocalGet)
    code_pure.U32(0)
    code_pure.B(wasm.OpI32Const)
    code_pure.I32(2)
    code_pure.B(wasm.OpI32Shl)
    code_pure.B(wasm.OpI32Load)
    code_pure.U32(2)
    code_pure.U32(0)
    code_pure.B(wasm.OpI32Add)
    code_pure.B(wasm.OpLocalSet)
    code_pure.U32(1)
    code_pure.B(wasm.OpLocalGet)
    code_pure.U32(0)
    code_pure.B(wasm.OpI32Const)
    code_pure.I32(1)
    code_pure.B(wasm.OpI32Add)
    code_pure.B(wasm.OpLocalSet)
    code_pure.U32(0)
    code_pure.B(wasm.OpBr)
    code_pure.U32(0)
    code_pure.B(wasm.OpEnd)
    code_pure.B(wasm.OpEnd)
    code_pure.B(wasm.OpLocalGet)
    code_pure.U32(1)
    code_pure.B(wasm.OpEnd)

    no_p: [0]u8 = []
    r1: [1]u8 = [0x7F]
    l2: [3]u8 = [0x01, 0x02, 0x7F]
    bp := BuildTestModule(a, no_p[..], r1[..], l2[..], code_pure.out.Items(), true, false, false)
    var mp := wasm.ValidateModule(alloc, bp).Must()
    defer mp.Free(alloc)

    var opts := OptOptions.Default()
    opts.verify_each_pass = true
    fp := BuildAndOptimizeO2(a, &mp, 0, BuildOptions.Default(false), opts).Must()
    VerifyFunc(&fp).Must()

    var pure_chk_in_loop := 0
    var pure_chk_outside := 0
    for bi in 0..fp.blocks.Len() {
        if fp.blocks[bi].dead {
            continue
        }
        c := CountOpInBlock(&fp, Trunc[BlockId](bi), IrOp.BoundsCheck)
        if fp.blocks[bi].loop_depth > 0 {
            pure_chk_in_loop += c
        } else {
            pure_chk_outside += c
        }
    }
    Assert(pure_chk_in_loop == 0)
    Assert(pure_chk_outside == 1)

    // Store loop (has side effects!): `for (i = 0; i < 20000; i += 1) i32.store(i << 2, i)`
    // MUST NOT hoist BoundsCheck before iteration 0's store!
    var code_store := WasmBuf.New(a)
    code_store.B(wasm.OpBlock)
    code_store.B(0x40)
    code_store.B(wasm.OpLoop)
    code_store.B(0x40)
    code_store.B(wasm.OpLocalGet)
    code_store.U32(0)
    code_store.B(wasm.OpI32Const)
    code_store.I32(20_000)
    code_store.B(wasm.OpI32GeU)
    code_store.B(wasm.OpBrIf)
    code_store.U32(1)
    code_store.B(wasm.OpLocalGet)
    code_store.U32(0)
    code_store.B(wasm.OpI32Const)
    code_store.I32(2)
    code_store.B(wasm.OpI32Shl)
    code_store.B(wasm.OpLocalGet)
    code_store.U32(0)
    code_store.B(wasm.OpI32Store)
    code_store.U32(2)
    code_store.U32(0)
    code_store.B(wasm.OpLocalGet)
    code_store.U32(0)
    code_store.B(wasm.OpI32Const)
    code_store.I32(1)
    code_store.B(wasm.OpI32Add)
    code_store.B(wasm.OpLocalSet)
    code_store.U32(0)
    code_store.B(wasm.OpBr)
    code_store.U32(0)
    code_store.B(wasm.OpEnd)
    code_store.B(wasm.OpEnd)
    code_store.B(wasm.OpLocalGet)
    code_store.U32(0)
    code_store.B(wasm.OpEnd)

    bs := BuildTestModule(a, no_p[..], r1[..], l2[..], code_store.out.Items(), true, false, false)
    var ms := wasm.ValidateModule(alloc, bs).Must()
    defer ms.Free(alloc)

    fs := BuildAndOptimizeO2(a, &ms, 0, BuildOptions.Default(false), opts).Must()
    VerifyFunc(&fs).Must()
    var store_chk_in_loop := 0
    for bi in 0..fs.blocks.Len() {
        if !fs.blocks[bi].dead && fs.blocks[bi].loop_depth > 0 {
            store_chk_in_loop += CountOpInBlock(&fs, Trunc[BlockId](bi), IrOp.BoundsCheck)
        }
    }
    // Store-loop BCE refuses hoisting; 4x unrolling preserves 1 in-loop `BoundsCheck` per unrolled iteration (`4`).
    Assert(store_chk_in_loop == 4)
}

test "opt: inlining multi-value callee and SIMD Const128/JumpTable remapping" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var mb := WasmBuf.New(a)
    mb.Header()
    // Type 0: (i32) -> (i32, i64)
    // Type 1: (i32) -> (i32)
    var tsec := WasmBuf.New(a)
    tsec.U32(2)
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.U32(2)
    tsec.B(0x7F)
    tsec.B(0x7E)
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F)
    mb.Section(wasm.SecType, tsec.out.Items())

    // Func 0 (type 0): returns (x + 1, i64.extend_i32_u(x) + 10)
    // Func 1 (type 1): calls func 0(p0), wraps second result, adds both!
    // Func 2 (type 1): SIMD helper using v128.const + i32x4.extract_lane 0
    // Func 3 (type 1): calls func 2(p0)
    var fsec := WasmBuf.New(a)
    fsec.U32(4)
    fsec.U32(0)
    fsec.U32(1)
    fsec.U32(1)
    fsec.U32(1)
    mb.Section(wasm.SecFunction, fsec.out.Items())

    var b0 := WasmBuf.New(a)
    b0.B(0x00)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpI32Const)
    b0.I32(1)
    b0.B(wasm.OpI32Add)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpI64ExtendI32U)
    b0.B(wasm.OpI64Const)
    b0.I64(10)
    b0.B(wasm.OpI64Add)
    b0.B(wasm.OpEnd)

    var b1 := WasmBuf.New(a)
    b1.B(0x00)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpCall)
    b1.U32(0)
    b1.B(wasm.OpI32WrapI64)
    b1.B(wasm.OpI32Add)
    b1.B(wasm.OpEnd)

    var b2 := WasmBuf.New(a)
    b2.B(0x00)
    b2.B(wasm.OpPrefixFd)
    b2.U32(wasm.SimdV128Const)
    for i in 0..16 {
        b2.B(Trunc[u8](i + 5))
    }
    b2.B(wasm.OpPrefixFd)
    b2.U32(wasm.SimdI32x4ExtractLane)
    b2.B(0)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpI32Add)
    b2.B(wasm.OpEnd)

    var b3 := WasmBuf.New(a)
    b3.B(0x00)
    b3.B(wasm.OpLocalGet)
    b3.U32(0)
    b3.B(wasm.OpCall)
    b3.U32(2)
    b3.B(wasm.OpEnd)

    var csec := WasmBuf.New(a)
    csec.U32(4)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())
    csec.U32(Trunc[u32](b1.out.Len()))
    csec.Bytes(b1.out.Items())
    csec.U32(Trunc[u32](b2.out.Len()))
    csec.Bytes(b2.out.Items())
    csec.U32(Trunc[u32](b3.out.Len()))
    csec.Bytes(b3.out.Items())
    mb.Section(wasm.SecCode, csec.out.Items())

    var m := wasm.ValidateModule(alloc, mb.Done()).Must()
    defer m.Free(alloc)

    var opts := OptOptions.Default()
    opts.verify_each_pass = true

    f1 := BuildAndOptimizeO2(a, &m, 1, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f1).Must()
    Assert(CountOp(&f1, IrOp.Call) == 0)

    f3 := BuildAndOptimizeO2(a, &m, 3, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f3).Must()
    Assert(CountOp(&f3, IrOp.Call) == 0)
    Assert(f3.consts128.Len() == 1)
    Assert(CountOp(&f3, IrOp.ConstV128) == 1)
}
