// Exhaustive unit tests for every Helios-Wasm O2 optimization pass:
// constant folding + trap preservation, Granlund-Montgomery magic-multiply unsigned div/rem,
// algebraic/LeaScale/address-mode/BrCmp fusion, scoped GVN & memory/global epoch barriers,
// LICM (with trap & grow safety), BCE (constant, dominated, and loop-IV), small-callee inlining,
// and demand-driven ADCE. Every pass is verified with `verify_each_pass: true`.

import oct_front.wasm

// Evaluates the emitted Granlund-Montgomery magic-multiply quotient for unsigned `x / d`.
EvalMagicDivU32(x: u32, d: u32): u32 {
    mg := ComputeMagicDivU32(d)
    hi := Trunc[u32]((u64(x) *% u64(mg.magic)) >> 32)
    if !mg.add_flag {
        return hi >> mg.shift
    }
    half := (x -% hi) >> 1
    return (half +% hi) >> (mg.shift - 1)
}

test "opt: constant folding + strict trap preservation (1/0, INT_MIN/-1, trunc NaN)" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // 1. Pure constant expression `(10 + 20) * 3` folds all the way to `ConstI32(90)`!
    var code1 := WasmBuf.New(a)
    code1.B(wasm.OpI32Const)
    code1.I32(10)
    code1.B(wasm.OpI32Const)
    code1.I32(20)
    code1.B(wasm.OpI32Add)
    code1.B(wasm.OpI32Const)
    code1.I32(3)
    code1.B(wasm.OpI32Mul)
    code1.B(wasm.OpEnd)

    no_p: [0]u8 = []
    res_i32: [1]u8 = [0x7F]
    no_l: [1]u8 = [0x00]
    b1 := BuildTestModule(a, no_p[..], res_i32[..], no_l[..], code1.out.Items(), false, false, false)
    var m1 := wasm.ValidateModule(alloc, b1).Must()
    defer m1.Free(alloc)

    var opts := OptOptions.Default()
    opts.verify_each_pass = true
    f1 := BuildAndOptimizeO2(a, &m1, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f1).Must()
    Assert(CountOp(&f1, IrOp.I32Add) == 0)
    Assert(CountOp(&f1, IrOp.I32Mul) == 0)
    Assert(CountOp(&f1, IrOp.ConstI32) == 1)
    c_id := f1.blocks[0].first_inst
    Assert(f1.insts[Cast[int](c_id)].op == IrOp.ConstI32)
    Assert(f1.insts[Cast[int](c_id)].imm == 90)

    // 2. Trapping `1 / 0` MUST NOT be folded or dropped by DCE!
    var code2 := WasmBuf.New(a)
    code2.B(wasm.OpI32Const)
    code2.I32(1)
    code2.B(wasm.OpI32Const)
    code2.I32(0)
    code2.B(wasm.OpI32DivS)
    code2.B(wasm.OpDrop)
    code2.B(wasm.OpI32Const)
    code2.I32(7)
    code2.B(wasm.OpEnd)
    b2 := BuildTestModule(a, no_p[..], res_i32[..], no_l[..], code2.out.Items(), false, false, false)
    var m2 := wasm.ValidateModule(alloc, b2).Must()
    defer m2.Free(alloc)
    f2 := BuildAndOptimizeO2(a, &m2, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f2).Must()
    Assert(CountOp(&f2, IrOp.I32DivS) == 1)

    // 3. Trapping `INT32_MIN / -1` stays trapping, while `INT32_MIN % -1` folds safely to 0!
    var code3 := WasmBuf.New(a)
    code3.B(wasm.OpI32Const)
    code3.I32(-2147483648)
    code3.B(wasm.OpI32Const)
    code3.I32(-1)
    code3.B(wasm.OpI32RemS)
    code3.B(wasm.OpI32Const)
    code3.I32(-2147483648)
    code3.B(wasm.OpI32Const)
    code3.I32(-1)
    code3.B(wasm.OpI32DivS)
    code3.B(wasm.OpI32Add)
    code3.B(wasm.OpEnd)
    b3 := BuildTestModule(a, no_p[..], res_i32[..], no_l[..], code3.out.Items(), false, false, false)
    var m3 := wasm.ValidateModule(alloc, b3).Must()
    defer m3.Free(alloc)
    f3 := BuildAndOptimizeO2(a, &m3, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f3).Must()
    Assert(CountOp(&f3, IrOp.I32RemS) == 0)
    Assert(CountOp(&f3, IrOp.I32DivS) == 1)

    // 4. Trapping `i32.trunc_f64_s(NaN)` stays trapping!
    var code4 := WasmBuf.New(a)
    code4.B(wasm.OpF64Const)
    code4.F64Bits(0x7FF8_0000_0000_0000)
    code4.B(wasm.OpI32TruncF64S)
    code4.B(wasm.OpEnd)
    b4 := BuildTestModule(a, no_p[..], res_i32[..], no_l[..], code4.out.Items(), false, false, false)
    var m4 := wasm.ValidateModule(alloc, b4).Must()
    defer m4.Free(alloc)
    f4 := BuildAndOptimizeO2(a, &m4, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f4).Must()
    Assert(CountOp(&f4, IrOp.I32TruncF64S) == 1)
}

test "opt: magic-multiply unsigned div/rem mathematical accuracy & IR lowering" (sys: &System) {
    // 1. Verify exact mathematical equality `EvalMagicDivU32(x, d) == x / d` across boundary & random values.
    divisors: [12]u32 = [3, 5, 6, 7, 9, 10, 11, 13, 100, 1000, 65_535, 0x7FFF_FFFF]
    for di in 0..12 {
        d := divisors[di]
        edges: [13]u32 = [
            0,
            1,
            2,
            d - 1,
            d,
            d + 1,
            d *% 2 -% 1,
            d *% 2,
            0x7FFF_FFFE,
            0x7FFF_FFFF,
            0x8000_0000,
            0xFFFF_FFFE,
            0xFFFF_FFFF,
        ]
        for ei in 0..13 {
            x := edges[ei]
            q := EvalMagicDivU32(x, d)
            Assert(q == x / d)
            Assert(x -% q *% d == x % d)
        }
        // Pseudo-random sweep (2,000 samples per divisor = 24,000 verified points).
        var rng: u32 = 0x1234_5678 ^ d
        for _ in 0..2000 {
            rng = rng *% 1_664_525 +% 1_013_904_223
            q := EvalMagicDivU32(rng, d)
            Assert(q == rng / d)
            Assert(rng -% q *% d == rng % d)
        }
    }

    // 2. Verify IR lowering of `div_u(x, 3) + div_u(x, 7) + div_u(x, 10) + rem_u(x, 100) + div_u(x, 8) + rem_u(x, 8)`.
    alloc := sys.heap.Alloc()
    a := sys.arena

    var code := WasmBuf.New(a)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(3)
    code.B(wasm.OpI32DivU)

    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(7)
    code.B(wasm.OpI32DivU)
    code.B(wasm.OpI32Add)

    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(10)
    code.B(wasm.OpI32DivU)
    code.B(wasm.OpI32Add)

    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(100)
    code.B(wasm.OpI32RemU)
    code.B(wasm.OpI32Add)

    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(8)
    code.B(wasm.OpI32DivU)
    code.B(wasm.OpI32Add)

    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(8)
    code.B(wasm.OpI32RemU)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpEnd)

    p1: [1]u8 = [0x7F]
    r1: [1]u8 = [0x7F]
    nl: [1]u8 = [0x00]
    bytes := BuildTestModule(a, p1[..], r1[..], nl[..], code.out.Items(), false, false, false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    var opts := OptOptions.Default()
    opts.verify_each_pass = true
    f := BuildAndOptimizeO2(a, &m, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f).Must()
    Assert(CountOp(&f, IrOp.I32DivU) == 0)
    Assert(CountOp(&f, IrOp.I32RemU) == 0)
    Assert(CountOp(&f, IrOp.I32MulHiU) == 4)
    Assert(CountOp(&f, IrOp.I32And) == 1)
}

test "opt: algebraic identities, LeaScale, address-mode folding, and BrCmp fusion" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // x * 3 + x * 8 + i32.load((x & 0xFF) + 16, off=4) + i32.load((x & 0xFF) << 2, off=8)
    // plus an `if (x <u 10)` to verify compare-branch fusion.
    var code := WasmBuf.New(a)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(10)
    code.B(wasm.OpI32LtU)
    code.B(wasm.OpIf)
    code.B(0x7F)
    // then: x * 3 + x * 8 + load((x & 0xFF) + 16, off=4) + load((x & 0xFF) << 2, off=8)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(3)
    code.B(wasm.OpI32Mul)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(8)
    code.B(wasm.OpI32Mul)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(0xFF)
    code.B(wasm.OpI32And)
    code.B(wasm.OpI32Const)
    code.I32(16)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpI32Load)
    code.U32(2)
    code.U32(4)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(0xFF)
    code.B(wasm.OpI32And)
    code.B(wasm.OpI32Const)
    code.I32(2)
    code.B(wasm.OpI32Shl)
    code.B(wasm.OpI32Load)
    code.U32(2)
    code.U32(8)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpElse)
    // else: unbounded `(x + 16)` MUST NOT fold into load offset (could wrap u32!).
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(16)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpI32Load)
    code.U32(2)
    code.U32(4)
    code.B(wasm.OpEnd)
    code.B(wasm.OpEnd)

    p1: [1]u8 = [0x7F]
    r1: [1]u8 = [0x7F]
    nl: [1]u8 = [0x00]
    bytes := BuildTestModule(a, p1[..], r1[..], nl[..], code.out.Items(), true, false, false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    var opts := OptOptions.Default()
    opts.verify_each_pass = true
    f := BuildAndOptimizeO2(a, &m, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f).Must()

    // Compare-branch fused at entry block & dead `I32LtU` removed by ADCE!
    match f.blocks[0].term {
        .BrCmpI32(cc, lhs: _, rhs: _, then_blk: _, then_args_off: _, then_args_len: _, else_blk: _, else_args_off: _, else_args_len: _) {
            Assert(cc == CmpLtU)
        }
        _ { Assert(false) }
    }
    Assert(CountOp(&f, IrOp.I32LtU) == 0)
    // `x * 3` -> `I32LeaScale`, `x * 8` -> `I32Shl`, `load((x & 0xFF) << 2, 8)` -> `LoadIndexed`.
    Assert(CountOp(&f, IrOp.I32Mul) == 0)
    Assert(CountOp(&f, IrOp.I32LeaScale) >= 1)
    Assert(CountOp(&f, IrOp.LoadIndexed) == 1)
    // Non-wrapping `load((x & 0xFF) + 16, 4)` folded offset to `20`, while unbounded `else` kept `off == 4`!
    var saw_off_20 := false
    var saw_off_4 := false
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            if f.insts[Cast[int](id)].op == IrOp.I32Load {
                if f.insts[Cast[int](id)].imm == 20 {
                    saw_off_20 = true
                }
                if f.insts[Cast[int](id)].imm == 4 {
                    saw_off_4 = true
                }
            }
            id = f.insts[Cast[int](id)].next
        }
    }
    Assert(saw_off_20)
    Assert(saw_off_4)
}

test "opt: scoped GVN deduplicates LoadMemBase/ALU across dominators and respects MemoryGrow/GlobalSet barriers" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // (load(x, 0) + load(x, 4)) + (memory.grow(1); load(x, 8)) + (g0 + g0) + (g1 + (g1=1; g1))
    var code := WasmBuf.New(a)
    // Two loads before memory.grow -> GVN deduplicates LoadMemBase to 1!
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Load)
    code.U32(2)
    code.U32(0)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Load)
    code.U32(2)
    code.U32(4)
    code.B(wasm.OpI32Add)
    // memory.grow invalidates LoadMemBase epoch!
    code.B(wasm.OpI32Const)
    code.I32(1)
    code.B(wasm.OpMemoryGrow)
    code.B(0x00)
    code.B(wasm.OpDrop)
    // Load after memory.grow MUST keep its own second LoadMemBase!
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Load)
    code.U32(2)
    code.U32(8)
    code.B(wasm.OpI32Add)
    // Two immutable global.get 0 -> deduplicated to 1!
    code.B(wasm.OpGlobalGet)
    code.U32(0)
    code.B(wasm.OpGlobalGet)
    code.U32(0)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpI32Add)
    // Mutable global.get 1 before and after global.set 1 -> MUST keep 2 GlobalGet(1)!
    code.B(wasm.OpGlobalGet)
    code.U32(1)
    code.B(wasm.OpI32Const)
    code.I32(5)
    code.B(wasm.OpGlobalSet)
    code.U32(1)
    code.B(wasm.OpGlobalGet)
    code.U32(1)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpEnd)

    p1: [1]u8 = [0x7F]
    r1: [1]u8 = [0x7F]
    nl: [1]u8 = [0x00]
    bytes := BuildTestModule(a, p1[..], r1[..], nl[..], code.out.Items(), true, true, false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    var opts := OptOptions.Default()
    opts.verify_each_pass = true
    f := BuildAndOptimizeO2(a, &m, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f).Must()

    // 3 loads total, 1 memory.grow between load 2 and load 3 -> exactly 2 LoadMemBase!
    Assert(CountOp(&f, IrOp.LoadMemBase) == 2)
    // 1 immutable GlobalGet(0) + 2 mutable GlobalGet(1) = 3 GlobalGet total!
    Assert(CountOp(&f, IrOp.GlobalGet) == 3)
}

test "opt: LICM hoists invariant LoadMemBase & pure arithmetic, refuses to hoist conditional trapping DivS" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // params: (n: i32, a: i32, b: i32); locals: (i: i32, acc: i32)
    // loop:
    //   acc += (a * b) + i32.load(i)
    //   if (i == 5) { acc += i32.div_s(a, b) }   <-- trapping op inside conditional MUST NOT hoist!
    //   i += 1; br_if loop (i <u n)
    var code := WasmBuf.New(a)
    code.B(wasm.OpLoop)
    code.B(0x40)
    // Invariant `a * b` + `LoadMemBase` inside loop.
    code.B(wasm.OpLocalGet)
    code.U32(4)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpLocalGet)
    code.U32(2)
    code.B(wasm.OpI32Mul)
    code.B(wasm.OpLocalGet)
    code.U32(3)
    code.B(wasm.OpI32Load)
    code.U32(2)
    code.U32(0)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalSet)
    code.U32(4)
    // Conditional trapping `div_s(a, b)` inside loop.
    code.B(wasm.OpLocalGet)
    code.U32(3)
    code.B(wasm.OpI32Const)
    code.I32(5)
    code.B(wasm.OpI32Eq)
    code.B(wasm.OpIf)
    code.B(0x40)
    code.B(wasm.OpLocalGet)
    code.U32(4)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpLocalGet)
    code.U32(2)
    code.B(wasm.OpI32DivS)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalSet)
    code.U32(4)
    code.B(wasm.OpEnd)
    // i += 1; br_if 0 (i <u n)
    code.B(wasm.OpLocalGet)
    code.U32(3)
    code.B(wasm.OpI32Const)
    code.I32(1)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalTee)
    code.U32(3)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32LtU)
    code.B(wasm.OpBrIf)
    code.U32(0)
    code.B(wasm.OpEnd)
    code.B(wasm.OpLocalGet)
    code.U32(4)
    code.B(wasm.OpEnd)

    params: [3]u8 = [0x7F, 0x7F, 0x7F]
    results: [1]u8 = [0x7F]
    locs: [3]u8 = [0x01, 0x02, 0x7F]
    bytes := BuildTestModule(a, params[..], results[..], locs[..], code.out.Items(), true, false, false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    var opts := OptOptions.Default()
    opts.verify_each_pass = true
    f := BuildAndOptimizeO2(a, &m, 0, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f).Must()

    // Both `I32Mul` (`a * b`) and `LoadMemBase` must have hoisted OUTSIDE the loop (`loop_depth == 0`)!
    // Meanwhile `I32DivS` must remain INSIDE the loop (`loop_depth >= 1`)!
    var mul_in_loop := 0
    var base_in_loop := 0
    var div_in_loop := 0
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        in_lp := f.blocks[bi].loop_depth > 0
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            op := f.insts[Cast[int](id)].op
            if op == IrOp.I32Mul && in_lp {
                mul_in_loop += 1
            }
            if op == IrOp.LoadMemBase && in_lp {
                base_in_loop += 1
            }
            if op == IrOp.I32DivS && in_lp {
                div_in_loop += 1
            }
            id = f.insts[Cast[int](id)].next
        }
    }
    Assert(mul_in_loop == 0)
    Assert(base_in_loop == 0)
    Assert(CountOp(&f, IrOp.I32Mul) == 1)
    Assert(CountOp(&f, IrOp.LoadMemBase) == 1)
    Assert(div_in_loop == 1)
}

test "opt: BCE eliminates constant-in-bounds, dominated checks, and counted-loop IV checks" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // 1. Constant-in-bounds check (off 100, 4B <= 65536) eliminated; out-of-bounds (off 65536) kept!
    //    Plus dominated checks: load(idx, off=12) followed by load(idx, off=0) -> only 1 check for `idx`!
    var code := WasmBuf.New(a)
    code.B(wasm.OpI32Const)
    code.I32(100)
    code.B(wasm.OpI32Load)
    code.U32(2)
    code.U32(0)

    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Load)
    code.U32(2)
    code.U32(12)
    code.B(wasm.OpI32Add)

    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Load)
    code.U32(2)
    code.U32(0)
    code.B(wasm.OpI32Add)

    code.B(wasm.OpI32Const)
    code.I32(65_536)
    code.B(wasm.OpI32Load)
    code.U32(2)
    code.U32(0)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpEnd)

    p1: [1]u8 = [0x7F]
    r1: [1]u8 = [0x7F]
    nl: [1]u8 = [0x00]
    bytes := BuildTestModule(a, p1[..], r1[..], nl[..], code.out.Items(), true, false, false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    var opts := OptOptions.Default()
    opts.verify_each_pass = true
    var f := BuildFunc(a, &m, 0, BuildOptions.Default(false)).Must()
    Assert(CountOp(&f, IrOp.BoundsCheck) == 4)
    OptimizeO2(a, mut f, &m, opts).Must()
    VerifyFunc(&f).Must()
    // Eliminated: const 100 (in bounds) + dominated `idx+0`! Remaining: `idx+12` + const 65536 = 2!
    Assert(CountOp(&f, IrOp.BoundsCheck) == 2)

    // 2. Counted loop IV BCE: `for (i = 0; i < 100; i += 1) acc += i32.load(i << 2)` on 1-page memory (65536B)
    //    Since max byte = 99*4 + 4 = 400 <= 65536, interior BoundsCheck is completely eliminated!
    var code2 := WasmBuf.New(a)
    code2.B(wasm.OpBlock)
    code2.B(0x40)
    code2.B(wasm.OpLoop)
    code2.B(0x40)
    // if i >=u 100 break
    code2.B(wasm.OpLocalGet)
    code2.U32(0)
    code2.B(wasm.OpI32Const)
    code2.I32(100)
    code2.B(wasm.OpI32GeU)
    code2.B(wasm.OpBrIf)
    code2.U32(1)
    // acc += i32.load(i << 2)
    code2.B(wasm.OpLocalGet)
    code2.U32(1)
    code2.B(wasm.OpLocalGet)
    code2.U32(0)
    code2.B(wasm.OpI32Const)
    code2.I32(2)
    code2.B(wasm.OpI32Shl)
    code2.B(wasm.OpI32Load)
    code2.U32(2)
    code2.U32(0)
    code2.B(wasm.OpI32Add)
    code2.B(wasm.OpLocalSet)
    code2.U32(1)
    // i += 1; br loop
    code2.B(wasm.OpLocalGet)
    code2.U32(0)
    code2.B(wasm.OpI32Const)
    code2.I32(1)
    code2.B(wasm.OpI32Add)
    code2.B(wasm.OpLocalSet)
    code2.U32(0)
    code2.B(wasm.OpBr)
    code2.U32(0)
    code2.B(wasm.OpEnd)
    code2.B(wasm.OpEnd)
    code2.B(wasm.OpLocalGet)
    code2.U32(1)
    code2.B(wasm.OpEnd)

    no_p: [0]u8 = []
    locs2: [3]u8 = [0x01, 0x02, 0x7F]
    bytes2 := BuildTestModule(a, no_p[..], r1[..], locs2[..], code2.out.Items(), true, false, false)
    var m2 := wasm.ValidateModule(alloc, bytes2).Must()
    defer m2.Free(alloc)

    var f2 := BuildFunc(a, &m2, 0, BuildOptions.Default(false)).Must()
    Assert(CountOp(&f2, IrOp.BoundsCheck) == 1)
    OptimizeO2(a, mut f2, &m2, opts).Must()
    VerifyFunc(&f2).Must()
    Assert(CountOp(&f2, IrOp.BoundsCheck) == 0)
}

test "opt: small-callee inlining + post-inline constant folding + recursion guard + ADCE" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var mb := WasmBuf.New(a)
    mb.Header()
    // Type 0: (i32, i32) -> (i32); Type 1: () -> (i32); Type 2: (i32) -> (i32)
    var tsec := WasmBuf.New(a)
    tsec.U32(3)
    tsec.B(0x60)
    tsec.U32(2)
    tsec.B(0x7F)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.B(0x60)
    tsec.U32(0)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F)
    mb.Section(wasm.SecType, tsec.out.Items())

    // Func 0 (type 0): helper `(a + b) * 2`
    // Func 1 (type 1): caller `call 0(10, 5)` -> inlines & folds to `30`!
    // Func 2 (type 2): self-recursive `if (n <= 1) return 1; else return n * call 2(n - 1)`
    var fsec := WasmBuf.New(a)
    fsec.U32(3)
    fsec.U32(0)
    fsec.U32(1)
    fsec.U32(2)
    mb.Section(wasm.SecFunction, fsec.out.Items())

    var b0 := WasmBuf.New(a)
    b0.B(0x00)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpLocalGet)
    b0.U32(1)
    b0.B(wasm.OpI32Add)
    b0.B(wasm.OpI32Const)
    b0.I32(2)
    b0.B(wasm.OpI32Mul)
    b0.B(wasm.OpEnd)

    var b1 := WasmBuf.New(a)
    b1.B(0x00)
    b1.B(wasm.OpI32Const)
    b1.I32(10)
    b1.B(wasm.OpI32Const)
    b1.I32(5)
    b1.B(wasm.OpCall)
    b1.U32(0)
    b1.B(wasm.OpEnd)

    var b2 := WasmBuf.New(a)
    b2.B(0x00)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpI32Const)
    b2.I32(1)
    b2.B(wasm.OpI32LeS)
    b2.B(wasm.OpIf)
    b2.B(0x7F)
    b2.B(wasm.OpI32Const)
    b2.I32(1)
    b2.B(wasm.OpElse)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpI32Const)
    b2.I32(1)
    b2.B(wasm.OpI32Sub)
    b2.B(wasm.OpCall)
    b2.U32(2)
    b2.B(wasm.OpI32Mul)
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

    var m := wasm.ValidateModule(alloc, mb.Done()).Must()
    defer m.Free(alloc)

    var opts := OptOptions.Default()
    opts.verify_each_pass = true

    // Caller func 1 inlines func 0 and folds `(10 + 5) * 2 -> 30` with 0 Calls left!
    f1 := BuildAndOptimizeO2(a, &m, 1, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f1).Must()
    Assert(CountOp(&f1, IrOp.Call) == 0)
    Assert(f1.LiveBlockCount() == 1)
    Assert(f1.LiveInstCount() == 1)
    Assert(f1.insts[Cast[int](f1.blocks[0].first_inst)].op == IrOp.ConstI32)
    Assert(f1.insts[Cast[int](f1.blocks[0].first_inst)].imm == 30)

    // Self-recursive func 2 preserves its recursive Call cleanly without infinite expansion.
    f2 := BuildAndOptimizeO2(a, &m, 2, BuildOptions.Default(true), opts).Must()
    VerifyFunc(&f2).Must()
    Assert(CountOp(&f2, IrOp.Call) == 1)
}
