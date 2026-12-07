// Unit tests for `oct_jit.wasm_ir`: core IR data model, single-pass Wasm Core 2.0 + SIMD128
// -> SSA IR builder (arithmetic, loops, multi-value blocks, if/else, br_table, globals,
// guarded & explicit-bounds memory, calls, tail calls, SIMD128), negative verifier checks, and G1 safety.

import oct_front.wasm

// Lightweight Wasm binary encoder for building spec-valid test modules in an arena.
struct WasmBuf {
    out: List[u8]
}

WasmBuf.New(a: &Arena): WasmBuf from a {
    return WasmBuf(out: List[u8].New(a))
}

WasmBuf.B(mut self, v: u8) {
    // INVARIANT W1-TEST: bounded test-builder arena allocation does not OOM.
    self.out.Push(v).Must()
}

WasmBuf.Bytes(mut self, xs: []u8) {
    // INVARIANT W1-TEST: bounded test-builder arena allocation does not OOM.
    self.out.Extend(xs).Must()
}

WasmBuf.Header(mut self) {
    self.Bytes(wasm.WasmMagic[..])
    self.Bytes(wasm.WasmVersion1[..])
}

WasmBuf.U32(mut self, val: u32) {
    var v := val
    for {
        var b := Trunc[u8](v & 0x7F)
        v = v >> 7
        if v != 0 {
            b = b | 0x80
        }
        self.B(b)
        if v == 0 {
            break
        }
    }
}

WasmBuf.I32(mut self, val: i32) {
    var v := val
    for {
        var b := Trunc[u8](Trunc[u32](v) & 0x7F)
        v = v >> 7
        done := (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0)
        if !done {
            b = b | 0x80
        }
        self.B(b)
        if done {
            break
        }
    }
}

WasmBuf.I64(mut self, val: i64) {
    var v := val
    for {
        var b := Trunc[u8](Trunc[u64](v) & 0x7F)
        v = v >> 7
        done := (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0)
        if !done {
            b = b | 0x80
        }
        self.B(b)
        if done {
            break
        }
    }
}

WasmBuf.F32Bits(mut self, bits: u32) {
    self.B(Trunc[u8](bits))
    self.B(Trunc[u8](bits >> 8))
    self.B(Trunc[u8](bits >> 16))
    self.B(Trunc[u8](bits >> 24))
}

WasmBuf.F64Bits(mut self, bits: u64) {
    for i in 0..8 {
        self.B(Trunc[u8](bits >> (Trunc[u64](i) * 8)))
    }
}

WasmBuf.Section(mut self, id: u8, payload: []u8) {
    self.B(id)
    self.U32(Trunc[u32](payload.Len()))
    self.Bytes(payload)
}

WasmBuf.Done(self): []u8 from self {
    WasmBuf(out) := self
    return out.Done()[..]
}

// Helper: builds a minimal 1-function Wasm module with optional 1-page memory and 2 globals
// (global 0: immutable i32 = 42, global 1: mutable i32 = 0) and 1 funcref table.
BuildTestModule(
    a: &Arena,
    params: []u8,
    results: []u8,
    locals_bytes: []u8,
    code: []u8,
    with_mem: bool,
    with_globals: bool,
    with_table: bool,
): []u8 from a {
    var m := WasmBuf.New(a)
    m.Header()

    // Type section: type 0 = func sig, type 1 = (i32) -> (i32, i64) multi-value helper sig.
    var tsec := WasmBuf.New(a)
    tsec.U32(2)
    tsec.B(0x60)
    tsec.U32(Trunc[u32](params.Len()))
    tsec.Bytes(params)
    tsec.U32(Trunc[u32](results.Len()))
    tsec.Bytes(results)
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.U32(2)
    tsec.B(0x7F)
    tsec.B(0x7E)
    m.Section(wasm.SecType, tsec.out.Items())

    // Function section: 1 func of type 0.
    var fsec := WasmBuf.New(a)
    fsec.U32(1)
    fsec.U32(0)
    m.Section(wasm.SecFunction, fsec.out.Items())

    if with_table {
        var tbl := WasmBuf.New(a)
        tbl.U32(1)
        tbl.B(0x70)
        tbl.B(0x00)
        tbl.U32(4)
        m.Section(wasm.SecTable, tbl.out.Items())
    }

    if with_mem {
        var mem := WasmBuf.New(a)
        mem.U32(1)
        mem.B(0x01)
        mem.U32(1)
        mem.U32(16)
        m.Section(wasm.SecMemory, mem.out.Items())
    }

    if with_globals {
        var gsec := WasmBuf.New(a)
        gsec.U32(2)
        // global 0: immutable i32 = 42
        gsec.B(0x7F)
        gsec.B(0x00)
        gsec.B(wasm.OpI32Const)
        gsec.I32(42)
        gsec.B(wasm.OpEnd)
        // global 1: mutable i32 = 0
        gsec.B(0x7F)
        gsec.B(0x01)
        gsec.B(wasm.OpI32Const)
        gsec.I32(0)
        gsec.B(wasm.OpEnd)
        m.Section(wasm.SecGlobal, gsec.out.Items())
    }

    // Code section.
    var body := WasmBuf.New(a)
    body.Bytes(locals_bytes)
    body.Bytes(code)
    var csec := WasmBuf.New(a)
    csec.U32(1)
    csec.U32(Trunc[u32](body.out.Len()))
    csec.Bytes(body.out.Items())
    m.Section(wasm.SecCode, csec.out.Items())

    return m.Done()
}

// Helper: counts live instructions with opcode `op` across all live blocks of `f`.
CountOp(f: &Func, op: IrOp): int {
    var cnt := 0
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            if f.insts[Cast[int](id)].op == op {
                cnt += 1
            }
            id = f.insts[Cast[int](id)].next
        }
    }
    return cnt
}

// Helper: counts live instructions with opcode `op` inside a single block `b`.
CountOpInBlock(f: &Func, b: BlockId, op: IrOp): int {
    var cnt := 0
    var id := f.blocks[Cast[int](b)].first_inst
    for id != NoInst {
        if f.insts[Cast[int](id)].op == op {
            cnt += 1
        }
        id = f.insts[Cast[int](id)].next
    }
    return cnt
}

test "wasm_ir layer witness, Const128, and packed immediates round-trip" {
    Assert(Layer() >= 3)
    Assert(IrType.I32.ByteSize() == 4)
    Assert(IrType.I64.ByteSize() == 8)
    Assert(IrType.V128.ByteSize() == 16)
    Assert(IrType.Ref.ByteSize() == 8)

    raw16: [16]u8 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    c := Const128.FromBytes(raw16)
    back := c.ToBytes()
    for i in 0..16 {
        Assert(back[i] == raw16[i])
    }

    p := PackMemImm2(3, 4, 11, 213)
    Assert(UnpackMemIdx(p) == 3)
    Assert(UnpackMemAlign(p) == 4)
    Assert(UnpackMemLane(p) == 11)
    Assert(UnpackMemSub(p) == 213)

    pi := PackIndexedImm2(0, 2, 3, IndexedI64W32U)
    Assert(UnpackMemIdx(pi) == 0)
    Assert(UnpackMemAlign(pi) == 2)
    Assert(UnpackIndexedScaleLog2(pi) == 3)
    Assert(UnpackIndexedKind(pi) == IndexedI64W32U)

    for cc in 0..10 {
        c8 := Trunc[u8](cc)
        Assert(InvertCmpCC(InvertCmpCC(c8)) == c8)
        Assert(SwapCmpCC(SwapCmpCC(c8)) == c8)
    }
}

test "wasm_ir builds and verifies arithmetic, conversions, and saturating truncs" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var code := WasmBuf.New(a)
    // (a + b) * (a - b) + i32.trunc_sat_f64_s(f64.convert_i32_s(a))
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpI32Sub)
    code.B(wasm.OpI32Mul)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpF64ConvertI32S)
    code.B(wasm.OpPrefixFc)
    code.U32(wasm.FcI32TruncSatF64S)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpEnd)

    params: [2]u8 = [0x7F, 0x7F]
    results: [1]u8 = [0x7F]
    no_locs: [1]u8 = [0x00]
    bytes := BuildTestModule(a, params[..], results[..], no_locs[..], code.out.Items(), false, false, false)

    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    f := BuildFunc(a, &m, 0, BuildOptions.Default(true)).Must()
    VerifyFunc(&f).Must()
    Assert(CountOp(&f, IrOp.I32Add) == 2)
    Assert(CountOp(&f, IrOp.I32Mul) == 1)
    Assert(CountOp(&f, IrOp.I32TruncSatF64S) == 1)
}

test "wasm_ir minimal SSA loop creates params ONLY for modified locals" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // params: (n: i32, unused_ro: i32); locals: (sum: i32, i: i32, untouched: i32)
    // loop modifies ONLY local 2 (sum) and local 3 (i); locals 0, 1, 4 are untouched!
    var code := WasmBuf.New(a)
    code.B(wasm.OpLoop)
    code.B(0x40)
    // sum = sum + i + unused_ro
    code.B(wasm.OpLocalGet)
    code.U32(2)
    code.B(wasm.OpLocalGet)
    code.U32(3)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalSet)
    code.U32(2)
    // i = i + 1
    code.B(wasm.OpLocalGet)
    code.U32(3)
    code.B(wasm.OpI32Const)
    code.I32(1)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpLocalTee)
    code.U32(3)
    // br_if 0 (i <u n)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32LtU)
    code.B(wasm.OpBrIf)
    code.U32(0)
    code.B(wasm.OpEnd)
    code.B(wasm.OpLocalGet)
    code.U32(2)
    code.B(wasm.OpLocalGet)
    code.U32(4)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpEnd)

    params: [2]u8 = [0x7F, 0x7F]
    results: [1]u8 = [0x7F]
    locs: [3]u8 = [0x01, 0x03, 0x7F]
    bytes := BuildTestModule(a, params[..], results[..], locs[..], code.out.Items(), false, false, false)

    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    f := BuildFunc(a, &m, 0, BuildOptions.Default(true)).Must()
    VerifyFunc(&f).Must()

    // Locate the loop header and assert it has EXACTLY 2 block parameters (sum and i, NOT all 5 locals!).
    var hdr_count := 0
    for bi in 0..f.blocks.Len() {
        if !f.blocks[bi].dead && f.blocks[bi].is_loop_header {
            hdr_count += 1
            Assert(f.blocks[bi].params_len == 2)
            Assert(f.blocks[bi].loop_depth == 1)
        }
    }
    Assert(hdr_count == 1)
}

test "wasm_ir multi-value block, if/else, if-without-else, and dead tail skipping" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // block (type 1: (i32) -> (i32, i64)) with if/else and unreachable tail after br
    var code := WasmBuf.New(a)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpBlock)
    code.B(0x01) // type 1: (i32) -> (i32, i64)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpIf)
    code.B(0x01) // (i32) -> (i32, i64)
    code.B(wasm.OpI32Const)
    code.I32(1)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpI64Const)
    code.I64(100)
    code.B(wasm.OpBr)
    code.U32(1) // branch directly out of enclosing block
    // Unreachable tail inside `then` (skipped cleanly by builder!)
    code.B(wasm.OpI32Const)
    code.I32(999)
    code.B(wasm.OpDrop)
    code.B(wasm.OpElse)
    code.B(wasm.OpI32Const)
    code.I32(2)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpI64Const)
    code.I64(200)
    code.B(wasm.OpEnd)
    code.B(wasm.OpEnd)
    // Stack now has (i32, i64); wrap i64 and add.
    code.B(wasm.OpI32WrapI64)
    code.B(wasm.OpI32Add)
    // Also test if-without-else mutating local 0.
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpIf)
    code.B(0x40)
    code.B(wasm.OpI32Const)
    code.I32(7)
    code.B(wasm.OpLocalSet)
    code.U32(0)
    code.B(wasm.OpEnd)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpEnd)

    params: [1]u8 = [0x7F]
    results: [1]u8 = [0x7F]
    no_locs: [1]u8 = [0x00]
    bytes := BuildTestModule(a, params[..], results[..], no_locs[..], code.out.Items(), false, false, false)

    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    f := BuildFunc(a, &m, 0, BuildOptions.Default(true)).Must()
    VerifyFunc(&f).Must()
    // Dead tail `i32.const 999` must not have been emitted.
    for bi in 0..f.blocks.Len() {
        if f.blocks[bi].dead {
            continue
        }
        var id := f.blocks[bi].first_inst
        for id != NoInst {
            if f.insts[Cast[int](id)].op == IrOp.ConstI32 {
                Assert(f.insts[Cast[int](id)].imm != 999)
            }
            id = f.insts[Cast[int](id)].next
        }
    }
}

test "wasm_ir br_table with multiple blocks and FuncRoot return target" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var code := WasmBuf.New(a)
    code.B(wasm.OpBlock)
    code.B(0x7F)
    code.B(wasm.OpBlock)
    code.B(0x7F)
    code.B(wasm.OpI32Const)
    code.I32(10)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpBrTable)
    code.U32(2)
    code.U32(0) // case 0 -> inner block
    code.U32(1) // case 1 -> outer block
    code.U32(2) // default -> function return!
    code.B(wasm.OpEnd)
    code.B(wasm.OpI32Const)
    code.I32(1)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpEnd)
    code.B(wasm.OpI32Const)
    code.I32(2)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpEnd)

    params: [1]u8 = [0x7F]
    results: [1]u8 = [0x7F]
    no_locs: [1]u8 = [0x00]
    bytes := BuildTestModule(a, params[..], results[..], no_locs[..], code.out.Items(), false, false, false)

    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    f := BuildFunc(a, &m, 0, BuildOptions.Default(true)).Must()
    VerifyFunc(&f).Must()
    Assert(f.jump_tables.Len() == 1)
    Assert(f.JumpTableEntries(0).Len() == 2)
}

test "wasm_ir memory guarded vs explicit bounds, globals, and tables" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var code := WasmBuf.New(a)
    // store i32 at (idx, off=4), load i32 at (idx, off=4), add immutable global 0 + mutable global 1
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpGlobalGet)
    code.U32(0)
    code.B(wasm.OpI32Store)
    code.U32(2)
    code.U32(4)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Load)
    code.U32(2)
    code.U32(4)
    code.B(wasm.OpGlobalGet)
    code.U32(1)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpGlobalSet)
    code.U32(1)
    code.B(wasm.OpGlobalGet)
    code.U32(1)
    code.B(wasm.OpPrefixFc)
    code.U32(wasm.FcTableSize)
    code.U32(0)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpEnd)

    params: [1]u8 = [0x7F]
    results: [1]u8 = [0x7F]
    no_locs: [1]u8 = [0x00]
    bytes := BuildTestModule(a, params[..], results[..], no_locs[..], code.out.Items(), true, true, true)

    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    // Guarded mode: 0 BoundsCheck, 2 LoadMemBase.
    fg := BuildFunc(a, &m, 0, BuildOptions.Default(true)).Must()
    VerifyFunc(&fg).Must()
    Assert(CountOp(&fg, IrOp.BoundsCheck) == 0)
    Assert(CountOp(&fg, IrOp.LoadMemBase) == 2)
    Assert(CountOp(&fg, IrOp.TableSize) == 1)

    // Non-guarded Compact mode: 2 BoundsCheck + 2 LoadMemSize.
    fc := BuildFunc(a, &m, 0, BuildOptions.Default(false)).Must()
    VerifyFunc(&fc).Must()
    Assert(CountOp(&fc, IrOp.BoundsCheck) == 2)
    Assert(CountOp(&fc, IrOp.LoadMemSize) == 2)
}

test "wasm_ir calls, call_indirect, and tail calls (return_call / return_call_indirect)" (sys: &System) {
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

    // 3 functions of type 0
    var fsec := WasmBuf.New(a)
    fsec.U32(3)
    fsec.U32(0)
    fsec.U32(0)
    fsec.U32(0)
    mb.Section(wasm.SecFunction, fsec.out.Items())

    // 1 funcref table
    var tbl := WasmBuf.New(a)
    tbl.U32(1)
    tbl.B(0x70)
    tbl.B(0x00)
    tbl.U32(4)
    mb.Section(wasm.SecTable, tbl.out.Items())

    // Func 0: call 1 + call_indirect type 0 table 0
    var b0 := WasmBuf.New(a)
    b0.B(0x00)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpCall)
    b0.U32(1)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpCallIndirect)
    b0.U32(0)
    b0.U32(0)
    b0.B(wasm.OpEnd)

    // Func 1: return_call 2
    var b1 := WasmBuf.New(a)
    b1.B(0x00)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpReturnCall)
    b1.U32(2)
    b1.B(wasm.OpEnd)

    // Func 2: return_call_indirect type 0 table 0
    var b2 := WasmBuf.New(a)
    b2.B(0x00)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpReturnCallIndirect)
    b2.U32(0)
    b2.U32(0)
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

    f0 := BuildFunc(a, &m, 0, BuildOptions.Default(true)).Must()
    VerifyFunc(&f0).Must()
    Assert(CountOp(&f0, IrOp.Call) == 1)
    Assert(CountOp(&f0, IrOp.CallIndirect) == 1)

    f1 := BuildFunc(a, &m, 1, BuildOptions.Default(true)).Must()
    VerifyFunc(&f1).Must()
    match f1.blocks[0].term {
        .ReturnCall(func_idx, args_off: _, args_len) {
            Assert(func_idx == 2)
            Assert(args_len == 1)
        }
        _ { Assert(false) }
    }

    f2 := BuildFunc(a, &m, 2, BuildOptions.Default(true)).Must()
    VerifyFunc(&f2).Must()
    match f2.blocks[0].term {
        .ReturnCallIndirect(type_idx, table_idx, callee: _, args_off: _, args_len) {
            Assert(type_idx == 0 && table_idx == 0 && args_len == 1)
        }
        _ { Assert(false) }
    }
}

test "wasm_ir builds and verifies full SIMD128 instruction families" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var code := WasmBuf.New(a)
    // v0 = v128.load(addr=0)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpPrefixFd)
    code.U32(wasm.SimdV128Load)
    code.U32(4)
    code.U32(0)
    // v1 = v128.const 16 bytes
    code.B(wasm.OpPrefixFd)
    code.U32(wasm.SimdV128Const)
    for i in 0..16 {
        code.B(Trunc[u8](i + 1))
    }
    // v2 = i8x16.shuffle(v0, v1, mask)
    code.B(wasm.OpPrefixFd)
    code.U32(wasm.SimdI8x16Shuffle)
    for i in 0..16 {
        code.B(Trunc[u8](i * 2))
    }
    // v3 = i32x4.splat(local 0)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpPrefixFd)
    code.U32(wasm.SimdI32x4Splat)
    // v4 = i32x4.add(v2, v3)
    code.B(wasm.OpPrefixFd)
    code.U32(wasm.SimdI32x4Add)
    // v5 = i32x4.shl(v4, 2)
    code.B(wasm.OpI32Const)
    code.I32(2)
    code.B(wasm.OpPrefixFd)
    code.U32(wasm.SimdI32x4Shl)
    // v6 = i32x4.replace_lane 1 (v5, local 0)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpPrefixFd)
    code.U32(wasm.SimdI32x4ReplaceLane)
    code.B(1)
    // v7 = v128.bitselect(v6, v6, v6) via local 1
    code.B(wasm.OpLocalTee)
    code.U32(1)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpPrefixFd)
    code.U32(wasm.SimdV128Bitselect)
    // v8 = f32x4.sqrt(v7)
    code.B(wasm.OpPrefixFd)
    code.U32(wasm.SimdF32x4Sqrt)
    // store v8 at (local 0, off=16)
    code.B(wasm.OpLocalTee)
    code.U32(1)
    code.B(wasm.OpDrop)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpPrefixFd)
    code.U32(wasm.SimdV128Store)
    code.U32(4)
    code.U32(16)
    // return i32x4.extract_lane 0 (v8) + v128.any_true(v8)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpPrefixFd)
    code.U32(wasm.SimdI32x4ExtractLane)
    code.B(0)
    code.B(wasm.OpLocalGet)
    code.U32(1)
    code.B(wasm.OpPrefixFd)
    code.U32(wasm.SimdV128AnyTrue)
    code.B(wasm.OpI32Add)
    code.B(wasm.OpEnd)

    params: [1]u8 = [0x7F]
    results: [1]u8 = [0x7F]
    locs: [3]u8 = [0x01, 0x01, 0x7B] // 1 local of v128
    bytes := BuildTestModule(a, params[..], results[..], locs[..], code.out.Items(), true, false, false)

    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    f := BuildFunc(a, &m, 0, BuildOptions.Default(false)).Must()
    VerifyFunc(&f).Must()
    Assert(CountOp(&f, IrOp.SimdLoad) == 1)
    Assert(CountOp(&f, IrOp.SimdStore) == 1)
    Assert(CountOp(&f, IrOp.SimdShuffle) == 1)
    Assert(CountOp(&f, IrOp.SimdSplat) == 1)
    Assert(CountOp(&f, IrOp.SimdBinary) == 1)
    Assert(CountOp(&f, IrOp.SimdShift) == 1)
    Assert(CountOp(&f, IrOp.SimdReplaceLane) == 1)
    Assert(CountOp(&f, IrOp.SimdTernary) == 1)
    Assert(CountOp(&f, IrOp.SimdUnary) == 1)
    Assert(CountOp(&f, IrOp.SimdExtractLane) == 1)
    Assert(CountOp(&f, IrOp.SimdTest) == 1)
    // Const pool holds: zero v128 (for local 1), explicit v128.const, and shuffle mask.
    Assert(f.consts128.Len() == 3)
}

test "wasm_ir verifier rejects malformed IR and BuildFunc is G1 panic-free" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // 1. Out-of-range func_idx fails cleanly without panicking.
    var code := WasmBuf.New(a)
    code.B(wasm.OpI32Const)
    code.I32(1)
    code.B(wasm.OpEnd)
    no_params: [0]u8 = []
    results: [1]u8 = [0x7F]
    no_locs: [1]u8 = [0x00]
    bytes := BuildTestModule(a, no_params[..], results[..], no_locs[..], code.out.Items(), false, false, false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    var got_idx_err := false
    _ = BuildFunc(a, &m, 99, BuildOptions.Default(true)) else e {
        Assert(e.kind == WasmIrErrorKind.InvalidFuncIdx)
        got_idx_err = true
        Func.New(a, 0, 0, 0, BuildOptions.Default(true)).Must()
    }
    Assert(got_idx_err)

    // 2. Verifier catches missing terminator.
    var bad1 := Func.New(a, 0, 0, 0, BuildOptions.Default(true)).Must()
    var v1_err := false
    VerifyFunc(&bad1) else e {
        Assert(e.kind == WasmIrErrorKind.VerifyFailed)
        v1_err = true
    }
    Assert(v1_err)

    // 3. Verifier catches non-dominating SSA value use across sibling branches.
    var bad2 := Func.New(a, 0, 0, 0, BuildOptions.Default(true)).Must()
    bad2.param_types.Push(IrType.I32).Must()
    bad2.result_types.Push(IrType.I32).Must()
    cond := bad2.AddBlockParam(EntryBlock, IrType.I32).Must()
    b_then := bad2.NewBlock().Must()
    b_else := bad2.NewBlock().Must()
    bad2.blocks[0].term = Term.BrIf(
        cond: cond,
        then_blk: b_then,
        then_args_off: 0,
        then_args_len: 0,
        else_blk: b_else,
        else_args_off: 0,
        else_args_len: 0,
    )
    def_id := bad2.AppendInst(b_then, IrOp.ConstI32, IrType.I32, NoVals, 7, 0).Must()
    def_v := bad2.insts[Cast[int](def_id)].result
    rv1: [1]ValId = [def_v]
    r1 := bad2.PushArgs(rv1[..]).Must()
    bad2.blocks[Cast[int](b_then)].term = Term.Return(vals_off: r1.off, vals_len: r1.len)
    // Illegal: `b_else` returns `def_v` defined in sibling `b_then`!
    rv2: [1]ValId = [def_v]
    r2 := bad2.PushArgs(rv2[..]).Must()
    bad2.blocks[Cast[int](b_else)].term = Term.Return(vals_off: r2.off, vals_len: r2.len)
    ComputeCfg(a, mut bad2).Must()
    var v2_err := false
    VerifyFunc(&bad2) else e {
        Assert(e.kind == WasmIrErrorKind.VerifyFailed)
        v2_err = true
    }
    Assert(v2_err)

    // 4. Verifier catches operand type mismatch (`I32Add` given `I64`).
    var bad3 := Func.New(a, 0, 0, 0, BuildOptions.Default(true)).Must()
    bad3.result_types.Push(IrType.I32).Must()
    c64_id := bad3.AppendInst(EntryBlock, IrOp.ConstI64, IrType.I64, NoVals, 1, 0).Must()
    c64 := bad3.insts[Cast[int](c64_id)].result
    c32_id := bad3.AppendInst(EntryBlock, IrOp.ConstI32, IrType.I32, NoVals, 2, 0).Must()
    c32 := bad3.insts[Cast[int](c32_id)].result
    add_args: [2]ValId = [c64, c32]
    add_id := bad3.AppendInst(EntryBlock, IrOp.I32Add, IrType.I32, add_args[..], 0, 0).Must()
    add_v := bad3.insts[Cast[int](add_id)].result
    rv3: [1]ValId = [add_v]
    r3 := bad3.PushArgs(rv3[..]).Must()
    bad3.blocks[0].term = Term.Return(vals_off: r3.off, vals_len: r3.len)
    ComputeCfg(a, mut bad3).Must()
    var v3_err := false
    VerifyFunc(&bad3) else e {
        Assert(e.kind == WasmIrErrorKind.VerifyFailed)
        v3_err = true
    }
    Assert(v3_err)
}
