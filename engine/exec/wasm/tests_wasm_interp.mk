// Comprehensive Core 2.0 + Tail-Call + Bulk-Memory + Reference-Types unit tests for `oct_exec.wasm`.
// Tests standalone `WasmStore` + Tier 0 `WasmInterp` over `cage.WasmLinearRegion` (zero unsafe, zero CS12 violations).

import front_wasm = oct_front.wasm
import oct_object.string

const NoBytes: [0]u8 = []
const TI32: [1]u8 = [0x7F]
const TI32x2: [2]u8 = [0x7F, 0x7F]
const TI64: [1]u8 = [0x7E]
const TI64x2: [2]u8 = [0x7E, 0x7E]
const TF64: [1]u8 = [0x7C]
const TF64x2: [2]u8 = [0x7C, 0x7C]

// Panic-free WebAssembly binary module builder for tests (CS12 clean: tracks `ok` instead of `.Must()`).
struct WasmBin {
    out: List[u8]
    ok: bool
}

WasmBin.New(a: &Arena): WasmBin from a {
    return WasmBin(out: List[u8].New(a), ok: true)
}

WasmBin.B(mut self, v: u8) {
    self.out.Push(v) else {
        self.ok = false
    }
}

WasmBin.Bytes(mut self, xs: []u8) {
    self.out.Extend(xs) else {
        self.ok = false
    }
}

WasmBin.Header(mut self) {
    self.Bytes(front_wasm.WasmMagic[..])
    self.Bytes(front_wasm.WasmVersion1[..])
}

WasmBin.U32(mut self, val: u32) {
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

WasmBin.Name(mut self, s: str) {
    bs := s.AsBytes()
    self.U32(Trunc[u32](bs.Len()))
    self.Bytes(bs)
}

WasmBin.Section(mut self, id: u8, payload: []u8) {
    self.B(id)
    self.U32(Trunc[u32](payload.Len()))
    self.Bytes(payload)
}

WasmBin.FuncBody(mut self, locals: []u8, code: []u8) {
    var body_len := Cast[u32](locals.Len() + code.Len() + 1)
    if locals.Len() == 0 {
        body_len = Cast[u32](1 + code.Len() + 1)
    }
    self.U32(body_len)
    if locals.Len() == 0 {
        self.U32(0)
    } else {
        self.Bytes(locals)
    }
    self.Bytes(code)
    self.B(0x0B)
}

WasmBin.Done(self): []u8 from self {
    WasmBin(out, ok: _) := self
    return out.Done()[..]
}

// Builds a single exported function `"f"` module with optional 1-page memory.
BuildExportedFunc(
    a: &Arena,
    params: []u8,
    results: []u8,
    locals: []u8,
    code: []u8,
    with_mem: bool,
): []u8 from a {
    var m := WasmBin.New(a)
    m.Header()

    var ts := WasmBin.New(a)
    ts.U32(1)
    ts.B(0x60)
    ts.U32(Trunc[u32](params.Len()))
    ts.Bytes(params)
    ts.U32(Trunc[u32](results.Len()))
    ts.Bytes(results)
    m.Section(1, ts.Done())

    var fs := WasmBin.New(a)
    fs.U32(1)
    fs.U32(0)
    m.Section(3, fs.Done())

    if with_mem {
        var ms := WasmBin.New(a)
        ms.U32(1)
        ms.B(0x01)
        ms.U32(1)
        ms.U32(4)
        m.Section(5, ms.Done())
    }

    var es := WasmBin.New(a)
    es.U32(if with_mem { u32(2) } else { u32(1) })
    es.Name("f")
    es.B(0x00)
    es.U32(0)
    if with_mem {
        es.Name("mem")
        es.B(0x02)
        es.U32(0)
    }
    m.Section(7, es.Done())

    var cs := WasmBin.New(a)
    cs.U32(1)
    cs.FuncBody(locals, code)
    m.Section(10, cs.Done())

    return m.Done()
}

RunSingleOk(sys: &System, bytes: []u8, args: []WasmVal, ck: mut string.Checks): ?WasmVal {
    alloc := sys.heap.Alloc()
    var store := WasmStore.New(alloc)
    defer store.Free(alloc)
    mod_id := store.AddModule(alloc, bytes) else {
        ck.That(false)
        return none
    }
    var no_imp: [0]WasmImportVal = []
    inst_id := store.Instantiate(alloc, mod_id, no_imp[..]) else {
        ck.That(false)
        return none
    }
    var res := store.CallExport(alloc, inst_id, "f", args) else {
        ck.That(false)
        return none
    }
    defer res.Free(alloc)
    if res.Len() == 0 {
        return some(WasmVal.I32(0))
    }
    return some(res[0])
}

RunSingleTrapIs(sys: &System, bytes: []u8, args: []WasmVal, want: WasmTrap): bool {
    alloc := sys.heap.Alloc()
    var store := WasmStore.New(alloc)
    defer store.Free(alloc)
    mod_id := store.AddModule(alloc, bytes) else {
        return false
    }
    var no_imp: [0]WasmImportVal = []
    inst_id := store.Instantiate(alloc, mod_id, no_imp[..]) else err {
        return match err {
            WasmTrapError(trap) { trap == want }
            _ { false }
        }
    }
    var res := store.CallExport(alloc, inst_id, "f", args) else err {
        return match err {
            WasmTrapError(trap) { trap == want }
            _ { false }
        }
    }
    res.Free(alloc)
    return false
}

ExpectTrap(store: mut WasmStore, alloc: &Alloc into store, inst_id: u32, name: str, args: []WasmVal, want: WasmTrap): bool {
    var res := store.CallExport(alloc, inst_id, name, args) else err {
        return match err {
            WasmTrapError(trap) { trap == want }
            _ { false }
        }
    }
    res.Free(alloc)
    return false
}

// ---- Test 1: Integer Arithmetic, Shifts, Bit Ops, Sign-Extension, and Div/Rem Traps ----

BodyCoreIntOps(sys: &System, ck: mut string.Checks) {
    var a := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer a.Free()

    // i32.div_s: -7 / 2 == -3; INT_MIN / -1 traps IntOverflow; x / 0 traps IntDivByZero.
    m_divs := BuildExportedFunc(&a, TI32x2[..], TI32[..], NoBytes[..], [u8(0x20), 0x00, 0x20, 0x01, 0x6D][..], false)
    if v := RunSingleOk(sys, m_divs, [WasmVal.I32(-7), WasmVal.I32(2)][..], mut *ck) {
        ck.That(v.AsI32() == -3)
    }
    ck.That(RunSingleTrapIs(sys, m_divs, [WasmVal.I32(-2147483648), WasmVal.I32(-1)][..], WasmTrap.IntOverflow))
    ck.That(RunSingleTrapIs(sys, m_divs, [WasmVal.I32(5), WasmVal.I32(0)][..], WasmTrap.IntDivByZero))

    // i32.rem_s: INT_MIN % -1 == 0 (no trap!), -7 % 2 == -1, % 0 traps IntDivByZero.
    m_rems := BuildExportedFunc(&a, TI32x2[..], TI32[..], NoBytes[..], [u8(0x20), 0x00, 0x20, 0x01, 0x6F][..], false)
    if v := RunSingleOk(sys, m_rems, [WasmVal.I32(-2147483648), WasmVal.I32(-1)][..], mut *ck) {
        ck.That(v.AsI32() == 0)
    }
    if v := RunSingleOk(sys, m_rems, [WasmVal.I32(-7), WasmVal.I32(2)][..], mut *ck) {
        ck.That(v.AsI32() == -1)
    }
    ck.That(RunSingleTrapIs(sys, m_rems, [WasmVal.I32(1), WasmVal.I32(0)][..], WasmTrap.IntDivByZero))

    // i64.div_s & rem_s edge cases.
    i64_min := I64MinVal
    m_div64 := BuildExportedFunc(&a, TI64x2[..], TI64[..], NoBytes[..], [u8(0x20), 0x00, 0x20, 0x01, 0x7F][..], false)
    if v := RunSingleOk(sys, m_div64, [WasmVal.I64(-100), WasmVal.I64(7)][..], mut *ck) {
        ck.That(v.AsI64() == -14)
    }
    ck.That(RunSingleTrapIs(sys, m_div64, [WasmVal.I64(i64_min), WasmVal.I64(-1)][..], WasmTrap.IntOverflow))
    m_rem64 := BuildExportedFunc(&a, TI64x2[..], TI64[..], NoBytes[..], [u8(0x20), 0x00, 0x20, 0x01, 0x81][..], false)
    if v := RunSingleOk(sys, m_rem64, [WasmVal.I64(i64_min), WasmVal.I64(-1)][..], mut *ck) {
        ck.That(v.AsI64() == 0)
    }

    // i32.clz, ctz, popcnt (including 0), rotl, shift masking (shift by 33 == shift by 1).
    m_bits := BuildExportedFunc(
        &a,
        TI32[..],
        TI32[..],
        NoBytes[..],
        [u8(0x20), 0x00, 0x67, 0x20, 0x00, 0x68, 0x41, 0xE4, 0x00, 0x6C, 0x6A, 0x20, 0x00, 0x69, 0x41, 0x90, 0xCE, 0x00, 0x6C, 0x6A][..],
        false,
    )
    if v := RunSingleOk(sys, m_bits, [WasmVal.I32(0)][..], mut *ck) {
        ck.That(v.AsI32() == 32 + 3200)
    }
    if v := RunSingleOk(sys, m_bits, [WasmVal.I32(0x0000_00F0)][..], mut *ck) {
        ck.That(v.AsI32() == 24 + 400 + 40000)
    }

    m_rotl := BuildExportedFunc(&a, TI32x2[..], TI32[..], NoBytes[..], [u8(0x20), 0x00, 0x20, 0x01, 0x77][..], false)
    if v := RunSingleOk(sys, m_rotl, [WasmVal.I32(Trunc[i32](u32(0x8000_0001))), WasmVal.I32(33)][..], mut *ck) {
        ck.That(v.AsU32() == 0x0000_0003)
    }

    // Sign-extension ops: i32.extend8_s(0x1280) == -128, i64.extend32_s(0x8000_0000) == -2147483648.
    m_ext8 := BuildExportedFunc(&a, TI32[..], TI32[..], NoBytes[..], [u8(0x20), 0x00, 0xC0][..], false)
    if v := RunSingleOk(sys, m_ext8, [WasmVal.I32(0x1280)][..], mut *ck) {
        ck.That(v.AsI32() == -128)
    }
    m_ext32 := BuildExportedFunc(&a, TI64[..], TI64[..], NoBytes[..], [u8(0x20), 0x00, 0xC4][..], false)
    if v := RunSingleOk(sys, m_ext32, [WasmVal.I64(Trunc[i64](u64(0x0000_0000_8000_0000)))][..], mut *ck) {
        ck.That(v.AsI64() == -2147483648)
    }
}

// ---- Test 2: IEEE-754 Float Ops, NaN, Trapping & Saturating Truncations ----

BodyCoreFloatOps(sys: &System, ck: mut string.Checks) {
    var a := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer a.Free()

    neg_zero := WasmVal.F64Bits(0x8000_0000_0000_0000)
    pos_zero := WasmVal.F64Bits(0x0000_0000_0000_0000)
    qnan := WasmVal.F64Bits(0x7FF8_0000_0000_0001)
    m_min := BuildExportedFunc(&a, TF64x2[..], TF64[..], NoBytes[..], [u8(0x20), 0x00, 0x20, 0x01, 0xA4][..], false)
    if v := RunSingleOk(sys, m_min, [neg_zero, pos_zero][..], mut *ck) {
        ck.That(v.lo == 0x8000_0000_0000_0000)
    }
    if v := RunSingleOk(sys, m_min, [pos_zero, neg_zero][..], mut *ck) {
        ck.That(v.lo == 0x8000_0000_0000_0000)
    }
    if v := RunSingleOk(sys, m_min, [qnan, WasmVal.F64(1.0)][..], mut *ck) {
        ck.That(v.lo == CanonNanF64Bits)
    }
    m_max := BuildExportedFunc(&a, TF64x2[..], TF64[..], NoBytes[..], [u8(0x20), 0x00, 0x20, 0x01, 0xA5][..], false)
    if v := RunSingleOk(sys, m_max, [neg_zero, pos_zero][..], mut *ck) {
        ck.That(v.lo == 0)
    }

    // f64.nearest ties-to-even: 2.5 -> 2.0, 3.5 -> 4.0, -0.5 -> -0.0.
    m_near := BuildExportedFunc(&a, TF64[..], TF64[..], NoBytes[..], [u8(0x20), 0x00, 0x9E][..], false)
    if v := RunSingleOk(sys, m_near, [WasmVal.F64(2.5)][..], mut *ck) {
        ck.That(v.AsF64() == 2.0)
    }
    if v := RunSingleOk(sys, m_near, [WasmVal.F64(3.5)][..], mut *ck) {
        ck.That(v.AsF64() == 4.0)
    }
    if v := RunSingleOk(sys, m_near, [WasmVal.F64(-0.5)][..], mut *ck) {
        ck.That(v.lo == 0x8000_0000_0000_0000)
    }

    // f64.abs preserves NaN payload while clearing sign bit.
    m_abs := BuildExportedFunc(&a, TF64[..], TF64[..], NoBytes[..], [u8(0x20), 0x00, 0x99][..], false)
    if v := RunSingleOk(sys, m_abs, [WasmVal.F64Bits(0xFFF8_1234_5678_9ABC)][..], mut *ck) {
        ck.That(v.lo == 0x7FF8_1234_5678_9ABC)
    }

    // Trapping i64.trunc_f64_s boundaries: -2^63 ok, +2^63 traps IntOverflow, NaN traps InvalidConversion.
    m_tr64s := BuildExportedFunc(&a, TF64[..], TI64[..], NoBytes[..], [u8(0x20), 0x00, 0xB0][..], false)
    if v := RunSingleOk(sys, m_tr64s, [WasmVal.F64(-9223372036854775808.0)][..], mut *ck) {
        ck.That(v.lo == 0x8000_0000_0000_0000)
    }
    if v := RunSingleOk(sys, m_tr64s, [WasmVal.F64(9223372036854774784.0)][..], mut *ck) {
        ck.That(v.AsI64() == 9223372036854774784)
    }
    ck.That(RunSingleTrapIs(sys, m_tr64s, [WasmVal.F64(9223372036854775808.0)][..], WasmTrap.IntOverflow))
    ck.That(RunSingleTrapIs(sys, m_tr64s, [qnan][..], WasmTrap.InvalidConversion))

    // Saturating i32.trunc_sat_f64_u (0xFC 3): NaN -> 0, -5.0 -> 0, 1e20 -> 0xFFFF_FFFF.
    m_sat := BuildExportedFunc(&a, TF64[..], TI32[..], NoBytes[..], [u8(0x20), 0x00, 0xFC, 0x03][..], false)
    if v := RunSingleOk(sys, m_sat, [qnan][..], mut *ck) {
        ck.That(v.AsU32() == 0)
    }
    if v := RunSingleOk(sys, m_sat, [WasmVal.F64(-5.0)][..], mut *ck) {
        ck.That(v.AsU32() == 0)
    }
    if v := RunSingleOk(sys, m_sat, [WasmVal.F64(1.0e20)][..], mut *ck) {
        ck.That(v.AsU32() == 0xFFFF_FFFF)
    }
}

// ---- Test 3: Multi-Value Control Flow, br_table, Recursion, Tail Calls (5,000 depth) ----

BodyCoreControlAndTailCalls(sys: &System, ck: mut string.Checks) {
    var a := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer a.Free()

    var m := WasmBin.New(&a)
    m.Header()

    var ts := WasmBin.New(&a)
    ts.U32(4)
    ts.Bytes([u8(0x60), 2, 0x7F, 0x7F, 2, 0x7F, 0x7F][..]) // type 0: (i32, i32) -> (i32, i32)
    ts.Bytes([u8(0x60), 1, 0x7F, 1, 0x7F][..])             // type 1: (i32) -> (i32)
    ts.Bytes([u8(0x60), 2, 0x7F, 0x7F, 1, 0x7F][..])       // type 2: (i32, i32) -> (i32)
    ts.Bytes([u8(0x60), 0, 0][..])                         // type 3: () -> ()
    m.Section(1, ts.Done())

    var fs := WasmBin.New(&a)
    fs.U32(4)
    fs.Bytes([u8(0), 1, 2, 3][..])
    m.Section(3, fs.Done())

    var es := WasmBin.New(&a)
    es.U32(4)
    es.Name("swap")
    es.Bytes([u8(0x00), 0][..])
    es.Name("brt")
    es.Bytes([u8(0x00), 1][..])
    es.Name("tail_sum")
    es.Bytes([u8(0x00), 2][..])
    es.Name("blow")
    es.Bytes([u8(0x00), 3][..])
    m.Section(7, es.Done())

    var cs := WasmBin.New(&a)
    cs.U32(4)
    // Func 0: multi-value block returning (b, a)
    cs.FuncBody(NoBytes[..], [u8(0x20), 0x00, 0x20, 0x01, 0x02, 0x00, 0x1A, 0x1A, 0x20, 0x01, 0x20, 0x00, 0x0C, 0x00, 0x0B][..])
    // Func 1: br_table 0->10, 1->20, default->99
    cs.FuncBody(NoBytes[..], [
        u8(0x02), 0x7F,
        0x02, 0x40,
        0x02, 0x40,
        0x02, 0x40,
        0x20, 0x00,
        0x0E, 0x02, 0x00, 0x01, 0x02,
        0x0B,
        0x41, 10, 0x0C, 0x02,
        0x0B,
        0x41, 20, 0x0C, 0x01,
        0x0B,
        0x41, 0xE3, 0x00,
        0x0B,
    ][..])
    // Func 2: tail_sum(n, acc): if n == 0 return acc; return_call 2 (n - 1, acc + n)
    cs.FuncBody(NoBytes[..], [
        u8(0x20), 0x00, 0x45,
        0x04, 0x40,
        0x20, 0x01, 0x0F,
        0x0B,
        0x20, 0x00, 0x41, 0x01, 0x6B,
        0x20, 0x01, 0x20, 0x00, 0x6A,
        0x12, 0x02,
    ][..])
    // Func 3: blow(): call 3
    cs.FuncBody(NoBytes[..], [u8(0x10), 0x03][..])
    m.Section(10, cs.Done())

    alloc := sys.heap.Alloc()
    var store := WasmStore.New(alloc)
    defer store.Free(alloc)
    mod_id := store.AddModule(alloc, m.Done()) else {
        ck.That(false)
        return
    }
    var no_imp: [0]WasmImportVal = []
    inst_id := store.Instantiate(alloc, mod_id, no_imp[..]) else {
        ck.That(false)
        return
    }

    var sw := store.CallExport(alloc, inst_id, "swap", [WasmVal.I32(11), WasmVal.I32(22)][..]) else {
        ck.That(false)
        return
    }
    ck.That(sw.Len() == 2 && sw[0].AsI32() == 22 && sw[1].AsI32() == 11)
    sw.Free(alloc)

    var b0 := store.CallExport(alloc, inst_id, "brt", [WasmVal.I32(0)][..]) else {
        ck.That(false)
        return
    }
    ck.That(b0.Len() == 1 && b0[0].AsI32() == 10)
    b0.Free(alloc)
    var b1 := store.CallExport(alloc, inst_id, "brt", [WasmVal.I32(1)][..]) else {
        ck.That(false)
        return
    }
    ck.That(b1.Len() == 1 && b1[0].AsI32() == 20)
    b1.Free(alloc)
    var b5 := store.CallExport(alloc, inst_id, "brt", [WasmVal.I32(5)][..]) else {
        ck.That(false)
        return
    }
    ck.That(b5.Len() == 1 && b5[0].AsI32() == 99)
    b5.Free(alloc)

    // Deep tail recursion: 5000 iterations (> MaxCallDepth = 1024), sum(1..5000) = 12_502_500.
    var ts_res := store.CallExport(alloc, inst_id, "tail_sum", [WasmVal.I32(5000), WasmVal.I32(0)][..]) else {
        ck.That(false)
        return
    }
    ck.That(ts_res.Len() == 1 && ts_res[0].AsI32() == 12_502_500)
    ts_res.Free(alloc)

    var no_args: [0]WasmVal = []
    ck.That(ExpectTrap(mut store, alloc, inst_id, "blow", no_args[..], WasmTrap.CallStackExhausted))
}

// ---- Test 4: Linear Memory, 64-bit OOB, Bulk Memory, DataDrop, and Guarded WasmLinearRegion ----

BodyCoreMemoryAndBulk(sys: &System, ck: mut string.Checks) {
    var a := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer a.Free()

    var m := WasmBin.New(&a)
    m.Header()

    var ts := WasmBin.New(&a)
    ts.U32(3)
    ts.Bytes([u8(0x60), 1, 0x7F, 1, 0x7F][..])
    ts.Bytes([u8(0x60), 0, 1, 0x7F][..])
    ts.Bytes([u8(0x60), 0, 0][..])
    m.Section(1, ts.Done())

    var ims := WasmBin.New(&a)
    ims.U32(1)
    ims.Name("env")
    ims.Name("mem")
    ims.B(0x02)
    ims.B(0x01)
    ims.U32(1)
    ims.U32(3)
    m.Section(2, ims.Done())

    var fs := WasmBin.New(&a)
    fs.U32(6)
    fs.Bytes([u8(0), 0, 0, 2, 2, 1][..])
    m.Section(3, fs.Done())

    var es := WasmBin.New(&a)
    es.U32(6)
    es.Name("ld32")
    es.Bytes([u8(0x00), 0][..])
    es.Name("oob64")
    es.Bytes([u8(0x00), 1][..])
    es.Name("grow")
    es.Bytes([u8(0x00), 2][..])
    es.Name("bulk")
    es.Bytes([u8(0x00), 3][..])
    es.Name("reinit_dropped")
    es.Bytes([u8(0x00), 4][..])
    es.Name("size")
    es.Bytes([u8(0x00), 5][..])
    m.Section(7, es.Done())

    var dc := WasmBin.New(&a)
    dc.U32(2)
    m.Section(12, dc.Done())

    var cs := WasmBin.New(&a)
    cs.U32(6)
    cs.FuncBody(NoBytes[..], [u8(0x20), 0x00, 0x28, 0x00, 0x00][..])
    cs.FuncBody(NoBytes[..], [u8(0x20), 0x00, 0x28, 0x00, 0x01][..])
    cs.FuncBody(NoBytes[..], [u8(0x20), 0x00, 0x40, 0x00][..])
    cs.FuncBody(NoBytes[..], [
        u8(0x41), 0xE4, 0x00, 0x41, 0xDA, 0x00, 0x41, 0x08, 0xFC, 0x0B, 0x00,
        0x41, 0xE6, 0x00, 0x41, 0xE4, 0x00, 0x41, 0x06, 0xFC, 0x0A, 0x00, 0x00,
        0x41, 0xC8, 0x01, 0x41, 0x00, 0x41, 0x04, 0xFC, 0x08, 0x01, 0x00,
        0xFC, 0x09, 0x01,
        0x41, 0xC8, 0x01, 0x41, 0x00, 0x41, 0x00, 0xFC, 0x08, 0x01, 0x00,
    ][..])
    cs.FuncBody(NoBytes[..], [u8(0x41), 0xC8, 0x01, 0x41, 0x00, 0x41, 0x01, 0xFC, 0x08, 0x01, 0x00][..])
    cs.FuncBody(NoBytes[..], [u8(0x3F), 0x00][..])
    m.Section(10, cs.Done())

    var ds := WasmBin.New(&a)
    ds.U32(2)
    ds.B(0x00)
    ds.Bytes([u8(0x41), 16, 0x0B][..])
    ds.U32(4)
    ds.Bytes("ABCD".AsBytes())
    ds.B(0x01)
    ds.U32(4)
    ds.Bytes("WXYZ".AsBytes())
    m.Section(11, ds.Done())

    alloc := sys.heap.Alloc()
    var store := WasmStore.New(alloc)
    defer store.Free(alloc)
    mem_addr := store.AddMemory(alloc, 1, some(u32(3)), false, true) else {
        ck.That(false)
        return
    }
    mod_id := store.AddModule(alloc, m.Done()) else {
        ck.That(false)
        return
    }
    inst_id := store.Instantiate(alloc, mod_id, [WasmImportVal(kind: WasmExternalKind.Memory, addr: mem_addr)][..]) else {
        ck.That(false)
        return
    }

    var r0 := store.CallExport(alloc, inst_id, "ld32", [WasmVal.I32(16)][..]) else {
        ck.That(false)
        return
    }
    ck.That(r0[0].AsU32() == 0x4443_4241)
    r0.Free(alloc)

    ck.That(ExpectTrap(mut store, alloc, inst_id, "oob64", [WasmVal.I32(-1)][..], WasmTrap.OutOfBoundsMemory))

    var no_args: [0]WasmVal = []
    var rbulk := store.CallExport(alloc, inst_id, "bulk", no_args[..]) else {
        ck.That(false)
        return
    }
    rbulk.Free(alloc)
    var r1 := store.CallExport(alloc, inst_id, "ld32", [WasmVal.I32(104)][..]) else {
        ck.That(false)
        return
    }
    ck.That(r1[0].AsU32() == 0x5A5A_5A5A)
    r1.Free(alloc)
    var r2 := store.CallExport(alloc, inst_id, "ld32", [WasmVal.I32(200)][..]) else {
        ck.That(false)
        return
    }
    ck.That(r2[0].AsU32() == 0x5A59_5857)
    r2.Free(alloc)

    ck.That(ExpectTrap(mut store, alloc, inst_id, "reinit_dropped", no_args[..], WasmTrap.OutOfBoundsMemory))

    var rg1 := store.CallExport(alloc, inst_id, "grow", [WasmVal.I32(2)][..]) else {
        ck.That(false)
        return
    }
    ck.That(rg1[0].AsI32() == 1)
    rg1.Free(alloc)
    var rsz := store.CallExport(alloc, inst_id, "size", no_args[..]) else {
        ck.That(false)
        return
    }
    ck.That(rsz[0].AsI32() == 3)
    rsz.Free(alloc)
    var rg2 := store.CallExport(alloc, inst_id, "grow", [WasmVal.I32(1)][..]) else {
        ck.That(false)
        return
    }
    ck.That(rg2[0].AsI32() == -1)
    rg2.Free(alloc)
}

// ---- Test 5: Tables, call_indirect, Ref Ops, Extended-Const Globals, Start, and Host Callbacks ----

HostAddCallback(ctx: uint, args: []WasmVal, results: mut []WasmVal): ?WasmTrap {
    if args.Len() != 2 || results.Len() != 1 {
        return some(WasmTrap.HostError)
    }
    if args[0].AsI32() == 666 {
        return some(WasmTrap.Unreachable)
    }
    results[0] = WasmVal.I32(args[0].AsI32() +% args[1].AsI32() +% Trunc[i32](ctx))
    return none
}

BodyCoreTablesGlobalsAndHost(sys: &System, ck: mut string.Checks) {
    var a := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer a.Free()

    var m := WasmBin.New(&a)
    m.Header()

    var ts := WasmBin.New(&a)
    ts.U32(4)
    ts.Bytes([u8(0x60), 2, 0x7F, 0x7F, 1, 0x7F][..])
    ts.Bytes([u8(0x60), 1, 0x7F, 1, 0x7F][..])
    ts.Bytes([u8(0x60), 0, 0][..])
    ts.Bytes([u8(0x60), 0, 1, 0x7F][..])
    m.Section(1, ts.Done())

    var ims := WasmBin.New(&a)
    ims.U32(2)
    ims.Name("h")
    ims.Name("add")
    ims.Bytes([u8(0x00), 0][..])
    ims.Name("h")
    ims.Name("base")
    ims.Bytes([u8(0x03), 0x7F, 0x00][..])
    m.Section(2, ims.Done())

    var fs := WasmBin.New(&a)
    fs.U32(6)
    fs.Bytes([u8(1), 0, 0, 2, 3, 3][..])
    m.Section(3, fs.Done())

    var tbls := WasmBin.New(&a)
    tbls.U32(1)
    tbls.Bytes([u8(0x70), 0x01, 4, 8][..])
    m.Section(4, tbls.Done())

    // Global 1: mut i32 = global.get 0 + 10 (extended-const)
    var gs := WasmBin.New(&a)
    gs.U32(1)
    gs.Bytes([u8(0x7F), 0x01, 0x23, 0x00, 0x41, 10, 0x6A, 0x0B][..])
    m.Section(6, gs.Done())

    var es := WasmBin.New(&a)
    es.U32(4)
    es.Name("call_host")
    es.Bytes([u8(0x00), 2][..])
    es.Name("call_tbl")
    es.Bytes([u8(0x00), 3][..])
    es.Name("get_g1")
    es.Bytes([u8(0x00), 5][..])
    es.Name("tbl_ops")
    es.Bytes([u8(0x00), 6][..])
    m.Section(7, es.Done())

    var st := WasmBin.New(&a)
    st.U32(4)
    m.Section(8, st.Done())

    var els := WasmBin.New(&a)
    els.U32(1)
    els.B(0x00)
    els.Bytes([u8(0x41), 1, 0x0B][..])
    els.U32(2)
    els.U32(1)
    els.U32(2)
    m.Section(9, els.Done())

    var cs := WasmBin.New(&a)
    cs.U32(6)
    cs.FuncBody(NoBytes[..], [u8(0x20), 0x00, 0x41, 0x02, 0x6C][..])
    cs.FuncBody(NoBytes[..], [u8(0x20), 0x00, 0x20, 0x01, 0x10, 0x00][..])
    cs.FuncBody(NoBytes[..], [u8(0x20), 0x01, 0x20, 0x00, 0x11, 0x01, 0x00][..])
    cs.FuncBody(NoBytes[..], [u8(0x23), 0x01, 0x41, 0x05, 0x6A, 0x24, 0x01][..])
    cs.FuncBody(NoBytes[..], [u8(0x23), 0x01][..])
    cs.FuncBody(NoBytes[..], [
        u8(0xD0), 0x70, 0x41, 0x02, 0xFC, 0x0F, 0x00, 0x1A,
        0x41, 0x04, 0xD2, 0x01, 0x26, 0x00,
        0xFC, 0x10, 0x00,
        0x41, 0x05, 0x25, 0x00, 0xD1, 0x41, 0xE4, 0x00, 0x6C, 0x6A,
        0x41, 0x04, 0x25, 0x00, 0xD1, 0x41, 0xE8, 0x07, 0x6C, 0x6A,
    ][..])
    m.Section(10, cs.Done())

    alloc := sys.heap.Alloc()
    var store := WasmStore.New(alloc)
    defer store.Free(alloc)

    host_addr := store.AddHostFunc(alloc, [front_wasm.ValType.I32, front_wasm.ValType.I32][..], [front_wasm.ValType.I32][..], HostAddCallback, 100) else {
        ck.That(false)
        return
    }
    g0_addr := store.AddGlobal(alloc, front_wasm.GlobalType(val_type: front_wasm.ValType.I32, mutable: false), WasmVal.I32(30)) else {
        ck.That(false)
        return
    }
    mod_id := store.AddModule(alloc, m.Done()) else {
        ck.That(false)
        return
    }
    inst_id := store.Instantiate(alloc, mod_id, [WasmImportVal(kind: WasmExternalKind.Func, addr: host_addr), WasmImportVal(kind: WasmExternalKind.Global, addr: g0_addr)][..]) else {
        ck.That(false)
        return
    }

    var no_args: [0]WasmVal = []
    var g1 := store.CallExport(alloc, inst_id, "get_g1", no_args[..]) else {
        ck.That(false)
        return
    }
    ck.That(g1[0].AsI32() == 45)
    g1.Free(alloc)

    var ch := store.CallExport(alloc, inst_id, "call_host", [WasmVal.I32(7), WasmVal.I32(8)][..]) else {
        ck.That(false)
        return
    }
    ck.That(ch[0].AsI32() == 115)
    ch.Free(alloc)
    ck.That(ExpectTrap(mut store, alloc, inst_id, "call_host", [WasmVal.I32(666), WasmVal.I32(0)][..], WasmTrap.Unreachable))

    var ci := store.CallExport(alloc, inst_id, "call_tbl", [WasmVal.I32(1), WasmVal.I32(21)][..]) else {
        ck.That(false)
        return
    }
    ck.That(ci[0].AsI32() == 42)
    ci.Free(alloc)
    ck.That(ExpectTrap(mut store, alloc, inst_id, "call_tbl", [WasmVal.I32(0), WasmVal.I32(1)][..], WasmTrap.IndirectCallNull))
    ck.That(ExpectTrap(mut store, alloc, inst_id, "call_tbl", [WasmVal.I32(2), WasmVal.I32(1)][..], WasmTrap.IndirectCallTypeMismatch))
    ck.That(ExpectTrap(mut store, alloc, inst_id, "call_tbl", [WasmVal.I32(99), WasmVal.I32(1)][..], WasmTrap.OutOfBoundsTable))

    var to := store.CallExport(alloc, inst_id, "tbl_ops", no_args[..]) else {
        ck.That(false)
        return
    }
    ck.That(to[0].AsI32() == 106)
    to.Free(alloc)
    var ci4 := store.CallExport(alloc, inst_id, "call_tbl", [WasmVal.I32(4), WasmVal.I32(15)][..]) else {
        ck.That(false)
        return
    }
    ck.That(ci4[0].AsI32() == 30)
    ci4.Free(alloc)
}

test "W1E Core 2.0 integer ops, shifts, bit ops, sign-ext, and div/rem traps" (sys: &System) {
    var ck := string.Checks.New()
    BodyCoreIntOps(sys, mut ck)
    Assert(ck.AllHeld())
}

test "W1E Core 2.0 IEEE-754 float ops, NaN, trapping & saturating truncations" (sys: &System) {
    var ck := string.Checks.New()
    BodyCoreFloatOps(sys, mut ck)
    Assert(ck.AllHeld())
}

test "W1E Core 2.0 multi-value control flow, br_table, 5000-deep tail calls, and stack exhaustion" (sys: &System) {
    var ck := string.Checks.New()
    BodyCoreControlAndTailCalls(sys, mut ck)
    Assert(ck.AllHeld())
}

test "W1E Core 2.0 linear memory, 64-bit OOB, bulk memory, data.drop, and guarded WasmLinearRegion" (sys: &System) {
    var ck := string.Checks.New()
    BodyCoreMemoryAndBulk(sys, mut ck)
    Assert(ck.AllHeld())
}

test "W1E Core 2.0 tables, call_indirect, ref ops, extended-const globals, start, and host callbacks" (sys: &System) {
    var ck := string.Checks.New()
    BodyCoreTablesGlobalsAndHost(sys, mut ck)
    Assert(ck.AllHeld())
}
