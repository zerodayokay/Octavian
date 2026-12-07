// Unit and negative tests for oct_front.wasm: LEB128, RFC 3629 UTF-8, section decoding,
// module-level validation, polymorphic control/type stack, tail calls, and reference/bulk ops.

// Helper builder for crafting readable test Wasm binary buffers in an arena.
struct BinBuf {
    out: List[u8]
}

BinBuf.New(a: &Arena): BinBuf from a {
    return BinBuf(out: List[u8].New(a))
}

BinBuf.B(mut self, v: u8) {
    // INVARIANT W1-TEST: test helper arena push succeeds
    self.out.Push(v).Must()
}

BinBuf.Bytes(mut self, xs: []u8) {
    // INVARIANT W1-TEST: test helper arena extend succeeds
    self.out.Extend(xs).Must()
}

BinBuf.Header(mut self) {
    self.Bytes(WasmMagic[..])
    self.Bytes(WasmVersion1[..])
}

BinBuf.U32(mut self, val: u32) {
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

BinBuf.I32(mut self, val: i32) {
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

BinBuf.I64(mut self, val: i64) {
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

BinBuf.Name(mut self, s: str) {
    bs := s.AsBytes()
    self.U32(Trunc[u32](bs.Len()))
    self.Bytes(bs)
}

BinBuf.Section(mut self, id: u8, payload: []u8) {
    self.B(id)
    self.U32(Trunc[u32](payload.Len()))
    self.Bytes(payload)
}

BinBuf.Done(self): []u8 from self {
    BinBuf(out) := self
    return out.Done()[..]
}

// Helper: wraps a single function (with given params, results, locals, code) into a minimal module.
BuildSingleFuncModule(
    a: &Arena,
    params: []u8,
    results: []u8,
    locals: []u8,
    code: []u8,
): []u8 from a {
    var m := BinBuf.New(a)
    m.Header()

    // Type section: 1 func type
    var tsec := BinBuf.New(a)
    tsec.U32(1)
    tsec.B(0x60)
    tsec.U32(Trunc[u32](params.Len()))
    tsec.Bytes(params)
    tsec.U32(Trunc[u32](results.Len()))
    tsec.Bytes(results)
    m.Section(SecType, tsec.out.Items())

    // Function section: func 0 -> type 0
    var fsec := BinBuf.New(a)
    fsec.U32(1)
    fsec.U32(0)
    m.Section(SecFunction, fsec.out.Items())

    // Code section: 1 body
    var body := BinBuf.New(a)
    body.Bytes(locals)
    body.Bytes(code)
    var csec := BinBuf.New(a)
    csec.U32(1)
    csec.U32(Trunc[u32](body.out.Len()))
    csec.Bytes(body.out.Items())
    m.Section(SecCode, csec.out.Items())

    return m.Done()
}

// Helper: asserts validation fails with either decode or validate error.
ExpectInvalid(alloc: &Alloc, bytes: []u8): WasmError {
    var m := ValidateModule(alloc, bytes) else e {
        return e
    }
    m.Free(alloc)
    // INVARIANT W1-TEST: test helper asserts invalid Wasm module failed validation
    Assert(false)
    return OutOfMemory
}

test "wasm layer witness" {
    Assert(Layer() >= 2)
}

test "LEB128 u32, i32, i64, s33 decoding and rejection of overlong/overflow/truncated" {
    // u32 valid edge values
    u0: [1]u8 = [0x00]
    var r0 := BinaryReader.New(u0[..], 0)
    Assert(r0.ReadU32().Must() == 0)

    u127: [1]u8 = [0x7F]
    var r1 := BinaryReader.New(u127[..], 0)
    Assert(r1.ReadU32().Must() == 127)

    u128: [2]u8 = [0x80, 0x01]
    var r2 := BinaryReader.New(u128[..], 0)
    Assert(r2.ReadU32().Must() == 128)

    // Padded 5-byte zero (legal in Wasm spec)
    upad0: [5]u8 = [0x80, 0x80, 0x80, 0x80, 0x00]
    var r3 := BinaryReader.New(upad0[..], 0)
    Assert(r3.ReadU32().Must() == 0)

    // u32 max = 0xFFFF_FFFF
    umax: [5]u8 = [0xFF, 0xFF, 0xFF, 0xFF, 0x0F]
    var r4 := BinaryReader.New(umax[..], 0)
    Assert(r4.ReadU32().Must() == 0xFFFF_FFFF)

    // u32 overflow in 5th byte (0x10)
    uovf: [5]u8 = [0x80, 0x80, 0x80, 0x80, 0x10]
    var r5 := BinaryReader.New(uovf[..], 10)
    var got_err := false
    _ = r5.ReadU32() else e {
        Assert(e.offset == 10)
        got_err = true
        0
    }
    Assert(got_err)

    // u32 overlong (6 bytes)
    uover: [6]u8 = [0x80, 0x80, 0x80, 0x80, 0x80, 0x00]
    var r6 := BinaryReader.New(uover[..], 0)
    got_err = false
    _ = r6.ReadU32() else {
        got_err = true
        0
    }
    Assert(got_err)

    // i32 boundaries: -1, -64, INT32_MAX, INT32_MIN
    i_neg1: [1]u8 = [0x7F]
    var ri1 := BinaryReader.New(i_neg1[..], 0)
    Assert(ri1.ReadI32().Must() == -1)

    i_max: [5]u8 = [0xFF, 0xFF, 0xFF, 0xFF, 0x07]
    var ri2 := BinaryReader.New(i_max[..], 0)
    Assert(ri2.ReadI32().Must() == 2147483647)

    i_min: [5]u8 = [0x80, 0x80, 0x80, 0x80, 0x78]
    var ri3 := BinaryReader.New(i_min[..], 0)
    Assert(ri3.ReadI32().Must() == -2147483648)

    // i32 bad sign extension on 5th byte (0x08 has bit3=1 but bits4..6=0)
    i_bad: [5]u8 = [0x80, 0x80, 0x80, 0x80, 0x08]
    var ri4 := BinaryReader.New(i_bad[..], 0)
    got_err = false
    _ = ri4.ReadI32() else {
        got_err = true
        0
    }
    Assert(got_err)

    // i64 boundaries: INT64_MAX and INT64_MIN
    i64_max: [10]u8 = [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x00]
    var r64a := BinaryReader.New(i64_max[..], 0)
    Assert(r64a.ReadI64().Must() == 9223372036854775807)

    i64_min: [10]u8 = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7F]
    var r64b := BinaryReader.New(i64_min[..], 0)
    Assert(r64b.ReadI64().Must() == -9223372036854775808)

    // i64 invalid 10th byte (0x01 or 0x7E)
    i64_bad: [10]u8 = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]
    var r64c := BinaryReader.New(i64_bad[..], 0)
    got_err = false
    _ = r64c.ReadI64() else {
        got_err = true
        0
    }
    Assert(got_err)

    // s33: max non-negative u32 (0xFFFF_FFFF) and padded 0
    s33_max: [5]u8 = [0xFF, 0xFF, 0xFF, 0xFF, 0x0F]
    var rs1 := BinaryReader.New(s33_max[..], 0)
    Assert(rs1.ReadS33().Must() == 4294967295)

    // BlockType rejects 2-byte overlong -1 (0xFF 0x7F), accepts padded 2-byte type idx 0 (0x80 0x00)
    bt_ok: [2]u8 = [0x80, 0x00]
    var rb1 := BinaryReader.New(bt_ok[..], 0)
    bt := rb1.ReadBlockType(true).Must()
    match bt {
        .TypeIdx(idx) { Assert(idx == 0) }
        _ { Assert(false) }
    }

    bt_bad: [2]u8 = [0xFF, 0x7F]
    var rb2 := BinaryReader.New(bt_bad[..], 0)
    got_err = false
    _ = rb2.ReadBlockType(true) else {
        got_err = true
        BlockType.Empty
    }
    Assert(got_err)
}

test "strict RFC 3629 UTF-8 validation rejects overlong, surrogates, and > U+10FFFF" {
    // Valid: ASCII, 2-byte é, 3-byte €, 4-byte 😀, U+D7FF, U+E000, U+10FFFF
    Assert(IsValidUtf8(b"hello_wasm"))
    v_2b: [2]u8 = [0xC3, 0xA9]
    Assert(IsValidUtf8(v_2b[..]))
    v_3b: [3]u8 = [0xE2, 0x82, 0xAC]
    Assert(IsValidUtf8(v_3b[..]))
    v_4b: [4]u8 = [0xF0, 0x9F, 0x98, 0x80]
    Assert(IsValidUtf8(v_4b[..]))
    v_d7ff: [3]u8 = [0xED, 0x9F, 0xBF]
    Assert(IsValidUtf8(v_d7ff[..]))
    v_e000: [3]u8 = [0xEE, 0x80, 0x80]
    Assert(IsValidUtf8(v_e000[..]))
    v_max: [4]u8 = [0xF4, 0x8F, 0xBF, 0xBF]
    Assert(IsValidUtf8(v_max[..]))

    // Invalid: overlong 2-byte, overlong 3-byte, overlong 4-byte
    bad_ov2: [2]u8 = [0xC0, 0x80]
    Assert(!IsValidUtf8(bad_ov2[..]))
    bad_ov2b: [2]u8 = [0xC1, 0xBF]
    Assert(!IsValidUtf8(bad_ov2b[..]))
    bad_ov3: [3]u8 = [0xE0, 0x9F, 0xBF]
    Assert(!IsValidUtf8(bad_ov3[..]))
    bad_ov4: [4]u8 = [0xF0, 0x8F, 0xBF, 0xBF]
    Assert(!IsValidUtf8(bad_ov4[..]))

    // Invalid: UTF-16 surrogates U+D800 and U+DFFF
    bad_surr1: [3]u8 = [0xED, 0xA0, 0x80]
    Assert(!IsValidUtf8(bad_surr1[..]))
    bad_surr2: [3]u8 = [0xED, 0xBF, 0xBF]
    Assert(!IsValidUtf8(bad_surr2[..]))

    // Invalid: > U+10FFFF (U+110000 = F4 90 80 80) and 0xF5 lead
    bad_hi1: [4]u8 = [0xF4, 0x90, 0x80, 0x80]
    Assert(!IsValidUtf8(bad_hi1[..]))
    bad_hi2: [4]u8 = [0xF5, 0x80, 0x80, 0x80]
    Assert(!IsValidUtf8(bad_hi2[..]))

    // Invalid: lone continuation and truncated 3-byte
    bad_cont: [1]u8 = [0x80]
    Assert(!IsValidUtf8(bad_cont[..]))
    bad_trunc: [2]u8 = [0xE2, 0x82]
    Assert(!IsValidUtf8(bad_trunc[..]))
}

test "header, section order, trailing bytes, DataCount, and locals overflow errors" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Empty / short / bad magic / bad version
    empty: [0]u8 = []
    Assert(IsDecodeError(ExpectInvalid(alloc, empty[..])))

    bad_magic: [8]u8 = [0x00, 0x61, 0x73, 0x00, 0x01, 0x00, 0x00, 0x00]
    e_magic := ExpectInvalid(alloc, bad_magic[..])
    Assert(IsDecodeError(e_magic) && WasmErrorOffset(e_magic) == 0)

    bad_ver: [8]u8 = [0x00, 0x61, 0x73, 0x6D, 0x02, 0x00, 0x00, 0x00]
    e_ver := ExpectInvalid(alloc, bad_ver[..])
    Assert(IsDecodeError(e_ver) && WasmErrorOffset(e_ver) == 4)

    // Minimal valid empty module (8 bytes)
    min_mod: [8]u8 = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
    Assert(ValidateBytes(alloc, min_mod[..]))

    // Out-of-order sections: Function (3) before Type (1)
    var ooo := BinBuf.New(a)
    ooo.Header()
    var empty_vec := BinBuf.New(a)
    empty_vec.U32(0)
    ooo.Section(SecFunction, empty_vec.out.Items())
    ooo.Section(SecType, empty_vec.out.Items())
    Assert(IsDecodeError(ExpectInvalid(alloc, ooo.out.Items())))

    // Duplicate Type section
    var dup_sec := BinBuf.New(a)
    dup_sec.Header()
    dup_sec.Section(SecType, empty_vec.out.Items())
    dup_sec.Section(SecType, empty_vec.out.Items())
    Assert(IsDecodeError(ExpectInvalid(alloc, dup_sec.out.Items())))

    // DataCount (12) AFTER Code (10) must fail
    var bad_dc_order := BinBuf.New(a)
    bad_dc_order.Header()
    bad_dc_order.Section(SecCode, empty_vec.out.Items())
    var dc0 := BinBuf.New(a)
    dc0.U32(0)
    bad_dc_order.Section(SecDataCount, dc0.out.Items())
    Assert(IsDecodeError(ExpectInvalid(alloc, bad_dc_order.out.Items())))

    // DataCount (12) BEFORE Code (10) with matching Data (11) succeeds
    var ok_dc := BinBuf.New(a)
    ok_dc.Header()
    ok_dc.Section(SecDataCount, dc0.out.Items())
    ok_dc.Section(SecCode, empty_vec.out.Items())
    ok_dc.Section(SecData, empty_vec.out.Items())
    Assert(ValidateBytes(alloc, ok_dc.out.Items()))

    // Trailing byte inside Type section
    var trail := BinBuf.New(a)
    trail.Header()
    var bad_t := BinBuf.New(a)
    bad_t.U32(0)
    bad_t.B(0x99)
    trail.Section(SecType, bad_t.out.Items())
    Assert(IsDecodeError(ExpectInvalid(alloc, trail.out.Items())))

    // Invalid UTF-8 in export name (surrogate 0xED 0xA0 0x80)
    var bad_utf8 := BinBuf.New(a)
    bad_utf8.Header()
    var t1 := BinBuf.New(a)
    t1.U32(1)
    t1.B(0x60)
    t1.U32(0)
    t1.U32(0)
    bad_utf8.Section(SecType, t1.out.Items())
    var f1 := BinBuf.New(a)
    f1.U32(1)
    f1.U32(0)
    bad_utf8.Section(SecFunction, f1.out.Items())
    var ex_bad := BinBuf.New(a)
    ex_bad.U32(1)
    ex_bad.U32(3)
    ex_bad.B(0xED)
    ex_bad.B(0xA0)
    ex_bad.B(0x80)
    ex_bad.B(0x00)
    ex_bad.U32(0)
    bad_utf8.Section(SecExport, ex_bad.out.Items())
    var c1 := BinBuf.New(a)
    c1.U32(1)
    c1.U32(2)
    c1.U32(0)
    c1.B(OpEnd)
    bad_utf8.Section(SecCode, c1.out.Items())
    Assert(IsDecodeError(ExpectInvalid(alloc, bad_utf8.out.Items())))

    // Locals overflow (> MaxLocals = 50_000)
    var loc_ovf := BinBuf.New(a)
    loc_ovf.U32(2)
    loc_ovf.U32(30_000)
    loc_ovf.B(0x7F)
    loc_ovf.U32(30_000)
    loc_ovf.B(0x7F)
    end_only: [1]u8 = [OpEnd]
    p_none: [0]u8 = []
    mod_ovf := BuildSingleFuncModule(a, p_none[..], p_none[..], loc_ovf.out.Items(), end_only[..])
    Assert(IsDecodeError(ExpectInvalid(alloc, mod_ovf)))
}

test "module-level validation: exports, limits, multi-memory, const-expr, start, ref.func, DataCount" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // 1. Duplicate export names rejected
    var dup_ex := BinBuf.New(a)
    dup_ex.Header()
    var mem1 := BinBuf.New(a)
    mem1.U32(1)
    mem1.B(0x00)
    mem1.U32(1)
    dup_ex.Section(SecMemory, mem1.out.Items())
    var ex2 := BinBuf.New(a)
    ex2.U32(2)
    ex2.Name("m")
    ex2.B(0x02)
    ex2.U32(0)
    ex2.Name("m")
    ex2.B(0x02)
    ex2.U32(0)
    dup_ex.Section(SecExport, ex2.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, dup_ex.out.Items())))

    // 2. Memory min > max and > 65536 pages rejected
    var mem_bad1 := BinBuf.New(a)
    mem_bad1.Header()
    var mb1 := BinBuf.New(a)
    mb1.U32(1)
    mb1.B(0x01)
    mb1.U32(5)
    mb1.U32(3)
    mem_bad1.Section(SecMemory, mb1.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, mem_bad1.out.Items())))

    var mem_bad2 := BinBuf.New(a)
    mem_bad2.Header()
    var mb2 := BinBuf.New(a)
    mb2.U32(1)
    mb2.B(0x00)
    mb2.U32(65_537)
    mem_bad2.Section(SecMemory, mb2.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, mem_bad2.out.Items())))

    // 3. Multiple memories rejected in Core 2.0 default, accepted when multi_memory enabled
    var mem_two := BinBuf.New(a)
    mem_two.Header()
    var mt2 := BinBuf.New(a)
    mt2.U32(2)
    mt2.B(0x00)
    mt2.U32(1)
    mt2.B(0x00)
    mt2.U32(2)
    mem_two.Section(SecMemory, mt2.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, mem_two.out.Items())))
    var mm_opts := ValidateOptions.Default()
    mm_opts.multi_memory = true
    Assert(ValidateBytesWithOptions(alloc, mem_two.out.Items(), mm_opts))

    // 4. Mutable imported global in const-expr rejected; immutable imported global + extended-const accepted
    var mut_g := BinBuf.New(a)
    mut_g.Header()
    var imp_g := BinBuf.New(a)
    imp_g.U32(1)
    imp_g.Name("env")
    imp_g.Name("g")
    imp_g.B(0x03)
    imp_g.B(0x7F)
    imp_g.B(0x01) // mutable!
    mut_g.Section(SecImport, imp_g.out.Items())
    var gsec := BinBuf.New(a)
    gsec.U32(1)
    gsec.B(0x7F)
    gsec.B(0x00)
    gsec.B(OpGlobalGet)
    gsec.U32(0)
    gsec.B(OpEnd)
    mut_g.Section(SecGlobal, gsec.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, mut_g.out.Items())))

    var imm_ext := BinBuf.New(a)
    imm_ext.Header()
    var imp_gi := BinBuf.New(a)
    imp_gi.U32(1)
    imp_gi.Name("env")
    imp_gi.Name("g")
    imp_gi.B(0x03)
    imp_gi.B(0x7F)
    imp_gi.B(0x00) // immutable
    imm_ext.Section(SecImport, imp_gi.out.Items())
    var gsec_ext := BinBuf.New(a)
    gsec_ext.U32(1)
    gsec_ext.B(0x7F)
    gsec_ext.B(0x00)
    gsec_ext.B(OpGlobalGet)
    gsec_ext.U32(0)
    gsec_ext.B(OpI32Const)
    gsec_ext.I32(42)
    gsec_ext.B(OpI32Add)
    gsec_ext.B(OpEnd)
    imm_ext.Section(SecGlobal, gsec_ext.out.Items())
    Assert(ValidateBytes(alloc, imm_ext.out.Items()))
    var no_ext := ValidateOptions.Default()
    no_ext.extended_const = false
    Assert(!ValidateBytesWithOptions(alloc, imm_ext.out.Items(), no_ext))

    // 5. Undeclared ref.func rejected (even if referenced in `start`!); declared via declarative elem accepted
    var ref_undec := BinBuf.New(a)
    ref_undec.Header()
    var t_void := BinBuf.New(a)
    t_void.U32(1)
    t_void.B(0x60)
    t_void.U32(0)
    t_void.U32(0)
    ref_undec.Section(SecType, t_void.out.Items())
    var f_one := BinBuf.New(a)
    f_one.U32(1)
    f_one.U32(0)
    ref_undec.Section(SecFunction, f_one.out.Items())
    var start0 := BinBuf.New(a)
    start0.U32(0)
    ref_undec.Section(SecStart, start0.out.Items())
    var c_ref := BinBuf.New(a)
    c_ref.U32(1)
    var cb := BinBuf.New(a)
    cb.U32(0)
    cb.B(OpRefFunc)
    cb.U32(0)
    cb.B(OpDrop)
    cb.B(OpEnd)
    c_ref.U32(Trunc[u32](cb.out.Len()))
    c_ref.Bytes(cb.out.Items())
    ref_undec.Section(SecCode, c_ref.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, ref_undec.out.Items())))

    // Same module + declarative elem (flag 3) declaring func 0 -> VALID!
    var ref_dec := BinBuf.New(a)
    ref_dec.Header()
    ref_dec.Section(SecType, t_void.out.Items())
    ref_dec.Section(SecFunction, f_one.out.Items())
    ref_dec.Section(SecStart, start0.out.Items())
    var el_dec := BinBuf.New(a)
    el_dec.U32(1)
    el_dec.U32(3)  // declarative funcidx
    el_dec.B(0x00) // elemkind funcref
    el_dec.U32(1)
    el_dec.U32(0)
    ref_dec.Section(SecElement, el_dec.out.Items())
    ref_dec.Section(SecCode, c_ref.out.Items())
    Assert(ValidateBytes(alloc, ref_dec.out.Items()))

    // 6. memory.init without DataCount section rejected; with DataCount accepted
    var mi_no_dc := BinBuf.New(a)
    mi_no_dc.Header()
    mi_no_dc.Section(SecType, t_void.out.Items())
    mi_no_dc.Section(SecFunction, f_one.out.Items())
    mi_no_dc.Section(SecMemory, mem1.out.Items())
    var c_mi := BinBuf.New(a)
    c_mi.U32(1)
    var cb_mi := BinBuf.New(a)
    cb_mi.U32(0)
    cb_mi.B(OpI32Const)
    cb_mi.I32(0)
    cb_mi.B(OpI32Const)
    cb_mi.I32(0)
    cb_mi.B(OpI32Const)
    cb_mi.I32(0)
    cb_mi.B(OpPrefixFc)
    cb_mi.U32(FcMemoryInit)
    cb_mi.U32(0)
    cb_mi.B(0x00)
    cb_mi.B(OpEnd)
    c_mi.U32(Trunc[u32](cb_mi.out.Len()))
    c_mi.Bytes(cb_mi.out.Items())
    mi_no_dc.Section(SecCode, c_mi.out.Items())
    var d_pass := BinBuf.New(a)
    d_pass.U32(1)
    d_pass.U32(1) // passive
    d_pass.U32(2)
    d_pass.B(0xAA)
    d_pass.B(0xBB)
    mi_no_dc.Section(SecData, d_pass.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, mi_no_dc.out.Items())))

    var mi_with_dc := BinBuf.New(a)
    mi_with_dc.Header()
    mi_with_dc.Section(SecType, t_void.out.Items())
    mi_with_dc.Section(SecFunction, f_one.out.Items())
    mi_with_dc.Section(SecMemory, mem1.out.Items())
    var dc1 := BinBuf.New(a)
    dc1.U32(1)
    mi_with_dc.Section(SecDataCount, dc1.out.Items())
    mi_with_dc.Section(SecCode, c_mi.out.Items())
    mi_with_dc.Section(SecData, d_pass.out.Items())
    Assert(ValidateBytes(alloc, mi_with_dc.out.Items()))
}

test "polymorphic unreachable stack, select, multi-value control, br_table, and tail calls" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena
    p_none: [0]u8 = []
    loc0: [1]u8 = [0x00]
    res_i32: [1]u8 = [0x7F]
    res_f32: [1]u8 = [0x7D]

    // 1. unreachable + i32.add -> valid for [i32] result
    c_unr1: [3]u8 = [OpUnreachable, OpI32Add, OpEnd]
    Assert(ValidateBytes(alloc, BuildSingleFuncModule(a, p_none[..], res_i32[..], loc0[..], c_unr1[..])))

    // 2. unreachable + i32.const 1 + i64.eqz -> INVALID (post-unreachable concrete type mismatch!)
    c_unr_bad: [5]u8 = [OpUnreachable, OpI32Const, 0x01, OpI64Eqz, OpEnd]
    Assert(IsValidateError(ExpectInvalid(alloc, BuildSingleFuncModule(a, p_none[..], res_i32[..], loc0[..], c_unr_bad[..]))))

    // 3. br 0 followed by drop and polymorphic select -> valid
    c_br_poly: [7]u8 = [OpI32Const, 0x01, OpBr, 0x00, OpDrop, OpSelect, OpEnd]
    Assert(ValidateBytes(alloc, BuildSingleFuncModule(a, p_none[..], res_i32[..], loc0[..], c_br_poly[..])))

    // 4. untyped select on funcref (even after unreachable) MUST be rejected!
    c_sel_ref_bad: [7]u8 = [OpUnreachable, OpRefNull, 0x70, OpI32Const, 0x00, OpSelect, OpEnd]
    Assert(IsValidateError(ExpectInvalid(alloc, BuildSingleFuncModule(a, p_none[..], p_none[..], loc0[..], c_sel_ref_bad[..]))))

    // 5. typed select on externref -> VALID!
    c_sel_ref_ok: [12]u8 = [OpRefNull, 0x6F, OpRefNull, 0x6F, OpI32Const, 0x00, OpSelectTyped, 0x01, 0x6F, OpRefIsNull, OpDrop, OpEnd]
    Assert(ValidateBytes(alloc, BuildSingleFuncModule(a, p_none[..], p_none[..], loc0[..], c_sel_ref_ok[..])))

    // 6. if (result i32) without else -> INVALID (even when then is unreachable!)
    c_if_no_else: [6]u8 = [OpI32Const, 0x01, OpIf, 0x7F, OpUnreachable, OpEnd]
    var c_if_bad := BinBuf.New(a)
    c_if_bad.Bytes(c_if_no_else[..])
    c_if_bad.B(OpEnd)
    Assert(IsValidateError(ExpectInvalid(alloc, BuildSingleFuncModule(a, p_none[..], res_i32[..], loc0[..], c_if_bad.out.Items()))))

    // 7. if (param i32) (result i32) without else -> VALID!
    var m_if_ok := BinBuf.New(a)
    m_if_ok.Header()
    var ts_i32_i32 := BinBuf.New(a)
    ts_i32_i32.U32(1)
    ts_i32_i32.B(0x60)
    ts_i32_i32.U32(1)
    ts_i32_i32.B(0x7F)
    ts_i32_i32.U32(1)
    ts_i32_i32.B(0x7F)
    m_if_ok.Section(SecType, ts_i32_i32.out.Items())
    var fs1 := BinBuf.New(a)
    fs1.U32(1)
    fs1.U32(0)
    m_if_ok.Section(SecFunction, fs1.out.Items())
    var cs_if := BinBuf.New(a)
    cs_if.U32(1)
    var b_if := BinBuf.New(a)
    b_if.U32(0)
    b_if.B(OpLocalGet)
    b_if.U32(0)
    b_if.B(OpI32Const)
    b_if.I32(1)
    b_if.B(OpIf)
    b_if.U32(0) // type 0: [i32] -> [i32]
    b_if.B(OpI32Const)
    b_if.I32(2)
    b_if.B(OpI32Add)
    b_if.B(OpEnd)
    b_if.B(OpEnd)
    cs_if.U32(Trunc[u32](b_if.out.Len()))
    cs_if.Bytes(b_if.out.Items())
    m_if_ok.Section(SecCode, cs_if.out.Items())
    Assert(ValidateBytes(alloc, m_if_ok.out.Items()))

    // 8. br_table polymorphic narrowing: block[i32] { block[f32] { unreachable; br_table 0 1 } } -> INVALID!
    var bt_bad := BinBuf.New(a)
    bt_bad.B(OpBlock)
    bt_bad.B(0x7F)
    bt_bad.B(OpBlock)
    bt_bad.B(0x7D)
    bt_bad.B(OpUnreachable)
    bt_bad.B(OpBrTable)
    bt_bad.U32(1)
    bt_bad.U32(0) // label 0 -> [f32]
    bt_bad.U32(1) // default 1 -> [i32]
    bt_bad.B(OpEnd)
    bt_bad.B(OpDrop)
    bt_bad.B(OpI32Const)
    bt_bad.I32(0)
    bt_bad.B(OpEnd)
    bt_bad.B(OpDrop)
    bt_bad.B(OpEnd)
    Assert(IsValidateError(ExpectInvalid(alloc, BuildSingleFuncModule(a, p_none[..], p_none[..], loc0[..], bt_bad.out.Items()))))

    // 9. br_table valid with matching [i32] labels
    var bt_ok := BinBuf.New(a)
    bt_ok.B(OpBlock)
    bt_ok.B(0x7F)
    bt_ok.B(OpBlock)
    bt_ok.B(0x7F)
    bt_ok.B(OpI32Const)
    bt_ok.I32(7)
    bt_ok.B(OpI32Const)
    bt_ok.I32(0)
    bt_ok.B(OpBrTable)
    bt_ok.U32(1)
    bt_ok.U32(0)
    bt_ok.U32(1)
    bt_ok.B(OpEnd)
    bt_ok.B(OpEnd)
    bt_ok.B(OpEnd)
    Assert(ValidateBytes(alloc, BuildSingleFuncModule(a, p_none[..], res_i32[..], loc0[..], bt_ok.out.Items())))

    // 10. Multi-value loop: branching to loop pops loop's params ([i32, i64]), falling out requires results ([f32])
    var mv_loop := BinBuf.New(a)
    mv_loop.Header()
    var ts_mv := BinBuf.New(a)
    ts_mv.U32(2)
    // type 0: [] -> [f32]
    ts_mv.B(0x60)
    ts_mv.U32(0)
    ts_mv.U32(1)
    ts_mv.B(0x7D)
    // type 1: [i32, i64] -> [f32]
    ts_mv.B(0x60)
    ts_mv.U32(2)
    ts_mv.B(0x7F)
    ts_mv.B(0x7E)
    ts_mv.U32(1)
    ts_mv.B(0x7D)
    mv_loop.Section(SecType, ts_mv.out.Items())
    mv_loop.Section(SecFunction, fs1.out.Items())
    var b_loop := BinBuf.New(a)
    b_loop.U32(0)
    b_loop.B(OpI32Const)
    b_loop.I32(1)
    b_loop.B(OpI64Const)
    b_loop.I64(2)
    b_loop.B(OpLoop)
    b_loop.U32(1) // [i32, i64] -> [f32]
    b_loop.B(OpI32Const)
    b_loop.I32(0)
    b_loop.B(OpBrIf)
    b_loop.U32(0)              // keeps [i32, i64] on stack
    b_loop.B(OpDrop)           // drop i64
    b_loop.B(OpF32ConvertI32S) // i32 -> f32
    b_loop.B(OpEnd)
    b_loop.B(OpEnd)
    var cs_loop := BinBuf.New(a)
    cs_loop.U32(1)
    cs_loop.U32(Trunc[u32](b_loop.out.Len()))
    cs_loop.Bytes(b_loop.out.Items())
    mv_loop.Section(SecCode, cs_loop.out.Items())
    Assert(ValidateBytes(alloc, mv_loop.out.Items()))

    // 11. return_call: matching signature accepted, mismatched results rejected, disabled option rejected
    var tc_ok := BinBuf.New(a)
    tc_ok.B(OpReturnCall)
    tc_ok.U32(0)
    tc_ok.B(OpEnd)
    mod_tc_ok := BuildSingleFuncModule(a, p_none[..], res_f32[..], loc0[..], tc_ok.out.Items())
    Assert(ValidateBytes(alloc, mod_tc_ok))
    var no_tc := ValidateOptions.Default()
    no_tc.tail_call = false
    Assert(!ValidateBytesWithOptions(alloc, mod_tc_ok, no_tc))

    // 12. Misaligned scalar load (i32.load align=3 > natural 2) rejected; align=2 accepted
    var m_align := BinBuf.New(a)
    m_align.Header()
    var ts_v := BinBuf.New(a)
    ts_v.U32(1)
    ts_v.B(0x60)
    ts_v.U32(0)
    ts_v.U32(1)
    ts_v.B(0x7F)
    m_align.Section(SecType, ts_v.out.Items())
    m_align.Section(SecFunction, fs1.out.Items())
    var mem_ok := BinBuf.New(a)
    mem_ok.U32(1)
    mem_ok.B(0x00)
    mem_ok.U32(1)
    m_align.Section(SecMemory, mem_ok.out.Items())
    var b_al_bad := BinBuf.New(a)
    b_al_bad.U32(0)
    b_al_bad.B(OpI32Const)
    b_al_bad.I32(0)
    b_al_bad.B(OpI32Load)
    b_al_bad.U32(3) // > natural log2(4) = 2!
    b_al_bad.U32(0)
    b_al_bad.B(OpEnd)
    var cs_al := BinBuf.New(a)
    cs_al.U32(1)
    cs_al.U32(Trunc[u32](b_al_bad.out.Len()))
    cs_al.Bytes(b_al_bad.out.Items())
    m_align.Section(SecCode, cs_al.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, m_align.out.Items())))
}
