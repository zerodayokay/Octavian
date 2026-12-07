// Exhaustive Core 2.0 instruction & negative edge tests:
// all 0x28..0x3E scalar mem ops, all 0x45..0xC4 numeric ops, all 0xFC 0..17 ops + invalid 18,
// all 8 Element segment flags (0..7), call_indirect/return_call_indirect errors, global.set,
// memory.size reserved byte, duplicate else, trailing bytes after end, and start signature errors.

test "all scalar load/store (0x28..0x3E) and numeric/conv/sign-ext (0x45..0xC4) opcodes validate" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var code := BinBuf.New(a)
    // Exercise every scalar load (0x28..0x35) at natural alignment
    for op_i in 0x28..0x36 {
        op := Trunc[u8](op_i)
        nat := match op {
            OpI32Load8S | OpI32Load8U | OpI64Load8S | OpI64Load8U { u32(0) }
            OpI32Load16S | OpI32Load16U | OpI64Load16S | OpI64Load16U { u32(1) }
            OpI32Load | OpF32Load | OpI64Load32S | OpI64Load32U { u32(2) }
            _ { u32(3) }
        }
        code.B(OpI32Const)
        code.I32(0)
        code.B(op)
        code.U32(nat)
        code.U32(0)
        code.B(OpDrop)
    }
    // Exercise every scalar store (0x36..0x3E) at natural alignment
    for op_i in 0x36..0x3F {
        op := Trunc[u8](op_i)
        nat := match op {
            OpI32Store8 | OpI64Store8 { u32(0) }
            OpI32Store16 | OpI64Store16 { u32(1) }
            OpI32Store | OpF32Store | OpI64Store32 { u32(2) }
            _ { u32(3) }
        }
        code.B(OpI32Const)
        code.I32(0)
        if op == OpI32Store || op == OpI32Store8 || op == OpI32Store16 {
            code.B(OpI32Const)
            code.I32(1)
        } else if op == OpF32Store {
            code.B(OpF32Const)
            for _ in 0..4 { code.B(0) }
        } else if op == OpF64Store {
            code.B(OpF64Const)
            for _ in 0..8 { code.B(0) }
        } else {
            code.B(OpI64Const)
            code.I64(1)
        }
        code.B(op)
        code.U32(nat)
        code.U32(0)
    }
    // Exercise memory.size and memory.grow
    code.B(OpMemorySize)
    code.B(0x00)
    code.B(OpMemoryGrow)
    code.B(0x00)
    code.B(OpDrop)

    // Exercise every single numeric / comparison / conversion / sign-ext opcode (0x45..0xC4)
    for op_i in 0x45..0xC5 {
        op := Trunc[u8](op_i)
        if op == OpI32Eqz || (op >= OpI32Clz && op <= OpI32Popcnt) || op == OpI32Extend8S || op == OpI32Extend16S ||
            op == OpI64ExtendI32S || op == OpI64ExtendI32U || op == OpF32ConvertI32S || op == OpF32ConvertI32U ||
            op == OpF64ConvertI32S || op == OpF64ConvertI32U || op == OpF32ReinterpretI32 {
            code.B(OpI32Const)
            code.I32(1)
        } else if (op >= OpI32Eq && op <= OpI32GeU) || (op >= OpI32Add && op <= OpI32Rotr) {
            code.B(OpI32Const)
            code.I32(1)
            code.B(OpI32Const)
            code.I32(2)
        } else if op == OpI64Eqz || (op >= OpI64Clz && op <= OpI64Popcnt) || (op >= OpI64Extend8S && op <= OpI64Extend32S) ||
            op == OpI32WrapI64 || op == OpF32ConvertI64S || op == OpF32ConvertI64U ||
            op == OpF64ConvertI64S || op == OpF64ConvertI64U || op == OpF64ReinterpretI64 {
            code.B(OpI64Const)
            code.I64(1)
        } else if (op >= OpI64Eq && op <= OpI64GeU) || (op >= OpI64Add && op <= OpI64Rotr) {
            code.B(OpI64Const)
            code.I64(1)
            code.B(OpI64Const)
            code.I64(2)
        } else if (op >= OpF32Abs && op <= OpF32Sqrt) || op == OpI32TruncF32S || op == OpI32TruncF32U ||
            op == OpI64TruncF32S || op == OpI64TruncF32U || op == OpF64PromoteF32 || op == OpI32ReinterpretF32 {
            code.B(OpF32Const)
            for _ in 0..4 { code.B(0) }
        } else if (op >= OpF32Eq && op <= OpF32Ge) || (op >= OpF32Add && op <= OpF32Copysign) {
            code.B(OpF32Const)
            for _ in 0..4 { code.B(0) }
            code.B(OpF32Const)
            for _ in 0..4 { code.B(0) }
        } else if (op >= OpF64Abs && op <= OpF64Sqrt) || op == OpI32TruncF64S || op == OpI32TruncF64U ||
            op == OpI64TruncF64S || op == OpI64TruncF64U || op == OpF32DemoteF64 || op == OpI64ReinterpretF64 {
            code.B(OpF64Const)
            for _ in 0..8 { code.B(0) }
        } else {
            code.B(OpF64Const)
            for _ in 0..8 { code.B(0) }
            code.B(OpF64Const)
            for _ in 0..8 { code.B(0) }
        }
        code.B(op)
        code.B(OpDrop)
    }

    Assert(ValidateBytes(alloc, BuildSimdFuncModule(a, code.out.Items())))
}

test "all 0xFC ops (0..17), invalid 0xFC 18, and table/elem/data negative checks" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Build a module with 2 tables (0: funcref, 1: externref), 1 memory, 1 elem (funcref), 1 data + DataCount.
    var w := BinBuf.New(a)
    w.Header()
    var ts := BinBuf.New(a)
    ts.U32(1)
    ts.B(0x60)
    ts.U32(0)
    ts.U32(0)
    w.Section(SecType, ts.out.Items())
    var fs := BinBuf.New(a)
    fs.U32(1)
    fs.U32(0)
    w.Section(SecFunction, fs.out.Items())
    var tbls := BinBuf.New(a)
    tbls.U32(2)
    tbls.B(0x70)
    tbls.B(0x00)
    tbls.U32(4)
    tbls.B(0x6F)
    tbls.B(0x00)
    tbls.U32(4)
    w.Section(SecTable, tbls.out.Items())
    var ms := BinBuf.New(a)
    ms.U32(1)
    ms.B(0x00)
    ms.U32(1)
    w.Section(SecMemory, ms.out.Items())
    var els := BinBuf.New(a)
    els.U32(1)
    els.U32(1) // passive funcref
    els.B(0x00)
    els.U32(1)
    els.U32(0)
    w.Section(SecElement, els.out.Items())
    var dc := BinBuf.New(a)
    dc.U32(1)
    w.Section(SecDataCount, dc.out.Items())

    // Exercise ALL 18 valid 0xFC opcodes (0..17)
    var b := BinBuf.New(a)
    b.U32(0)
    for sub in 0..8 {
        if sub == 0 || sub == 1 || sub == 4 || sub == 5 {
            b.B(OpF32Const)
            for _ in 0..4 { b.B(0) }
        } else {
            b.B(OpF64Const)
            for _ in 0..8 { b.B(0) }
        }
        b.B(OpPrefixFc)
        b.U32(Trunc[u32](sub))
        b.B(OpDrop)
    }
    // 8: memory.init, 9: data.drop, 10: memory.copy, 11: memory.fill
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpPrefixFc)
    b.U32(FcMemoryInit)
    b.U32(0)
    b.B(0x00)
    b.B(OpPrefixFc)
    b.U32(FcDataDrop)
    b.U32(0)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpPrefixFc)
    b.U32(FcMemoryCopy)
    b.B(0x00)
    b.B(0x00)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpPrefixFc)
    b.U32(FcMemoryFill)
    b.B(0x00)
    // 12: table.init, 13: elem.drop, 14: table.copy, 15: table.grow, 16: table.size, 17: table.fill
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpPrefixFc)
    b.U32(FcTableInit)
    b.U32(0)
    b.U32(0)
    b.B(OpPrefixFc)
    b.U32(FcElemDrop)
    b.U32(0)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpPrefixFc)
    b.U32(FcTableCopy)
    b.U32(0)
    b.U32(0)
    b.B(OpRefNull)
    b.B(0x6F)
    b.B(OpI32Const)
    b.I32(1)
    b.B(OpPrefixFc)
    b.U32(FcTableGrow)
    b.U32(1)
    b.B(OpDrop)
    b.B(OpPrefixFc)
    b.U32(FcTableSize)
    b.U32(1)
    b.B(OpDrop)
    b.B(OpI32Const)
    b.I32(0)
    b.B(OpRefNull)
    b.B(0x6F)
    b.B(OpI32Const)
    b.I32(2)
    b.B(OpPrefixFc)
    b.U32(FcTableFill)
    b.U32(1)
    b.B(OpEnd)

    var cs := BinBuf.New(a)
    cs.U32(1)
    cs.U32(Trunc[u32](b.out.Len()))
    cs.Bytes(b.out.Items())
    w.Section(SecCode, cs.out.Items())
    var ds := BinBuf.New(a)
    ds.U32(1)
    ds.U32(1) // passive
    ds.U32(0)
    w.Section(SecData, ds.out.Items())
    Assert(ValidateBytes(alloc, w.out.Items()))

    // Negative: invalid 0xFC 18 rejected
    var bad_fc := BinBuf.New(a)
    bad_fc.B(OpPrefixFc)
    bad_fc.U32(18)
    Assert(IsDecodeError(ExpectInvalid(alloc, BuildSimdFuncModule(a, bad_fc.out.Items()))))

    // Negative: table.copy between funcref (0) and externref (1) rejected
    var bad_tc := BinBuf.New(a)
    bad_tc.Header()
    bad_tc.Section(SecType, ts.out.Items())
    bad_tc.Section(SecFunction, fs.out.Items())
    bad_tc.Section(SecTable, tbls.out.Items())
    var btc := BinBuf.New(a)
    btc.U32(0)
    btc.B(OpI32Const)
    btc.I32(0)
    btc.B(OpI32Const)
    btc.I32(0)
    btc.B(OpI32Const)
    btc.I32(0)
    btc.B(OpPrefixFc)
    btc.U32(FcTableCopy)
    btc.U32(0)
    btc.U32(1) // externref -> funcref mismatch!
    btc.B(OpEnd)
    var ctc := BinBuf.New(a)
    ctc.U32(1)
    ctc.U32(Trunc[u32](btc.out.Len()))
    ctc.Bytes(btc.out.Items())
    bad_tc.Section(SecCode, ctc.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, bad_tc.out.Items())))

    // Negative: call_indirect on externref table (1) rejected
    var bad_ci := BinBuf.New(a)
    bad_ci.Header()
    bad_ci.Section(SecType, ts.out.Items())
    bad_ci.Section(SecFunction, fs.out.Items())
    bad_ci.Section(SecTable, tbls.out.Items())
    var bci := BinBuf.New(a)
    bci.U32(0)
    bci.B(OpI32Const)
    bci.I32(0)
    bci.B(OpCallIndirect)
    bci.U32(0)
    bci.U32(1) // externref table!
    bci.B(OpEnd)
    var cci := BinBuf.New(a)
    cci.U32(1)
    cci.U32(Trunc[u32](bci.out.Len()))
    cci.Bytes(bci.out.Items())
    bad_ci.Section(SecCode, cci.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, bad_ci.out.Items())))
}

test "control/global/memory/start/element negative and boundary checks" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena
    p_none: [0]u8 = []
    loc0: [1]u8 = [0x00]

    // 1. Duplicate else rejected
    dup_else: [7]u8 = [OpI32Const, 0x01, OpIf, 0x40, OpElse, OpElse, OpEnd]
    var c_de := BinBuf.New(a)
    c_de.Bytes(dup_else[..])
    c_de.B(OpEnd)
    Assert(IsValidateError(ExpectInvalid(alloc, BuildSingleFuncModule(a, p_none[..], p_none[..], loc0[..], c_de.out.Items()))))

    // 2. Trailing byte after function's closing end rejected
    trail_end: [2]u8 = [OpEnd, OpNop]
    Assert(IsDecodeError(ExpectInvalid(alloc, BuildSingleFuncModule(a, p_none[..], p_none[..], loc0[..], trail_end[..]))))

    // 3. memory.size with non-zero reserved byte (0x01) rejected in Core 2.0
    var bad_ms := BinBuf.New(a)
    bad_ms.B(OpMemorySize)
    bad_ms.B(0x01)
    bad_ms.B(OpDrop)
    Assert(IsDecodeError(ExpectInvalid(alloc, BuildSimdFuncModule(a, bad_ms.out.Items()))))

    // 4. global.set on immutable global rejected
    var imm_set := BinBuf.New(a)
    imm_set.Header()
    var ts := BinBuf.New(a)
    ts.U32(1)
    ts.B(0x60)
    ts.U32(0)
    ts.U32(0)
    imm_set.Section(SecType, ts.out.Items())
    var fs := BinBuf.New(a)
    fs.U32(1)
    fs.U32(0)
    imm_set.Section(SecFunction, fs.out.Items())
    var gs := BinBuf.New(a)
    gs.U32(1)
    gs.B(0x7F)
    gs.B(0x00) // immutable
    gs.B(OpI32Const)
    gs.I32(0)
    gs.B(OpEnd)
    imm_set.Section(SecGlobal, gs.out.Items())
    var bgs := BinBuf.New(a)
    bgs.U32(0)
    bgs.B(OpI32Const)
    bgs.I32(1)
    bgs.B(OpGlobalSet)
    bgs.U32(0)
    bgs.B(OpEnd)
    var cgs := BinBuf.New(a)
    cgs.U32(1)
    cgs.U32(Trunc[u32](bgs.out.Len()))
    cgs.Bytes(bgs.out.Items())
    imm_set.Section(SecCode, cgs.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, imm_set.out.Items())))

    // 5. start function with non-empty return type rejected
    var bad_start := BinBuf.New(a)
    bad_start.Header()
    var ts_r := BinBuf.New(a)
    ts_r.U32(1)
    ts_r.B(0x60)
    ts_r.U32(0)
    ts_r.U32(1)
    ts_r.B(0x7F)
    bad_start.Section(SecType, ts_r.out.Items())
    bad_start.Section(SecFunction, fs.out.Items())
    var st0 := BinBuf.New(a)
    st0.U32(0)
    bad_start.Section(SecStart, st0.out.Items())
    var bst := BinBuf.New(a)
    bst.U32(0)
    bst.B(OpI32Const)
    bst.I32(0)
    bst.B(OpEnd)
    var cst := BinBuf.New(a)
    cst.U32(1)
    cst.U32(Trunc[u32](bst.out.Len()))
    cst.Bytes(bst.out.Items())
    bad_start.Section(SecCode, cst.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, bad_start.out.Items())))

    // 6. All 8 Element segment flags (0..7) decode and validate cleanly in one module
    var all_el := BinBuf.New(a)
    all_el.Header()
    all_el.Section(SecType, ts.out.Items())
    all_el.Section(SecFunction, fs.out.Items())
    var tbl2 := BinBuf.New(a)
    tbl2.U32(2)
    tbl2.B(0x70)
    tbl2.B(0x00)
    tbl2.U32(1)
    tbl2.B(0x6F)
    tbl2.B(0x00)
    tbl2.U32(1)
    all_el.Section(SecTable, tbl2.out.Items())
    var el8 := BinBuf.New(a)
    el8.U32(8)
    // flag 0: active table 0, funcidx
    el8.U32(0)
    el8.B(OpI32Const)
    el8.I32(0)
    el8.B(OpEnd)
    el8.U32(1)
    el8.U32(0)
    // flag 1: passive, elemkind 0x00, funcidx
    el8.U32(1)
    el8.B(0x00)
    el8.U32(1)
    el8.U32(0)
    // flag 2: active explicit table 0, elemkind 0x00, funcidx
    el8.U32(2)
    el8.U32(0)
    el8.B(OpI32Const)
    el8.I32(0)
    el8.B(OpEnd)
    el8.B(0x00)
    el8.U32(1)
    el8.U32(0)
    // flag 3: declarative, elemkind 0x00, funcidx
    el8.U32(3)
    el8.B(0x00)
    el8.U32(1)
    el8.U32(0)
    // flag 4: active table 0, expr
    el8.U32(4)
    el8.B(OpI32Const)
    el8.I32(0)
    el8.B(OpEnd)
    el8.U32(1)
    el8.B(OpRefFunc)
    el8.U32(0)
    el8.B(OpEnd)
    // flag 5: passive, reftype externref, expr
    el8.U32(5)
    el8.B(0x6F)
    el8.U32(1)
    el8.B(OpRefNull)
    el8.B(0x6F)
    el8.B(OpEnd)
    // flag 6: active explicit table 1 (externref), reftype externref, expr
    el8.U32(6)
    el8.U32(1)
    el8.B(OpI32Const)
    el8.I32(0)
    el8.B(OpEnd)
    el8.B(0x6F)
    el8.U32(1)
    el8.B(OpRefNull)
    el8.B(0x6F)
    el8.B(OpEnd)
    // flag 7: declarative, reftype funcref, expr
    el8.U32(7)
    el8.B(0x70)
    el8.U32(1)
    el8.B(OpRefNull)
    el8.B(0x70)
    el8.B(OpEnd)
    all_el.Section(SecElement, el8.out.Items())
    var b_nop := BinBuf.New(a)
    b_nop.U32(0)
    b_nop.B(OpEnd)
    var c_nop := BinBuf.New(a)
    c_nop.U32(1)
    c_nop.U32(Trunc[u32](b_nop.out.Len()))
    c_nop.Bytes(b_nop.out.Items())
    all_el.Section(SecCode, c_nop.out.Items())
    var m8 := ValidateModule(alloc, all_el.out.Items()).Must()
    defer m8.Free(alloc)
    Assert(m8.elements.Len() == 8)
    Assert(m8.elements[5].elem_type == RefType.ExternRef)
    Assert(m8.elements[6].table_idx == 1 && m8.elements[6].mode == ElemModeKind.Active)
    Assert(m8.elements[7].mode == ElemModeKind.Declarative)
}
