// Exhaustive SIMD128 opcode matrix tests, kitchen-sink Core 2.0 module inspection test,
// deep-nesting DoS guard test, and 300+ deterministic mutated fuzz tests (G1 zero panics).

// Helper: constructs a 1-memory, 1-function module executing a single SIMD128 instruction body.
BuildSimdFuncModule(a: &Arena, body_code: []u8): []u8 from a {
    var m := BinBuf.New(a)
    m.Header()
    var ts := BinBuf.New(a)
    ts.U32(1)
    ts.B(0x60)
    ts.U32(0)
    ts.U32(0)
    m.Section(SecType, ts.out.Items())
    var fs := BinBuf.New(a)
    fs.U32(1)
    fs.U32(0)
    m.Section(SecFunction, fs.out.Items())
    var ms := BinBuf.New(a)
    ms.U32(1)
    ms.B(0x00)
    ms.U32(1)
    m.Section(SecMemory, ms.out.Items())
    var b := BinBuf.New(a)
    b.U32(0)
    b.Bytes(body_code)
    b.B(OpEnd)
    var cs := BinBuf.New(a)
    cs.U32(1)
    cs.U32(Trunc[u32](b.out.Len()))
    cs.Bytes(b.out.Items())
    m.Section(SecCode, cs.out.Items())
    return m.Done()
}

// Emits a zero `v128.const` instruction into `b`.
EmitV128Zero(b: mut BinBuf) {
    b.B(OpPrefixFd)
    b.U32(SimdV128Const)
    for _ in 0..16 {
        b.B(0x00)
    }
}

test "all 236 Core 2.0 SIMD128 opcodes validate and all 20 reserved + >=256 reject" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var valid_count := 0
    var reserved_count := 0
    for sub_i in 0..260 {
        sub := Trunc[u32](sub_i)
        var code := BinBuf.New(a)

        // Check reserved holes and >= 256: even after `unreachable`, illegal opcodes must fail decoding!
        if sub >= 256 || IsReservedSimdSubop(sub) {
            code.B(OpUnreachable)
            code.B(OpPrefixFd)
            code.U32(sub)
            Assert(!ValidateBytes(alloc, BuildSimdFuncModule(a, code.out.Items())))
            if sub < 256 {
                reserved_count += 1
            }
            continue
        }

        // Valid Core 2.0 SIMD128 opcode: push exact typed operands, emit op + valid immediates, drop result.
        if sub <= 10 || sub == SimdV128Load32Zero || sub == SimdV128Load64Zero {
            code.B(OpI32Const)
            code.I32(0)
            code.B(OpPrefixFd)
            code.U32(sub)
            code.U32(0) // align 0 always <= natural
            code.U32(0) // offset
            code.B(OpDrop)
        } else if sub == SimdV128Store {
            code.B(OpI32Const)
            code.I32(0)
            EmitV128Zero(mut code)
            code.B(OpPrefixFd)
            code.U32(sub)
            code.U32(4) // natural align 16B = 2^4
            code.U32(0)
        } else if sub == SimdV128Const {
            EmitV128Zero(mut code)
            code.B(OpDrop)
        } else if sub == SimdI8x16Shuffle {
            EmitV128Zero(mut code)
            EmitV128Zero(mut code)
            code.B(OpPrefixFd)
            code.U32(sub)
            for k in 0..16 {
                code.B(Trunc[u8](k * 2 + 1)) // max 31 < 32
            }
            code.B(OpDrop)
        } else if sub >= SimdI8x16Splat && sub <= SimdF64x2Splat {
            if sub == SimdI64x2Splat {
                code.B(OpI64Const)
                code.I64(0)
            } else if sub == SimdF32x4Splat {
                code.B(OpF32Const)
                for _ in 0..4 { code.B(0) }
            } else if sub == SimdF64x2Splat {
                code.B(OpF64Const)
                for _ in 0..8 { code.B(0) }
            } else {
                code.B(OpI32Const)
                code.I32(0)
            }
            code.B(OpPrefixFd)
            code.U32(sub)
            code.B(OpDrop)
        } else if sub >= SimdI8x16ExtractLaneS && sub <= SimdF64x2ReplaceLane {
            EmitV128Zero(mut code)
            is_rep := sub == SimdI8x16ReplaceLane || sub == SimdI16x8ReplaceLane || sub == SimdI32x4ReplaceLane ||
                sub == SimdI64x2ReplaceLane || sub == SimdF32x4ReplaceLane || sub == SimdF64x2ReplaceLane
            if is_rep {
                if sub == SimdI64x2ReplaceLane {
                    code.B(OpI64Const)
                    code.I64(0)
                } else if sub == SimdF32x4ReplaceLane {
                    code.B(OpF32Const)
                    for _ in 0..4 { code.B(0) }
                } else if sub == SimdF64x2ReplaceLane {
                    code.B(OpF64Const)
                    for _ in 0..8 { code.B(0) }
                } else {
                    code.B(OpI32Const)
                    code.I32(0)
                }
            }
            code.B(OpPrefixFd)
            code.U32(sub)
            code.B(0x01) // valid lane index for all shapes (2, 4, 8, 16)
            code.B(OpDrop)
        } else if sub == SimdV128Bitselect {
            EmitV128Zero(mut code)
            EmitV128Zero(mut code)
            EmitV128Zero(mut code)
            code.B(OpPrefixFd)
            code.U32(sub)
            code.B(OpDrop)
        } else if sub >= SimdV128Load8Lane && sub <= SimdV128Store64Lane {
            code.B(OpI32Const)
            code.I32(0)
            EmitV128Zero(mut code)
            code.B(OpPrefixFd)
            code.U32(sub)
            code.U32(0)  // align 0
            code.U32(0)  // offset
            code.B(0x01) // lane 1 (< 2..16)
            if sub <= SimdV128Load64Lane {
                code.B(OpDrop)
            }
        } else if (sub >= SimdI8x16Shl && sub <= SimdI8x16ShrU) ||
            (sub >= SimdI16x8Shl && sub <= SimdI16x8ShrU) ||
            (sub >= SimdI32x4Shl && sub <= SimdI32x4ShrU) ||
            (sub >= SimdI64x2Shl && sub <= SimdI64x2ShrU) {
            EmitV128Zero(mut code)
            code.B(OpI32Const)
            code.I32(1)
            code.B(OpPrefixFd)
            code.U32(sub)
            code.B(OpDrop)
        } else if sub == SimdV128Not || sub == SimdV128AnyTrue ||
            sub == SimdI8x16AllTrue || sub == SimdI8x16Bitmask ||
            sub == SimdI16x8AllTrue || sub == SimdI16x8Bitmask ||
            sub == SimdI32x4AllTrue || sub == SimdI32x4Bitmask ||
            sub == SimdI64x2AllTrue || sub == SimdI64x2Bitmask ||
            IsSimdUnaryV128(sub) {
            EmitV128Zero(mut code)
            code.B(OpPrefixFd)
            code.U32(sub)
            code.B(OpDrop)
        } else {
            EmitV128Zero(mut code)
            EmitV128Zero(mut code)
            code.B(OpPrefixFd)
            code.U32(sub)
            code.B(OpDrop)
        }

        Assert(ValidateBytes(alloc, BuildSimdFuncModule(a, code.out.Items())))
        valid_count += 1
    }
    Assert(valid_count == 236)
    Assert(reserved_count == 20)
}

test "SIMD128 lane bounds, shuffle >= 32, misaligned vector loads, and feature toggle" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // i8x16.shuffle lane == 32 rejected
    var shuf_bad := BinBuf.New(a)
    EmitV128Zero(mut shuf_bad)
    EmitV128Zero(mut shuf_bad)
    shuf_bad.B(OpPrefixFd)
    shuf_bad.U32(SimdI8x16Shuffle)
    for i in 0..15 { shuf_bad.B(Trunc[u8](i)) }
    shuf_bad.B(32) // out of bounds!
    shuf_bad.B(OpDrop)
    Assert(IsValidateError(ExpectInvalid(alloc, BuildSimdFuncModule(a, shuf_bad.out.Items()))))

    // i32x4.extract_lane with lane 4 rejected (max valid is 3)
    var ext_bad := BinBuf.New(a)
    EmitV128Zero(mut ext_bad)
    ext_bad.B(OpPrefixFd)
    ext_bad.U32(SimdI32x4ExtractLane)
    ext_bad.B(4)
    ext_bad.B(OpDrop)
    Assert(IsValidateError(ExpectInvalid(alloc, BuildSimdFuncModule(a, ext_bad.out.Items()))))

    // i64x2.replace_lane with lane 2 rejected (max valid is 1)
    var rep_bad := BinBuf.New(a)
    EmitV128Zero(mut rep_bad)
    rep_bad.B(OpI64Const)
    rep_bad.I64(9)
    rep_bad.B(OpPrefixFd)
    rep_bad.U32(SimdI64x2ReplaceLane)
    rep_bad.B(2)
    rep_bad.B(OpDrop)
    Assert(IsValidateError(ExpectInvalid(alloc, BuildSimdFuncModule(a, rep_bad.out.Items()))))

    // v128.load with align 5 (> 4) rejected
    var al_bad := BinBuf.New(a)
    al_bad.B(OpI32Const)
    al_bad.I32(0)
    al_bad.B(OpPrefixFd)
    al_bad.U32(SimdV128Load)
    al_bad.U32(5)
    al_bad.U32(0)
    al_bad.B(OpDrop)
    Assert(IsValidateError(ExpectInvalid(alloc, BuildSimdFuncModule(a, al_bad.out.Items()))))

    // v128.load16_lane with align 2 (> 1) rejected and lane 8 (>= 8) rejected
    var ll_al := BinBuf.New(a)
    ll_al.B(OpI32Const)
    ll_al.I32(0)
    EmitV128Zero(mut ll_al)
    ll_al.B(OpPrefixFd)
    ll_al.U32(SimdV128Load16Lane)
    ll_al.U32(2)
    ll_al.U32(0)
    ll_al.B(0)
    ll_al.B(OpDrop)
    Assert(IsValidateError(ExpectInvalid(alloc, BuildSimdFuncModule(a, ll_al.out.Items()))))

    var ll_ln := BinBuf.New(a)
    ll_ln.B(OpI32Const)
    ll_ln.I32(0)
    EmitV128Zero(mut ll_ln)
    ll_ln.B(OpPrefixFd)
    ll_ln.U32(SimdV128Load16Lane)
    ll_ln.U32(1)
    ll_ln.U32(0)
    ll_ln.B(8)
    ll_ln.B(OpDrop)
    Assert(IsValidateError(ExpectInvalid(alloc, BuildSimdFuncModule(a, ll_ln.out.Items()))))

    // Disabling SIMD128 rejects valid v128.const module
    var ok_simd := BinBuf.New(a)
    EmitV128Zero(mut ok_simd)
    ok_simd.B(OpDrop)
    mod_ok := BuildSimdFuncModule(a, ok_simd.out.Items())
    Assert(ValidateBytes(alloc, mod_ok))
    var no_simd := ValidateOptions.Default()
    no_simd.simd128 = false
    Assert(!ValidateBytesWithOptions(alloc, mod_ok, no_simd))
}

test "complete kitchen-sink Core 2.0 + SIMD128 module decode, validate, and inspection API" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var w := BinBuf.New(a)
    w.Header()

    // Interleaved custom section 0 before Type
    var cust0 := BinBuf.New(a)
    cust0.Name("producers")
    cust0.Bytes(b"octavian-test")
    w.Section(SecCustom, cust0.out.Items())

    // Type section: type 0 = ()->(), type 1 = (i32, i32)->(i32, i64), type 2 = (v128)->(v128)
    var ts := BinBuf.New(a)
    ts.U32(3)
    ts.B(0x60)
    ts.U32(0)
    ts.U32(0)
    ts.B(0x60)
    ts.U32(2)
    ts.B(0x7F)
    ts.B(0x7F)
    ts.U32(2)
    ts.B(0x7F)
    ts.B(0x7E)
    ts.B(0x60)
    ts.U32(1)
    ts.B(0x7B)
    ts.U32(1)
    ts.B(0x7B)
    w.Section(SecType, ts.out.Items())

    // Import section: 1 func (type 0), 1 immutable global i32
    var imp_sec := BinBuf.New(a)
    imp_sec.U32(2)
    imp_sec.Name("env")
    imp_sec.Name("imp_fn")
    imp_sec.B(0x00)
    imp_sec.U32(0)
    imp_sec.Name("env")
    imp_sec.Name("base")
    imp_sec.B(0x03)
    imp_sec.B(0x7F)
    imp_sec.B(0x00)
    w.Section(SecImport, imp_sec.out.Items())

    // Function section: 2 defined functions (func 1 -> type 1, func 2 -> type 2)
    var fs := BinBuf.New(a)
    fs.U32(2)
    fs.U32(1)
    fs.U32(2)
    w.Section(SecFunction, fs.out.Items())

    // Table section: 2 tables (0: funcref [2..8], 1: externref [1..])
    var tbls := BinBuf.New(a)
    tbls.U32(2)
    tbls.B(0x70)
    tbls.B(0x01)
    tbls.U32(2)
    tbls.U32(8)
    tbls.B(0x6F)
    tbls.B(0x00)
    tbls.U32(1)
    w.Section(SecTable, tbls.out.Items())

    // Memory section: 1 memory [1..16]
    var mems := BinBuf.New(a)
    mems.U32(1)
    mems.B(0x01)
    mems.U32(1)
    mems.U32(16)
    w.Section(SecMemory, mems.out.Items())

    // Global section: 1 mutable i32 global initialized with extended-const (global.get 0 + 10)
    var globs := BinBuf.New(a)
    globs.U32(1)
    globs.B(0x7F)
    globs.B(0x01)
    globs.B(OpGlobalGet)
    globs.U32(0)
    globs.B(OpI32Const)
    globs.I32(10)
    globs.B(OpI32Add)
    globs.B(OpEnd)
    w.Section(SecGlobal, globs.out.Items())

    // Export section: export func 1, table 0, memory 0, global 1
    var exps := BinBuf.New(a)
    exps.U32(4)
    exps.Name("compute")
    exps.B(0x00)
    exps.U32(1)
    exps.Name("tbl")
    exps.B(0x01)
    exps.U32(0)
    exps.Name("mem")
    exps.B(0x02)
    exps.U32(0)
    exps.Name("counter")
    exps.B(0x03)
    exps.U32(1)
    w.Section(SecExport, exps.out.Items())

    // Start section: func 0 (imported ()->())
    var st := BinBuf.New(a)
    st.U32(0)
    w.Section(SecStart, st.out.Items())

    // Element section: active flag 0 + passive flag 5 (externref) + declarative flag 3
    var elems := BinBuf.New(a)
    elems.U32(3)
    // seg 0: active table 0 offset 0 -> [func 0, func 1]
    elems.U32(0)
    elems.B(OpI32Const)
    elems.I32(0)
    elems.B(OpEnd)
    elems.U32(2)
    elems.U32(0)
    elems.U32(1)
    // seg 1: passive externref -> [ref.null externref]
    elems.U32(5)
    elems.B(0x6F)
    elems.U32(1)
    elems.B(OpRefNull)
    elems.B(0x6F)
    elems.B(OpEnd)
    // seg 2: declarative func 2
    elems.U32(3)
    elems.B(0x00)
    elems.U32(1)
    elems.U32(2)
    w.Section(SecElement, elems.out.Items())

    // DataCount section: 2 segments
    var dc := BinBuf.New(a)
    dc.U32(2)
    w.Section(SecDataCount, dc.out.Items())

    // Code section: 2 bodies exercising bulk memory, table ops, ref ops, saturating trunc, sign-ext, tail call, SIMD
    var b1 := BinBuf.New(a)
    b1.U32(1) // 1 local run: 1 f64
    b1.U32(1)
    b1.B(0x7C)
    // memory.init 1, data.drop 1, memory.fill, memory.copy
    b1.B(OpI32Const)
    b1.I32(0)
    b1.B(OpI32Const)
    b1.I32(0)
    b1.B(OpI32Const)
    b1.I32(4)
    b1.B(OpPrefixFc)
    b1.U32(FcMemoryInit)
    b1.U32(1)
    b1.B(0x00)
    b1.B(OpPrefixFc)
    b1.U32(FcDataDrop)
    b1.U32(1)
    // table.init elem 1 -> table 1 (both externref!)
    b1.B(OpI32Const)
    b1.I32(0)
    b1.B(OpI32Const)
    b1.I32(0)
    b1.B(OpI32Const)
    b1.I32(1)
    b1.B(OpPrefixFc)
    b1.U32(FcTableInit)
    b1.U32(1)
    b1.U32(1)
    // ref.func 2 (declared in seg 2!) -> table.set 0
    b1.B(OpI32Const)
    b1.I32(0)
    b1.B(OpRefFunc)
    b1.U32(2)
    b1.B(OpTableSet)
    b1.U32(0)
    // saturating trunc + sign-ext + global.set + multi-value return
    b1.B(OpLocalGet)
    b1.U32(2) // f64 local
    b1.B(OpPrefixFc)
    b1.U32(FcI64TruncSatF64S)
    b1.B(OpI64Extend16S)
    b1.B(OpLocalGet)
    b1.U32(0)
    b1.B(OpLocalGet)
    b1.U32(1)
    b1.B(OpI32Add)
    b1.B(OpI32Extend8S)
    b1.B(OpGlobalSet)
    b1.U32(1)
    b1.B(OpGlobalGet)
    b1.U32(1)
    // Stack currently has [i64, i32]; swap via local 0 or reorder:
    // Actually drop both and push [i32, i64] cleanly:
    b1.B(OpDrop)
    b1.B(OpDrop)
    b1.B(OpLocalGet)
    b1.U32(0)
    b1.B(OpLocalGet)
    b1.U32(1)
    b1.B(OpI64ExtendI32U)
    b1.B(OpEnd)

    var b2 := BinBuf.New(a)
    b2.U32(0)
    b2.B(OpLocalGet)
    b2.U32(0)
    b2.B(OpPrefixFd)
    b2.U32(SimdI32x4Abs)
    b2.B(OpReturnCall)
    b2.U32(2)
    b2.B(OpEnd)

    var cs := BinBuf.New(a)
    cs.U32(2)
    cs.U32(Trunc[u32](b1.out.Len()))
    cs.Bytes(b1.out.Items())
    cs.U32(Trunc[u32](b2.out.Len()))
    cs.Bytes(b2.out.Items())
    w.Section(SecCode, cs.out.Items())

    // Data section: 1 active + 1 passive
    var ds := BinBuf.New(a)
    ds.U32(2)
    ds.U32(0)
    ds.B(OpI32Const)
    ds.I32(0)
    ds.B(OpEnd)
    ds.U32(4)
    ds.Bytes(b"WASM")
    ds.U32(1)
    ds.U32(4)
    ds.Bytes(b"DATA")
    w.Section(SecData, ds.out.Items())

    // Trailing custom section
    var cust1 := BinBuf.New(a)
    cust1.Name("name")
    cust1.Bytes(b"\x00")
    w.Section(SecCustom, cust1.out.Items())

    var mod := ValidateModule(alloc, w.out.Items()).Must()
    defer mod.Free(alloc)

    Assert(mod.types.Len() == 3)
    Assert(mod.num_imported_funcs == 1)
    Assert(mod.num_imported_globals == 1)
    Assert(mod.TotalFuncs() == 3)
    Assert(mod.TotalTables() == 2)
    Assert(mod.TotalMemories() == 1)
    Assert(mod.TotalGlobals() == 2)
    Assert(mod.exports.Len() == 4)
    Assert(mod.elements.Len() == 3)
    Assert(mod.data_segments.Len() == 2)
    Assert(mod.custom_sections.Len() == 2)
    Assert(mod.custom_sections[0].name.Str() == "producers")
    Assert(mod.codes.Len() == 2)

    ft1 := mod.FuncTypeOf(1).Must()
    Assert(ft1.params.Len() == 2 && ft1.results.Len() == 2)
    Assert(ft1.results[0] == ValType.I32 && ft1.results[1] == ValType.I64)
    Assert(mod.FuncTypeOf(99).IsNone())

    sig_v := mod.BlockSig(BlockType.Val(val_type: ValType.V128)).Must()
    Assert(sig_v.params.Len() == 0 && sig_v.results.Len() == 1 && sig_v.results[0] == ValType.V128)
    sig_t := mod.BlockSig(BlockType.TypeIdx(idx: 1)).Must()
    Assert(sig_t.params.Len() == 2 && sig_t.results.Len() == 2)
}

test "DoS guard rejects excessive control nesting depth without panicking" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena
    p_none: [0]u8 = []
    loc0: [1]u8 = [0x00]

    var deep := BinBuf.New(a)
    depth := MaxNestingDepth + 4
    for _ in 0..depth {
        deep.B(OpBlock)
        deep.B(0x40)
    }
    for _ in 0..depth {
        deep.B(OpEnd)
    }
    deep.B(OpEnd)
    mod_deep := BuildSingleFuncModule(a, p_none[..], p_none[..], loc0[..], deep.out.Items())
    Assert(IsValidateError(ExpectInvalid(alloc, mod_deep)))
}

// Deterministic xorshift64 PRNG for repeatable fuzz corpus generation.
NextRng(state: mut u64): u64 {
    var x := *state
    x = x ^ (x << 13)
    x = x ^ (x >> 7)
    x = x ^ (x << 17)
    *state = x
    return x
}

test "deterministic fuzz corpus of 320+ mutated and adversarial binaries never panics or leaks (G1)" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Seed valid module with types, memory, table, globals, SIMD, control flow, bulk ops
    var seed := BinBuf.New(a)
    seed.Header()
    var ts := BinBuf.New(a)
    ts.U32(1)
    ts.B(0x60)
    ts.U32(1)
    ts.B(0x7F)
    ts.U32(1)
    ts.B(0x7F)
    seed.Section(SecType, ts.out.Items())
    var fs := BinBuf.New(a)
    fs.U32(1)
    fs.U32(0)
    seed.Section(SecFunction, fs.out.Items())
    var ms := BinBuf.New(a)
    ms.U32(1)
    ms.B(0x00)
    ms.U32(1)
    seed.Section(SecMemory, ms.out.Items())
    var b := BinBuf.New(a)
    b.U32(0)
    b.B(OpLocalGet)
    b.U32(0)
    b.B(OpI32Load)
    b.U32(2)
    b.U32(0)
    b.B(OpPrefixFd)
    b.U32(SimdI32x4Splat)
    b.B(OpPrefixFd)
    b.U32(SimdI32x4ExtractLane)
    b.B(0x00)
    b.B(OpEnd)
    var cs := BinBuf.New(a)
    cs.U32(1)
    cs.U32(Trunc[u32](b.out.Len()))
    cs.Bytes(b.out.Items())
    seed.Section(SecCode, cs.out.Items())
    base := seed.out.Items()
    Assert(ValidateBytes(alloc, base))

    var rng: u64 = 0x5EED_C0DE_1234_5678
    var buf := List[u8].New(a)

    // 1. Every prefix truncation of `base` (0..base.Len())
    for cut in 0..base.Len() {
        _ = ValidateBytes(alloc, base[0..cut])
    }

    // 2. Single-byte mutations at every position of `base`
    for pos in 0..base.Len() {
        buf.Clear()
        buf.Extend(base).Must()
        buf[pos] = buf[pos] ^ 0xFF
        _ = ValidateBytes(alloc, buf.Items())
    }

    // 3. 240 randomized multi-byte mutations, insertions, prefix-0xFC/0xFD & LEB128 boundary bombs
    for iter in 0..240 {
        buf.Clear()
        if iter % 4 == 0 {
            // Pure random bytes with valid 8-byte Wasm header
            buf.Extend(WasmMagic[..]).Must()
            buf.Extend(WasmVersion1[..]).Must()
            extra := Cast[int](NextRng(mut rng) % 96)
            for _ in 0..extra {
                buf.Push(Trunc[u8](NextRng(mut rng))).Must()
            }
        } else if iter % 4 == 1 {
            // Mutate base with 1..6 random byte overwrites
            buf.Extend(base).Must()
            edits := 1 + Cast[int](NextRng(mut rng) % 6)
            for _ in 0..edits {
                idx := Cast[int](NextRng(mut rng) % Cast[u64](buf.Len()))
                buf[idx] = Trunc[u8](NextRng(mut rng))
            }
        } else if iter % 4 == 2 {
            // Adversarial 0xFC / 0xFD / LEB128 0x80-run inside function body
            var adv := BinBuf.New(a)
            kind := iter % 3
            if kind == 0 {
                adv.B(OpPrefixFc)
                adv.U32(Trunc[u32](NextRng(mut rng) % 40))
            } else if kind == 1 {
                adv.B(OpPrefixFd)
                adv.U32(Trunc[u32](NextRng(mut rng) % 320))
            } else {
                adv.B(OpBrTable)
                for _ in 0..12 {
                    adv.B(Trunc[u8](0x80 | (NextRng(mut rng) & 0x7F)))
                }
            }
            for _ in 0..20 {
                adv.B(Trunc[u8](NextRng(mut rng)))
            }
            mod_adv := BuildSimdFuncModule(a, adv.out.Items())
            _ = ValidateBytes(alloc, mod_adv)
            continue
        } else {
            // Completely arbitrary unheadered bytes
            n := Cast[int](NextRng(mut rng) % 64)
            for _ in 0..n {
                buf.Push(Trunc[u8](NextRng(mut rng))).Must()
            }
        }
        _ = ValidateBytes(alloc, buf.Items())
    }
}
