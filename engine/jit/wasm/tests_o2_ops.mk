// Tier 2 `Helios-Wasm O2` control-flow, ABI contract, bulk-memory/table, and full scalar int/FP tests:
// - `br_table` with block-param edge moves, multi-value overflow ABI (W1F `B3`), `return_call*`
// - W1F `B2` multi-table `call_indirect`/`return_call_indirect` `Unsupported` rejection
// - Bulk memory/tables/globals/refs/select & all scalar int/FP/trunc_sat/convert ops across Baseline/V2/V3.

import oct_front.wasm
import oct_platform.cpu
import wasm_ir

// --- Test 7: `br_table` Edge Moves, Multi-Value Overflow Calls (W1F B3), Tail Calls, W1F B2 Table Reject, Bulk/Tables ---

test "o2_ctrl_br_table_multival_overflow_tail_and_w1f_contracts" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var mbin := WBin.New(a)
    mbin.Header()

    var tsec := WBin.New(a)
    tsec.U32(2)
    // Type 0: 10 params (GPR overflow + XMM + V128) -> 7 results (GPR/XMM/I32/F32/V128 overflow!)
    t0_p: [10]u8 = [0x7F, 0x7E, 0x7F, 0x7E, 0x7F, 0x7E, 0x7F, 0x7D, 0x7C, 0x7B]
    t0_r: [7]u8 = [0x7F, 0x7E, 0x7F, 0x7E, 0x7F, 0x7D, 0x7B]
    tsec.B(0x60)
    tsec.U32(10)
    tsec.Bytes(t0_p[..])
    tsec.U32(7)
    tsec.Bytes(t0_r[..])
    // Type 1: `(i32) -> (i32)`
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7F)
    tsec.U32(1)
    tsec.B(0x7F)
    mbin.Sec(wasm.SecType, tsec.out.Items())

    var fsec := WBin.New(a)
    fsec.U32(4)
    fsec.U32(0)
    fsec.U32(1)
    fsec.U32(1)
    fsec.U32(1)
    mbin.Sec(wasm.SecFunction, fsec.out.Items())

    // Two funcref tables (table 0 and table 1)
    var tblsec := WBin.New(a)
    tblsec.U32(2)
    tblsec.B(0x70)
    tblsec.B(0x00)
    tblsec.U32(4)
    tblsec.B(0x70)
    tblsec.B(0x00)
    tblsec.U32(4)
    mbin.Sec(wasm.SecTable, tblsec.out.Items())

    var msec := WBin.New(a)
    msec.U32(1)
    msec.B(0x00)
    msec.U32(1)
    mbin.Sec(wasm.SecMemory, msec.out.Items())

    // Mutable global 0 (i32) and global 1 (v128)
    var gsec := WBin.New(a)
    gsec.U32(2)
    gsec.B(0x7F)
    gsec.B(0x01)
    gsec.B(wasm.OpI32Const)
    gsec.I32(0)
    gsec.B(wasm.OpEnd)
    gsec.B(0x7B)
    gsec.B(0x01)
    gsec.V128Const(1, 2)
    gsec.B(wasm.OpEnd)
    mbin.Sec(wasm.SecGlobal, gsec.out.Items())

    // Passive elem segment 0 (refs func 1)
    var esec := WBin.New(a)
    esec.U32(1)
    esec.U32(1) // passive elemkind=0x00
    esec.B(0x00)
    esec.U32(1)
    esec.U32(1)
    mbin.Sec(wasm.SecElement, esec.out.Items())

    // Data count = 1 (required before code section for `memory.init` / `data.drop`!)
    var dcsec := WBin.New(a)
    dcsec.U32(1)
    mbin.Sec(wasm.SecDataCount, dcsec.out.Items())

    // Func 0: multi-value overflow call + call_indirect(table 0) + return 7 values
    var b0 := WBin.New(a)
    b0.U32(0)
    for k in 0..10 {
        b0.B(wasm.OpLocalGet)
        b0.U32(Trunc[u32](k))
    }
    b0.B(wasm.OpLocalGet)
    b0.U32(0) // table idx for call_indirect
    b0.B(wasm.OpCallIndirect)
    b0.U32(0) // type 0
    b0.U32(0) // table 0
    b0.B(wasm.OpEnd)

    // Func 1: br_table with edge moves + bulk memory/tables/globals/refs/select + return_call(1)
    var b1 := WBin.New(a)
    b1.U32(0)
    b1.B(wasm.OpMemorySize)
    b1.B(0)
    b1.B(wasm.OpMemoryGrow)
    b1.B(0)
    b1.B(wasm.OpDrop)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(16)
    b1.B(wasm.OpPrefixFc)
    b1.U32(wasm.FcMemoryCopy)
    b1.B(0)
    b1.B(0)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(7)
    b1.B(wasm.OpI32Const)
    b1.I32(8)
    b1.B(wasm.OpPrefixFc)
    b1.U32(wasm.FcMemoryFill)
    b1.B(0)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(4)
    b1.B(wasm.OpPrefixFc)
    b1.U32(wasm.FcMemoryInit)
    b1.U32(0)
    b1.B(0)
    b1.B(wasm.OpPrefixFc)
    b1.U32(wasm.FcDataDrop)
    b1.U32(0)
    // Tables + refs + globals + select
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpRefFunc)
    b1.U32(1)
    b1.B(wasm.OpTableSet)
    b1.U32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpTableGet)
    b1.U32(0)
    b1.B(wasm.OpRefIsNull)
    b1.B(wasm.OpGlobalSet)
    b1.U32(0)
    b1.B(wasm.OpRefNull)
    b1.B(0x70)
    b1.B(wasm.OpI32Const)
    b1.I32(1)
    b1.B(wasm.OpPrefixFc)
    b1.U32(wasm.FcTableGrow)
    b1.U32(0)
    b1.B(wasm.OpDrop)
    b1.B(wasm.OpPrefixFc)
    b1.U32(wasm.FcTableSize)
    b1.U32(0)
    b1.B(wasm.OpDrop)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpRefNull)
    b1.B(0x70)
    b1.B(wasm.OpI32Const)
    b1.I32(1)
    b1.B(wasm.OpPrefixFc)
    b1.U32(wasm.FcTableFill)
    b1.U32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(1)
    b1.B(wasm.OpPrefixFc)
    b1.U32(wasm.FcTableCopy)
    b1.U32(0)
    b1.U32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpI32Const)
    b1.I32(1)
    b1.B(wasm.OpPrefixFc)
    b1.U32(wasm.FcTableInit)
    b1.U32(0)
    b1.U32(0)
    b1.B(wasm.OpPrefixFc)
    b1.U32(wasm.FcElemDrop)
    b1.U32(0)
    // v128 global + select
    b1.B(wasm.OpGlobalGet)
    b1.U32(1)
    b1.B(wasm.OpGlobalGet)
    b1.U32(1)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpSelectTyped)
    b1.U32(1)
    b1.B(0x7B)
    b1.B(wasm.OpGlobalSet)
    b1.U32(1)
    // `br_table` returning i32 block param
    b1.B(wasm.OpBlock)
    b1.B(0x7F)
    b1.B(wasm.OpBlock)
    b1.B(0x7F)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpBrTable)
    b1.U32(2)
    b1.U32(0)
    b1.U32(1)
    b1.U32(1)
    b1.B(wasm.OpEnd)
    b1.B(wasm.OpI32Const)
    b1.I32(10)
    b1.B(wasm.OpI32Add)
    b1.B(wasm.OpEnd)
    b1.B(wasm.OpReturnCall)
    b1.U32(1)
    b1.B(wasm.OpEnd)

    // Func 2: `call_indirect` table_idx = 1 (MUST return Unsupported!)
    var b2 := WBin.New(a)
    b2.U32(0)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpCallIndirect)
    b2.U32(1)
    b2.U32(1) // table 1
    b2.B(wasm.OpEnd)

    // Func 3: `return_call_indirect` table_idx = 1 (MUST return Unsupported!)
    var b3 := WBin.New(a)
    b3.U32(0)
    b3.B(wasm.OpLocalGet)
    b3.U32(0)
    b3.B(wasm.OpLocalGet)
    b3.U32(0)
    b3.B(wasm.OpReturnCallIndirect)
    b3.U32(1)
    b3.U32(1) // table 1
    b3.B(wasm.OpEnd)

    var csec := WBin.New(a)
    csec.U32(4)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())
    csec.U32(Trunc[u32](b1.out.Len()))
    csec.Bytes(b1.out.Items())
    csec.U32(Trunc[u32](b2.out.Len()))
    csec.Bytes(b2.out.Items())
    csec.U32(Trunc[u32](b3.out.Len()))
    csec.Bytes(b3.out.Items())
    mbin.Sec(wasm.SecCode, csec.out.Items())

    // Passive data segment 0 (4 bytes)
    var dsec := WBin.New(a)
    dsec.U32(1)
    dsec.U32(1)
    dsec.U32(4)
    d_bytes: [4]u8 = [1, 2, 3, 4]
    dsec.Bytes(d_bytes[..])
    mbin.Sec(wasm.SecData, dsec.out.Items())

    m := ValidateTestMod(alloc, mbin.Done())
    defer m.Free(alloc)

    for os_i in 0..2 {
        os := if os_i == 0 { TargetOs.Windows } else { TargetOs.Linux }
        o0 := CompileHeliosO2(a, &m, 0, O2TestOpts(cpu.FeatureSet.V3, os, true)).Must()
        o1 := CompileHeliosO2(a, &m, 1, O2TestOpts(cpu.FeatureSet.Baseline, os, true)).Must()
        Assert(o0.tier == WasmTier.HeliosO2 && o0.code_len > 0)
        Assert(o1.tier == WasmTier.HeliosO2 && o1.code_len > 0)
    }

    // Func 2 & Func 3 MUST reject `table_idx == 1` with `WasmCompileErrorKind.Unsupported` (W1F B2)!
    var got_unsup2 := false
    var ok2 := true
    _ = CompileHeliosO2(a, &m, 2, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)) else e {
        ok2 = false
        got_unsup2 = e.kind == WasmCompileErrorKind.Unsupported
    }
    Assert(!ok2 && got_unsup2)

    var got_unsup3 := false
    var ok3 := true
    _ = CompileHeliosO2(a, &m, 3, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)) else e {
        ok3 = false
        got_unsup3 = e.kind == WasmCompileErrorKind.Unsupported
    }
    Assert(!ok3 && got_unsup3)
}

// --- Test 8: All Core 2.0 Scalar Int, FP, Trunc-Sat & Conversion Ops Across Baseline / V2 / V3 ---

test "o2_all_scalar_int_fp_and_trunc_sat_ops_all_tiers" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var c := WBin.New(a)
    i32_bin: [16]u8 = [
        wasm.OpI32Add, wasm.OpI32Sub, wasm.OpI32Mul, wasm.OpI32DivS, wasm.OpI32DivU,
        wasm.OpI32RemS, wasm.OpI32RemU, wasm.OpI32And, wasm.OpI32Or, wasm.OpI32Xor,
        wasm.OpI32Shl, wasm.OpI32ShrS, wasm.OpI32ShrU, wasm.OpI32Rotl, wasm.OpI32Rotr,
        wasm.OpI32LtS,
    ]
    for k in 0..i32_bin.Len() {
        c.B(wasm.OpLocalGet)
        c.U32(0)
        c.B(wasm.OpLocalGet)
        c.U32(1)
        c.B(i32_bin[k])
        c.B(wasm.OpLocalGet)
        c.U32(0)
        c.B(wasm.OpI32Xor)
        c.B(wasm.OpLocalSet)
        c.U32(0)
    }
    i32_un: [6]u8 = [wasm.OpI32Clz, wasm.OpI32Ctz, wasm.OpI32Popcnt, wasm.OpI32Eqz, wasm.OpI32Extend8S, wasm.OpI32Extend16S]
    for k in 0..i32_un.Len() {
        c.B(wasm.OpLocalGet)
        c.U32(0)
        c.B(i32_un[k])
        c.B(wasm.OpLocalGet)
        c.U32(0)
        c.B(wasm.OpI32Add)
        c.B(wasm.OpLocalSet)
        c.U32(0)
    }
    i64_bin: [15]u8 = [
        wasm.OpI64Add, wasm.OpI64Sub, wasm.OpI64Mul, wasm.OpI64DivS, wasm.OpI64DivU,
        wasm.OpI64RemS, wasm.OpI64RemU, wasm.OpI64And, wasm.OpI64Or, wasm.OpI64Xor,
        wasm.OpI64Shl, wasm.OpI64ShrS, wasm.OpI64ShrU, wasm.OpI64Rotl, wasm.OpI64Rotr,
    ]
    for k in 0..i64_bin.Len() {
        c.B(wasm.OpLocalGet)
        c.U32(2)
        c.B(wasm.OpLocalGet)
        c.U32(3)
        c.B(i64_bin[k])
        c.B(wasm.OpLocalGet)
        c.U32(2)
        c.B(wasm.OpI64Xor)
        c.B(wasm.OpLocalSet)
        c.U32(2)
    }
    i64_un: [6]u8 = [wasm.OpI64Clz, wasm.OpI64Ctz, wasm.OpI64Popcnt, wasm.OpI64Extend8S, wasm.OpI64Extend16S, wasm.OpI64Extend32S]
    for k in 0..i64_un.Len() {
        c.B(wasm.OpLocalGet)
        c.U32(2)
        c.B(i64_un[k])
        c.B(wasm.OpLocalGet)
        c.U32(2)
        c.B(wasm.OpI64Add)
        c.B(wasm.OpLocalSet)
        c.U32(2)
    }
    f32_un: [7]u8 = [wasm.OpF32Abs, wasm.OpF32Neg, wasm.OpF32Ceil, wasm.OpF32Floor, wasm.OpF32Trunc, wasm.OpF32Nearest, wasm.OpF32Sqrt]
    for k in 0..f32_un.Len() {
        c.B(wasm.OpLocalGet)
        c.U32(4)
        c.B(f32_un[k])
        c.B(wasm.OpLocalGet)
        c.U32(4)
        c.B(wasm.OpF32Add)
        c.B(wasm.OpLocalSet)
        c.U32(4)
    }
    f32_bin: [7]u8 = [wasm.OpF32Add, wasm.OpF32Sub, wasm.OpF32Mul, wasm.OpF32Div, wasm.OpF32Min, wasm.OpF32Max, wasm.OpF32Copysign]
    for k in 0..f32_bin.Len() {
        c.B(wasm.OpLocalGet)
        c.U32(4)
        c.B(wasm.OpLocalGet)
        c.U32(5)
        c.B(f32_bin[k])
        c.B(wasm.OpLocalSet)
        c.U32(4)
    }
    f32_cmp: [6]u8 = [wasm.OpF32Eq, wasm.OpF32Ne, wasm.OpF32Lt, wasm.OpF32Gt, wasm.OpF32Le, wasm.OpF32Ge]
    for k in 0..f32_cmp.Len() {
        c.B(wasm.OpLocalGet)
        c.U32(4)
        c.B(wasm.OpLocalGet)
        c.U32(5)
        c.B(f32_cmp[k])
        c.B(wasm.OpLocalGet)
        c.U32(0)
        c.B(wasm.OpI32Add)
        c.B(wasm.OpLocalSet)
        c.U32(0)
    }
    f64_un: [7]u8 = [wasm.OpF64Abs, wasm.OpF64Neg, wasm.OpF64Ceil, wasm.OpF64Floor, wasm.OpF64Trunc, wasm.OpF64Nearest, wasm.OpF64Sqrt]
    for k in 0..f64_un.Len() {
        c.B(wasm.OpLocalGet)
        c.U32(6)
        c.B(f64_un[k])
        c.B(wasm.OpLocalGet)
        c.U32(6)
        c.B(wasm.OpF64Add)
        c.B(wasm.OpLocalSet)
        c.U32(6)
    }
    f64_bin: [7]u8 = [wasm.OpF64Add, wasm.OpF64Sub, wasm.OpF64Mul, wasm.OpF64Div, wasm.OpF64Min, wasm.OpF64Max, wasm.OpF64Copysign]
    for k in 0..f64_bin.Len() {
        c.B(wasm.OpLocalGet)
        c.U32(6)
        c.B(wasm.OpLocalGet)
        c.U32(7)
        c.B(f64_bin[k])
        c.B(wasm.OpLocalSet)
        c.U32(6)
    }
    f64_cmp: [6]u8 = [wasm.OpF64Eq, wasm.OpF64Ne, wasm.OpF64Lt, wasm.OpF64Gt, wasm.OpF64Le, wasm.OpF64Ge]
    for k in 0..f64_cmp.Len() {
        c.B(wasm.OpLocalGet)
        c.U32(6)
        c.B(wasm.OpLocalGet)
        c.U32(7)
        c.B(f64_cmp[k])
        c.B(wasm.OpLocalGet)
        c.U32(0)
        c.B(wasm.OpI32Add)
        c.B(wasm.OpLocalSet)
        c.U32(0)
    }
    for sub in 0..8 {
        src_loc: u32 = if sub == 0 || sub == 1 || sub == 4 || sub == 5 { 4 } else { 6 }
        dst_loc: u32 = if sub < 4 { 0 } else { 2 }
        c.B(wasm.OpLocalGet)
        c.U32(src_loc)
        c.B(wasm.OpPrefixFc)
        c.U32(Trunc[u32](sub))
        c.B(wasm.OpLocalGet)
        c.U32(dst_loc)
        c.B(if sub < 4 { wasm.OpI32Xor } else { wasm.OpI64Xor })
        c.B(wasm.OpLocalSet)
        c.U32(dst_loc)
    }
    trap_tr: [8]u8 = [
        wasm.OpI32TruncF32S, wasm.OpI32TruncF32U, wasm.OpI32TruncF64S, wasm.OpI32TruncF64U,
        wasm.OpI64TruncF32S, wasm.OpI64TruncF32U, wasm.OpI64TruncF64S, wasm.OpI64TruncF64U,
    ]
    for k in 0..8 {
        src_loc: u32 = if k == 0 || k == 1 || k == 4 || k == 5 { 4 } else { 6 }
        dst_loc: u32 = if k < 4 { 0 } else { 2 }
        c.B(wasm.OpLocalGet)
        c.U32(src_loc)
        c.B(trap_tr[k])
        c.B(wasm.OpLocalGet)
        c.U32(dst_loc)
        c.B(if k < 4 { wasm.OpI32Xor } else { wasm.OpI64Xor })
        c.B(wasm.OpLocalSet)
        c.U32(dst_loc)
    }
    c.B(wasm.OpLocalGet)
    c.U32(0)
    c.B(wasm.OpF32ConvertI32S)
    c.B(wasm.OpLocalGet)
    c.U32(0)
    c.B(wasm.OpF32ConvertI32U)
    c.B(wasm.OpF32Add)
    c.B(wasm.OpLocalGet)
    c.U32(2)
    c.B(wasm.OpF32ConvertI64S)
    c.B(wasm.OpF32Add)
    c.B(wasm.OpLocalGet)
    c.U32(2)
    c.B(wasm.OpF32ConvertI64U)
    c.B(wasm.OpF32Add)
    c.B(wasm.OpLocalGet)
    c.U32(6)
    c.B(wasm.OpF32DemoteF64)
    c.B(wasm.OpF32Add)
    c.B(wasm.OpLocalGet)
    c.U32(0)
    c.B(wasm.OpF32ReinterpretI32)
    c.B(wasm.OpF32Add)
    c.B(wasm.OpLocalSet)
    c.U32(4)

    c.B(wasm.OpLocalGet)
    c.U32(0)
    c.B(wasm.OpF64ConvertI32S)
    c.B(wasm.OpLocalGet)
    c.U32(0)
    c.B(wasm.OpF64ConvertI32U)
    c.B(wasm.OpF64Add)
    c.B(wasm.OpLocalGet)
    c.U32(2)
    c.B(wasm.OpF64ConvertI64S)
    c.B(wasm.OpF64Add)
    c.B(wasm.OpLocalGet)
    c.U32(2)
    c.B(wasm.OpF64ConvertI64U)
    c.B(wasm.OpF64Add)
    c.B(wasm.OpLocalGet)
    c.U32(4)
    c.B(wasm.OpF64PromoteF32)
    c.B(wasm.OpF64Add)
    c.B(wasm.OpLocalGet)
    c.U32(2)
    c.B(wasm.OpF64ReinterpretI64)
    c.B(wasm.OpF64Add)
    c.B(wasm.OpLocalSet)
    c.U32(6)

    c.B(wasm.OpLocalGet)
    c.U32(4)
    c.B(wasm.OpI32ReinterpretF32)
    c.B(wasm.OpLocalGet)
    c.U32(0)
    c.B(wasm.OpI32Xor)
    c.B(wasm.OpLocalGet)
    c.U32(6)
    c.B(wasm.OpI64ReinterpretF64)
    c.B(wasm.OpLocalGet)
    c.U32(2)
    c.B(wasm.OpI64Xor)
    c.B(wasm.OpLocalGet)
    c.U32(4)
    c.B(wasm.OpLocalGet)
    c.U32(6)
    c.B(wasm.OpEnd)

    var locs := WBin.New(a)
    locs.U32(0)
    ps: [8]u8 = [0x7F, 0x7F, 0x7E, 0x7E, 0x7D, 0x7D, 0x7C, 0x7C]
    rs: [4]u8 = [0x7F, 0x7E, 0x7D, 0x7C]
    bytes := BuildTestModule(a, ps[..], rs[..], locs.out.Items(), c.out.Items(), false)
    m := ValidateTestMod(alloc, bytes)
    defer m.Free(alloc)

    tiers: [3]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3]
    for ti in 0..3 {
        for oi in 0..2 {
            os := if oi == 0 { TargetOs.Windows } else { TargetOs.Linux }
            out := CompileHeliosO2(a, &m, 0, O2TestOpts(tiers[ti], os, true)).Must()
            Assert(out.tier == WasmTier.HeliosO2)
            Assert(out.code_len > 200)
            Assert(out.frame_bytes % 16 == 8)
        }
    }
}

// --- Test 9: W1J Self-Recursion (`call rel32`), Callee-Saved `r13`, Compact Frame & Same-Instance Calls ---

test "o2_w1j_self_recursion_direct_call_r13_and_compact_frame" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Build a 3-function module (0 imports, 0 tables, 0 memories):
    //   func 0: recursive `fib(n: i32) -> i32`
    //   func 1: self-tail-recursive `tail_sum(n: i32, acc: i32) -> i32`
    //   func 2: `two_live(x: i32, y: i32) -> i32` calling func 0 with BOTH `x` and `y` live across call!
    var mbin := WBin.New(a)
    mbin.Header()

    var tsec := WBin.New(a)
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
    mbin.Sec(wasm.SecType, tsec.out.Items())

    var fsec := WBin.New(a)
    fsec.U32(3)
    fsec.U32(0)
    fsec.U32(1)
    fsec.U32(1)
    mbin.Sec(wasm.SecFunction, fsec.out.Items())

    // Body 0: `if (n <= 1) return n; return fib(n - 1) + fib(n - 2)`
    var b0 := WBin.New(a)
    b0.U32(0)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpI32Const)
    b0.I32(1)
    b0.B(wasm.OpI32LeS)
    b0.B(wasm.OpIf)
    b0.B(0x40)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpReturn)
    b0.B(wasm.OpEnd)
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

    // Body 1: `if (n <= 0) return acc; return_call tail_sum(n - 1, acc + n)`
    var b1 := WBin.New(a)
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

    // Body 2: `call fib(x) + x + x + y` (both `x` and `y` cross call; `x` has higher weight -> wins `r13`, `y` spills!)
    var b2 := WBin.New(a)
    b2.U32(0)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpCall)
    b2.U32(0)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpI32Add)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpI32Add)
    b2.B(wasm.OpLocalGet)
    b2.U32(1)
    b2.B(wasm.OpI32Add)
    b2.B(wasm.OpEnd)

    var csec := WBin.New(a)
    csec.U32(3)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())
    csec.U32(Trunc[u32](b1.out.Len()))
    csec.Bytes(b1.out.Items())
    csec.U32(Trunc[u32](b2.out.Len()))
    csec.Bytes(b2.out.Items())
    mbin.Sec(wasm.SecCode, csec.out.Items())

    m := ValidateTestMod(alloc, mbin.Done())
    defer m.Free(alloc)

    bopt := wasm_ir.BuildOptions.Default(true)
    var oopt := wasm_ir.OptOptions.Default()
    oopt.enable_inline = false

    // 1. Inspect `fib` regalloc & codegen:
    f0 := wasm_ir.BuildAndOptimizeO2(a, &m, 0, bopt, oopt).Must()
    ra0 := AllocateRegsO2(a, &m, &f0, cpu.FeatureSet.V3).Must()
    Assert(ra0.uses_r13 && ra0.r13_save_off < 0)
    Assert(!ra0.has_helper_calls && !ra0.uses_full_scratch)
    ep0 := f0.BlockParams(wasm_ir.EntryBlock)
    Assert(ra0.locs[Cast[int](ep0[0])].kind == O2LocKind.Gpr && ra0.locs[Cast[int](ep0[0])].gpr == RegCalleeSaved)

    out0 := CompileHeliosO2FromIr(a, &m, &f0, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    Assert(out0.frame_bytes <= 32 && out0.frame_bytes % 16 == 8)
    // Verify BOTH recursive calls emit direct `call rel32` (`0xE8`) targeting offset 0 (`self_entry_label`)!
    c0 := out0.code[0..Cast[int](out0.code_len)]
    var direct_self_calls := 0
    for pc in 0..(c0.Len() - 4) {
        if c0[pc] == 0xE8 {
            rel := Trunc[i32](ReadLeU32(c0, pc + 1))
            if pc + 5 + Cast[int](rel) == 0 {
                direct_self_calls += 1
            }
        }
    }
    Assert(direct_self_calls == 2)

    // 2. Inspect `tail_sum`: compact frame (<= 24B) and direct relative `jmp` to offset 0 (`self_entry_label`)!
    out1 := CompileHeliosO2(a, &m, 1, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    Assert(out1.frame_bytes <= 24 && out1.frame_bytes % 16 == 8)
    c1 := out1.code[0..Cast[int](out1.code_len)]
    var direct_self_jmps := 0
    for pc in 0..(c1.Len() - 1) {
        if c1[pc] == 0xEB && pc + 2 + Cast[int](Trunc[i8](c1[pc + 1])) == 0 {
            direct_self_jmps += 1
        } else if c1[pc] == 0xE9 && pc + 5 <= c1.Len() {
            rel := Trunc[i32](ReadLeU32(c1, pc + 1))
            if pc + 5 + Cast[int](rel) == 0 {
                direct_self_jmps += 1
            }
        }
    }
    Assert(direct_self_jmps >= 1)

    // 3. Inspect `two_live`: memory-free same-module call grants BOTH `r13` and `rbx` (`x` and `y` both stay in callee-saved regs!).
    f2 := wasm_ir.BuildAndOptimizeO2(a, &m, 2, bopt, oopt).Must()
    ra2 := AllocateRegsO2(a, &m, &f2, cpu.FeatureSet.V3).Must()
    Assert(ra2.uses_r13 && ra2.uses_rbx && !ra2.uses_r14 && !ra2.uses_r15)
    ep2 := f2.BlockParams(wasm_ir.EntryBlock)
    Assert(ra2.locs[Cast[int](ep2[0])].kind == O2LocKind.Gpr && ra2.locs[Cast[int](ep2[0])].gpr == RegCalleeSaved)
    Assert(ra2.locs[Cast[int](ep2[1])].kind == O2LocKind.Gpr && ra2.locs[Cast[int](ep2[1])].gpr == RegMem0Base)
    Assert(ra2.spill8_slots == 0)
    out2 := CompileHeliosO2FromIr(a, &m, &f2, 2, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    Assert(out2.code_len > 0 && out2.frame_bytes % 16 == 8)
}

// --- Test 10: W1J `ImmFolded` Dead-Constant Suppression, Shift-Pair Rotate Folding (`rorx`), & `val_is_zext32` ---

test "o2_w1j_imm_folded_rotate_fold_and_zext32_addressing" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Func A: SHA-256-like mixing loop using `(x >>> 7) | (x << 25)`, `i32.rotr`, `i32.xor`, `i32.add` with many constants!
    var mix := WBin.New(a)
    mix.B(wasm.OpLoop)
    mix.B(0x40)
    mix.B(wasm.OpLocalGet)
    mix.U32(0)
    mix.B(wasm.OpI32Const)
    mix.I32(7)
    mix.B(wasm.OpI32ShrU)
    mix.B(wasm.OpLocalGet)
    mix.U32(0)
    mix.B(wasm.OpI32Const)
    mix.I32(25)
    mix.B(wasm.OpI32Shl)
    mix.B(wasm.OpI32Or)
    mix.B(wasm.OpLocalGet)
    mix.U32(0)
    mix.B(wasm.OpI32Const)
    mix.I32(18)
    mix.B(wasm.OpI32Rotr)
    mix.B(wasm.OpI32Xor)
    mix.B(wasm.OpLocalGet)
    mix.U32(0)
    mix.B(wasm.OpI32Const)
    mix.I32(3)
    mix.B(wasm.OpI32ShrU)
    mix.B(wasm.OpI32Xor)
    mix.B(wasm.OpI32Const)
    mix.I32(0x428A_2F98)
    mix.B(wasm.OpI32Add)
    mix.B(wasm.OpLocalSet)
    mix.U32(0)
    mix.B(wasm.OpLocalGet)
    mix.U32(1)
    mix.B(wasm.OpI32Const)
    mix.I32(1)
    mix.B(wasm.OpI32Add)
    mix.B(wasm.OpLocalTee)
    mix.U32(1)
    mix.B(wasm.OpI32Const)
    mix.I32(64)
    mix.B(wasm.OpI32LtU)
    mix.B(wasm.OpBrIf)
    mix.U32(0)
    mix.B(wasm.OpEnd)
    mix.B(wasm.OpLocalGet)
    mix.U32(0)
    mix.B(wasm.OpEnd)

    var mix_locs := WBin.New(a)
    mix_locs.U32(1)
    mix_locs.U32(1)
    mix_locs.B(0x7F)
    p1: [1]u8 = [0x7F]
    r1: [1]u8 = [0x7F]
    mix_bytes := BuildTestModule(a, p1[..], r1[..], mix_locs.out.Items(), mix.out.Items(), false)
    mix_m := ValidateTestMod(alloc, mix_bytes)
    defer mix_m.Free(alloc)

    f_mix := wasm_ir.BuildAndOptimizeO2(a, &mix_m, 0, wasm_ir.BuildOptions.Default(true), wasm_ir.OptOptions.Default()).Must()
    var rotr_count := 0
    for ii in 0..f_mix.insts.Len() {
        ins := &f_mix.insts[ii]
        if (ins.flags & wasm_ir.InstFlagDead) == 0 && ins.op == wasm_ir.IrOp.I32Rotr {
            rotr_count += 1
        }
    }
    // 4x unrolled pure mix loop folds shift-pairs to `I32Rotr` in all 4 unrolled iterations (`4 * 2 = 8`).
    Assert(rotr_count == 8)

    ra_mix := AllocateRegsO2(a, &mix_m, &f_mix, cpu.FeatureSet.V3).Must()
    Assert(ra_mix.spill8_slots == 0)
    var imm_folded_cnt := 0
    for vi in 0..ra_mix.locs.Len() {
        if ra_mix.locs[vi].kind == O2LocKind.ImmFolded {
            imm_folded_cnt += 1
        }
    }
    Assert(imm_folded_cnt >= 5)
    out_mix := CompileHeliosO2FromIr(a, &mix_m, &f_mix, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    Assert(out_mix.code_len > 0 && out_mix.frame_bytes % 16 == 8)

    // Func B: Array sum loop `sum += i32.load(i << 2)` to verify `val_is_zext32` is true on loop IV & address,
    // and conservatively false on the EntryBlock parameter `n`.
    var sum := WBin.New(a)
    sum.B(wasm.OpLoop)
    sum.B(0x40)
    sum.B(wasm.OpLocalGet)
    sum.U32(2)
    sum.B(wasm.OpLocalGet)
    sum.U32(1)
    sum.B(wasm.OpI32Const)
    sum.I32(2)
    sum.B(wasm.OpI32Shl)
    sum.B(wasm.OpI32Load)
    sum.MemArg(2, 0)
    sum.B(wasm.OpI32Add)
    sum.B(wasm.OpLocalSet)
    sum.U32(2)
    sum.B(wasm.OpLocalGet)
    sum.U32(1)
    sum.B(wasm.OpI32Const)
    sum.I32(1)
    sum.B(wasm.OpI32Add)
    sum.B(wasm.OpLocalTee)
    sum.U32(1)
    sum.B(wasm.OpLocalGet)
    sum.U32(0)
    sum.B(wasm.OpI32LtU)
    sum.B(wasm.OpBrIf)
    sum.U32(0)
    sum.B(wasm.OpEnd)
    sum.B(wasm.OpLocalGet)
    sum.U32(2)
    sum.B(wasm.OpEnd)

    var sum_locs := WBin.New(a)
    sum_locs.U32(1)
    sum_locs.U32(2)
    sum_locs.B(0x7F)
    sum_bytes := BuildTestModule(a, p1[..], r1[..], sum_locs.out.Items(), sum.out.Items(), true)
    sum_m := ValidateTestMod(alloc, sum_bytes)
    defer sum_m.Free(alloc)

    f_sum := wasm_ir.BuildAndOptimizeO2(a, &sum_m, 0, wasm_ir.BuildOptions.Default(true), wasm_ir.OptOptions.Default()).Must()
    ra_sum := AllocateRegsO2(a, &sum_m, &f_sum, cpu.FeatureSet.V3).Must()
    ep_sum := f_sum.BlockParams(wasm_ir.EntryBlock)
    Assert(!ra_sum.val_is_zext32[Cast[int](ep_sum[0])])
    var zext_loads := 0
    for ii in 0..f_sum.insts.Len() {
        ins := &f_sum.insts[ii]
        if (ins.flags & wasm_ir.InstFlagDead) == 0 && (ins.op == wasm_ir.IrOp.I32Load || ins.op == wasm_ir.IrOp.LoadIndexed) {
            largs := f_sum.InstArgs(Trunc[wasm_ir.InstId](ii))
            if largs.Len() >= 2 && ra_sum.val_is_zext32[Cast[int](largs[1])] {
                zext_loads += 1
            }
        }
    }
    Assert(zext_loads >= 1)
    out_sum := CompileHeliosO2FromIr(a, &sum_m, &f_sum, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    // 4x unrolled small array sum loop emits 4 guarded hardware trap sites (1 per unrolled iteration).
    Assert(out_sum.code_len > 0 && out_sum.trap_sites.Len() == 4)
}
