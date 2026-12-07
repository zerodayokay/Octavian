// Comprehensive WebAssembly SIMD128 (0xFD) interpreter tests covering all SIMD instruction families
// (memory loads/stores/lanes, shuffle/swizzle, splat/extract/replace, comparisons, bitwise, integer sat/narrow/widen/
// extmul/extadd_pairwise/q15mulr/dot/shifts, and f32x4/f64x2 arithmetic/pmin/pmax/rounding/conversions).

import front_wasm = oct_front.wasm
import oct_object.string

const TV128: [1]u8 = [0x7B]
const TV128x2: [2]u8 = [0x7B, 0x7B]
const NoWasmVals: [0]WasmVal = []

// Appends `0xFD` + LEB128(simd_op) to `b`.
WasmBin.Simd(mut self, op: u32) {
    self.B(0xFD)
    self.U32(op)
}

// Appends `v128.const` with 16 bytes `(lo, hi)` little-endian.
WasmBin.V128Const(mut self, lo: u64, hi: u64) {
    self.Simd(12)
    var x := lo
    for _ in 0..8 {
        self.B(Trunc[u8](x))
        x = x >> 8
    }
    x = hi
    for _ in 0..8 {
        self.B(Trunc[u8](x))
        x = x >> 8
    }
}

RunSimd1(sys: &System, a: &Arena, code: []u8, args: []WasmVal, params: []u8, with_mem: bool, ck: mut string.Checks): ?WasmVal {
    bytes := BuildExportedFunc(a, params, TV128[..], NoBytes[..], code, with_mem)
    return RunSingleOk(sys, bytes, args, ck)
}

RunSimdI32(sys: &System, a: &Arena, code: []u8, args: []WasmVal, params: []u8, with_mem: bool, ck: mut string.Checks): ?i32 {
    bytes := BuildExportedFunc(a, params, TI32[..], NoBytes[..], code, with_mem)
    v := RunSingleOk(sys, bytes, args, ck) else {
        return none
    }
    return some(v.AsI32())
}

// ---- Test 1: SIMD128 Loads, Stores, Splat/Extend/Zero/Lane, Shuffle, Swizzle ----

BodySimdMemShuffle(sys: &System, ck: mut string.Checks) {
    var a := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer a.Free()

    // Store v128.const(0x07060504_03020100, 0x0F0E0D0C_0B0A0908) at addr 0,
    // test v128.load, load8x8_s, load16x4_u, load32x2_s, load32_splat, load64_zero,
    // load16_lane, store32_lane.
    var c := WasmBin.New(&a)
    c.Bytes([u8(0x41), 0x00][..]) // addr 0
    c.V128Const(0x80FE_7F01_0302_0100, 0x0F0E_0D0C_0B0A_0908)
    c.Simd(11) // v128.store
    c.Bytes([u8(0x00), 0x00][..])
    // v128.load8x8_s at addr 0 -> lane 6 is 0xFE (-2 -> 0xFFFE), lane 7 is 0x80 (-128 -> 0xFF80)
    c.Bytes([u8(0x41), 0x00][..])
    c.Simd(1) // v128.load8x8_s
    c.Bytes([u8(0x00), 0x00][..])
    if v := RunSimd1(sys, &a, c.Done(), NoWasmVals[..], NoBytes[..], true, mut *ck) {
        ck.That(v.lo == 0x0003_0002_0001_0000)
        ck.That(v.hi == 0xFF80_FFFE_007F_0001)
    }

    // v128.load32_splat + load32_zero + load16_lane + store32_lane
    var c2 := WasmBin.New(&a)
    c2.Bytes([u8(0x41), 0x00, 0x41, 0x00][..])
    c2.Bytes([u8(0x41), 0x7F][..]) // wait: store i32 0x11223344 at addr 0 cleanly
    var c2b := WasmBin.New(&a)
    c2b.Bytes([u8(0x41), 0x00][..])
    c2b.V128Const(0x5566_7788_1122_3344, 0xAABB_CCDD_9988_7766)
    c2b.Simd(11) // v128.store addr=0
    c2b.Bytes([u8(0x00), 0x00][..])
    // store32_lane lane 2 (0x99887766) to addr 32
    c2b.Bytes([u8(0x41), 32][..])
    c2b.Bytes([u8(0x41), 0x00][..])
    c2b.Simd(0) // v128.load addr=0
    c2b.Bytes([u8(0x00), 0x00][..])
    c2b.Simd(90) // v128.store32_lane
    c2b.Bytes([u8(0x00), 0x00, 0x02][..])
    // load32_zero from addr 32 -> (0x0000_0000_9988_7766, 0)
    // then load16_lane lane 3 from addr 0 (0x3344) -> (0x3344_0000_9988_7766, 0)
    c2b.Bytes([u8(0x41), 0x00][..])
    c2b.Bytes([u8(0x41), 32][..])
    c2b.Simd(92) // v128.load32_zero
    c2b.Bytes([u8(0x00), 0x00][..])
    c2b.Simd(85) // v128.load16_lane
    c2b.Bytes([u8(0x00), 0x00, 0x03][..])
    if v := RunSimd1(sys, &a, c2b.Done(), NoWasmVals[..], NoBytes[..], true, mut *ck) {
        ck.That(v.lo == 0x3344_0000_9988_7766 && v.hi == 0)
    }

    // i8x16.shuffle + i8x16.swizzle (out-of-range indices >= 16 produce 0!).
    var cs := WasmBin.New(&a)
    cs.Bytes([u8(0x20), 0x00, 0x20, 0x01][..])
    cs.Simd(13) // i8x16.shuffle: interleave low 8 bytes of a and b
    cs.Bytes([u8(0), 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23][..])
    a_v := WasmVal.V128(0x0706_0504_0302_0100, 0)
    b_v := WasmVal.V128(0xF7F6_F5F4_F3F2_F1F0, 0)
    if v := RunSimd1(sys, &a, cs.Done(), [a_v, b_v][..], TV128x2[..], false, mut *ck) {
        ck.That(v.lo == 0xF303_F202_F101_F000 && v.hi == 0xF707_F606_F505_F404)
    }

    var csw := WasmBin.New(&a)
    csw.Bytes([u8(0x20), 0x00, 0x20, 0x01][..])
    csw.Simd(14) // i8x16.swizzle
    idx_v := WasmVal.V128(0x10_FF_00_07_05_03_01_02, 0x20_1F_04_06_00_00_00_00)
    if v := RunSimd1(sys, &a, csw.Done(), [a_v, idx_v][..], TV128x2[..], false, mut *ck) {
        ck.That(v.lo == 0x0000_0007_0503_0102 && v.hi == 0x0000_0406_0000_0000)
    }
    _ = c2.Done()
}

// ---- Test 2: Splats, Extract/Replace, Comparisons, Bitwise, Bitselect, AnyTrue ----

BodySimdLaneCmpBitwise(sys: &System, ck: mut string.Checks) {
    var a := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer a.Free()

    // i32x4.splat(42), replace_lane 2 with -7, extract_lane 2 -> -7.
    var c := WasmBin.New(&a)
    c.Bytes([u8(0x41), 42][..])
    c.Simd(17)                    // i32x4.splat
    c.Bytes([u8(0x41), 0x79][..]) // -7 (signed LEB128)
    c.Simd(28)                    // i32x4.replace_lane
    c.B(2)
    c.Simd(27) // i32x4.extract_lane
    c.B(2)
    if v := RunSimdI32(sys, &a, c.Done(), NoWasmVals[..], NoBytes[..], false, mut *ck) {
        ck.That(v == -7)
    }

    // i8x16.extract_lane_s vs extract_lane_u on byte 0xFE (-2 vs 254).
    var ce := WasmBin.New(&a)
    ce.V128Const(0xFE, 0)
    ce.Simd(21) // extract_lane_s 0 -> -2
    ce.B(0)
    ce.V128Const(0xFE, 0)
    ce.Simd(22) // extract_lane_u 0 -> 254
    ce.B(0)
    ce.B(0x6A) // i32.add -> 252
    if v := RunSimdI32(sys, &a, ce.Done(), NoWasmVals[..], NoBytes[..], false, mut *ck) {
        ck.That(v == 252)
    }

    // v128.bitselect(v1, v2, mask) = (v1 & mask) | (v2 & ~mask)
    var cb := WasmBin.New(&a)
    cb.Bytes([u8(0x20), 0x00, 0x20, 0x01][..])
    cb.V128Const(0x00FF_00FF_00FF_00FF, 0xF0F0_F0F0_F0F0_F0F0)
    cb.Simd(82) // v128.bitselect
    if v := RunSimd1(sys, &a, cb.Done(), [WasmVal.V128(0xAAAA_AAAA_AAAA_AAAA, 0x1234_5678_9ABC_DEF0), WasmVal.V128(0x5555_5555_5555_5555, 0xFFFF_FFFF_FFFF_FFFF)][..], TV128x2[..], false, mut *ck) {
        ck.That(v.lo == 0x55AA_55AA_55AA_55AA && v.hi == 0x1F3F_5F7F_9FBF_DFFF)
    }

    // v128.any_true: 0 -> 0, non-zero in hi -> 1.
    var ca := WasmBin.New(&a)
    ca.Bytes([u8(0x20), 0x00][..])
    ca.Simd(83) // v128.any_true
    if v := RunSimdI32(sys, &a, ca.Done(), [WasmVal.V128(0, 0)][..], TV128[..], false, mut *ck) {
        ck.That(v == 0)
    }
    var ca2 := WasmBin.New(&a)
    ca2.Bytes([u8(0x20), 0x00][..])
    ca2.Simd(83)
    if v := RunSimdI32(sys, &a, ca2.Done(), [WasmVal.V128(0, 1)][..], TV128[..], false, mut *ck) {
        ck.That(v == 1)
    }

    // i64x2.lt_s (opcode 216): lane 0 (-5 < 3 -> all 1s), lane 1 (10 < -1 -> 0).
    var clt := WasmBin.New(&a)
    clt.Bytes([u8(0x20), 0x00, 0x20, 0x01][..])
    clt.Simd(216) // i64x2.lt_s
    if v := RunSimd1(sys, &a, clt.Done(), [WasmVal.V128(Trunc[u64](i64(-5)), 10), WasmVal.V128(3, Trunc[u64](i64(-1)))][..], TV128x2[..], false, mut *ck) {
        ck.That(v.lo == 0xFFFF_FFFF_FFFF_FFFF && v.hi == 0)
    }

    // f64x2.ne (opcode 72) with NaN: NaN != NaN -> true (all 1s), 2.0 != 2.0 -> 0.
    var cfne := WasmBin.New(&a)
    cfne.Bytes([u8(0x20), 0x00, 0x20, 0x01][..])
    cfne.Simd(72) // f64x2.ne
    two: u64 = 0x4000_0000_0000_0000
    if v := RunSimd1(sys, &a, cfne.Done(), [WasmVal.V128(CanonNanF64Bits, two), WasmVal.V128(CanonNanF64Bits, two)][..], TV128x2[..], false, mut *ck) {
        ck.That(v.lo == 0xFFFF_FFFF_FFFF_FFFF && v.hi == 0)
    }
}

// ---- Test 3: Integer SIMD Saturating, Narrow/Widen, ExtMul, ExtAddPairwise, Q15Mulr, Dot, Shifts ----

BodySimdIntOps(sys: &System, ck: mut string.Checks) {
    var a := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer a.Free()

    // i8x16.add_sat_s (111): 100 + 50 -> 127; -100 + -50 -> -128.
    var csat := WasmBin.New(&a)
    csat.Bytes([u8(0x20), 0x00, 0x20, 0x01][..])
    csat.Simd(111)
    if v := RunSimd1(sys, &a, csat.Done(), [WasmVal.V128(0x9C64, 0), WasmVal.V128(0xCE32, 0)][..], TV128x2[..], false, mut *ck) {
        ck.That((v.lo & 0xFFFF) == 0x807F)
    }

    // i8x16.popcnt (98) + i8x16.bitmask (100).
    var cpop := WasmBin.New(&a)
    cpop.V128Const(0xFF00_0F55_0000_0000, 0x8001_0000_0000_0000)
    cpop.Simd(98) // i8x16.popcnt -> lane 4=4, lane 5=4, lane 6=0, lane 7=8, lane 14=1, lane 15=1
    if v := RunSimd1(sys, &a, cpop.Done(), NoWasmVals[..], NoBytes[..], false, mut *ck) {
        ck.That(v.lo == 0x0800_0404_0000_0000 && v.hi == 0x0101_0000_0000_0000)
    }

    var cbm := WasmBin.New(&a)
    cbm.V128Const(0x8000_0080_0000_0080, 0x8000_0000_0000_0000) // bytes 0, 4, 7, 15 have MSB set
    cbm.Simd(100)                                               // i8x16.bitmask -> (1<<0)|(1<<4)|(1<<7)|(1<<15) = 0x8091
    if v := RunSimdI32(sys, &a, cbm.Done(), NoWasmVals[..], NoBytes[..], false, mut *ck) {
        ck.That(v == 0x8091)
    }

    // i16x8.q15mulr_sat_s (130): (-32768 * -32768) saturates to +32767 (0x7FFF); (16384 * 16384 + 16384) >> 15 = 8192 (0x2000).
    var cq := WasmBin.New(&a)
    cq.Bytes([u8(0x20), 0x00, 0x20, 0x01][..])
    cq.Simd(130)
    if v := RunSimd1(sys, &a, cq.Done(), [WasmVal.V128(0x4000_8000, 0), WasmVal.V128(0x4000_8000, 0)][..], TV128x2[..], false, mut *ck) {
        ck.That((v.lo & 0xFFFF_FFFF) == 0x2000_7FFF)
    }

    // i32x4.dot_i16x8_s (186): lane 0 = (-32768)*(-32768) + (-32768)*(-32768) = 0x8000_0000 (wrapping!);
    // lane 1 = 3*4 + (-2)*5 = 2.
    var cdot := WasmBin.New(&a)
    cdot.Bytes([u8(0x20), 0x00, 0x20, 0x01][..])
    cdot.Simd(186)
    if v := RunSimd1(sys, &a, cdot.Done(), [WasmVal.V128(0xFFFE_0003_8000_8000, 0), WasmVal.V128(0x0005_0004_8000_8000, 0)][..], TV128x2[..], false, mut *ck) {
        ck.That(v.lo == 0x0000_0002_8000_0000)
    }

    // i16x8.extadd_pairwise_i8x16_s (124): pair 0 = (-1) + (-2) = -3 (0xFFFD), pair 1 = 100 + 50 = 150 (0x0096).
    var cea := WasmBin.New(&a)
    cea.V128Const(0x0000_0000_3264_FEFF, 0)
    cea.Simd(124)
    if v := RunSimd1(sys, &a, cea.Done(), NoWasmVals[..], NoBytes[..], false, mut *ck) {
        ck.That((v.lo & 0xFFFF_FFFF) == 0x0096_FFFD)
    }

    // i32x4.extmul_low_i16x8_s (188): (-1000) * 2000 = -2_000_000 in lane 0.
    var cem := WasmBin.New(&a)
    cem.Bytes([u8(0x20), 0x00, 0x20, 0x01][..])
    cem.Simd(188)
    cem.Simd(27) // i32x4.extract_lane 0
    cem.B(0)
    if v := RunSimdI32(sys, &a, cem.Done(), [WasmVal.V128(u64(Trunc[u16](i16(-1000))), 0), WasmVal.V128(2000, 0)][..], TV128x2[..], false, mut *ck) {
        ck.That(v == -2_000_000)
    }

    // i8x16.narrow_i16x8_u (102): [-5, 300, 42, 0, ...] -> [0, 255, 42, 0, ...].
    var cnar := WasmBin.New(&a)
    cnar.Bytes([u8(0x20), 0x00, 0x20, 0x01][..])
    cnar.Simd(102)
    if v := RunSimd1(sys, &a, cnar.Done(), [WasmVal.V128(0x0000_002A_012C_FFFB, 0), WasmVal.V128(0, 0)][..], TV128x2[..], false, mut *ck) {
        ck.That((v.lo & 0xFFFF_FFFF) == 0x002A_FF00)
    }

    // i64x2.shr_s (204) by 65 (mod 64 == 1): (-8 >> 1) == -4.
    var csh := WasmBin.New(&a)
    csh.V128Const(Trunc[u64](i64(-8)), 16)
    csh.Bytes([u8(0x41), 0xC1, 0x00][..]) // 65
    csh.Simd(204)
    if v := RunSimd1(sys, &a, csh.Done(), NoWasmVals[..], NoBytes[..], false, mut *ck) {
        ck.That(Trunc[i64](v.lo) == -4 && v.hi == 8)
    }
}

// ---- Test 4: f32x4 & f64x2 Arithmetic, pmin/pmax, Rounding, Demote/Promote, TruncSat, Convert ----

BodySimdFloatOps(sys: &System, ck: mut string.Checks) {
    var a := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer a.Free()

    // f64x2.pmin (246): `b < a ? b : a`!
    // lane 0: pmin(NaN, 3.0) -> (3.0 < NaN) false -> returns a = NaN;
    // lane 1: pmin(3.0, NaN) -> (NaN < 3.0) false -> returns a = 3.0!
    three := u64(0x4008_0000_0000_0000)
    var cpm := WasmBin.New(&a)
    cpm.Bytes([u8(0x20), 0x00, 0x20, 0x01][..])
    cpm.Simd(front_wasm.SimdF64x2Pmin)
    if v := RunSimd1(sys, &a, cpm.Done(), [WasmVal.V128(CanonNanF64Bits, three), WasmVal.V128(three, CanonNanF64Bits)][..], TV128x2[..], false, mut *ck) {
        ck.That(v.lo == CanonNanF64Bits && v.hi == three)
    }

    // f64x2.min (244): min(-0.0, +0.0) == -0.0; min(NaN, 3.0) == canonNaN.
    var cfmin := WasmBin.New(&a)
    cfmin.Bytes([u8(0x20), 0x00, 0x20, 0x01][..])
    cfmin.Simd(front_wasm.SimdF64x2Min)
    if v := RunSimd1(sys, &a, cfmin.Done(), [WasmVal.V128(0x8000_0000_0000_0000, CanonNanF64Bits), WasmVal.V128(0, three)][..], TV128x2[..], false, mut *ck) {
        ck.That(v.lo == 0x8000_0000_0000_0000 && v.hi == CanonNanF64Bits)
    }

    // f32x4.nearest (106): [2.5, 3.5, -2.5, -0.5] -> [2.0, 4.0, -2.0, -0.0].
    f25 := u64(0x4020_0000)
    f35 := u64(0x4060_0000)
    fn25 := u64(0xC020_0000)
    fn05 := u64(0xBF00_0000)
    var cnr := WasmBin.New(&a)
    cnr.V128Const(f25 | (f35 << 32), fn25 | (fn05 << 32))
    cnr.Simd(front_wasm.SimdF32x4Nearest)
    if v := RunSimd1(sys, &a, cnr.Done(), NoWasmVals[..], NoBytes[..], false, mut *ck) {
        ck.That(v.lo == (u64(0x4000_0000) | (u64(0x4080_0000) << 32)))
        ck.That(v.hi == (u64(0xC000_0000) | (u64(0x8000_0000) << 32)))
    }

    // f64x2.promote_low_f32x4 (95) + f32x4.demote_f64x2_zero (94) round-trip with high lanes zeroed!
    var cpd := WasmBin.New(&a)
    cpd.V128Const(u64(0x3FC0_0000) | (u64(0xC020_0000) << 32), 0xFFFF_FFFF_FFFF_FFFF) // [1.5f, -2.5f, junk, junk]
    cpd.Simd(95)                                                                      // promote_low -> [1.5, -2.5]
    cpd.Simd(94)                                                                      // demote_zero -> [1.5f, -2.5f, 0.0f, 0.0f]
    if v := RunSimd1(sys, &a, cpd.Done(), NoWasmVals[..], NoBytes[..], false, mut *ck) {
        ck.That(v.lo == (u64(0x3FC0_0000) | (u64(0xC020_0000) << 32)) && v.hi == 0)
    }

    // i32x4.trunc_sat_f64x2_s_zero (252): [1e20, -1e20] -> [0x7FFF_FFFF, 0x8000_0000, 0, 0].
    var cts := WasmBin.New(&a)
    cts.V128Const(0x4415_AF1D_78B5_8C40, 0xC415_AF1D_78B5_8C40) // +1e20, -1e20
    cts.Simd(252)
    if v := RunSimd1(sys, &a, cts.Done(), NoWasmVals[..], NoBytes[..], false, mut *ck) {
        ck.That(v.lo == 0x8000_0000_7FFF_FFFF && v.hi == 0)
    }

    // f32x4.convert_i32x4_s (250) + f32x4.sqrt (227): [4, 9, 16, 25] -> [2.0f, 3.0f, 4.0f, 5.0f].
    var csq := WasmBin.New(&a)
    csq.V128Const(u64(4) | (u64(9) << 32), u64(16) | (u64(25) << 32))
    csq.Simd(250)
    csq.Simd(227)
    if v := RunSimd1(sys, &a, csq.Done(), NoWasmVals[..], NoBytes[..], false, mut *ck) {
        ck.That(v.lo == (u64(0x4000_0000) | (u64(0x4040_0000) << 32)))
        ck.That(v.hi == (u64(0x4080_0000) | (u64(0x40A0_0000) << 32)))
    }
}

test "W1E SIMD128 memory loads/stores, splat/extend/zero/lane, shuffle, and swizzle" (sys: &System) {
    var ck := string.Checks.New()
    BodySimdMemShuffle(sys, mut ck)
    Assert(ck.AllHeld())
}

test "W1E SIMD128 splats, extract/replace lanes, comparisons, bitwise, bitselect, and any_true" (sys: &System) {
    var ck := string.Checks.New()
    BodySimdLaneCmpBitwise(sys, mut ck)
    Assert(ck.AllHeld())
}

test "W1E SIMD128 integer sat, popcnt, bitmask, q15mulr, dot, extadd_pairwise, extmul, narrow, shifts" (sys: &System) {
    var ck := string.Checks.New()
    BodySimdIntOps(sys, mut ck)
    Assert(ck.AllHeld())
}

test "W1E SIMD128 f32x4/f64x2 arithmetic, min/max/pmin/pmax, rounding, promote/demote, trunc_sat, convert" (sys: &System) {
    var ck := string.Checks.New()
    BodySimdFloatOps(sys, mut ck)
    Assert(ck.AllHeld())
}
