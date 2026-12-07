// WebAssembly Core 2.0 SIMD128 (`0xFD`) Tier 0 interpreter — Part 2:
// Integer & floating-point lane arithmetic, saturating ops, shifts, narrowing/widening, extmul,
// extadd_pairwise, q15mulr_sat_s, dot, i64x2 comparisons, and float<->int vector conversions (96..255).

import front_wasm = oct_front.wasm
import std.math

// Dispatches SIMD128 opcodes `96..255`.
ExecSimdArithOp(alloc: &Alloc, sub: u32, stk: mut HeapList[WasmVal]): ?WasmTrap {
    if sub <= front_wasm.SimdI32x4ExtaddPairwiseI16x8U {
        return ExecSimdI8x16AndPairwise(alloc, sub, stk)
    }
    if sub <= front_wasm.SimdI16x8ExtmulHighI8x16U {
        return ExecSimdI16x8(alloc, sub, stk)
    }
    if sub <= front_wasm.SimdI32x4ExtmulHighI16x8U {
        return ExecSimdI32x4(alloc, sub, stk)
    }
    if sub <= front_wasm.SimdI64x2ExtmulHighI32x4U {
        return ExecSimdI64x2(alloc, sub, stk)
    }
    return ExecSimdFloatAndConv(alloc, sub, stk)
}

// Executes `0xFD 96..127`: `i8x16.*`, `f32x4.{ceil,floor,trunc,nearest}`, `f64x2.{ceil,floor,trunc}`, `extadd_pairwise`.
ExecSimdI8x16AndPairwise(alloc: &Alloc, sub: u32, stk: mut HeapList[WasmVal]): ?WasmTrap {
    var out := WasmVal.V128(0, 0)
    match sub {
        front_wasm.SimdI8x16Abs {
            a := PopVal(stk)
            for i in 0..16 {
                si := GetLaneI8(a, i)
                u := GetLaneU8(a, i)
                out = SetLaneU8(out, i, if si < 0 { 0 -% u } else { u })
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI8x16Neg {
            a := PopVal(stk)
            for i in 0..16 {
                out = SetLaneU8(out, i, 0 -% GetLaneU8(a, i))
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI8x16Popcnt {
            a := PopVal(stk)
            for i in 0..16 {
                out = SetLaneU8(out, i, Trunc[u8](math.OnesCount8(GetLaneU8(a, i))))
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI8x16AllTrue {
            a := PopVal(stk)
            var ok := true
            for i in 0..16 {
                if GetLaneU8(a, i) == 0 {
                    ok = false
                }
            }
            return PushBool(alloc, stk, ok)
        }
        front_wasm.SimdI8x16Bitmask {
            a := PopVal(stk)
            var mask: u32 = 0
            for i in 0..16 {
                if (GetLaneU8(a, i) & 0x80) != 0 {
                    mask = mask | (u32(1) << Cast[u32](i))
                }
            }
            return PushVal(alloc, stk, WasmVal.U32(mask))
        }
        front_wasm.SimdI8x16NarrowI16x8S | front_wasm.SimdI8x16NarrowI16x8U {
            b := PopVal(stk)
            a := PopVal(stk)
            is_s := sub == front_wasm.SimdI8x16NarrowI16x8S
            for i in 0..8 {
                va := i32(GetLaneI16(a, i))
                vb := i32(GetLaneI16(b, i))
                out = SetLaneU8(out, i, if is_s { SatI8(va) } else { SatU8(va) })
                out = SetLaneU8(out, i + 8, if is_s { SatI8(vb) } else { SatU8(vb) })
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdF32x4Ceil | front_wasm.SimdF32x4Floor | front_wasm.SimdF32x4Trunc | front_wasm.SimdF32x4Nearest {
            a := PopVal(stk)
            for i in 0..4 {
                x := f32.FromBits(GetLaneU32(a, i))
                r := match sub {
                    front_wasm.SimdF32x4Ceil { math.CeilF32(x) }
                    front_wasm.SimdF32x4Floor { math.FloorF32(x) }
                    front_wasm.SimdF32x4Trunc { math.RoundToZeroF32(x) }
                    _ { math.RoundEvenF32(x) }
                }
                out = SetLaneU32(out, i, CanonF32Bits(r))
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI8x16Shl | front_wasm.SimdI8x16ShrS | front_wasm.SimdI8x16ShrU {
            sh := PopVal(stk).AsU32() & 7
            a := PopVal(stk)
            for i in 0..16 {
                r: u8 = match sub {
                    front_wasm.SimdI8x16Shl { GetLaneU8(a, i) << sh }
                    front_wasm.SimdI8x16ShrS { Trunc[u8](GetLaneI8(a, i) >> sh) }
                    _ { GetLaneU8(a, i) >> sh }
                }
                out = SetLaneU8(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdF64x2Ceil | front_wasm.SimdF64x2Floor | front_wasm.SimdF64x2Trunc {
            a := PopVal(stk)
            for i in 0..2 {
                x := f64.FromBits(GetLaneU64(a, i))
                r := match sub {
                    front_wasm.SimdF64x2Ceil { math.Ceil(x) }
                    front_wasm.SimdF64x2Floor { math.Floor(x) }
                    _ { math.RoundToZero(x) }
                }
                out = SetLaneU64(out, i, CanonF64Bits(r))
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI16x8ExtaddPairwiseI8x16S {
            a := PopVal(stk)
            for i in 0..8 {
                sum := i32(GetLaneI8(a, i * 2)) +% i32(GetLaneI8(a, i * 2 + 1))
                out = SetLaneU16(out, i, Trunc[u16](Trunc[u32](sum)))
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI16x8ExtaddPairwiseI8x16U {
            a := PopVal(stk)
            for i in 0..8 {
                sum := u32(GetLaneU8(a, i * 2)) +% u32(GetLaneU8(a, i * 2 + 1))
                out = SetLaneU16(out, i, Trunc[u16](sum))
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI32x4ExtaddPairwiseI16x8S {
            a := PopVal(stk)
            for i in 0..4 {
                sum := i32(GetLaneI16(a, i * 2)) +% i32(GetLaneI16(a, i * 2 + 1))
                out = SetLaneU32(out, i, Trunc[u32](sum))
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI32x4ExtaddPairwiseI16x8U {
            a := PopVal(stk)
            for i in 0..4 {
                sum := u32(GetLaneU16(a, i * 2)) +% u32(GetLaneU16(a, i * 2 + 1))
                out = SetLaneU32(out, i, sum)
            }
            return PushVal(alloc, stk, out)
        }
        _ {
            b := PopVal(stk)
            a := PopVal(stk)
            for i in 0..16 {
                au := GetLaneU8(a, i)
                bu := GetLaneU8(b, i)
                ai := i32(GetLaneI8(a, i))
                bi := i32(GetLaneI8(b, i))
                r: u8 = match sub {
                    front_wasm.SimdI8x16Add { au +% bu }
                    front_wasm.SimdI8x16AddSatS { SatI8(ai + bi) }
                    front_wasm.SimdI8x16AddSatU { SatU8(i32(au) + i32(bu)) }
                    front_wasm.SimdI8x16Sub { au -% bu }
                    front_wasm.SimdI8x16SubSatS { SatI8(ai - bi) }
                    front_wasm.SimdI8x16SubSatU { SatU8(i32(au) - i32(bu)) }
                    front_wasm.SimdI8x16MinS { if ai < bi { au } else { bu } }
                    front_wasm.SimdI8x16MinU { if au < bu { au } else { bu } }
                    front_wasm.SimdI8x16MaxS { if ai > bi { au } else { bu } }
                    front_wasm.SimdI8x16MaxU { if au > bu { au } else { bu } }
                    _ { Trunc[u8]((u32(au) +% u32(bu) +% 1) >> 1) }
                }
                out = SetLaneU8(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
    }
}

// Executes `0xFD 128..159`: `i16x8.*` and `f64x2.nearest` (148).
ExecSimdI16x8(alloc: &Alloc, sub: u32, stk: mut HeapList[WasmVal]): ?WasmTrap {
    var out := WasmVal.V128(0, 0)
    match sub {
        front_wasm.SimdI16x8Abs {
            a := PopVal(stk)
            for i in 0..8 {
                si := GetLaneI16(a, i)
                u := GetLaneU16(a, i)
                out = SetLaneU16(out, i, if si < 0 { 0 -% u } else { u })
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI16x8Neg {
            a := PopVal(stk)
            for i in 0..8 {
                out = SetLaneU16(out, i, 0 -% GetLaneU16(a, i))
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI16x8AllTrue {
            a := PopVal(stk)
            var ok := true
            for i in 0..8 {
                if GetLaneU16(a, i) == 0 {
                    ok = false
                }
            }
            return PushBool(alloc, stk, ok)
        }
        front_wasm.SimdI16x8Bitmask {
            a := PopVal(stk)
            var mask: u32 = 0
            for i in 0..8 {
                if (GetLaneU16(a, i) & 0x8000) != 0 {
                    mask = mask | (u32(1) << Cast[u32](i))
                }
            }
            return PushVal(alloc, stk, WasmVal.U32(mask))
        }
        front_wasm.SimdI16x8NarrowI32x4S | front_wasm.SimdI16x8NarrowI32x4U {
            b := PopVal(stk)
            a := PopVal(stk)
            is_s := sub == front_wasm.SimdI16x8NarrowI32x4S
            for i in 0..4 {
                va := GetLaneI32(a, i)
                vb := GetLaneI32(b, i)
                out = SetLaneU16(out, i, if is_s { SatI16(va) } else { SatU16(va) })
                out = SetLaneU16(out, i + 4, if is_s { SatI16(vb) } else { SatU16(vb) })
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI16x8ExtendLowI8x16S | front_wasm.SimdI16x8ExtendHighI8x16S | front_wasm.SimdI16x8ExtendLowI8x16U | front_wasm.SimdI16x8ExtendHighI8x16U {
            a := PopVal(stk)
            base := if sub == front_wasm.SimdI16x8ExtendHighI8x16S || sub == front_wasm.SimdI16x8ExtendHighI8x16U { 8 } else { 0 }
            is_s := sub == front_wasm.SimdI16x8ExtendLowI8x16S || sub == front_wasm.SimdI16x8ExtendHighI8x16S
            for i in 0..8 {
                r: u16 = if is_s { Trunc[u16](i16(GetLaneI8(a, base + i))) } else { u16(GetLaneU8(a, base + i)) }
                out = SetLaneU16(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI16x8Shl | front_wasm.SimdI16x8ShrS | front_wasm.SimdI16x8ShrU {
            sh := PopVal(stk).AsU32() & 15
            a := PopVal(stk)
            for i in 0..8 {
                r: u16 = match sub {
                    front_wasm.SimdI16x8Shl { GetLaneU16(a, i) << sh }
                    front_wasm.SimdI16x8ShrS { Trunc[u16](GetLaneI16(a, i) >> sh) }
                    _ { GetLaneU16(a, i) >> sh }
                }
                out = SetLaneU16(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdF64x2Nearest {
            a := PopVal(stk)
            r0 := CanonF64Bits(math.RoundEven(f64.FromBits(a.lo)))
            r1 := CanonF64Bits(math.RoundEven(f64.FromBits(a.hi)))
            return PushVal(alloc, stk, WasmVal.V128(r0, r1))
        }
        front_wasm.SimdI16x8ExtmulLowI8x16S | front_wasm.SimdI16x8ExtmulHighI8x16S | front_wasm.SimdI16x8ExtmulLowI8x16U | front_wasm.SimdI16x8ExtmulHighI8x16U {
            b := PopVal(stk)
            a := PopVal(stk)
            base := if sub == front_wasm.SimdI16x8ExtmulHighI8x16S || sub == front_wasm.SimdI16x8ExtmulHighI8x16U { 8 } else { 0 }
            is_s := sub == front_wasm.SimdI16x8ExtmulLowI8x16S || sub == front_wasm.SimdI16x8ExtmulHighI8x16S
            for i in 0..8 {
                r: u16 = if is_s {
                    Trunc[u16](i16(GetLaneI8(a, base + i)) *% i16(GetLaneI8(b, base + i)))
                } else {
                    u16(GetLaneU8(a, base + i)) *% u16(GetLaneU8(b, base + i))
                }
                out = SetLaneU16(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        _ {
            b := PopVal(stk)
            a := PopVal(stk)
            for i in 0..8 {
                au := GetLaneU16(a, i)
                bu := GetLaneU16(b, i)
                ai := i32(GetLaneI16(a, i))
                bi := i32(GetLaneI16(b, i))
                r: u16 = match sub {
                    front_wasm.SimdI16x8Q15mulrSatS { SatI16((ai *% bi +% 0x4000) >> 15) }
                    front_wasm.SimdI16x8Add { au +% bu }
                    front_wasm.SimdI16x8AddSatS { SatI16(ai + bi) }
                    front_wasm.SimdI16x8AddSatU { SatU16(i32(au) + i32(bu)) }
                    front_wasm.SimdI16x8Sub { au -% bu }
                    front_wasm.SimdI16x8SubSatS { SatI16(ai - bi) }
                    front_wasm.SimdI16x8SubSatU { SatU16(i32(au) - i32(bu)) }
                    front_wasm.SimdI16x8Mul { au *% bu }
                    front_wasm.SimdI16x8MinS { if ai < bi { au } else { bu } }
                    front_wasm.SimdI16x8MinU { if au < bu { au } else { bu } }
                    front_wasm.SimdI16x8MaxS { if ai > bi { au } else { bu } }
                    front_wasm.SimdI16x8MaxU { if au > bu { au } else { bu } }
                    front_wasm.SimdI16x8AvgrU { Trunc[u16]((u32(au) +% u32(bu) +% 1) >> 1) }
                    _ { return some(WasmTrap.Unreachable) }
                }
                out = SetLaneU16(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
    }
}

// Executes `0xFD 160..191`: `i32x4.*`.
ExecSimdI32x4(alloc: &Alloc, sub: u32, stk: mut HeapList[WasmVal]): ?WasmTrap {
    var out := WasmVal.V128(0, 0)
    match sub {
        front_wasm.SimdI32x4Abs {
            a := PopVal(stk)
            for i in 0..4 {
                si := GetLaneI32(a, i)
                u := GetLaneU32(a, i)
                out = SetLaneU32(out, i, if si < 0 { 0 -% u } else { u })
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI32x4Neg {
            a := PopVal(stk)
            for i in 0..4 {
                out = SetLaneU32(out, i, 0 -% GetLaneU32(a, i))
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI32x4AllTrue {
            a := PopVal(stk)
            var ok := true
            for i in 0..4 {
                if GetLaneU32(a, i) == 0 {
                    ok = false
                }
            }
            return PushBool(alloc, stk, ok)
        }
        front_wasm.SimdI32x4Bitmask {
            a := PopVal(stk)
            var mask: u32 = 0
            for i in 0..4 {
                if (GetLaneU32(a, i) & 0x8000_0000) != 0 {
                    mask = mask | (u32(1) << Cast[u32](i))
                }
            }
            return PushVal(alloc, stk, WasmVal.U32(mask))
        }
        front_wasm.SimdI32x4ExtendLowI16x8S | front_wasm.SimdI32x4ExtendHighI16x8S | front_wasm.SimdI32x4ExtendLowI16x8U | front_wasm.SimdI32x4ExtendHighI16x8U {
            a := PopVal(stk)
            base := if sub == front_wasm.SimdI32x4ExtendHighI16x8S || sub == front_wasm.SimdI32x4ExtendHighI16x8U { 4 } else { 0 }
            is_s := sub == front_wasm.SimdI32x4ExtendLowI16x8S || sub == front_wasm.SimdI32x4ExtendHighI16x8S
            for i in 0..4 {
                r: u32 = if is_s { Trunc[u32](i32(GetLaneI16(a, base + i))) } else { u32(GetLaneU16(a, base + i)) }
                out = SetLaneU32(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI32x4Shl | front_wasm.SimdI32x4ShrS | front_wasm.SimdI32x4ShrU {
            sh := PopVal(stk).AsU32() & 31
            a := PopVal(stk)
            for i in 0..4 {
                r: u32 = match sub {
                    front_wasm.SimdI32x4Shl { GetLaneU32(a, i) << sh }
                    front_wasm.SimdI32x4ShrS { Trunc[u32](GetLaneI32(a, i) >> sh) }
                    _ { GetLaneU32(a, i) >> sh }
                }
                out = SetLaneU32(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI32x4DotI16x8S {
            b := PopVal(stk)
            a := PopVal(stk)
            for i in 0..4 {
                p0 := i32(GetLaneI16(a, i * 2)) *% i32(GetLaneI16(b, i * 2))
                p1 := i32(GetLaneI16(a, i * 2 + 1)) *% i32(GetLaneI16(b, i * 2 + 1))
                out = SetLaneU32(out, i, Trunc[u32](p0 +% p1))
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI32x4ExtmulLowI16x8S | front_wasm.SimdI32x4ExtmulHighI16x8S | front_wasm.SimdI32x4ExtmulLowI16x8U | front_wasm.SimdI32x4ExtmulHighI16x8U {
            b := PopVal(stk)
            a := PopVal(stk)
            base := if sub == front_wasm.SimdI32x4ExtmulHighI16x8S || sub == front_wasm.SimdI32x4ExtmulHighI16x8U { 4 } else { 0 }
            is_s := sub == front_wasm.SimdI32x4ExtmulLowI16x8S || sub == front_wasm.SimdI32x4ExtmulHighI16x8S
            for i in 0..4 {
                r: u32 = if is_s {
                    Trunc[u32](i32(GetLaneI16(a, base + i)) *% i32(GetLaneI16(b, base + i)))
                } else {
                    u32(GetLaneU16(a, base + i)) *% u32(GetLaneU16(b, base + i))
                }
                out = SetLaneU32(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        _ {
            b := PopVal(stk)
            a := PopVal(stk)
            for i in 0..4 {
                au := GetLaneU32(a, i)
                bu := GetLaneU32(b, i)
                ai := GetLaneI32(a, i)
                bi := GetLaneI32(b, i)
                r: u32 = match sub {
                    front_wasm.SimdI32x4Add { au +% bu }
                    front_wasm.SimdI32x4Sub { au -% bu }
                    front_wasm.SimdI32x4Mul { au *% bu }
                    front_wasm.SimdI32x4MinS { if ai < bi { au } else { bu } }
                    front_wasm.SimdI32x4MinU { if au < bu { au } else { bu } }
                    front_wasm.SimdI32x4MaxS { if ai > bi { au } else { bu } }
                    front_wasm.SimdI32x4MaxU { if au > bu { au } else { bu } }
                    _ { return some(WasmTrap.Unreachable) }
                }
                out = SetLaneU32(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
    }
}

// Executes `0xFD 192..223`: `i64x2.*`.
ExecSimdI64x2(alloc: &Alloc, sub: u32, stk: mut HeapList[WasmVal]): ?WasmTrap {
    var out := WasmVal.V128(0, 0)
    match sub {
        front_wasm.SimdI64x2Abs {
            a := PopVal(stk)
            for i in 0..2 {
                si := GetLaneI64(a, i)
                u := GetLaneU64(a, i)
                out = SetLaneU64(out, i, if si < 0 { 0 -% u } else { u })
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI64x2Neg {
            a := PopVal(stk)
            return PushVal(alloc, stk, WasmVal.V128(0 -% a.lo, 0 -% a.hi))
        }
        front_wasm.SimdI64x2AllTrue {
            a := PopVal(stk)
            return PushBool(alloc, stk, a.lo != 0 && a.hi != 0)
        }
        front_wasm.SimdI64x2Bitmask {
            a := PopVal(stk)
            m0 := if (a.lo >> 63) != 0 { u32(1) } else { u32(0) }
            m1 := if (a.hi >> 63) != 0 { u32(2) } else { u32(0) }
            return PushVal(alloc, stk, WasmVal.U32(m0 | m1))
        }
        front_wasm.SimdI64x2ExtendLowI32x4S | front_wasm.SimdI64x2ExtendHighI32x4S | front_wasm.SimdI64x2ExtendLowI32x4U | front_wasm.SimdI64x2ExtendHighI32x4U {
            a := PopVal(stk)
            base := if sub == front_wasm.SimdI64x2ExtendHighI32x4S || sub == front_wasm.SimdI64x2ExtendHighI32x4U { 2 } else { 0 }
            is_s := sub == front_wasm.SimdI64x2ExtendLowI32x4S || sub == front_wasm.SimdI64x2ExtendHighI32x4S
            for i in 0..2 {
                r: u64 = if is_s { Trunc[u64](i64(GetLaneI32(a, base + i))) } else { u64(GetLaneU32(a, base + i)) }
                out = SetLaneU64(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI64x2Shl | front_wasm.SimdI64x2ShrS | front_wasm.SimdI64x2ShrU {
            sh := u64(PopVal(stk).AsU32() & 63)
            a := PopVal(stk)
            for i in 0..2 {
                r: u64 = match sub {
                    front_wasm.SimdI64x2Shl { GetLaneU64(a, i) << sh }
                    front_wasm.SimdI64x2ShrS { Trunc[u64](GetLaneI64(a, i) >> sh) }
                    _ { GetLaneU64(a, i) >> sh }
                }
                out = SetLaneU64(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI64x2ExtmulLowI32x4S | front_wasm.SimdI64x2ExtmulHighI32x4S | front_wasm.SimdI64x2ExtmulLowI32x4U | front_wasm.SimdI64x2ExtmulHighI32x4U {
            b := PopVal(stk)
            a := PopVal(stk)
            base := if sub == front_wasm.SimdI64x2ExtmulHighI32x4S || sub == front_wasm.SimdI64x2ExtmulHighI32x4U { 2 } else { 0 }
            is_s := sub == front_wasm.SimdI64x2ExtmulLowI32x4S || sub == front_wasm.SimdI64x2ExtmulHighI32x4S
            for i in 0..2 {
                r: u64 = if is_s {
                    Trunc[u64](i64(GetLaneI32(a, base + i)) *% i64(GetLaneI32(b, base + i)))
                } else {
                    u64(GetLaneU32(a, base + i)) *% u64(GetLaneU32(b, base + i))
                }
                out = SetLaneU64(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        _ {
            b := PopVal(stk)
            a := PopVal(stk)
            for i in 0..2 {
                au := GetLaneU64(a, i)
                bu := GetLaneU64(b, i)
                ai := GetLaneI64(a, i)
                bi := GetLaneI64(b, i)
                r: u64 = match sub {
                    front_wasm.SimdI64x2Add { au +% bu }
                    front_wasm.SimdI64x2Sub { au -% bu }
                    front_wasm.SimdI64x2Mul { au *% bu }
                    front_wasm.SimdI64x2Eq { if au == bu { 0xFFFF_FFFF_FFFF_FFFF } else { 0 } }
                    front_wasm.SimdI64x2Ne { if au != bu { 0xFFFF_FFFF_FFFF_FFFF } else { 0 } }
                    front_wasm.SimdI64x2LtS { if ai < bi { 0xFFFF_FFFF_FFFF_FFFF } else { 0 } }
                    front_wasm.SimdI64x2GtS { if ai > bi { 0xFFFF_FFFF_FFFF_FFFF } else { 0 } }
                    front_wasm.SimdI64x2LeS { if ai <= bi { 0xFFFF_FFFF_FFFF_FFFF } else { 0 } }
                    front_wasm.SimdI64x2GeS { if ai >= bi { 0xFFFF_FFFF_FFFF_FFFF } else { 0 } }
                    _ { return some(WasmTrap.Unreachable) }
                }
                out = SetLaneU64(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
    }
}

// Executes `0xFD 224..255`: `f32x4.*`, `f64x2.*`, and float<->int vector conversions.
ExecSimdFloatAndConv(alloc: &Alloc, sub: u32, stk: mut HeapList[WasmVal]): ?WasmTrap {
    var out := WasmVal.V128(0, 0)
    match sub {
        front_wasm.SimdF32x4Abs | front_wasm.SimdF32x4Neg | front_wasm.SimdF32x4Sqrt {
            a := PopVal(stk)
            for i in 0..4 {
                bits := GetLaneU32(a, i)
                r: u32 = match sub {
                    front_wasm.SimdF32x4Abs { bits & 0x7FFF_FFFF }
                    front_wasm.SimdF32x4Neg { bits ^ 0x8000_0000 }
                    _ { CanonF32Bits(math.SqrtF32(f32.FromBits(bits))) }
                }
                out = SetLaneU32(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdF32x4Add | front_wasm.SimdF32x4Sub | front_wasm.SimdF32x4Mul | front_wasm.SimdF32x4Div | front_wasm.SimdF32x4Min | front_wasm.SimdF32x4Max | front_wasm.SimdF32x4Pmin | front_wasm.SimdF32x4Pmax {
            b := PopVal(stk)
            a := PopVal(stk)
            for i in 0..4 {
                ab := GetLaneU32(a, i)
                bb := GetLaneU32(b, i)
                af := f32.FromBits(ab)
                bf := f32.FromBits(bb)
                r: u32 = match sub {
                    front_wasm.SimdF32x4Add { CanonF32Bits(af + bf) }
                    front_wasm.SimdF32x4Sub { CanonF32Bits(af - bf) }
                    front_wasm.SimdF32x4Mul { CanonF32Bits(af * bf) }
                    front_wasm.SimdF32x4Div { CanonF32Bits(af / bf) }
                    front_wasm.SimdF32x4Min { WasmF32Min(ab, bb) }
                    front_wasm.SimdF32x4Max { WasmF32Max(ab, bb) }
                    front_wasm.SimdF32x4Pmin { WasmF32Pmin(ab, bb) }
                    _ { WasmF32Pmax(ab, bb) }
                }
                out = SetLaneU32(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdF64x2Abs | front_wasm.SimdF64x2Neg | front_wasm.SimdF64x2Sqrt {
            a := PopVal(stk)
            for i in 0..2 {
                bits := GetLaneU64(a, i)
                r: u64 = match sub {
                    front_wasm.SimdF64x2Abs { bits & 0x7FFF_FFFF_FFFF_FFFF }
                    front_wasm.SimdF64x2Neg { bits ^ 0x8000_0000_0000_0000 }
                    _ { CanonF64Bits(math.Sqrt(f64.FromBits(bits))) }
                }
                out = SetLaneU64(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdF64x2Add | front_wasm.SimdF64x2Sub | front_wasm.SimdF64x2Mul | front_wasm.SimdF64x2Div | front_wasm.SimdF64x2Min | front_wasm.SimdF64x2Max | front_wasm.SimdF64x2Pmin | front_wasm.SimdF64x2Pmax {
            b := PopVal(stk)
            a := PopVal(stk)
            for i in 0..2 {
                ab := GetLaneU64(a, i)
                bb := GetLaneU64(b, i)
                af := f64.FromBits(ab)
                bf := f64.FromBits(bb)
                r: u64 = match sub {
                    front_wasm.SimdF64x2Add { CanonF64Bits(af + bf) }
                    front_wasm.SimdF64x2Sub { CanonF64Bits(af - bf) }
                    front_wasm.SimdF64x2Mul { CanonF64Bits(af * bf) }
                    front_wasm.SimdF64x2Div { CanonF64Bits(af / bf) }
                    front_wasm.SimdF64x2Min { WasmF64Min(ab, bb) }
                    front_wasm.SimdF64x2Max { WasmF64Max(ab, bb) }
                    front_wasm.SimdF64x2Pmin { WasmF64Pmin(ab, bb) }
                    _ { WasmF64Pmax(ab, bb) }
                }
                out = SetLaneU64(out, i, r)
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI32x4TruncSatF32x4S {
            a := PopVal(stk)
            for i in 0..4 {
                out = SetLaneU32(out, i, Trunc[u32](TruncSatF32ToI32S(f32.FromBits(GetLaneU32(a, i)))))
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI32x4TruncSatF32x4U {
            a := PopVal(stk)
            for i in 0..4 {
                out = SetLaneU32(out, i, TruncSatF32ToI32U(f32.FromBits(GetLaneU32(a, i))))
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdF32x4ConvertI32x4S {
            a := PopVal(stk)
            for i in 0..4 {
                out = SetLaneU32(out, i, Cast[f32](GetLaneI32(a, i)).Bits())
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdF32x4ConvertI32x4U {
            a := PopVal(stk)
            for i in 0..4 {
                out = SetLaneU32(out, i, Cast[f32](GetLaneU32(a, i)).Bits())
            }
            return PushVal(alloc, stk, out)
        }
        front_wasm.SimdI32x4TruncSatF64x2SZero {
            a := PopVal(stk)
            r0 := Trunc[u32](TruncSatF64ToI32S(f64.FromBits(a.lo)))
            r1 := Trunc[u32](TruncSatF64ToI32S(f64.FromBits(a.hi)))
            return PushVal(alloc, stk, WasmVal.V128(u64(r0) | (u64(r1) << 32), 0))
        }
        front_wasm.SimdI32x4TruncSatF64x2UZero {
            a := PopVal(stk)
            r0 := TruncSatF64ToI32U(f64.FromBits(a.lo))
            r1 := TruncSatF64ToI32U(f64.FromBits(a.hi))
            return PushVal(alloc, stk, WasmVal.V128(u64(r0) | (u64(r1) << 32), 0))
        }
        front_wasm.SimdF64x2ConvertLowI32x4S {
            a := PopVal(stk)
            r0 := Cast[f64](GetLaneI32(a, 0)).Bits()
            r1 := Cast[f64](GetLaneI32(a, 1)).Bits()
            return PushVal(alloc, stk, WasmVal.V128(r0, r1))
        }
        front_wasm.SimdF64x2ConvertLowI32x4U {
            a := PopVal(stk)
            r0 := Cast[f64](GetLaneU32(a, 0)).Bits()
            r1 := Cast[f64](GetLaneU32(a, 1)).Bits()
            return PushVal(alloc, stk, WasmVal.V128(r0, r1))
        }
        _ {
            return some(WasmTrap.Unreachable)
        }
    }
}
