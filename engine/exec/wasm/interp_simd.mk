// WebAssembly Core 2.0 SIMD128 (`0xFD`) Tier 0 interpreter — Part 1:
// Lane accessors, memory loads/stores/splats/lanes/zero (0..11, 84..93), const/shuffle/swizzle (12..14),
// splats (15..20), extract/replace lane (21..34), comparisons (35..76), bitwise/any_true (77..83),
// and f32x4/f64x2 demote/promote (94..95). Pure safe Mk, bit-exact.

import front_wasm = oct_front.wasm
import std.math

// ---- Pure 128-bit lane accessors over (lo: u64, hi: u64) ----

GetLaneU8(v: WasmVal, lane: int): u8 {
    if lane < 8 {
        return Trunc[u8]((v.lo >> (Cast[u64](lane) << 3)) & 0xFF)
    }
    return Trunc[u8]((v.hi >> (Cast[u64](lane - 8) << 3)) & 0xFF)
}

GetLaneI8(v: WasmVal, lane: int): i8 {
    return Trunc[i8](GetLaneU8(v, lane))
}

SetLaneU8(v: WasmVal, lane: int, val: u8): WasmVal {
    if lane < 8 {
        sh := Cast[u64](lane) << 3
        return WasmVal.V128((v.lo & ~(u64(0xFF) << sh)) | (u64(val) << sh), v.hi)
    }
    sh := Cast[u64](lane - 8) << 3
    return WasmVal.V128(v.lo, (v.hi & ~(u64(0xFF) << sh)) | (u64(val) << sh))
}

GetLaneU16(v: WasmVal, lane: int): u16 {
    if lane < 4 {
        return Trunc[u16]((v.lo >> (Cast[u64](lane) << 4)) & 0xFFFF)
    }
    return Trunc[u16]((v.hi >> (Cast[u64](lane - 4) << 4)) & 0xFFFF)
}

GetLaneI16(v: WasmVal, lane: int): i16 {
    return Trunc[i16](GetLaneU16(v, lane))
}

SetLaneU16(v: WasmVal, lane: int, val: u16): WasmVal {
    if lane < 4 {
        sh := Cast[u64](lane) << 4
        return WasmVal.V128((v.lo & ~(u64(0xFFFF) << sh)) | (u64(val) << sh), v.hi)
    }
    sh := Cast[u64](lane - 4) << 4
    return WasmVal.V128(v.lo, (v.hi & ~(u64(0xFFFF) << sh)) | (u64(val) << sh))
}

GetLaneU32(v: WasmVal, lane: int): u32 {
    if lane < 2 {
        return Trunc[u32]((v.lo >> (Cast[u64](lane) << 5)) & 0xFFFF_FFFF)
    }
    return Trunc[u32]((v.hi >> (Cast[u64](lane - 2) << 5)) & 0xFFFF_FFFF)
}

GetLaneI32(v: WasmVal, lane: int): i32 {
    return Trunc[i32](GetLaneU32(v, lane))
}

SetLaneU32(v: WasmVal, lane: int, val: u32): WasmVal {
    if lane < 2 {
        sh := Cast[u64](lane) << 5
        return WasmVal.V128((v.lo & ~(u64(0xFFFF_FFFF) << sh)) | (u64(val) << sh), v.hi)
    }
    sh := Cast[u64](lane - 2) << 5
    return WasmVal.V128(v.lo, (v.hi & ~(u64(0xFFFF_FFFF) << sh)) | (u64(val) << sh))
}

GetLaneU64(v: WasmVal, lane: int): u64 {
    return if lane == 0 { v.lo } else { v.hi }
}

GetLaneI64(v: WasmVal, lane: int): i64 {
    return Trunc[i64](GetLaneU64(v, lane))
}

SetLaneU64(v: WasmVal, lane: int, val: u64): WasmVal {
    return if lane == 0 { WasmVal.V128(val, v.hi) } else { WasmVal.V128(v.lo, val) }
}

SplatU8(b: u8): WasmVal {
    q := u64(b) *% 0x0101_0101_0101_0101
    return WasmVal.V128(q, q)
}

SplatU16(w: u16): WasmVal {
    q := u64(w) *% 0x0001_0001_0001_0001
    return WasmVal.V128(q, q)
}

SplatU32(d: u32): WasmVal {
    q := u64(d) | (u64(d) << 32)
    return WasmVal.V128(q, q)
}

SplatU64(q: u64): WasmVal {
    return WasmVal.V128(q, q)
}

SatI8(x: i32): u8 {
    if x < -128 {
        return 0x80
    }
    if x > 127 {
        return 0x7F
    }
    return Trunc[u8](Trunc[u32](x))
}

SatU8(x: i32): u8 {
    if x < 0 {
        return 0
    }
    if x > 255 {
        return 0xFF
    }
    return Trunc[u8](Trunc[u32](x))
}

SatI16(x: i32): u16 {
    if x < -32768 {
        return 0x8000
    }
    if x > 32767 {
        return 0x7FFF
    }
    return Trunc[u16](Trunc[u32](x))
}

SatU16(x: i32): u16 {
    if x < 0 {
        return 0
    }
    if x > 65535 {
        return 0xFFFF
    }
    return Trunc[u16](Trunc[u32](x))
}

/// Executes any WebAssembly Core 2.0 SIMD128 (`0xFD`) instruction against `host`.
ExecSimdOp[H: WasmHost](
    alloc: &Alloc,
    host: mut H,
    inst_id: u32,
    r: mut front_wasm.BinaryReader,
    stk: mut HeapList[WasmVal],
): ?WasmTrap {
    sub := r.ReadU32() else {
        return some(WasmTrap.Unreachable)
    }

    // --- Vector memory loads (0..10, 92..93) and v128.store (11) ---
    if sub <= front_wasm.SimdV128Store || sub == front_wasm.SimdV128Load32Zero || sub == front_wasm.SimdV128Load64Zero {
        ma := ReadMemArg(r)
        if sub == front_wasm.SimdV128Store {
            val := PopVal(stk)
            base := PopVal(stk).AsU32()
            if !host.MemStoreV128(inst_id, ma.mem_idx, EffAddr(base, ma.offset), val.lo, val.hi) {
                return some(WasmTrap.OutOfBoundsMemory)
            }
            return none
        }
        base := PopVal(stk).AsU32()
        addr := EffAddr(base, ma.offset)
        match sub {
            front_wasm.SimdV128Load {
                pair := host.MemLoadV128(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.V128(pair.lo, pair.hi))
            }
            front_wasm.SimdV128Load8x8S {
                q := host.MemLoadU64(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                var out := WasmVal.V128(0, 0)
                for i in 0..8 {
                    b := Trunc[i8]((q >> (Cast[u64](i) << 3)) & 0xFF)
                    out = SetLaneU16(out, i, Trunc[u16](i16(b)))
                }
                return PushVal(alloc, stk, out)
            }
            front_wasm.SimdV128Load8x8U {
                q := host.MemLoadU64(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                var out := WasmVal.V128(0, 0)
                for i in 0..8 {
                    b := Trunc[u8]((q >> (Cast[u64](i) << 3)) & 0xFF)
                    out = SetLaneU16(out, i, u16(b))
                }
                return PushVal(alloc, stk, out)
            }
            front_wasm.SimdV128Load16x4S {
                q := host.MemLoadU64(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                var out := WasmVal.V128(0, 0)
                for i in 0..4 {
                    w := Trunc[i16]((q >> (Cast[u64](i) << 4)) & 0xFFFF)
                    out = SetLaneU32(out, i, Trunc[u32](i32(w)))
                }
                return PushVal(alloc, stk, out)
            }
            front_wasm.SimdV128Load16x4U {
                q := host.MemLoadU64(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                var out := WasmVal.V128(0, 0)
                for i in 0..4 {
                    w := Trunc[u16]((q >> (Cast[u64](i) << 4)) & 0xFFFF)
                    out = SetLaneU32(out, i, u32(w))
                }
                return PushVal(alloc, stk, out)
            }
            front_wasm.SimdV128Load32x2S {
                q := host.MemLoadU64(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                lo_i := i64(Trunc[i32](q & 0xFFFF_FFFF))
                hi_i := i64(Trunc[i32](q >> 32))
                return PushVal(alloc, stk, WasmVal.V128(Trunc[u64](lo_i), Trunc[u64](hi_i)))
            }
            front_wasm.SimdV128Load32x2U {
                q := host.MemLoadU64(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.V128(q & 0xFFFF_FFFF, q >> 32))
            }
            front_wasm.SimdV128Load8Splat {
                b := host.MemLoadU8(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, SplatU8(b))
            }
            front_wasm.SimdV128Load16Splat {
                w := host.MemLoadU16(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, SplatU16(w))
            }
            front_wasm.SimdV128Load32Splat {
                d := host.MemLoadU32(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, SplatU32(d))
            }
            front_wasm.SimdV128Load64Splat {
                q := host.MemLoadU64(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, SplatU64(q))
            }
            front_wasm.SimdV128Load32Zero {
                d := host.MemLoadU32(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.V128(u64(d), 0))
            }
            _ {
                q := host.MemLoadU64(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.V128(q, 0))
            }
        }
    }

    // --- Lane memory loads/stores (84..91) ---
    if sub >= front_wasm.SimdV128Load8Lane && sub <= front_wasm.SimdV128Store64Lane {
        ma := ReadMemArg(r)
        lane := Cast[int](r.ReadByte() else { 0 })
        vec := PopVal(stk)
        base := PopVal(stk).AsU32()
        addr := EffAddr(base, ma.offset)
        match sub {
            front_wasm.SimdV128Load8Lane {
                b := host.MemLoadU8(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, SetLaneU8(vec, lane, b))
            }
            front_wasm.SimdV128Load16Lane {
                w := host.MemLoadU16(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, SetLaneU16(vec, lane, w))
            }
            front_wasm.SimdV128Load32Lane {
                d := host.MemLoadU32(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, SetLaneU32(vec, lane, d))
            }
            front_wasm.SimdV128Load64Lane {
                q := host.MemLoadU64(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, SetLaneU64(vec, lane, q))
            }
            front_wasm.SimdV128Store8Lane {
                if !host.MemStoreU8(inst_id, ma.mem_idx, addr, GetLaneU8(vec, lane)) {
                    return some(WasmTrap.OutOfBoundsMemory)
                }
                return none
            }
            front_wasm.SimdV128Store16Lane {
                if !host.MemStoreU16(inst_id, ma.mem_idx, addr, GetLaneU16(vec, lane)) {
                    return some(WasmTrap.OutOfBoundsMemory)
                }
                return none
            }
            front_wasm.SimdV128Store32Lane {
                if !host.MemStoreU32(inst_id, ma.mem_idx, addr, GetLaneU32(vec, lane)) {
                    return some(WasmTrap.OutOfBoundsMemory)
                }
                return none
            }
            _ {
                if !host.MemStoreU64(inst_id, ma.mem_idx, addr, GetLaneU64(vec, lane)) {
                    return some(WasmTrap.OutOfBoundsMemory)
                }
                return none
            }
        }
    }

    // --- v128.const (12), i8x16.shuffle (13), i8x16.swizzle (14) ---
    if sub == front_wasm.SimdV128Const {
        bs := r.ReadV128() else { [0; 16] }
        return PushVal(alloc, stk, WasmVal.V128Bytes(bs))
    }
    if sub == front_wasm.SimdI8x16Shuffle {
        lanes := r.ReadV128() else { [0; 16] }
        b := PopVal(stk)
        a := PopVal(stk)
        var out: [16]u8 = [0; 16]
        for i in 0..16 {
            idx := Cast[int](lanes[i])
            out[i] = if idx < 16 { GetLaneU8(a, idx) } else { GetLaneU8(b, idx - 16) }
        }
        return PushVal(alloc, stk, WasmVal.V128Bytes(out))
    }
    if sub == front_wasm.SimdI8x16Swizzle {
        idx_v := PopVal(stk)
        a := PopVal(stk)
        var out: [16]u8 = [0; 16]
        for i in 0..16 {
            idx := Cast[int](GetLaneU8(idx_v, i))
            out[i] = if idx < 16 { GetLaneU8(a, idx) } else { 0 }
        }
        return PushVal(alloc, stk, WasmVal.V128Bytes(out))
    }

    // --- Splats (15..20) ---
    if sub >= front_wasm.SimdI8x16Splat && sub <= front_wasm.SimdF64x2Splat {
        v := PopVal(stk)
        out := match sub {
            front_wasm.SimdI8x16Splat { SplatU8(Trunc[u8](v.AsU32())) }
            front_wasm.SimdI16x8Splat { SplatU16(Trunc[u16](v.AsU32())) }
            front_wasm.SimdI32x4Splat { SplatU32(v.AsU32()) }
            front_wasm.SimdI64x2Splat { SplatU64(v.AsU64()) }
            front_wasm.SimdF32x4Splat { SplatU32(v.AsF32Bits()) }
            _ { SplatU64(v.AsF64Bits()) }
        }
        return PushVal(alloc, stk, out)
    }

    // --- Extract & Replace lane (21..34) ---
    if sub >= front_wasm.SimdI8x16ExtractLaneS && sub <= front_wasm.SimdF64x2ReplaceLane {
        lane := Cast[int](r.ReadByte() else { 0 })
        match sub {
            front_wasm.SimdI8x16ExtractLaneS {
                v := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.I32(i32(GetLaneI8(v, lane))))
            }
            front_wasm.SimdI8x16ExtractLaneU {
                v := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.U32(u32(GetLaneU8(v, lane))))
            }
            front_wasm.SimdI8x16ReplaceLane {
                x := PopVal(stk).AsU32()
                v := PopVal(stk)
                return PushVal(alloc, stk, SetLaneU8(v, lane, Trunc[u8](x)))
            }
            front_wasm.SimdI16x8ExtractLaneS {
                v := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.I32(i32(GetLaneI16(v, lane))))
            }
            front_wasm.SimdI16x8ExtractLaneU {
                v := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.U32(u32(GetLaneU16(v, lane))))
            }
            front_wasm.SimdI16x8ReplaceLane {
                x := PopVal(stk).AsU32()
                v := PopVal(stk)
                return PushVal(alloc, stk, SetLaneU16(v, lane, Trunc[u16](x)))
            }
            front_wasm.SimdI32x4ExtractLane {
                v := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.U32(GetLaneU32(v, lane)))
            }
            front_wasm.SimdI32x4ReplaceLane {
                x := PopVal(stk).AsU32()
                v := PopVal(stk)
                return PushVal(alloc, stk, SetLaneU32(v, lane, x))
            }
            front_wasm.SimdI64x2ExtractLane {
                v := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.U64(GetLaneU64(v, lane)))
            }
            front_wasm.SimdI64x2ReplaceLane {
                x := PopVal(stk).AsU64()
                v := PopVal(stk)
                return PushVal(alloc, stk, SetLaneU64(v, lane, x))
            }
            front_wasm.SimdF32x4ExtractLane {
                v := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.F32Bits(GetLaneU32(v, lane)))
            }
            front_wasm.SimdF32x4ReplaceLane {
                x := PopVal(stk).AsF32Bits()
                v := PopVal(stk)
                return PushVal(alloc, stk, SetLaneU32(v, lane, x))
            }
            front_wasm.SimdF64x2ExtractLane {
                v := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.F64Bits(GetLaneU64(v, lane)))
            }
            _ {
                x := PopVal(stk).AsF64Bits()
                v := PopVal(stk)
                return PushVal(alloc, stk, SetLaneU64(v, lane, x))
            }
        }
    }

    // --- Vector comparisons (35..76) ---
    if sub >= front_wasm.SimdI8x16Eq && sub <= front_wasm.SimdF64x2Ge {
        return ExecSimdCmp(alloc, sub, stk)
    }

    // --- Bitwise & v128.any_true (77..83) ---
    if sub >= front_wasm.SimdV128Not && sub <= front_wasm.SimdV128AnyTrue {
        match sub {
            front_wasm.SimdV128Not {
                a := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.V128(~a.lo, ~a.hi))
            }
            front_wasm.SimdV128And {
                b := PopVal(stk)
                a := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.V128(a.lo & b.lo, a.hi & b.hi))
            }
            front_wasm.SimdV128Andnot {
                b := PopVal(stk)
                a := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.V128(a.lo & ~b.lo, a.hi & ~b.hi))
            }
            front_wasm.SimdV128Or {
                b := PopVal(stk)
                a := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.V128(a.lo | b.lo, a.hi | b.hi))
            }
            front_wasm.SimdV128Xor {
                b := PopVal(stk)
                a := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.V128(a.lo ^ b.lo, a.hi ^ b.hi))
            }
            front_wasm.SimdV128Bitselect {
                c := PopVal(stk)
                b := PopVal(stk)
                a := PopVal(stk)
                return PushVal(alloc, stk, WasmVal.V128((a.lo & c.lo) | (b.lo & ~c.lo), (a.hi & c.hi) | (b.hi & ~c.hi)))
            }
            _ {
                a := PopVal(stk)
                return PushBool(alloc, stk, (a.lo | a.hi) != 0)
            }
        }
    }

    // --- f32x4.demote_f64x2_zero (94) & f64x2.promote_low_f32x4 (95) ---
    if sub == front_wasm.SimdF32x4DemoteF64x2Zero {
        a := PopVal(stk)
        f0 := f64.FromBits(a.lo)
        f1 := f64.FromBits(a.hi)
        r0 := if math.IsNan(f0) { CanonNanF32Bits } else { Cast[f32](f0).Bits() }
        r1 := if math.IsNan(f1) { CanonNanF32Bits } else { Cast[f32](f1).Bits() }
        return PushVal(alloc, stk, WasmVal.V128(u64(r0) | (u64(r1) << 32), 0))
    }
    if sub == front_wasm.SimdF64x2PromoteLowF32x4 {
        a := PopVal(stk)
        f0 := f32.FromBits(GetLaneU32(a, 0))
        f1 := f32.FromBits(GetLaneU32(a, 1))
        r0 := if math.IsNanF32(f0) { CanonNanF64Bits } else { Cast[f64](f0).Bits() }
        r1 := if math.IsNanF32(f1) { CanonNanF64Bits } else { Cast[f64](f1).Bits() }
        return PushVal(alloc, stk, WasmVal.V128(r0, r1))
    }

    // --- Remaining SIMD128 numeric, narrow/widen, shift, extmul, dot, float, and conversion ops (96..255) ---
    return ExecSimdArithOp(alloc, sub, stk)
}

// Executes SIMD128 lane-wise comparison instructions (`0xFD 35..76`).
ExecSimdCmp(alloc: &Alloc, sub: u32, stk: mut HeapList[WasmVal]): ?WasmTrap {
    b := PopVal(stk)
    a := PopVal(stk)
    var out := WasmVal.V128(0, 0)
    if sub <= front_wasm.SimdI8x16GeU {
        for i in 0..16 {
            au := GetLaneU8(a, i)
            bu := GetLaneU8(b, i)
            ai := GetLaneI8(a, i)
            bi := GetLaneI8(b, i)
            c := match sub {
                front_wasm.SimdI8x16Eq { au == bu }
                front_wasm.SimdI8x16Ne { au != bu }
                front_wasm.SimdI8x16LtS { ai < bi }
                front_wasm.SimdI8x16LtU { au < bu }
                front_wasm.SimdI8x16GtS { ai > bi }
                front_wasm.SimdI8x16GtU { au > bu }
                front_wasm.SimdI8x16LeS { ai <= bi }
                front_wasm.SimdI8x16LeU { au <= bu }
                front_wasm.SimdI8x16GeS { ai >= bi }
                _ { au >= bu }
            }
            if c {
                out = SetLaneU8(out, i, 0xFF)
            }
        }
        return PushVal(alloc, stk, out)
    }
    if sub <= front_wasm.SimdI16x8GeU {
        for i in 0..8 {
            au := GetLaneU16(a, i)
            bu := GetLaneU16(b, i)
            ai := GetLaneI16(a, i)
            bi := GetLaneI16(b, i)
            c := match sub {
                front_wasm.SimdI16x8Eq { au == bu }
                front_wasm.SimdI16x8Ne { au != bu }
                front_wasm.SimdI16x8LtS { ai < bi }
                front_wasm.SimdI16x8LtU { au < bu }
                front_wasm.SimdI16x8GtS { ai > bi }
                front_wasm.SimdI16x8GtU { au > bu }
                front_wasm.SimdI16x8LeS { ai <= bi }
                front_wasm.SimdI16x8LeU { au <= bu }
                front_wasm.SimdI16x8GeS { ai >= bi }
                _ { au >= bu }
            }
            if c {
                out = SetLaneU16(out, i, 0xFFFF)
            }
        }
        return PushVal(alloc, stk, out)
    }
    if sub <= front_wasm.SimdI32x4GeU {
        for i in 0..4 {
            au := GetLaneU32(a, i)
            bu := GetLaneU32(b, i)
            ai := GetLaneI32(a, i)
            bi := GetLaneI32(b, i)
            c := match sub {
                front_wasm.SimdI32x4Eq { au == bu }
                front_wasm.SimdI32x4Ne { au != bu }
                front_wasm.SimdI32x4LtS { ai < bi }
                front_wasm.SimdI32x4LtU { au < bu }
                front_wasm.SimdI32x4GtS { ai > bi }
                front_wasm.SimdI32x4GtU { au > bu }
                front_wasm.SimdI32x4LeS { ai <= bi }
                front_wasm.SimdI32x4LeU { au <= bu }
                front_wasm.SimdI32x4GeS { ai >= bi }
                _ { au >= bu }
            }
            if c {
                out = SetLaneU32(out, i, 0xFFFF_FFFF)
            }
        }
        return PushVal(alloc, stk, out)
    }
    if sub <= front_wasm.SimdF32x4Ge {
        for i in 0..4 {
            af := f32.FromBits(GetLaneU32(a, i))
            bf := f32.FromBits(GetLaneU32(b, i))
            c := match sub {
                front_wasm.SimdF32x4Eq { af == bf }
                front_wasm.SimdF32x4Ne { af != bf }
                front_wasm.SimdF32x4Lt { af < bf }
                front_wasm.SimdF32x4Gt { af > bf }
                front_wasm.SimdF32x4Le { af <= bf }
                _ { af >= bf }
            }
            if c {
                out = SetLaneU32(out, i, 0xFFFF_FFFF)
            }
        }
        return PushVal(alloc, stk, out)
    }
    for i in 0..2 {
        af := f64.FromBits(GetLaneU64(a, i))
        bf := f64.FromBits(GetLaneU64(b, i))
        c := match sub {
            front_wasm.SimdF64x2Eq { af == bf }
            front_wasm.SimdF64x2Ne { af != bf }
            front_wasm.SimdF64x2Lt { af < bf }
            front_wasm.SimdF64x2Gt { af > bf }
            front_wasm.SimdF64x2Le { af <= bf }
            _ { af >= bf }
        }
        if c {
            out = SetLaneU64(out, i, 0xFFFF_FFFF_FFFF_FFFF)
        }
    }
    return PushVal(alloc, stk, out)
}
