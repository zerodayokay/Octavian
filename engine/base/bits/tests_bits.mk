// Why: Verifies all bitfield, alignment, endian, overflow-checked, wrapping, and cage-bound primitives in `oct_base.bits`.
// What: Unit tests for `Layer`, word/endian helpers, two's-complement conversions, bitmasks, safe shifts, checked/saturating/wrapping arithmetic, `WithinC8Bound`, `InUsableCageOffset`, and `MaskIndex`.
// How: Exercises boundary inputs (`0`, `-1`, `i32`/`i64`/`u32`/`u64` extremes) and verifies every postcondition directly.

test "bits layer and word extraction" {
    Assert(Layer() == 1)
    w: u64 = 0xFFFB_0000_1234_5678
    Assert(High16(w) == 0xFFFB)
    Assert(High32(w) == 0xFFFB_0000)
    Assert(Low32(w) == 0x1234_5678)
    Assert(PackU64(0xFFFB_0000, 0x1234_5678) == w)
    Assert(TagWord(0xFFFB, 0x1234_5678) == w)
}

test "bits i32 two's complement round-trip" {
    Assert(I32Bits(0) == 0)
    Assert(I32Bits(1) == 1)
    Assert(I32Bits(-1) == 0xFFFF_FFFF)
    Assert(I32Bits(-2147483648) == 0x8000_0000)
    Assert(I32Bits(2147483647) == 0x7FFF_FFFF)

    Assert(U32AsI32(0) == 0)
    Assert(U32AsI32(1) == 1)
    Assert(U32AsI32(0xFFFF_FFFF) == -1)
    Assert(U32AsI32(0x8000_0000) == -2147483648)
    Assert(U32AsI32(0x7FFF_FFFF) == 2147483647)
}

test "bits ReadU64LE ReadU32LE WriteU64LE WriteU32LE" {
    var buf: [12]u8 = [0x78, 0x56, 0x34, 0x12, 0xEF, 0xCD, 0xAB, 0x90, 0, 0, 0, 0]
    s := buf[0..8]
    if w := ReadU64LE(s, 0) {
        Assert(w == 0x90AB_CDEF_1234_5678)
    } else {
        Assert(false)
    }
    if w32 := ReadU32LE(s, 0) {
        Assert(w32 == 0x1234_5678)
    } else {
        Assert(false)
    }
    if w32 := ReadU32LE(s, 4) {
        Assert(w32 == 0x90AB_CDEF)
    } else {
        Assert(false)
    }
    Assert(ReadU64LE(s, -1).IsNone())
    Assert(ReadU64LE(s, 1).IsNone())
    Assert(ReadU64LE(s, 0x7FFF_FFFF_FFFF_FFFF).IsNone())
    Assert(ReadU64LE(s[0..7], 0).IsNone())
    Assert(ReadU32LE(s, -1).IsNone())
    Assert(ReadU32LE(s, 5).IsNone())
    Assert(ReadU32LE(s[0..3], 0).IsNone())

    Assert(WriteU64LE(mut buf[0..12], 2, 0x0102_0304_0506_0708))
    Assert(ReadU64LE(buf[0..12], 2).Must() == 0x0102_0304_0506_0708)
    Assert(!WriteU64LE(mut buf[0..12], 5, 1))
    Assert(!WriteU64LE(mut buf[0..12], -1, 1))

    Assert(WriteU32LE(mut buf[0..12], 8, 0xDEAD_BEEF))
    Assert(ReadU32LE(buf[0..12], 8).Must() == 0xDEAD_BEEF)
    Assert(!WriteU32LE(mut buf[0..12], 9, 1))
    Assert(!WriteU32LE(mut buf[0..12], -1, 1))
}

test "bits power-of-two and alignment helpers" {
    Assert(!IsPowerOfTwo(0))
    Assert(IsPowerOfTwo(1))
    Assert(IsPowerOfTwo(4096))
    Assert(IsPowerOfTwo(65536))
    Assert(!IsPowerOfTwo(3))
    Assert(!IsPowerOfTwo(4097))
    Assert(IsPowerOfTwo(0x8000_0000_0000_0000))

    Assert(!IsPowerOfTwoU32(0))
    Assert(IsPowerOfTwoU32(1))
    Assert(IsPowerOfTwoU32(0x8000_0000))
    Assert(!IsPowerOfTwoU32(3))

    Assert(IsAlignedU64(0, 4096))
    Assert(IsAlignedU64(8192, 4096))
    Assert(!IsAlignedU64(8193, 4096))
    Assert(!IsAlignedU64(0, 3))

    Assert(IsAlignedU32(0, 64))
    Assert(IsAlignedU32(128, 64))
    Assert(!IsAlignedU32(129, 64))
    Assert(!IsAlignedU32(0, 0))

    if a := AlignUpU64(1, 4096) { Assert(a == 4096) } else { Assert(false) }
    if a := AlignUpU64(4096, 4096) { Assert(a == 4096) } else { Assert(false) }
    if a := AlignUpU64(4097, 4096) { Assert(a == 8192) } else { Assert(false) }
    Assert(AlignUpU64(10, 3).IsNone())
    Assert(AlignUpU64(0xFFFF_FFFF_FFFF_FFFF, 4096).IsNone())

    if d := AlignDownU64(4097, 4096) { Assert(d == 4096) } else { Assert(false) }
    if d := AlignDownU64(0, 65536) { Assert(d == 0) } else { Assert(false) }
    Assert(AlignDownU64(10, 0).IsNone())

    if a32 := AlignUpU32(1, 16) { Assert(a32 == 16) } else { Assert(false) }
    if a32 := AlignUpU32(32, 16) { Assert(a32 == 32) } else { Assert(false) }
    Assert(AlignUpU32(10, 5).IsNone())
    Assert(AlignUpU32(0xFFFF_FFFF, 16).IsNone())

    if d32 := AlignDownU32(31, 16) { Assert(d32 == 16) } else { Assert(false) }
    Assert(AlignDownU32(10, 0).IsNone())

    if p := NextPowerOfTwoU64(0) { Assert(p == 1) } else { Assert(false) }
    if p := NextPowerOfTwoU64(1) { Assert(p == 1) } else { Assert(false) }
    if p := NextPowerOfTwoU64(5) { Assert(p == 8) } else { Assert(false) }
    if p := NextPowerOfTwoU64(1024) { Assert(p == 1024) } else { Assert(false) }
    if p := NextPowerOfTwoU64(0x8000_0000_0000_0000) { Assert(p == 0x8000_0000_0000_0000) } else { Assert(false) }
    Assert(NextPowerOfTwoU64(0x8000_0000_0000_0001).IsNone())

    if p32 := NextPowerOfTwoU32(0) { Assert(p32 == 1) } else { Assert(false) }
    if p32 := NextPowerOfTwoU32(1) { Assert(p32 == 1) } else { Assert(false) }
    if p32 := NextPowerOfTwoU32(5) { Assert(p32 == 8) } else { Assert(false) }
    if p32 := NextPowerOfTwoU32(0x8000_0000) { Assert(p32 == 0x8000_0000) } else { Assert(false) }
    Assert(NextPowerOfTwoU32(0x8000_0001).IsNone())
}

test "bits masks bitfields and safe shifts" {
    Assert(LowBitsMask(-1) == 0)
    Assert(LowBitsMask(0) == 0)
    Assert(LowBitsMask(1) == 1)
    Assert(LowBitsMask(8) == 0xFF)
    Assert(LowBitsMask(63) == 0x7FFF_FFFF_FFFF_FFFF)
    Assert(LowBitsMask(64) == 0xFFFF_FFFF_FFFF_FFFF)
    Assert(LowBitsMask(100) == 0xFFFF_FFFF_FFFF_FFFF)

    Assert(LowBitsMask32(-1) == 0)
    Assert(LowBitsMask32(0) == 0)
    Assert(LowBitsMask32(5) == 31)
    Assert(LowBitsMask32(32) == 0xFFFF_FFFF)
    Assert(LowBitsMask32(64) == 0xFFFF_FFFF)

    w: u64 = 0x1234_5678_9ABC_DEF0
    Assert(BitRange(w, 0, 8) == 0xF0)
    Assert(BitRange(w, 4, 8) == 0xEF)
    Assert(BitRange(w, 60, 8) == 1)
    Assert(BitRange(w, -1, 4) == 0)
    Assert(BitRange(w, 64, 4) == 0)
    Assert(BitRange(w, 0, 0) == 0)

    w2 := SetBitRange(w, 8, 8, 0xAA)
    Assert(BitRange(w2, 8, 8) == 0xAA)
    Assert(BitRange(w2, 0, 8) == 0xF0)
    Assert(SetBitRange(w, -1, 8, 0) == w)
    Assert(SetBitRange(w, 64, 8, 0) == w)

    Assert(!TestBit(1, -1))
    Assert(!TestBit(1, 64))
    Assert(TestBit(1, 0))
    Assert(!TestBit(1, 1))
    Assert(SetBit(0, 5) == 32)
    Assert(SetBit(0, 64) == 0)
    Assert(ClearBit(32, 5) == 0)
    Assert(ClearBit(32, -1) == 32)

    Assert(SafeShlU64(1, 0) == 1)
    Assert(SafeShlU64(1, 63) == 0x8000_0000_0000_0000)
    Assert(SafeShlU64(1, 64) == 0)
    Assert(SafeShrU64(0x8000_0000_0000_0000, 63) == 1)
    Assert(SafeShrU64(0xFFFF_FFFF_FFFF_FFFF, 64) == 0)
    Assert(SafeSarI64(-16, 2) == -4)
    Assert(SafeSarI64(-16, 64) == -1)
    Assert(SafeSarI64(16, 64) == 0)

    Assert(SafeShlU32(1, 31) == 0x8000_0000)
    Assert(SafeShlU32(1, 32) == 0)
    Assert(SafeShrU32(0x8000_0000, 31) == 1)
    Assert(SafeShrU32(0xFFFF_FFFF, 32) == 0)
    Assert(SafeSarI32(-8, 1) == -4)
    Assert(SafeSarI32(-8, 32) == -1)
    Assert(SafeSarI32(8, 32) == 0)

    Assert(ShlU32Masked(1, 32) == 1)
    Assert(ShlU32Masked(1, 33) == 2)
    Assert(ShrU32Masked(0x8000_0000, 33) == 0x4000_0000)
    Assert(SarI32Masked(-8, 33) == -4)
}

test "bits checked saturating and wrapping intrinsics" {
    Assert(CheckedAddU64(10, 20).Must() == 30)
    Assert(CheckedAddU64(0xFFFF_FFFF_FFFF_FFFF, 1).IsNone())
    Assert(CheckedSubU64(20, 10).Must() == 10)
    Assert(CheckedSubU64(10, 20).IsNone())
    Assert(CheckedMulU64(6, 7).Must() == 42)
    Assert(CheckedMulU64(0x1_0000_0000, 0x1_0000_0000).IsNone())

    Assert(CheckedAddU32(10, 20).Must() == 30)
    Assert(CheckedAddU32(0xFFFF_FFFF, 1).IsNone())
    Assert(CheckedSubU32(20, 10).Must() == 10)
    Assert(CheckedSubU32(10, 20).IsNone())
    Assert(CheckedMulU32(65536, 65536).IsNone())
    Assert(CheckedMulU32(65535, 65535).Must() == 4294836225)

    Assert(CheckedAddI32(2147483647, 1).IsNone())
    Assert(CheckedAddI32(-2147483648, -1).IsNone())
    Assert(CheckedAddI32(10, -3).Must() == 7)
    Assert(CheckedSubI32(-2147483648, 1).IsNone())
    Assert(CheckedSubI32(10, 25).Must() == -15)
    Assert(CheckedMulI32(-2147483648, -1).IsNone())
    Assert(CheckedMulI32(-6, 7).Must() == -42)

    Assert(CheckedAddI64(0x7FFF_FFFF_FFFF_FFFF, 1).IsNone())
    Assert(CheckedAddI64(100, -25).Must() == 75)
    Assert(CheckedSubI64(-0x7FFF_FFFF_FFFF_FFFF - 1, 1).IsNone())
    Assert(CheckedSubI64(10, 30).Must() == -20)
    Assert(CheckedMulI64(-0x7FFF_FFFF_FFFF_FFFF - 1, -1).IsNone())
    Assert(CheckedMulI64(1000, 2000).Must() == 2000000)

    Assert(SaturatingAddU64(0xFFFF_FFFF_FFFF_FFFF, 10) == 0xFFFF_FFFF_FFFF_FFFF)
    Assert(SaturatingAddU64(10, 20) == 30)
    Assert(SaturatingSubU64(5, 10) == 0)
    Assert(SaturatingSubU64(20, 5) == 15)

    Assert(SaturatingAddU32(0xFFFF_FFFF, 10) == 0xFFFF_FFFF)
    Assert(SaturatingSubU32(5, 10) == 0)

    Assert(WrapAddI32(2147483647, 1) == -2147483648)
    Assert(WrapSubI32(-2147483648, 1) == 2147483647)
    Assert(WrapMulI32(65536, 65536) == 0)

    Assert(ToInt32(4294967297.5) == 1)
    Assert(ToInt32(-1.0) == -1)
    Assert(ToInt32(2147483648.0) == -2147483648)
    Assert(ToInt32(0.0 / 0.0) == 0)
    Assert(ToInt32(1.0 / 0.0) == 0)

    Assert(ToUint32(4294967297.5) == 1)
    Assert(ToUint32(-1.0) == 0xFFFF_FFFF)
    Assert(ToUint32(0.0 / 0.0) == 0)

    Assert(ClampF64ToI32(1e20) == 2147483647)
    Assert(ClampF64ToI32(-1e20) == -2147483648)
    Assert(ClampF64ToI32(0.0 / 0.0) == 0)
    Assert(ClampF64ToU32(-5.0) == 0)
    Assert(ClampF64ToU32(1e20) == 0xFFFF_FFFF)
    Assert(ClampF64ToI64(1e30) == 0x7FFF_FFFF_FFFF_FFFF)
    Assert(ClampF64ToU64(-1.0) == 0)
    Assert(ClampF64ToU64(1e30) == 0xFFFF_FFFF_FFFF_FFFF)
}

test "bits C8 bound over synthetic instance layouts and elements" {
    max_idx: u32 = 0xFFFF_FFFF
    Assert(CageOffset(0) == 0)
    Assert(CageOffset(max_idx) < CageUsableBytes)

    // Synthetic instance layouts: ordinary object (up to 2^16 descriptors + bounded internal fields)
    // and exotic/host objects with internal slots.
    ordinary_max := FieldOffsetBound(16, 65535, 64)
    Assert(ordinary_max < MaxFieldOffset)
    Assert(WithinC8Bound(C8AddressOffset(max_idx, ordinary_max)))

    // Synthetic maximum trusted field offset (2^20) with max 32-bit cage index.
    Assert(WithinC8Bound(C8AddressOffset(max_idx, MaxFieldOffset)))

    // Synthetic element access with wrapping 32-bit slot = (start + i) mod 2^32.
    elem_max := ElemOffset(0xFFFF_FFFF, 0, 8, 8)
    Assert(elem_max == 24 +% (u64(0xFFFF_FFFF) *% 8) +% 8)
    Assert(WithinC8Bound(C8AddressOffset(max_idx, elem_max)))

    // Wrapping slot addition: 0xFFFF_FFFF +% 1 == 0, so offset stays small and bounded.
    elem_wrap := ElemOffset(0xFFFF_FFFF, 1, 8, 8)
    Assert(elem_wrap == 32)
    Assert(WithinC8Bound(C8AddressOffset(max_idx, elem_wrap)))

    // Strict upper bound: every computed cage address must be strictly below 2^36 + 2^20.
    Assert(WithinC8Bound(C8AddressBound -% 1))
    Assert(!WithinC8Bound(C8AddressBound))
    Assert(!WithinC8Bound(C8AddressBound +% 1))
    Assert(!WithinC8Bound(CageTotalBytes))
}

test "bits C11 usable-cage boundary and MaskIndex" {
    base: u64 = 0x0000_0200_0000_0000
    Assert(InUsableCageOffset(base, base))
    Assert(InUsableCageOffset(base +% CageUsableBytes -% 1, base))
    Assert(!InUsableCageOffset(base -% 1, base))
    Assert(!InUsableCageOffset(base +% CageUsableBytes, base))

    Assert(MaskIndex(0, 16) == 0)
    Assert(MaskIndex(15, 16) == 15)
    Assert(MaskIndex(16, 16) == 0)
    Assert(MaskIndex(0xFFFF_FFFF, 16) == 15)
    Assert(MaskIndex(42, 0) == 0)
}
