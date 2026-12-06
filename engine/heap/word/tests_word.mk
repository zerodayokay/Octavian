// Why: verifies NaN-boxing canonicalization, zero-index rejection, tag-boundary predicates, and panic-free classification of arbitrary raw 64-bit words.
// What: tests for `Box`/`UnboxDouble`, `EncodeRef`, `RefIndex`, `IsDouble`/`IsInt32`/`IsNumber`/`IsReference`/`IsSentinel`, and `BoxInt32`/`BoxBool`.
// How: tests quiet/signaling/tag-shaped NaNs, boundary words around `0xFFF9..0xFFFF`, and adversarial corrupted cage words.

import oct_base.bits
import std.testing

test "word V1 canonical NaN boxing across every NaN class" {
    Assert(Layer() == 2)
    Assert(SizeOf[Value]() == 8)

    // Positive/negative quiet, signalling, payload-bearing, and tag-shaped NaNs (V1, V9).
    nans: [20]u64 = [
        0x7FF8_0000_0000_0000, // +qNaN canonical
        0xFFF8_0000_0000_0000, // -qNaN canonical
        0x7FF0_0000_0000_0001, // +sNaN min payload
        0x7FF3_0000_0000_0042, // +sNaN with bits 48..50 set
        0x7FF7_FFFF_FFFF_FFFF, // +sNaN max payload
        0x7FF8_0000_0000_0001, // +qNaN low payload
        0x7FFF_FFFF_FFFF_FFFE, // +qNaN whose negation would be EXC
        0x7FFF_FFFF_FFFF_FFFF, // +qNaN max
        0xFFF0_0000_0000_0001, // -sNaN min payload
        0xFFF3_0000_0000_0042, // -sNaN that quiets into Object tag (01 V1)
        0xFFF7_FFFF_FFFF_FFFF, // -sNaN max payload
        0xFFF8_0000_0000_0001, // -qNaN low payload (E8 hole NaN)
        0xFFF9_0000_0000_0001, // -qNaN shaped like Int32(1)
        0xFFFA_0000_0000_0000, // -qNaN shaped like Special(undefined)
        0xFFFB_0000_0000_0001, // -qNaN shaped like Object(1)
        0xFFFC_0000_0000_0001, // -qNaN shaped like String(1)
        0xFFFD_0000_0000_0001, // -qNaN shaped like Symbol(1)
        0xFFFE_0000_0000_0001, // -qNaN shaped like BigInt(1)
        0xFFFF_FFFF_FFFF_FFFE, // -qNaN shaped like EXC
        0xFFFF_FFFF_FFFF_FFFF, // -qNaN shaped like TERM
    ]
    Assert(IsCanonicalNaN(CanonicalPosNaN) && IsValidBoxedDouble(CanonicalPosNaN))
    Assert(IsCanonicalNaN(CanonicalNaN) && IsValidBoxedDouble(CanonicalNaN))
    Assert(!IsValidBoxedDouble(DoubleLimit))
    for raw_bits in nans {
        d := f64.FromBits(raw_bits)
        Assert(d != d)
        if raw_bits != CanonicalPosNaN && raw_bits != CanonicalNaN {
            Assert(!IsCanonicalNaN(raw_bits))
            Assert(!IsValidBoxedDouble(raw_bits))
        }
        boxed := Box(d)
        Assert(boxed == CanonicalNaN)
        Assert(IsDouble(boxed))
        Assert(IsNumber(boxed))
        Assert(IsCanonicalNaN(boxed))
        Assert(IsValidBoxedDouble(boxed))
        Assert(!IsInt32(boxed))
        Assert(!IsReference(boxed))
        Assert(!IsSentinel(boxed))
    }

    // Non-NaN doubles preserve exact bit patterns, including +0, -0, subnormals, +/-Inf.
    normals: [10]u64 = [
        0x0000_0000_0000_0000, // +0.0
        0x8000_0000_0000_0000, // -0.0
        0x0000_0000_0000_0001, // min +subnormal
        0x8000_0000_0000_0001, // min -subnormal
        0x3FF0_0000_0000_0000, // 1.0
        0xBFF0_0000_0000_0000, // -1.0
        0x7FEF_FFFF_FFFF_FFFF, // max finite
        0xFFEF_FFFF_FFFF_FFFF, // min finite
        0x7FF0_0000_0000_0000, // +Inf
        0xFFF0_0000_0000_0000, // -Inf
    ]
    for raw_bits in normals {
        d := f64.FromBits(raw_bits)
        boxed := Box(d)
        Assert(boxed == raw_bits)
        Assert(IsDouble(boxed))
        Assert(IsNumber(boxed))
        Assert(IsValidBoxedDouble(boxed))
        Assert(!IsCanonicalNaN(boxed))
    }
}

test "word V2 reference encoding rejects index 0" {
    Assert(EncodeObject(0).IsNone())
    Assert(EncodeString(0).IsNone())
    Assert(EncodeSymbol(0).IsNone())
    Assert(EncodeBigInt(0).IsNone())
    Assert(EncodeRef(TagInt32, 1).IsNone())
    Assert(EncodeRef(TagReserved, 1).IsNone())

    if o := EncodeObject(1) {
        Assert(IsObject(o) && IsReference(o) && !IsNumber(o) && !IsSentinel(o))
        Assert(RefIndex(o) == 1)
    } else {
        Assert(false)
    }
    if s := EncodeString(0xFFFF_FFFF) {
        Assert(IsString(s) && IsReference(s) && RefIndex(s) == 0xFFFF_FFFF)
    } else {
        Assert(false)
    }
    if sym := EncodeSymbol(42) {
        Assert(IsSymbol(sym) && IsReference(sym) && RefIndex(sym) == 42)
    } else {
        Assert(false)
    }
    if bi := EncodeBigInt(7) {
        Assert(IsBigInt(bi) && IsReference(bi) && RefIndex(bi) == 7)
    } else {
        Assert(false)
    }

    u := EncodeRefUnchecked(TagObject, 99)
    Assert(IsObject(u) && RefIndex(u) == 99)

    uo := EncodeObjectUnchecked(12)
    Assert(IsObject(uo) && IsReference(uo) && RefIndex(uo) == 12)
    us := EncodeStringUnchecked(34)
    Assert(IsString(us) && IsReference(us) && RefIndex(us) == 34)
    usym := EncodeSymbolUnchecked(56)
    Assert(IsSymbol(usym) && IsReference(usym) && RefIndex(usym) == 56)
    ubi := EncodeBigIntUnchecked(78)
    Assert(IsBigInt(ubi) && IsReference(ubi) && RefIndex(ubi) == 78)
}

test "word V4 boundary words and CT9.1 sentinels" {
    // Highest word of every tag class is strictly below Exc.
    highest: [7]Value = [
        DoubleLimit - 1,       // highest double word: FFF8_FFFF_FFFF_FFFF
        0xFFF9_FFFF_FFFF_FFFF, // highest Int32-tagged word
        0xFFFA_FFFF_FFFF_FFFF, // highest Special-tagged word
        0xFFFB_FFFF_FFFF_FFFF, // highest Object-tagged word
        0xFFFC_FFFF_FFFF_FFFF, // highest String-tagged word
        0xFFFD_FFFF_FFFF_FFFF, // highest Symbol-tagged word
        0xFFFE_FFFF_FFFF_FFFF, // highest BigInt-tagged word
    ]
    for w in highest {
        Assert(w < Exc)
        Assert(!IsSentinel(w))
    }

    // Boundary between Double and Int32.
    Assert(IsDouble(DoubleLimit - 1))
    Assert(!IsDouble(DoubleLimit))
    Assert(IsInt32(DoubleLimit))
    Assert(IsNumber(DoubleLimit))
    Assert(IsInt32(BoxInt32(-2147483648)))
    Assert(UnboxInt32(BoxInt32(-2147483648)) == -2147483648)
    Assert(UnboxInt32(BoxInt32(-1)) == -1)
    Assert(UnboxInt32(BoxInt32(2147483647)) == 2147483647)

    // Boundary between Int32/Number and Special.
    Assert(IsNumber(NumberLimit - 1))
    Assert(!IsNumber(NumberLimit))
    Assert(IsSpecial(NumberLimit))
    Assert(IsUndefined(Undefined) && IsUndefinedOrNull(Undefined) && !IsBoolean(Undefined))
    Assert(IsNull(Null) && IsUndefinedOrNull(Null) && !IsBoolean(Null))
    Assert(IsBoolean(False) && IsBoolean(True) && !IsUndefinedOrNull(False) && !IsUndefinedOrNull(True))
    Assert(BoxBool(false) == False && BoxBool(true) == True)
    Assert(IsInternalSpecial(Hole) && IsInternalSpecial(Uninitialized))
    Assert(IsInternalSpecial(OptimizedOut) && IsInternalSpecial(ArgumentsMarker))
    Assert(!IsInternalSpecial(True) && !IsInternalSpecial(Undefined))
    unassigned_special: Value = 0xFFFA_0000_0000_0008
    Assert(IsSpecial(unassigned_special) && !IsUndefinedOrNull(unassigned_special))
    Assert(!IsBoolean(unassigned_special) && !IsInternalSpecial(unassigned_special))

    // Boundary of IsReference: [FFFB_0000_0000_0000, FFFF_0000_0000_0000).
    Assert(!IsReference(RefBase - 1))
    Assert(IsReference(RefBase))
    Assert(IsReference(0xFFFE_FFFF_FFFF_FFFF))
    Assert(!IsReference(0xFFFF_0000_0000_0000))
    Assert(!IsReference(0))
    Assert(!IsReference(Exc))
    Assert(!IsReference(Term))

    // CT9.1: unsigned cmp -2; jae matches ONLY Exc (FFFE) and Term (FFFF).
    Assert((u64(0) -% 2) == Exc)
    Assert((u64(0) -% 1) == Term)
    Assert(!IsSentinel(0))
    Assert(!IsSentinel(0x7FFF_FFFF_FFFF_FFFF))
    Assert(!IsSentinel(0x8000_0000_0000_0000))
    Assert(!IsSentinel(0xFFFF_0000_0000_0000))
    Assert(!IsSentinel(Exc - 1))
    Assert(IsSentinel(Exc) && IsExc(Exc) && !IsTerm(Exc))
    Assert(IsSentinel(Term) && IsTerm(Term) && !IsExc(Term))

    // Corrupted cage words with bits 47..32 nonzero classify without panicking.
    corrupt_int: Value = 0xFFF9_0001_0000_0001
    Assert(!IsInt32(corrupt_int))
    Assert(IsNumber(corrupt_int))
    Assert(!IsReference(corrupt_int))
    Assert(!IsSentinel(corrupt_int))

    corrupt_obj: Value = 0xFFFB_0001_0000_0001
    Assert(!IsObject(corrupt_obj))
    Assert(IsReference(corrupt_obj))
    Assert(RefIndex(corrupt_obj) == 1)
}

FuzzBoxing(data: []u8) {
    // Interpret every 8-byte chunk as a raw word and as a raw f64 bit pattern.
    var off := 0
    for off + 8 <= data.Len() {
        if raw_bits := bits.ReadU64LE(data, off) {
            d := f64.FromBits(raw_bits)
            boxed := Box(d)
            // INVARIANT V1, V4: Box always produces a valid boxed double below DoubleLimit, never tagged or sentinel.
            Assert(IsDouble(boxed) && IsNumber(boxed) && IsValidBoxedDouble(boxed))
            // INVARIANT V4: a boxed double never satisfies Int32, reference, or sentinel predicates.
            Assert(!IsInt32(boxed) && !IsReference(boxed) && !IsSentinel(boxed))
            if d != d {
                // INVARIANT V1: every NaN bit pattern boxes to CanonicalNaN.
                Assert(boxed == CanonicalNaN)
            } else {
                // INVARIANT V1: every non-NaN IEEE-754 binary64 preserves its exact bit pattern.
                Assert(boxed == raw_bits)
            }
            // INVARIANT V1: IsValidBoxedDouble accepts exactly non-NaN doubles and the two canonical quiet NaNs.
            Assert(IsValidBoxedDouble(raw_bits) == (raw_bits < DoubleLimit && (d == d || IsCanonicalNaN(raw_bits))))

            // Exercise every value-classification predicate on arbitrary raw 64-bit words without panicking.
            is_sent := IsSentinel(raw_bits)
            // INVARIANT CT9.1: IsSentinel matches exclusively Exc and Term.
            Assert(is_sent == (raw_bits == Exc || raw_bits == Term))
            if IsDouble(raw_bits) {
                // INVARIANT V4: Double words are numbers and disjoint from Int32, reference, and sentinel words.
                Assert(IsNumber(raw_bits) && !IsInt32(raw_bits) && !IsReference(raw_bits) && !is_sent)
            }
            if IsInt32(raw_bits) {
                // INVARIANT V4: Int32 words are numbers and disjoint from Double, reference, and sentinel words.
                Assert(IsNumber(raw_bits) && !IsDouble(raw_bits) && !IsReference(raw_bits) && !is_sent)
            }
            if IsObject(raw_bits) || IsString(raw_bits) || IsSymbol(raw_bits) || IsBigInt(raw_bits) {
                // INVARIANT V4: every reference kind satisfies IsReference and is disjoint from numbers and sentinels.
                Assert(IsReference(raw_bits) && !IsNumber(raw_bits) && !is_sent)
            }
            _ = IsUndefinedOrNull(raw_bits)
            _ = IsBoolean(raw_bits)
            _ = IsSpecial(raw_bits)
            _ = IsInternalSpecial(raw_bits)
            _ = RefIndex(raw_bits)
        }
        off = off + 8
    }
}

test "boxing" {
    testing.Fuzz(FuzzBoxing)
}
