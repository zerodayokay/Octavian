// Why: JS values across the interpreter, JITs, and heap must share one branch-minimal 64-bit NaN-boxed representation with panic-free classification.
// What: `Layer`, `Value`, NaN-box tags/sentinels (`CanonicalNaN`..`Term`), `Box`, `UnboxDouble`, `BoxInt32`, `UnboxInt32`, `BoxBool`, `Encode*`, `RefIndex`, and `Is*` predicates.
// How: places doubles below `0xFFF9_0000_0000_0000` (canonicalizing NaNs to `0xFFF8_0000_0000_0000`), encodes tags in bits 63..48, and classifies via unsigned comparisons.

import oct_base.bits
import std.build

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer()
}

/// A NaN-boxed 64-bit JavaScript value word.
export type Value = u64

/// Canonical negative quiet NaN produced by Box on any NaN input (V1).
export const CanonicalNaN: Value = 0xFFF8_0000_0000_0000

/// Canonical positive quiet NaN produced by compile-time/LLVM folding (V1).
export const CanonicalPosNaN: Value = 0x7FF8_0000_0000_0000

/// Upper 16-bit tag for Int32 values.
export const TagInt32: u16 = 0xFFF9

/// Upper 16-bit tag for Special values.
export const TagSpecial: u16 = 0xFFFA

/// Upper 16-bit tag for Object references.
export const TagObject: u16 = 0xFFFB

/// Upper 16-bit tag for String references.
export const TagString: u16 = 0xFFFC

/// Upper 16-bit tag for Symbol references.
export const TagSymbol: u16 = 0xFFFD

/// Upper 16-bit tag for BigInt references.
export const TagBigInt: u16 = 0xFFFE

/// Upper 16-bit tag for engine-internal reserved words and sentinels (CT9.1).
export const TagReserved: u16 = 0xFFFF

/// High 32-bit prefix for Int32 words (V4, bits 47..32 == 0).
export const HiInt32: u32 = 0xFFF9_0000

/// High 32-bit prefix for Special words (V4, bits 47..32 == 0).
export const HiSpecial: u32 = 0xFFFA_0000

/// High 32-bit prefix for Object words (V4, bits 47..32 == 0).
export const HiObject: u32 = 0xFFFB_0000

/// High 32-bit prefix for String words (V4, bits 47..32 == 0).
export const HiString: u32 = 0xFFFC_0000

/// High 32-bit prefix for Symbol words (V4, bits 47..32 == 0).
export const HiSymbol: u32 = 0xFFFD_0000

/// High 32-bit prefix for BigInt words (V4, bits 47..32 == 0).
export const HiBigInt: u32 = 0xFFFE_0000

/// V4 threshold: every word strictly below DoubleLimit decodes as a double.
export const DoubleLimit: Value = 0xFFF9_0000_0000_0000

/// V4 threshold: every word strictly below NumberLimit is a number (Double or Int32).
export const NumberLimit: Value = 0xFFFA_0000_0000_0000

/// V4 base of the four contiguous reference tags (Object..BigInt).
export const RefBase: Value = 0xFFFB_0000_0000_0000

/// V4 span (4 << 48) covering Object, String, Symbol, and BigInt tag ranges.
export const RefSpan: Value = 0x0004_0000_0000_0000

/// JavaScript undefined special value word.
export const Undefined: Value = 0xFFFA_0000_0000_0000

/// JavaScript null special value word.
export const Null: Value = 0xFFFA_0000_0000_0001

/// JavaScript false special value word.
export const False: Value = 0xFFFA_0000_0000_0002

/// JavaScript true special value word.
export const True: Value = 0xFFFA_0000_0000_0003

/// Engine-internal hole special word for absent Any elements (E8, V7).
export const Hole: Value = 0xFFFA_0000_0000_0004

/// Engine-internal uninitialized TDZ special word (CL5, V7).
export const Uninitialized: Value = 0xFFFA_0000_0000_0005

/// Engine-internal optimized-out exit-recipe marker (12-jit, V7).
export const OptimizedOut: Value = 0xFFFA_0000_0000_0006

/// Engine-internal lazily materialized arguments marker (03-execution, V7).
export const ArgumentsMarker: Value = 0xFFFA_0000_0000_0007

/// Internal return channel for declining work before execution. Never a JavaScript value.
export const Fallback: Value = 0xFFFF_FFFF_FFFF_FFFD

/// Return-channel exception sentinel (CT9.1). No valid value word is >= Exc.
export const Exc: Value = 0xFFFF_FFFF_FFFF_FFFE

/// Return-channel termination sentinel (CT9.1). No valid value word is >= Exc.
export const Term: Value = 0xFFFF_FFFF_FFFF_FFFF

/// Boxes an f64 into a Value word, canonicalizing every NaN to CanonicalNaN (V1).
export Box(x: f64): Value
    // INVARIANT V1: every boxed double is below DoubleLimit, NaN yields CanonicalNaN, and non-NaN preserves bits.
    ensures result < DoubleLimit && ((x != x && result == CanonicalNaN) || (x == x && result == x.Bits()))
{
    w := if x != x { CanonicalNaN } else { x.Bits() }
    if build.Profile != build.ProfileKind.Release {
        // INVARIANT V1: a NaN input boxes to FFF8_0000_0000_0000 and every boxed double is strictly below DoubleLimit.
        Assert((!(x != x) || w == CanonicalNaN) && w < DoubleLimit)
    }
    return w
}

/// Reinterprets a value word's bits as an f64 without panicking.
export UnboxDouble(w: Value): f64 {
    return f64.FromBits(w)
}

/// Returns true iff w is one of V1's two canonical quiet NaNs.
export IsCanonicalNaN(w: Value): bool {
    return w == CanonicalNaN || w == CanonicalPosNaN
}

/// Returns true iff w is a valid boxed double per V1 (non-NaN or a canonical NaN).
export IsValidBoxedDouble(w: Value): bool {
    if w >= DoubleLimit {
        return false
    }
    d := f64.FromBits(w)
    return d == d || IsCanonicalNaN(w)
}

/// Boxes a 32-bit signed integer into an Int32 value word.
export BoxInt32(n: i32): Value {
    return bits.TagWord(TagInt32, bits.I32Bits(n))
}

/// Extracts the signed 32-bit integer payload from an Int32 value word.
export UnboxInt32(w: Value): i32 {
    return bits.U32AsI32(bits.Low32(w))
}

/// Boxes a boolean into True or False.
export BoxBool(b: bool): Value {
    if b {
        return True
    }
    return False
}

/// Checked V2 reference encoder: rejects cage index 0 and non-reference tags.
export EncodeRef(tag: u16, idx: u32): ?Value {
    if idx == 0 || tag < TagObject || tag > TagBigInt {
        return none
    }
    return some(bits.TagWord(tag, idx))
}

/// Checked V2 Object reference encoder (rejects index 0).
export EncodeObject(idx: u32): ?Value {
    return EncodeRef(TagObject, idx)
}

/// Checked V2 String reference encoder (rejects index 0).
export EncodeString(idx: u32): ?Value {
    return EncodeRef(TagString, idx)
}

/// Checked V2 Symbol reference encoder (rejects index 0).
export EncodeSymbol(idx: u32): ?Value {
    return EncodeRef(TagSymbol, idx)
}

/// Checked V2 BigInt reference encoder (rejects index 0).
export EncodeBigInt(idx: u32): ?Value {
    return EncodeRef(TagBigInt, idx)
}

/// Total reference encoder for callers that prove a nonzero cage index.
export EncodeRefUnchecked(tag: u16, idx: u32): Value
    // INVARIANT V2: index 0 is never a heap cell and reference tags are Object..BigInt.
    requires idx != 0 && tag >= TagObject && tag <= TagBigInt
    // INVARIANT V2: encoded reference words carry tag in bits 63..48 and nonzero idx in bits 31..0.
    ensures IsReference(result) && RefIndex(result) == idx && bits.High16(result) == tag
{
    return bits.TagWord(tag, idx)
}

/// Total Object reference encoder for callers that prove a nonzero cage index.
export EncodeObjectUnchecked(idx: u32): Value
    // INVARIANT V2: index 0 is never a heap cell.
    requires idx != 0
    // INVARIANT V2: result is an Object reference word with cage index idx.
    ensures IsObject(result) && IsReference(result) && RefIndex(result) == idx
{
    return bits.TagWord(TagObject, idx)
}

/// Total String reference encoder for callers that prove a nonzero cage index.
export EncodeStringUnchecked(idx: u32): Value
    // INVARIANT V2: index 0 is never a heap cell.
    requires idx != 0
    // INVARIANT V2: result is a String reference word with cage index idx.
    ensures IsString(result) && IsReference(result) && RefIndex(result) == idx
{
    return bits.TagWord(TagString, idx)
}

/// Total Symbol reference encoder for callers that prove a nonzero cage index.
export EncodeSymbolUnchecked(idx: u32): Value
    // INVARIANT V2: index 0 is never a heap cell.
    requires idx != 0
    // INVARIANT V2: result is a Symbol reference word with cage index idx.
    ensures IsSymbol(result) && IsReference(result) && RefIndex(result) == idx
{
    return bits.TagWord(TagSymbol, idx)
}

/// Total BigInt reference encoder for callers that prove a nonzero cage index.
export EncodeBigIntUnchecked(idx: u32): Value
    // INVARIANT V2: index 0 is never a heap cell.
    requires idx != 0
    // INVARIANT V2: result is a BigInt reference word with cage index idx.
    ensures IsBigInt(result) && IsReference(result) && RefIndex(result) == idx
{
    return bits.TagWord(TagBigInt, idx)
}

/// Extracts the 32-bit cage index from a reference word without panicking.
export RefIndex(w: Value): u32 {
    return bits.Low32(w)
}

/// V4: unsigned w < FFF9_0000_0000_0000.
export IsDouble(w: Value): bool {
    return w < DoubleLimit
}

/// V4: w >> 32 == FFF9_0000.
export IsInt32(w: Value): bool {
    return bits.High32(w) == HiInt32
}

/// V4: unsigned w < FFFA_0000_0000_0000.
export IsNumber(w: Value): bool {
    return w < NumberLimit
}

/// True for Object..BigInt reference tags: `(w -% FFFB_0000_0000_0000) < 4 << 48` via wrapping subtraction.
export IsReference(w: Value): bool {
    return (w -% RefBase) < RefSpan
}

/// V4: w >> 32 == FFFB_0000.
export IsObject(w: Value): bool {
    return bits.High32(w) == HiObject
}

/// V4: w >> 32 == FFFC_0000.
export IsString(w: Value): bool {
    return bits.High32(w) == HiString
}

/// V4: w >> 32 == FFFD_0000.
export IsSymbol(w: Value): bool {
    return bits.High32(w) == HiSymbol
}

/// V4: w >> 32 == FFFE_0000.
export IsBigInt(w: Value): bool {
    return bits.High32(w) == HiBigInt
}

/// V4 & CT9.1: unsigned w >= FFFF_FFFF_FFFF_FFFE (cmp -2; jae). Matches only Exc and Term.
export IsSentinel(w: Value): bool {
    return w >= Exc
}

/// V4: (w | 1) == FFFA_0000_0000_0001.
export IsUndefinedOrNull(w: Value): bool {
    return (w | 1) == Null
}

/// 01 section 1: (w | 1) == FFFA_0000_0000_0003.
export IsBoolean(w: Value): bool {
    return (w | 1) == True
}

/// Returns true iff w has the Special high-32 prefix (bits 47..32 == 0).
export IsSpecial(w: Value): bool {
    return bits.High32(w) == HiSpecial
}

/// Returns true iff w is the Undefined special word.
export IsUndefined(w: Value): bool {
    return w == Undefined
}

/// Returns true iff w is the Null special word.
export IsNull(w: Value): bool {
    return w == Null
}

/// Returns true iff w is the Exc sentinel.
export IsExc(w: Value): bool {
    return w == Exc
}

/// Returns true iff w is the Term sentinel.
export IsTerm(w: Value): bool {
    return w == Term
}

/// Returns true iff w is one of the engine-internal specials (payloads 4..7, V7).
export IsInternalSpecial(w: Value): bool {
    return w >= Hole && w <= ArgumentsMarker
}
