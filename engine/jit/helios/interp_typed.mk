// Why: Models byte-level typed-array memory aliasing, element rounding/clamping/truncation, and canonical NaN storage for the Helios IR interpreter.
// What: Internal element-kind constants (`InterpInt8`..`InterpBigUint64`, `InterpCanonicalNaN32`), `InterpTypedWidth`, `InterpNumberOfRep`, and `Model.LoadTyped`/`Model.StoreTyped`.
// How: Stores elements as little-endian bytes inside the data-cage model so overlapping typed-array views alias accurately and stores reflect exact width truncation, `Uint8Clamped` rounding, and canonical NaN normalization.

import helios_ir
import layout
import oct_heap.word
import std.math

// The typed elements kinds matching the object layout constants.
const InterpInt8: u64 = 12
const InterpUint8: u64 = 13
const InterpUint8Clamped: u64 = 14
const InterpInt16: u64 = 15
const InterpUint16: u64 = 16
const InterpInt32: u64 = 17
const InterpUint32: u64 = 18
const InterpFloat32: u64 = 20
const InterpFloat64: u64 = 21
const InterpBigInt64: u64 = 22
const InterpBigUint64: u64 = 23

// Float32's canonical NaN, the bits every store of a NaN writes in that width.
const InterpCanonicalNaN32: u64 = 0x7FC0_0000

// The width in bytes of typed kind `kind`, or 0 for a kind the model does not keep (Float16, or no typed kind).
InterpTypedWidth(kind: u64): u64 {
    if kind == InterpInt8 || kind == InterpUint8 || kind == InterpUint8Clamped {
        return 1
    }
    if kind == InterpInt16 || kind == InterpUint16 {
        return 2
    }
    if kind == InterpInt32 || kind == InterpUint32 || kind == InterpFloat32 {
        return 4
    }
    if kind == InterpFloat64 || kind == InterpBigInt64 || kind == InterpBigUint64 {
        return 8
    }
    return 0
}

// What a typed access gave: its value, or why the model cannot give one.
enum InterpTyped {
    Value(v: u64)
    Unsupported
    Malformed
}

// The number value `v` of representation `r` holds, as a double, or none for a value that is no number (the
// lowering converts before it stores).
InterpNumberOfRep(r: helios_ir.Rep, v: u64): ?f64 {
    return match r {
        .Int32 { some(f64(InterpAsI32(v))) }
        .Uint32 { some(f64(InterpAsU32(v))) }
        .Float64 { some(InterpAsF64(v)) }
        .Bit { some(if v != 0 { 1.0 } else { 0.0 }) }
        .Tagged { if word.IsNumber(v) { some(InterpNumberOf(v)) } else { none } }
        _ { none }
    }
}

// ECMA-262 ToUint8Clamp (7.1.12): NaN and below 0 give 0, above 255 gives 255, else the nearest integer, ties to even.
InterpClampU8(x: f64): u64 {
    if !(x > 0.0) {
        return 0
    }
    if x >= 255.0 {
        return 255
    }
    f := math.Floor(x)
    d := x - f
    up := d > 0.5 || (d == 0.5 && math.Mod(f, 2.0) != 0.0)
    return math.CastSat[u64](if up { f + 1.0 } else { f })
}

// The bits of element kind `kind` that storing `v` of representation `r` writes, or why there are none.
InterpTypedBits(kind: u64, r: helios_ir.Rep, v: u64): InterpTyped {
    if kind == InterpBigInt64 || kind == InterpBigUint64 {
        // A BigInt element stores the raw 64-bit value the lowering computed (a Word64).
        return if r == helios_ir.Rep.Word64 { InterpTyped.Value(v: v) } else { InterpTyped.Malformed }
    }
    if r == helios_ir.Rep.Word64 && kind != InterpFloat32 && kind != InterpFloat64 && kind != InterpUint8Clamped {
        // A raw word stores its low bits (an integer element's modular conversion).
        return InterpTyped.Value(v: v)
    }
    x := InterpNumberOfRep(r, v) else { return InterpTyped.Malformed }
    if kind == InterpUint8Clamped {
        return InterpTyped.Value(v: InterpClampU8(x))
    }
    if kind == InterpFloat32 {
        // Every NaN is stored as the canonical NaN of the element's width.
        if x != x {
            return InterpTyped.Value(v: InterpCanonicalNaN32)
        }
        return InterpTyped.Value(v: u64(Cast[f32](InterpFroundF64(x)).Bits()))
    }
    if kind == InterpFloat64 {
        return InterpTyped.Value(v: if x != x { word.CanonicalNaN } else { x.Bits() })
    }
    // An integer element: ToInt32's low bits (ToInt8 to ToUint32 are its low 8, 16 or 32 bits).
    return InterpTyped.Value(v: u64(Trunc[u32](math.WrapI32(x))))
}

// The value of representation `r` that loading element bits `bits` of kind `kind` gives, or why there is none.
InterpTypedValue(kind: u64, r: helios_ir.Rep, bits: u64): InterpTyped {
    if kind == InterpBigInt64 || kind == InterpBigUint64 {
        return if r == helios_ir.Rep.Word64 { InterpTyped.Value(v: bits) } else { InterpTyped.Malformed }
    }
    if kind == InterpFloat32 || kind == InterpFloat64 {
        // TA5: a double read from memory is unsafe: boxing canonicalizes it.
        x := if kind == InterpFloat32 { f64(f32.FromBits(Trunc[u32](bits))) } else { f64.FromBits(bits) }
        return match r {
            .Float64 { InterpTyped.Value(v: x.Bits()) }
            .Word64 { InterpTyped.Value(v: bits) }
            .Tagged { InterpTyped.Value(v: word.Box(x)) }
            _ { InterpTyped.Malformed }
        }
    }
    // An integer element: its 32-bit pattern, sign- or zero-extended from the element's width.
    signed := kind == InterpInt8 || kind == InterpInt16 || kind == InterpInt32
    u: u32 = if kind == InterpInt8 {
        Trunc[u32](i32(Trunc[i8](bits)))
    } else if kind == InterpInt16 {
        Trunc[u32](i32(Trunc[i16](bits)))
    } else if kind == InterpUint8 || kind == InterpUint8Clamped {
        u32(Trunc[u8](bits))
    } else if kind == InterpUint16 {
        u32(Trunc[u16](bits))
    } else {
        Trunc[u32](bits)
    }
    return match r {
        .Int32 | .Uint32 { InterpTyped.Value(v: u64(u)) }
        .Word64 { InterpTyped.Value(v: if signed { Trunc[u64](i64(Trunc[i32](u))) } else { u64(u) }) }
        .Float64 { InterpTyped.Value(v: (if signed { f64(Trunc[i32](u)) } else { f64(u) }).Bits()) }
        .Tagged { InterpTyped.Value(v: if signed { word.BoxInt32(Trunc[i32](u)) } else { InterpBoxU32(u) }) }
        _ { InterpTyped.Malformed }
    }
}

// The byte address element `index` of kind width `w` at data-cage offset `base` starts at (wrapping by design: a
// graph's operands are arbitrary).
InterpTypedAddr(base: u64, index: u64, w: u64): u64 {
    return base +% index *% w
}

/// Loads element `index` of typed kind `kind` at data-cage offset `base` as representation `r`, under `locs`.
Model.LoadTyped(&self, kind: u64, base: u64, index: u64, r: helios_ir.Rep, locs: helios_ir.LocSet): InterpTyped {
    w := InterpTypedWidth(kind)
    if w == 0 {
        return if kind == 19 { InterpTyped.Unsupported } else { InterpTyped.Malformed }
    }
    at := InterpTypedAddr(base, index, w)
    var bits: u64 = 0
    for k in 0..w {
        bits = bits | ((self.Read(ModelClass.Typed, at +% k, 0, locs) & 0xFF) << (8 * k))
    }
    return InterpTypedValue(kind, r, bits)
}

/// Stores `v`, of representation `r`, to element `index` of typed kind `kind` at data-cage offset `base`, under
/// `locs`: the model's `Value(0)`, or why it cannot.
Model.StoreTyped(mut self, kind: u64, base: u64, index: u64, r: helios_ir.Rep, v: u64, locs: helios_ir.LocSet): layout.CompileError!InterpTyped {
    w := InterpTypedWidth(kind)
    if w == 0 {
        return if kind == 19 { InterpTyped.Unsupported } else { InterpTyped.Malformed }
    }
    bits := match InterpTypedBits(kind, r, v) {
        .Value(v: x) { x }
        .Unsupported { return InterpTyped.Unsupported }
        .Malformed { return InterpTyped.Malformed }
    }
    at := InterpTypedAddr(base, index, w)
    for k in 0..w {
        try self.Write(ModelClass.Typed, at +% k, 0, locs, (bits >> (8 * k)) & 0xFF)
    }
    return InterpTyped.Value(v: 0)
}
