import oct_base.bits
import oct_base.num
import oct_heap.cage
import oct_heap.shared_mem
import oct_heap.trusted
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.elements
import oct_object.prop
import oct_object.shape
import oct_object.tuning
import oct_object.value
import oct_platform.vm
import stdmath = std.math

// ECMA-262 10.4.5 Integer-Indexed Exotic Objects (TypedArray element dispatch, 01-values-objects.md TA1 / EX6):
// CanonicalNumericIndexString, IsValidIntegerIndex, TypedArrayGetElement, TypedArraySetElement,
// TypedArrayDefineOwnProperty, and TypedArrayOwnIndexes across all 12 TypedArray kinds (Int8..BigUint64,
// including Float16, Uint8Clamped, BigInt64/BigUint64, AUTO length-tracking over resizable ArrayBuffers, and
// detached/OOB handling).

/// Byte offset of `[[ViewedArrayBuffer]]` inside a TypedArray cell (word 2, Value).
const OffTaBuffer: u64 = cage.ObjectHeaderBytes

/// Byte offset of `[[ByteOffset]]` inside a TypedArray cell (word 3, raw u64).
const OffTaByteOffset: u64 = cage.ObjectHeaderBytes +% 8

/// Byte offset of `[[ByteLength]]` inside a TypedArray cell (word 4, raw u64; `AutoLength` for AUTO).
const OffTaByteLength: u64 = cage.ObjectHeaderBytes +% 16

/// Byte offset of `[[ArrayLength]]` inside a TypedArray cell (word 5, raw u64; `AutoLength` for AUTO).
const OffTaArrayLength: u64 = cage.ObjectHeaderBytes +% 24

/// Fixed byte size of an `Instance*Array` cell with 0 inline property slots (16 + 4 * 8 = 48).
const TypedArrayCellBytes: u64 = cage.ObjectHeaderBytes +% 32

/// Sentinel value for `[[ByteLength]]` and `[[ArrayLength]]` on a length-tracking TypedArray (`AUTO`).
const AutoLength: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// Byte offset of packed metadata inside `InstanceArrayBuffer` / `InstanceSharedArrayBuffer` (word 2, raw u64).
const OffBufferMeta: u64 = cage.ObjectHeaderBytes

/// Fixed byte size of `InstanceSharedArrayBuffer` (24 bytes: header + 1 raw word).
const ArrayBufferCellBytes: u64 = cage.ObjectHeaderBytes +% 8

/// Byte offset of extended backing descriptor inside `InstanceArrayBuffer` (word 3, raw u64).
const OffBufferExt: u64 = cage.ObjectHeaderBytes +% 8

/// Fixed byte size of `InstanceArrayBuffer` (32 bytes: header + 2 raw words).
const ArrayBufferFullCellBytes: u64 = cage.ObjectHeaderBytes +% 16

/// Low 32-bit mask for `StoreIndex.raw` or `wasm_mem_id` in `OffBufferExt`.
const BufferExtIdMask: u64 = 0xFFFF_FFFF

/// Flag bit 34 in `OffBufferExt`: external/guarded Wasm linear memory accessed via `env.WasmHooks()`.
const FlagBufferExternalMem: u64 = u64(1) << 34

/// Flag bit 35 in `OffBufferExt`: non-moving `DataCage` `data.Stores` backing.
const FlagBufferDataStore: u64 = u64(1) << 35

/// Flag bit 36 in `OffBufferExt`: `OffBufferMeta` lengths are scaled in 64 KiB Wasm pages.
const FlagBufferLenInWasmPages: u64 = u64(1) << 36

/// Flag bit 37 in `OffBufferExt`: host-backed external memory dispatched via `Env.HostExtRead`/`HostExtWrite`.
const FlagBufferHostExt: u64 = u64(1) << 37

/// Mask for 31-bit byte length in `OffBufferMeta`.
const BufferLenMask: u64 = 0x7FFF_FFFF

/// Flag bit 31 in `OffBufferMeta`: buffer is detached.
const FlagBufferDetached: u64 = u64(1) << 31

/// Poll cadence mask for BI3 polls.
const TaPollMask: int = 4095

/// Largest decimal digit count fitting in `2^(64 * BigIntMaxLimbs) - 1`.
const MaxBigIntDecimalDigits: int = 323_228_497

/// Empty limb slice for `0n`.
const ZeroBigIntLimbs: [0]u64 = []

/// Element shift (`log2(elementSize)`) for TypedArray `inst_type`.
ElemShift(inst_type: u16): u64 {
    return match inst_type {
        cell.InstanceInt8Array | cell.InstanceUint8Array | cell.InstanceUint8ClampedArray { 0 }
        cell.InstanceInt16Array | cell.InstanceUint16Array | cell.InstanceFloat16Array { 1 }
        cell.InstanceInt32Array | cell.InstanceUint32Array | cell.InstanceFloat32Array { 2 }
        _ { 3 }
    }
}

/// True when `inst_type` is `BigInt64Array` or `BigUint64Array`.
IsBigIntTypedArray(inst_type: u16): bool {
    return inst_type == cell.InstanceBigInt64Array || inst_type == cell.InstanceBigUint64Array
}

/// Witness record caching a TypedArray's underlying buffer byte length (ECMA-262 10.4.5.10).
struct TypedArrayWitness {
    ta_idx: u32
    buf_idx: u32
    inst_type: u16
    byte_offset: u64
    raw_byte_len: u64
    raw_array_len: u64
    cached_buf_len: u64
    detached: bool
    is_shared: bool
    store_idx: trusted.StoreIndex
}

DetachedTypedArrayWitness(ta_idx: u32, inst_type: u16): TypedArrayWitness {
    return TypedArrayWitness(
        ta_idx: ta_idx,
        buf_idx: 0,
        inst_type: inst_type,
        byte_offset: 0,
        raw_byte_len: 0,
        raw_array_len: 0,
        cached_buf_len: 0,
        detached: true,
        is_shared: false,
        store_idx: trusted.NoStore,
    )
}

// ECMA-262 10.4.5.10 MakeTypedArrayWithBufferWitnessRecord (sec-maketypedarraywithbufferwitnessrecord)
MakeTypedArrayWitness(env: &Env, ta_idx: u32, inst_type: u16): TypedArrayWitness {
    buf_val := env.s.bt.CellLoadValue(env.s.c, ta_idx, TypedArrayCellBytes, OffTaBuffer)
    if !word.IsObject(buf_val) {
        return DetachedTypedArrayWitness(ta_idx, inst_type)
    }
    buf_idx := word.RefIndex(buf_val)
    sid := env.s.bt.CellLoadShapeId(env.s.c, buf_idx, cage.ObjectHeaderBytes)
    buf_inst := env.ss.GetShape(sid).instance_type
    byte_offset := env.s.bt.CellLoadValue(env.s.c, ta_idx, TypedArrayCellBytes, OffTaByteOffset)
    raw_byte_len := env.s.bt.CellLoadValue(env.s.c, ta_idx, TypedArrayCellBytes, OffTaByteLength)
    raw_array_len := env.s.bt.CellLoadValue(env.s.c, ta_idx, TypedArrayCellBytes, OffTaArrayLength)
    if buf_inst == cell.InstanceSharedArrayBuffer {
        raw_store := env.s.bt.CellLoadValue(env.s.c, buf_idx, ArrayBufferCellBytes, OffBufferMeta)
        s_idx := trusted.StoreIndex(raw: Trunc[u32](raw_store & 0xFFFF_FFFF))
        cached_len := env.realm.SharedStoreByteLength(s_idx)
        return TypedArrayWitness(
            ta_idx: ta_idx,
            buf_idx: buf_idx,
            inst_type: inst_type,
            byte_offset: byte_offset,
            raw_byte_len: raw_byte_len,
            raw_array_len: raw_array_len,
            cached_buf_len: cached_len,
            detached: false,
            is_shared: true,
            store_idx: s_idx,
        )
    }
    if buf_inst != cell.InstanceArrayBuffer {
        return DetachedTypedArrayWitness(ta_idx, inst_type)
    }
    meta := env.s.bt.CellLoadValue(env.s.c, buf_idx, ArrayBufferCellBytes, OffBufferMeta)
    ext := env.s.bt.CellLoadValue(env.s.c, buf_idx, ArrayBufferFullCellBytes, OffBufferExt)
    detached := (meta & FlagBufferDetached) != 0
    raw_len := meta & BufferLenMask
    cached_len := if detached {
        u64(0)
    } else if (ext & FlagBufferLenInWasmPages) != 0 {
        raw_len << 16
    } else {
        raw_len
    }
    return TypedArrayWitness(
        ta_idx: ta_idx,
        buf_idx: buf_idx,
        inst_type: inst_type,
        byte_offset: byte_offset,
        raw_byte_len: raw_byte_len,
        raw_array_len: raw_array_len,
        cached_buf_len: cached_len,
        detached: detached,
        is_shared: false,
        store_idx: trusted.NoStore,
    )
}

// ECMA-262 10.4.5.14 IsTypedArrayOutOfBounds (sec-istypedarrayoutofbounds)
TaWitnessOutOfBounds(w: &TypedArrayWitness): bool {
    // 1-3. If cachedBufferByteLength is DETACHED, return true.
    if w.detached {
        return true
    }
    // 4. If byteOffsetStart > bufferByteLength, return true.
    if w.byte_offset > w.cached_buf_len {
        return true
    }
    // 5. If [[ArrayLength]] is AUTO, only byteOffsetStart > bufferByteLength fails.
    if w.raw_array_len == AutoLength {
        return false
    }
    // 6. Else, byteOffsetEnd = byteOffsetStart + [[ByteLength]].
    return w.raw_byte_len > (w.cached_buf_len -% w.byte_offset)
}

// ECMA-262 10.4.5.13 TypedArrayLength (sec-typedarraylength)
// Clamps fixed lengths to `(min(raw_byte_len, cached_buf_len - byte_offset)) >> shift` (`01-values-objects.md` TA3, G1).
TaWitnessLength(w: &TypedArrayWitness): u64 {
    if TaWitnessOutOfBounds(w) {
        return 0
    }
    shift := ElemShift(w.inst_type)
    avail := (w.cached_buf_len -% w.byte_offset) >> shift
    if w.raw_array_len == AutoLength {
        return avail
    }
    max_fixed := w.raw_byte_len >> shift
    cap := if max_fixed < avail { max_fixed } else { avail }
    return if w.raw_array_len < cap { w.raw_array_len } else { cap }
}

// ECMA-262 7.1.23 CanonicalNumericIndexString (sec-canonicalnumericindexstring)
/// Returns `some(n)` when property `key` is a canonical numeric index string (`"-0"`, array index, `"NaN"`,
/// `"Infinity"`, `"-Infinity"`, `"1.5"`, `"-1"`, etc.), else `none` (Symbols and non-numeric strings).
export CanonicalNumericIndex(env: &Env, key: prop.PropertyKey): ?f64 {
    match key {
        .Index(i) {
            return some(f64(i))
        }
        .Named(k) {
            if !word.IsString(k.word) {
                return none
            }
            cl := env.s.Cells()
            s := cl.Unthin(word.RefIndex(k.word))
            span := cl.SpanOf(s) else {
                return none
            }
            bytes := cl.SpanBytes(span) else {
                return none
            }
            return CanonicalNumericIndexBytes(bytes)
        }
    }
}

/// ECMA-262 7.1.16 CanonicalNumericIndexString over UTF-8/WTF-8 bytes (no allocation).
CanonicalNumericIndexBytes(bytes: []u8): ?f64 {
    n := bytes.Len()
    if n == 0 {
        return none
    }
    // 1. If argument is "-0", return -0.
    if n == 2 && bytes[0] == 0x2D && bytes[1] == 0x30 {
        return some(-0.0)
    }
    // Every canonical Number::toString output fits in NumberStringCap (32) bytes.
    if n > num.NumberStringCap {
        return none
    }
    text := str.From(bytes) else {
        return none
    }
    // 2. Let n be ! ToNumber(argument).
    val := num.StringToNumber(text)
    // 3. If SameValue(! ToString(n), argument) is true, return n.
    var buf: [num.NumberStringCap]u8 = [0; num.NumberStringCap]
    m := num.NumberToStringInto(mut buf, val)
    if m != n {
        return none
    }
    for i in 0..m {
        if buf[i] != bytes[i] {
            return none
        }
    }
    return some(val)
}

// ECMA-262 10.4.5.8 IsValidIntegerIndex (sec-isvalidintegerindex)
/// Checks whether `index` is a valid integer index in `[0, length)` for `w` (non-detached, in-bounds, integral,
/// not `-0`). Returns `some(u64(index))` if valid, else `none`.
IsValidIntegerIndexWitness(w: &TypedArrayWitness, index: f64): ?u64 {
    // 1, 4-6. Detached or out-of-bounds TypedArray is never valid.
    if TaWitnessOutOfBounds(w) {
        return none
    }
    // 2. If index is not an integral Number, return false.
    if !stdmath.IsFinite(index) || stdmath.RoundToZero(index) != index {
        return none
    }
    // 3. If index is -0, return false.
    if index == 0.0 && (index.Bits() >> 63) != 0 {
        return none
    }
    // 7-8. If R(index) < 0 or R(index) >= length, return false.
    if index < 0.0 {
        return none
    }
    len := TaWitnessLength(w)
    if index >= Cast[f64](len) {
        return none
    }
    // 9. Return true.
    return some(Cast[u64](index))
}

// ECMA-262 10.4.5.16 IsValidIntegerIndex (sec-isvalidintegerindex)
/// Convenience check of `IsValidIntegerIndex` for TypedArray `ta_idx` of `inst_type`.
export IsValidIntegerIndex(env: &Env, ta_idx: u32, inst_type: u16, index: f64): bool {
    w := MakeTypedArrayWitness(env, ta_idx, inst_type)
    return IsValidIntegerIndexWitness(&w, index).IsSome()
}

/// Reads 1 byte at byte offset `pos` from `LayoutInt32Store` `store_idx`.
TaReadByte(env: &Env, store_idx: u32, store_size: u64, pos: u64): u8 {
    off := elements.StoreHeaderBytes +% ((pos >> 2) << 2)
    w := env.s.bt.CellLoadRef32(env.s.c, store_idx, store_size, off)
    shift := (pos & 3) << 3
    return Trunc[u8]((w >> shift) & 0xFF)
}

/// Writes 1 byte `b` at byte offset `pos` into `LayoutInt32Store` `store_idx`.
TaWriteByte(env: &Env, store_idx: u32, store_size: u64, pos: u64, b: u8): bool {
    off := elements.StoreHeaderBytes +% ((pos >> 2) << 2)
    shift := (pos & 3) << 3
    old := env.s.bt.CellLoadRef32(env.s.c, store_idx, store_size, off)
    next := (old & ~(u32(0xFF) << shift)) | (u32(b) << shift)
    return env.s.bt.CellStoreRef32(env.s.c, store_idx, store_size, off, next)
}

TaReadU16LE(env: &Env, store_idx: u32, store_size: u64, pos: u64): u16 {
    b0 := u16(TaReadByte(env, store_idx, store_size, pos))
    b1 := u16(TaReadByte(env, store_idx, store_size, pos +% 1))
    return b0 | (b1 << 8)
}

TaWriteU16LE(env: &Env, store_idx: u32, store_size: u64, pos: u64, v: u16): bool {
    b0 := Trunc[u8](v & 0xFF)
    b1 := Trunc[u8]((v >> 8) & 0xFF)
    return TaWriteByte(env, store_idx, store_size, pos, b0) && TaWriteByte(env, store_idx, store_size, pos +% 1, b1)
}

TaReadU32LE(env: &Env, store_idx: u32, store_size: u64, pos: u64): u32 {
    if (pos & 3) == 0 {
        return env.s.bt.CellLoadRef32(env.s.c, store_idx, store_size, elements.StoreHeaderBytes +% pos)
    }
    b0 := u32(TaReadByte(env, store_idx, store_size, pos))
    b1 := u32(TaReadByte(env, store_idx, store_size, pos +% 1))
    b2 := u32(TaReadByte(env, store_idx, store_size, pos +% 2))
    b3 := u32(TaReadByte(env, store_idx, store_size, pos +% 3))
    return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
}

TaWriteU32LE(env: &Env, store_idx: u32, store_size: u64, pos: u64, v: u32): bool {
    if (pos & 3) == 0 {
        return env.s.bt.CellStoreRef32(env.s.c, store_idx, store_size, elements.StoreHeaderBytes +% pos, v)
    }
    b0 := Trunc[u8](v & 0xFF)
    b1 := Trunc[u8]((v >> 8) & 0xFF)
    b2 := Trunc[u8]((v >> 16) & 0xFF)
    b3 := Trunc[u8]((v >> 24) & 0xFF)
    return TaWriteByte(env, store_idx, store_size, pos, b0) && TaWriteByte(env, store_idx, store_size, pos +% 1, b1) && TaWriteByte(env, store_idx, store_size, pos +% 2, b2) && TaWriteByte(env, store_idx, store_size, pos +% 3, b3)
}

TaReadU64LE(env: &Env, store_idx: u32, store_size: u64, pos: u64): u64 {
    lo := u64(TaReadU32LE(env, store_idx, store_size, pos))
    hi := u64(TaReadU32LE(env, store_idx, store_size, pos +% 4))
    return lo | (hi << 32)
}

TaWriteU64LE(env: &Env, store_idx: u32, store_size: u64, pos: u64, v: u64): bool {
    lo := Trunc[u32](v & 0xFFFF_FFFF)
    hi := Trunc[u32]((v >> 32) & 0xFFFF_FFFF)
    return TaWriteU32LE(env, store_idx, store_size, pos, lo) && TaWriteU32LE(env, store_idx, store_size, pos +% 4, hi)
}

TaFloat16ToF64(h: u16): f64 {
    sign := u64((h >> 15) & 1) << 63
    exp := u64((h >> 10) & 0x1F)
    mant := u64(h & 0x3FF)
    if exp == 0 {
        if mant == 0 {
            return f64.FromBits(sign)
        }
        var m := mant
        var e: u64 = 1009
        for (m & 0x400) == 0 {
            m = m << 1
            e = e -% 1
        }
        return f64.FromBits(sign | (e << 52) | ((m & 0x3FF) << 42))
    }
    if exp == 31 {
        if mant == 0 {
            return f64.FromBits(sign | 0x7FF0_0000_0000_0000)
        }
        return stdmath.Nan
    }
    return f64.FromBits(sign | ((exp +% 1008) << 52) | (mant << 42))
}

TaF64ToFloat16(x: f64): u16 {
    b := x.Bits()
    sign := Trunc[u16]((b >> 48) & 0x8000)
    exp := Cast[int]((b >> 52) & 0x7FF)
    mant := b & 0x000F_FFFF_FFFF_FFFF
    if exp == 0x7FF {
        if mant != 0 {
            return 0x7E00
        }
        return sign | 0x7C00
    }
    if exp == 0 {
        return sign
    }
    unbiased := exp - 1023
    if unbiased < -25 {
        return sign
    }
    if unbiased > 15 {
        return sign | 0x7C00
    }
    sig53 := (u64(1) << 52) | mant
    if unbiased >= -14 {
        half_bit := u64(1) << 41
        rem := sig53 & ((u64(1) << 42) -% 1)
        var q := sig53 >> 42
        if rem > half_bit || (rem == half_bit && (q & 1) != 0) {
            q = q +% 1
        }
        var out_exp := unbiased + 15
        if q == 2048 {
            q = 1024
            out_exp += 1
        }
        if out_exp >= 31 {
            return sign | 0x7C00
        }
        return sign | (Trunc[u16](out_exp) << 10) | Trunc[u16](q & 0x3FF)
    }
    shift := 28 - unbiased
    q_sub := sig53 >> shift
    mask := (u64(1) << shift) -% 1
    rem_sub := sig53 & mask
    half_sub := u64(1) << (shift - 1)
    var rounded := q_sub
    if rem_sub > half_sub || (rem_sub == half_sub && (rounded & 1) != 0) {
        rounded = rounded +% 1
    }
    return sign | Trunc[u16](rounded)
}

TaF64ToF32Bits(x: f64): u32 {
    if stdmath.IsNan(x) {
        return 0x7FC0_0000
    }
    sign_bit := Trunc[u32]((x.Bits() >> 32) & 0x8000_0000)
    if x == 0.0 {
        return sign_bit
    }
    if stdmath.IsInf(x) || stdmath.Abs(x) >= f64.FromBits(0x47EF_FFFF_F000_0000) {
        return sign_bit | 0x7F80_0000
    }
    return Cast[f32](x).Bits()
}

// ECMA-262 7.1.9 ToUint32 (sec-touint32) on an already converted f64.
TaUint32Of(n: f64): u32 {
    if !stdmath.IsFinite(n) || n == 0.0 {
        return 0
    }
    two_pow_32: f64 = 4294967296.0
    var m := stdmath.Mod(stdmath.RoundToZero(n), two_pow_32)
    if m < 0.0 {
        m = m + two_pow_32
    }
    return Cast[u32](m)
}

// ECMA-262 7.1.8 ToInt32 (sec-toint32) on an already converted f64.
TaInt32Of(n: f64): i32 {
    return bits.U32AsI32(TaUint32Of(n))
}

// ECMA-262 7.1.14 ToUint8Clamp (sec-touint8clamp)
TaToUint8Clamp(n: f64): u8 {
    if stdmath.IsNan(n) || n <= 0.0 {
        return 0
    }
    if n >= 255.0 {
        return 255
    }
    f := stdmath.Floor(n)
    b := Cast[u8](f)
    if f + 0.5 < n {
        return b +% 1
    }
    if n < f + 0.5 {
        return b
    }
    if (b & 1) != 0 {
        return b +% 1
    }
    return b
}

TaBufferStoreSize(env: &Env, store_idx: u32): u64 {
    cap := env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    return elements.LatticeStoreBytes(elements.KindPackedInt32, cap)
}

/// Reads raw element bits at byte offset `pos` from a SharedArrayBuffer via `oct_heap.shared_mem` (`04 14.3`, A30, A31).
TaReadSharedBits(env: &Env, w: &TypedArrayWitness, pos: u64, shift: u64): ?u64 {
    sv := env.realm.SharedStoreView(w.store_idx)
    elem_bytes := u64(1) << shift
    if pos > sv.byte_len || elem_bytes > (sv.byte_len -% pos) {
        return none
    }
    off := sv.offset +% pos
    if (off & (elem_bytes -% 1)) != 0 {
        return none
    }
    return match shift {
        0 { some(u64(shared_mem.Load8(env.s.c, off))) }
        1 { some(u64(shared_mem.Load16(env.s.c, off))) }
        2 { some(u64(shared_mem.Load32(env.s.c, off))) }
        _ { some(shared_mem.Load64(env.s.c, off)) }
    }
}

/// Reads raw element bits at byte offset `pos` from an unshared `ArrayBuffer` (Heap, DataStore, or ExternalMem).
TaReadLocalBits(env: &Env, w: &TypedArrayWitness, pos: u64, shift: u64): ?u64 {
    ext := env.s.bt.CellLoadValue(env.s.c, w.buf_idx, ArrayBufferFullCellBytes, OffBufferExt)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        elem_bytes := u64(1) << shift
        if pos > sv.byte_len || elem_bytes > (sv.byte_len -% pos) {
            return none
        }
        off := sv.offset +% pos
        return match shift {
            0 { some(u64(env.s.c.DataLoad8(off))) }
            1 { some(u64(env.s.c.DataLoad16(off))) }
            2 { some(u64(env.s.c.DataLoad32(off))) }
            _ { some(env.s.c.DataLoad64(off)) }
        }
    }
    if (ext & FlagBufferExternalMem) != 0 {
        elem_bytes := Cast[int](u64(1) << shift)
        var b: [8]u8 = [0; 8]
        mem_id := Trunc[u32](ext & BufferExtIdMask)
        ok := if (ext & FlagBufferHostExt) != 0 {
            env.HostExtRead(mem_id, pos, mut b[0..elem_bytes])
        } else {
            hooks := env.WasmHooks() else {
                return none
            }
            hooks.MemRead(mem_id, pos, mut b[0..elem_bytes])
        }
        if !ok {
            return none
        }
        var out: u64 = 0
        for k in 0..elem_bytes {
            out = out | (u64(b[k]) << (Cast[u64](k) << 3))
        }
        return some(out)
    }
    store_idx := env.s.bt.CellLoadRef32(env.s.c, w.buf_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store_idx == 0 {
        return none
    }
    store_size := TaBufferStoreSize(env, store_idx)
    return match shift {
        0 { some(u64(TaReadByte(env, store_idx, store_size, pos))) }
        1 { some(u64(TaReadU16LE(env, store_idx, store_size, pos))) }
        2 { some(u64(TaReadU32LE(env, store_idx, store_size, pos))) }
        _ { some(TaReadU64LE(env, store_idx, store_size, pos)) }
    }
}

/// Decodes raw little-endian element bits for TypedArray `inst_type`.
TaDecodeBits(env: mut Env, inst_type: u16, raw: u64): word.Value {
    return match inst_type {
        cell.InstanceInt8Array { word.BoxInt32(i32(Trunc[i8](Trunc[u8](raw)))) }
        cell.InstanceUint8Array | cell.InstanceUint8ClampedArray { word.BoxInt32(i32(Trunc[u8](raw))) }
        cell.InstanceInt16Array { word.BoxInt32(i32(Trunc[i16](Trunc[u16](raw)))) }
        cell.InstanceUint16Array { word.BoxInt32(i32(Trunc[u16](raw))) }
        cell.InstanceInt32Array { word.BoxInt32(bits.U32AsI32(Trunc[u32](raw))) }
        cell.InstanceUint32Array { value.FromNumber(f64(Trunc[u32](raw))) }
        cell.InstanceFloat16Array { word.Box(TaFloat16ToF64(Trunc[u16](raw))) }
        cell.InstanceFloat32Array { word.Box(f64(f32.FromBits(Trunc[u32](raw)))) }
        cell.InstanceFloat64Array { word.Box(f64.FromBits(raw)) }
        cell.InstanceBigInt64Array { TypedGetBigInt64(env, raw) }
        _ { TypedGetBigUint64(env, raw) }
    }
}

// ECMA-262 10.4.5.17 TypedArrayGetElement (sec-typedarraygetelement)
/// Reads element `num_idx` from TypedArray `ta_idx` of `inst_type`, returning `word.Undefined` when invalid,
/// detached, or out of bounds. Allocates a BigInt cell for `BigInt64Array` / `BigUint64Array`.
export TypedArrayGetElement(env: mut Env, ta_idx: u32, inst_type: u16, num_idx: f64): word.Value {
    // 1. If IsValidIntegerIndex(O, index) is false, return undefined.
    w := MakeTypedArrayWitness(&*env, ta_idx, inst_type)
    index := IsValidIntegerIndexWitness(&w, num_idx) else {
        return word.Undefined
    }
    // 2-5. Compute byte offset and read from buffer backing store (routing SAB through shared_mem, A31).
    shift := ElemShift(inst_type)
    pos := w.byte_offset +% (index << shift)
    raw := if w.is_shared {
        TaReadSharedBits(&*env, &w, pos, shift)
    } else {
        TaReadLocalBits(&*env, &w, pos, shift)
    } else {
        return word.Undefined
    }
    return TaDecodeBits(env, inst_type, raw)
}

TypedGetBigInt64(env: mut Env, u: u64): word.Value {
    s := Trunc[i64](u)
    if s == 0 {
        bi := bigint.NewBigInt(mut HeapOf(mut *env.s), false, &ZeroBigIntLimbs) else err {
            _ = err
            return Fault(env, OutOfMemory)
        }
        return word.EncodeBigInt(bi) else { Fault(env, vm.RangeError) }
    }
    if s < 0 {
        mag: [1]u64 = [0 -% u]
        bi := bigint.NewBigInt(mut HeapOf(mut *env.s), true, &mag) else err {
            _ = err
            return Fault(env, OutOfMemory)
        }
        return word.EncodeBigInt(bi) else { Fault(env, vm.RangeError) }
    }
    mag: [1]u64 = [u]
    bi := bigint.NewBigInt(mut HeapOf(mut *env.s), false, &mag) else err {
        _ = err
        return Fault(env, OutOfMemory)
    }
    return word.EncodeBigInt(bi) else { Fault(env, vm.RangeError) }
}

TypedGetBigUint64(env: mut Env, u: u64): word.Value {
    if u == 0 {
        bi := bigint.NewBigInt(mut HeapOf(mut *env.s), false, &ZeroBigIntLimbs) else err {
            _ = err
            return Fault(env, OutOfMemory)
        }
        return word.EncodeBigInt(bi) else { Fault(env, vm.RangeError) }
    }
    mag: [1]u64 = [u]
    bi := bigint.NewBigInt(mut HeapOf(mut *env.s), false, &mag) else err {
        _ = err
        return Fault(env, OutOfMemory)
    }
    return word.EncodeBigInt(bi) else { Fault(env, vm.RangeError) }
}

/// Encodes converted `(num_val, bi_bits)` into raw little-endian element bits for `inst_type`.
TaEncodeBits(inst_type: u16, num_val: f64, bi_bits: u64): u64 {
    return match inst_type {
        cell.InstanceInt8Array { u64(Trunc[u8](TaInt32Of(num_val))) }
        cell.InstanceUint8Array { u64(Trunc[u8](TaUint32Of(num_val))) }
        cell.InstanceUint8ClampedArray { u64(TaToUint8Clamp(num_val)) }
        cell.InstanceInt16Array { u64(Trunc[u16](TaInt32Of(num_val))) }
        cell.InstanceUint16Array { u64(Trunc[u16](TaUint32Of(num_val))) }
        cell.InstanceInt32Array { u64(bits.I32Bits(TaInt32Of(num_val))) }
        cell.InstanceUint32Array { u64(TaUint32Of(num_val)) }
        cell.InstanceFloat16Array { u64(TaF64ToFloat16(num_val)) }
        cell.InstanceFloat32Array { u64(TaF64ToF32Bits(num_val)) }
        cell.InstanceFloat64Array { num_val.Bits() }
        _ { bi_bits }
    }
}

/// Writes raw element bits at byte offset `pos` into a SharedArrayBuffer via `oct_heap.shared_mem` (`04 14.3`, A30, A31).
TaWriteSharedBits(env: &Env, w: &TypedArrayWitness, pos: u64, shift: u64, raw: u64): bool {
    sv := env.realm.SharedStoreView(w.store_idx)
    elem_bytes := u64(1) << shift
    if pos > sv.byte_len || elem_bytes > (sv.byte_len -% pos) {
        return false
    }
    off := sv.offset +% pos
    if (off & (elem_bytes -% 1)) != 0 {
        return false
    }
    if shift == 0 {
        shared_mem.Store8(env.s.c, off, Trunc[u8](raw))
    } else if shift == 1 {
        shared_mem.Store16(env.s.c, off, Trunc[u16](raw))
    } else if shift == 2 {
        shared_mem.Store32(env.s.c, off, Trunc[u32](raw))
    } else {
        shared_mem.Store64(env.s.c, off, raw)
    }
    return true
}

/// Writes raw element bits at byte offset `pos` into an unshared `ArrayBuffer` (Heap, DataStore, or ExternalMem).
TaWriteLocalBits(env: &Env, w: &TypedArrayWitness, pos: u64, shift: u64, raw: u64): bool {
    ext := env.s.bt.CellLoadValue(env.s.c, w.buf_idx, ArrayBufferFullCellBytes, OffBufferExt)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        elem_bytes := u64(1) << shift
        if pos > sv.byte_len || elem_bytes > (sv.byte_len -% pos) {
            return false
        }
        off := sv.offset +% pos
        if shift == 0 {
            env.s.c.DataStore8(off, Trunc[u8](raw))
        } else if shift == 1 {
            env.s.c.DataStore16(off, Trunc[u16](raw))
        } else if shift == 2 {
            env.s.c.DataStore32(off, Trunc[u32](raw))
        } else {
            env.s.c.DataStore64(off, raw)
        }
        return true
    }
    if (ext & FlagBufferExternalMem) != 0 {
        elem_bytes := Cast[int](u64(1) << shift)
        var b: [8]u8 = [0; 8]
        for k in 0..elem_bytes {
            b[k] = Trunc[u8]((raw >> (Cast[u64](k) << 3)) & 0xFF)
        }
        mem_id := Trunc[u32](ext & BufferExtIdMask)
        if (ext & FlagBufferHostExt) != 0 {
            return env.HostExtWrite(mem_id, pos, b[0..elem_bytes])
        }
        hooks := env.WasmHooks() else {
            return false
        }
        return hooks.MemWrite(mem_id, pos, b[0..elem_bytes])
    }
    store_idx := env.s.bt.CellLoadRef32(env.s.c, w.buf_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store_idx == 0 {
        return false
    }
    store_size := TaBufferStoreSize(env, store_idx)
    if shift == 0 {
        return TaWriteByte(env, store_idx, store_size, pos, Trunc[u8](raw))
    }
    if shift == 1 {
        return TaWriteU16LE(env, store_idx, store_size, pos, Trunc[u16](raw))
    }
    if shift == 2 {
        return TaWriteU32LE(env, store_idx, store_size, pos, Trunc[u32](raw))
    }
    return TaWriteU64LE(env, store_idx, store_size, pos, raw)
}

TaJsSpaceLenAt(b: []u8, i: int): int {
    n := b.Len()
    if i < 0 || i >= n {
        return 0
    }
    c0 := b[i]
    if (c0 >= 0x09 && c0 <= 0x0D) || c0 == 0x20 {
        return 1
    }
    if c0 == 0xC2 && i + 1 < n && b[i + 1] == 0xA0 {
        return 2
    }
    if i + 2 >= n {
        return 0
    }
    c1 := b[i + 1]
    c2 := b[i + 2]
    if c0 == 0xE1 && c1 == 0x9A && c2 == 0x80 {
        return 3
    }
    if c0 == 0xE2 && c1 == 0x80 {
        if (c2 >= 0x80 && c2 <= 0x8A) || c2 == 0xA8 || c2 == 0xA9 || c2 == 0xAF {
            return 3
        }
        return 0
    }
    if c0 == 0xE2 && c1 == 0x81 && c2 == 0x9F {
        return 3
    }
    if c0 == 0xE3 && c1 == 0x80 && c2 == 0x80 {
        return 3
    }
    if c0 == 0xEF && c1 == 0xBB && c2 == 0xBF {
        return 3
    }
    return 0
}

TaJsSpaceLenBefore(b: []u8, end: int): int {
    if end <= 0 || end > b.Len() {
        return 0
    }
    c_last := b[end - 1]
    if (c_last >= 0x09 && c_last <= 0x0D) || c_last == 0x20 {
        return 1
    }
    if end >= 2 && b[end - 2] == 0xC2 && c_last == 0xA0 {
        return 2
    }
    if end >= 3 && TaJsSpaceLenAt(b, end - 3) == 3 {
        return 3
    }
    return 0
}

TaDigitValue(c: u8, radix: i32): i32 {
    var d: i32 = -1
    if c >= 0x30 && c <= 0x39 {
        d = Trunc[i32](c - 0x30)
    } else if c >= 0x41 && c <= 0x5A {
        d = Trunc[i32](c - 0x41) + 10
    } else if c >= 0x61 && c <= 0x7A {
        d = Trunc[i32](c - 0x61) + 10
    }
    if d < 0 || d >= radix {
        return -1
    }
    return d
}

// ECMA-262 7.1.16 StringToBigInt modulo 2^64 for TypedArray BigInt element stores.
// Returns `word.Undefined` on success (`bits` set), or `word.Exc` / `word.Term` on SyntaxError/RangeError/OOM/Term.
StringToBigUint64(env: mut Env, s: u32): (sent: word.Value, bits: u64) {
    flat := env.s.Flatten(s) else {
        return (sent: InternalIn(env), bits: 0)
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return (sent: InternalIn(env), bits: 0)
    }
    bytes := cl.SpanBytes(span) else {
        return (sent: InternalIn(env), bits: 0)
    }
    var start := 0
    var steps := 0
    for start < bytes.Len() {
        if (steps & TaPollMask) == TaPollMask && TermPending(&*env) {
            return (sent: word.Term, bits: 0)
        }
        step := TaJsSpaceLenAt(bytes, start)
        if step == 0 {
            break
        }
        start += step
        steps += 1
    }
    var end := bytes.Len()
    for end > start {
        if (steps & TaPollMask) == TaPollMask && TermPending(&*env) {
            return (sent: word.Term, bits: 0)
        }
        step := TaJsSpaceLenBefore(bytes, end)
        if step == 0 {
            break
        }
        end -= step
        steps += 1
    }
    if start == end {
        return (sent: word.Undefined, bits: 0)
    }
    if end - start >= 2 && bytes[start] == 0x30 {
        p := bytes[start + 1]
        var bpd := 0
        if p == 0x62 || p == 0x42 {
            bpd = 1
        } else if p == 0x6F || p == 0x4F {
            bpd = 3
        } else if p == 0x78 || p == 0x58 {
            bpd = 4
        }
        if bpd > 0 {
            dstart := start + 2
            if dstart >= end {
                return (sent: ThrowIn(env, ErrorKind.SyntaxError, "Cannot convert string to a BigInt"), bits: 0)
            }
            radix := Trunc[i32](1 << bpd)
            for i in dstart..end {
                if (i & TaPollMask) == TaPollMask && TermPending(&*env) {
                    return (sent: word.Term, bits: 0)
                }
                if TaDigitValue(bytes[i], radix) < 0 {
                    return (sent: ThrowIn(env, ErrorKind.SyntaxError, "Cannot convert string to a BigInt"), bits: 0)
                }
            }
            var nz := dstart
            for nz < end && bytes[nz] == 0x30 {
                nz += 1
            }
            if nz == end {
                return (sent: word.Undefined, bits: 0)
            }
            first_d := Trunc[u32](TaDigitValue(bytes[nz], radix))
            top_bits := 32 - stdmath.LeadingZeros32(first_d)
            total_bits := Trunc[u64](end - nz - 1) *% Trunc[u64](bpd) +% Trunc[u64](top_bits)
            nlimbs := (total_bits +% 63) / 64
            if nlimbs > tuning.BigIntMaxLimbs {
                return (sent: ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded"), bits: 0)
            }
            var acc: u64 = 0
            for i in nz..end {
                if (i & TaPollMask) == TaPollMask && TermPending(&*env) {
                    return (sent: word.Term, bits: 0)
                }
                d := Trunc[u64](TaDigitValue(bytes[i], radix))
                acc = (acc << bpd) | d
            }
            return (sent: word.Undefined, bits: acc)
        }
    }
    var neg := false
    var dstart := start
    if bytes[start] == 0x2B {
        dstart += 1
    } else if bytes[start] == 0x2D {
        neg = true
        dstart += 1
    }
    if dstart >= end {
        return (sent: ThrowIn(env, ErrorKind.SyntaxError, "Cannot convert string to a BigInt"), bits: 0)
    }
    for i in dstart..end {
        if (i & TaPollMask) == TaPollMask && TermPending(&*env) {
            return (sent: word.Term, bits: 0)
        }
        if bytes[i] < 0x30 || bytes[i] > 0x39 {
            return (sent: ThrowIn(env, ErrorKind.SyntaxError, "Cannot convert string to a BigInt"), bits: 0)
        }
    }
    var nz := dstart
    for nz < end && bytes[nz] == 0x30 {
        nz += 1
    }
    if nz == end {
        return (sent: word.Undefined, bits: 0)
    }
    if end - nz > MaxBigIntDecimalDigits {
        return (sent: ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded"), bits: 0)
    }
    var acc: u64 = 0
    for i in nz..end {
        if (i & TaPollMask) == TaPollMask && TermPending(&*env) {
            return (sent: word.Term, bits: 0)
        }
        acc = acc *% 10 +% u64(bytes[i] - 0x30)
    }
    return (sent: word.Undefined, bits: if neg { 0 -% acc } else { acc })
}

// ECMA-262 7.1.15 ToBigInt + 7.1.18 ToBigUint64 (`ℝ(n) mod 2^64`).
ValueToBigUint64(env: mut Env, v: word.Value): (sent: word.Value, bits: u64) {
    prim := ToPrimitive(env, v, Hint.Number)
    if word.IsSentinel(prim) {
        return (sent: prim, bits: 0)
    }
    if word.IsBigInt(prim) {
        idx := word.RefIndex(prim)
        var h := HeapOf(mut *env.s)
        cl := bigint.CellsOf(&h)
        n := cl.LimbCount(idx)
        if n == 0 {
            return (sent: word.Undefined, bits: 0)
        }
        lo := cl.Limb(idx, n, 0)
        return (sent: word.Undefined, bits: if cl.IsNegative(idx) { 0 -% lo } else { lo })
    }
    if prim == word.True {
        return (sent: word.Undefined, bits: 1)
    }
    if prim == word.False {
        return (sent: word.Undefined, bits: 0)
    }
    if word.IsString(prim) {
        return StringToBigUint64(env, word.RefIndex(prim))
    }
    return (sent: ThrowIn(env, ErrorKind.TypeError, "Cannot convert value to a BigInt"), bits: 0)
}

// ECMA-262 10.4.5.18 TypedArraySetElement (sec-typedarraysetelement)
/// Converts `v` FIRST (`ToBigInt`/`ToNumber`) with `obj` and `v` rooted in `Temps` (CS38), then re-reads the
/// TypedArray witness and stores `index` if still valid and in bounds. Returns `word.True`, or a sentinel.
export TypedArraySetElement(env: mut Env, obj: u32, inst_type: u16, num_idx: f64, v: word.Value): word.Value {
    obj_w := word.EncodeObject(obj) else {
        return Fault(env, vm.RangeError)
    }
    t := ReserveTopWith(env, &[obj_w, v]) else {
        return word.Exc
    }
    defer Release(env, t)
    return TypedArraySetElementRooted(env, &t, inst_type, num_idx)
}

TypedArraySetElementRooted(env: mut Env, t: &Temps, inst_type: u16, num_idx: f64): word.Value {
    // 1. If O.[[ContentType]] is bigint, let numValue be ? ToBigInt(value).
    // 2. Otherwise, let numValue be ? ToNumber(value).
    var num_val := 0.0
    var bi_bits: u64 = 0
    if IsBigIntTypedArray(inst_type) {
        res := ValueToBigUint64(env, t.Load(&*env.vs, 1))
        if word.IsSentinel(res.sent) {
            return res.sent
        }
        bi_bits = res.bits
    } else {
        nv := ToNumber(env, t.Load(&*env.vs, 1))
        if word.IsSentinel(nv) {
            return nv
        }
        num_val = value.NumberValue(nv)
    }
    // 3. Let offset be O.[[ByteOffset]].
    // 4. Let elementSize be the Element Size value specified in Table 71 for O.[[TypedArrayName]].
    // 5. If IsValidIntegerIndex(O, index) is true, write numValue into backing store (re-reading witness after conversion).
    cur_idx := word.RefIndex(t.Load(&*env.vs, 0))
    w := MakeTypedArrayWitness(&*env, cur_idx, inst_type)
    if index := IsValidIntegerIndexWitness(&w, num_idx) {
        shift := ElemShift(inst_type)
        pos := w.byte_offset +% (index << shift)
        raw := TaEncodeBits(inst_type, num_val, bi_bits)
        ok := if w.is_shared {
            TaWriteSharedBits(&*env, &w, pos, shift, raw)
        } else {
            TaWriteLocalBits(&*env, &w, pos, shift, raw)
        }
        if !ok {
            return InternalIn(env)
        }
    }
    // 6. Return unused (`[[Set]]` returns true).
    return word.True
}

// ECMA-262 10.4.5.4 [[DefineOwnProperty]] (sec-typedarray-defineownproperty)
/// TypedArray `[[DefineOwnProperty]]` for canonical numeric index `num_idx`.
export TypedArrayDefineOwnProperty(
    env: mut Env,
    obj: u32,
    inst_type: u16,
    num_idx: f64,
    desc: &PropertyDescriptor,
): word.Value {
    // 1.b.i. If IsValidIntegerIndex(O, numericIndex) is false, return false.
    if !IsValidIntegerIndex(&*env, obj, inst_type, num_idx) {
        return word.False
    }
    // 1.b.ii. If Desc has a [[Configurable]] field and Desc.[[Configurable]] is false, return false.
    if desc.Has(DescConfigurable) && (desc.attrs & shape.AttrConfigurable) == 0 {
        return word.False
    }
    // 1.b.iii. If Desc has an [[Enumerable]] field and Desc.[[Enumerable]] is false, return false.
    if desc.Has(DescEnumerable) && (desc.attrs & shape.AttrEnumerable) == 0 {
        return word.False
    }
    // 1.b.iv. If IsAccessorDescriptor(Desc) is true, return false.
    if IsAccessorDescriptor(desc) {
        return word.False
    }
    // 1.b.v. If Desc has a [[Writable]] field and Desc.[[Writable]] is false, return false.
    if desc.Has(DescWritable) && (desc.attrs & shape.AttrWritable) == 0 {
        return word.False
    }
    // 1.b.vi. If Desc has a [[Value]] field, perform ? TypedArraySetElement(O, numericIndex, Desc.[[Value]]).
    if desc.Has(DescValue) {
        return TypedArraySetElement(env, obj, inst_type, num_idx, desc.value)
    }
    // 1.b.vii. Return true.
    return word.True
}

// ECMA-262 10.4.5.8 [[OwnPropertyKeys]] (sec-typedarray-ownpropertykeys)
/// Appends ascending in-bounds integer indexes of TypedArray `obj` to `out`.
export TypedArrayOwnIndexes(env: &Env, obj: u32, inst_type: u16, out: mut List[u32]): OutOfMemory!void {
    w := MakeTypedArrayWitness(env, obj, inst_type)
    if TaWitnessOutOfBounds(&w) {
        return
    }
    len := TaWitnessLength(&w)
    base := out.Len()
    try out.Resize(base + Cast[int](len), 0)
    tail := mut out.ItemsMut()[base..]
    var i: u32 = 0
    for slot in mut tail {
        *slot = i
        i = i +% 1
    }
}
