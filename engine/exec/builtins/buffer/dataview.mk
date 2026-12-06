// Why: Implements the `DataView` constructor, prototype getters (`buffer`, `byteLength`, `byteOffset`), and all 11 typed getter/setter methods (`Int8`..`BigUint64` including `Float16`).
// What: `OffDataViewBuffer`, `OffDataViewByteOffset`, `OffDataViewByteLength`, `DataViewCellBytes`, `AutoByteLength`, `ElementKind`, `DataViewWitness`, `MakeDataViewWithBufferWitnessRecord`, `IsDataViewOutOfBounds`, `DataViewWitnessByteLength`, `DataViewConstructor`, `DataViewProtoBuffer`, `DataViewProtoByteLength`, `DataViewProtoByteOffset`, and all 22 `DataViewProtoGet*` / `DataViewProtoSet*` natives.
// How: Evaluates offset and value coercions before buffer-bounds revalidation, handles `AUTO` length-tracking views on resizable/growable buffers, and routes shared-buffer accesses through `shared_mem` with canonical NaN normalization.

import builtins.bigint
import builtins.object
import oct_base.bits
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.value
import runtime

/// Byte offset of `[[ViewedArrayBuffer]]` inside `InstanceDataView` (word 2, Value).
export const OffDataViewBuffer: u64 = cage.ObjectHeaderBytes

/// Byte offset of `[[ByteOffset]]` inside `InstanceDataView` (word 3, raw u64).
export const OffDataViewByteOffset: u64 = cage.ObjectHeaderBytes +% 8

/// Byte offset of `[[ByteLength]]` inside `InstanceDataView` (word 4, raw u64; `AutoByteLength` for AUTO).
export const OffDataViewByteLength: u64 = cage.ObjectHeaderBytes +% 16

/// Fixed byte size of an `InstanceDataView` cell (40 bytes: header + 3 internal words).
export const DataViewCellBytes: u64 = cage.ObjectHeaderBytes +% 24

/// Sentinel `[[ByteLength]]` value for a length-tracking DataView over a resizable ArrayBuffer (`AUTO`).
export const AutoByteLength: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// Typed element kinds for DataView accessors (ECMA-262 Table 70).
export enum ElementKind {
    Int8
    Uint8
    Int16
    Uint16
    Int32
    Uint32
    Float16
    Float32
    Float64
    BigInt64
    BigUint64
}

/// Witness record caching a DataView's underlying buffer byte length (ECMA-262 25.3.1.1).
export struct DataViewWitness {
    export view_idx: u32
    export buf_idx: u32
    export view_offset: u64
    export view_byte_len: u64
    export cached_buf_len: u64
    export detached: bool
}

/// Element byte width of `kind`.
ElementSize(kind: ElementKind): u64 {
    return match kind {
        ElementKind.Int8 { 1 }
        ElementKind.Uint8 { 1 }
        ElementKind.Int16 { 2 }
        ElementKind.Uint16 { 2 }
        ElementKind.Float16 { 2 }
        ElementKind.Int32 { 4 }
        ElementKind.Uint32 { 4 }
        ElementKind.Float32 { 4 }
        ElementKind.Float64 { 8 }
        ElementKind.BigInt64 { 8 }
        ElementKind.BigUint64 { 8 }
    }
}

/// Reads `[[ViewedArrayBuffer]]` from `InstanceDataView` `view_idx`.
DataViewBufferOf(env: &runtime.Env, view_idx: u32): word.Value {
    return env.s.bt.CellLoadValue(env.s.c, view_idx, DataViewCellBytes, OffDataViewBuffer)
}

/// Reads `[[ByteOffset]]` from `InstanceDataView` `view_idx`.
DataViewByteOffsetOf(env: &runtime.Env, view_idx: u32): u64 {
    return env.s.bt.CellLoadValue(env.s.c, view_idx, DataViewCellBytes, OffDataViewByteOffset)
}

/// Reads `[[ByteLength]]` from `InstanceDataView` `view_idx`.
DataViewByteLengthOf(env: &runtime.Env, view_idx: u32): u64 {
    return env.s.bt.CellLoadValue(env.s.c, view_idx, DataViewCellBytes, OffDataViewByteLength)
}

// ECMA-262 25.3.1.2 MakeDataViewWithBufferWitnessRecord (sec-makedataviewwithbufferwitnessrecord)
/// Captures a `DataViewWitness` snapshot of `view_idx` against its underlying buffer's current length.
export MakeDataViewWithBufferWitnessRecord(env: &runtime.Env, view_idx: u32): DataViewWitness {
    // 1. Let buffer be view.[[ViewedArrayBuffer]].
    buf_val := DataViewBufferOf(env, view_idx)
    buf_idx := word.RefIndex(buf_val)
    // 2-3. If IsSharedArrayBuffer(buffer), read SeqCst length; else if IsDetachedBuffer, DETACHED; else ArrayBufferByteLength.
    if IsSharedArrayBufferCell(env, buf_idx) {
        return DataViewWitness(
            view_idx: view_idx,
            buf_idx: buf_idx,
            view_offset: DataViewByteOffsetOf(env, view_idx),
            view_byte_len: DataViewByteLengthOf(env, view_idx),
            cached_buf_len: SharedBufferByteLength(env, buf_idx),
            detached: false,
        )
    }
    meta := ReadBufferMeta(env, buf_idx)
    detached := MetaDetached(meta)
    cached_len := if detached { u64(0) } else { MetaByteLen(meta) }
    return DataViewWitness(
        view_idx: view_idx,
        buf_idx: buf_idx,
        view_offset: DataViewByteOffsetOf(env, view_idx),
        view_byte_len: DataViewByteLengthOf(env, view_idx),
        cached_buf_len: cached_len,
        detached: detached,
    )
}

/// Returns true when the DataView witnessed by `w` is out of bounds or its buffer is detached (25.3.1.3).
export IsDataViewOutOfBounds(w: &DataViewWitness): bool {
    if w.detached {
        return true
    }
    if w.view_offset > w.cached_buf_len {
        return true
    }
    if w.view_byte_len == AutoByteLength {
        return false
    }
    return w.view_byte_len > (w.cached_buf_len -% w.view_offset)
}

/// Returns the effective byte length of the in-bounds DataView witnessed by `w` (25.3.1.1).
export DataViewWitnessByteLength(w: &DataViewWitness): u64 {
    if w.view_byte_len == AutoByteLength {
        return w.cached_buf_len -% w.view_offset
    }
    return w.view_byte_len
}

DataViewCtorBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If NewTarget is undefined, throw TypeError.
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor DataView requires 'new'")
    }
    t.Store(mut *env.vs, 0, nt)
    // 2. Perform ? RequireInternalSlot(buffer, [[ArrayBufferData]]).
    buf_arg := runtime.Arg(&*env, fp, 0)
    if !IsAnyBufferObj(&*env, buf_arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "First argument to DataView constructor must be an ArrayBuffer")
    }
    t.Store(mut *env.vs, 1, buf_arg)
    // 3. Let offset be ? ToIndex(byteOffset).
    off_arg := runtime.Arg(&*env, fp, 1)
    offset := ToIndexU64(env, off_arg) else {
        return word.Exc
    }
    // 4. If IsDetachedBuffer(buffer) is true, throw TypeError.
    buf_idx := word.RefIndex(t.Load(&*env.vs, 1))
    if IsAnyBufferDetached(&*env, buf_idx) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot construct a DataView over a detached ArrayBuffer")
    }
    // 5-6. Let bufferByteLength be ArrayBufferByteLength(buffer); if offset > bufferByteLength, throw RangeError.
    buf_len := AnyBufferByteLength(&*env, buf_idx)
    if offset > buf_len {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "DataView byteOffset is outside the bounds of the buffer")
    }
    // 7-8. Determine initial viewByteLength (AUTO when byteLength is undefined on resizable/growable buffer).
    bl_arg := runtime.Arg(&*env, fp, 2)
    has_explicit_len := !word.IsUndefined(bl_arg)
    var view_byte_len: u64 = AutoByteLength
    if has_explicit_len {
        view_byte_len = ToIndexU64(env, bl_arg) else {
            return word.Exc
        }
        if view_byte_len > (buf_len -% offset) {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "DataView byteLength exceeds buffer bounds")
        }
    } else if IsFixedLengthAnyBuffer(&*env, word.RefIndex(t.Load(&*env.vs, 1))) {
        view_byte_len = buf_len -% offset
    }
    // 10. Let O be ? OrdinaryCreateFromConstructor(NewTarget, "%DataView.prototype%", ...).
    proto := GetProtoFromConstructor(env, t.Load(&*env.vs, 0), realm.IntrinsicId.DataView)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, 2, proto)
    if !AllocWithProto(env, t, 3, 2, cell.InstanceDataView, 3, realm.IntrinsicId.DataViewProto) {
        return word.Exc
    }
    // 11-14. Re-validate against detached/resized/grown buffer after user-observable ToIndex/prototype Get.
    buf_cur := word.RefIndex(t.Load(&*env.vs, 1))
    if IsAnyBufferDetached(&*env, buf_cur) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "ArrayBuffer was detached during DataView construction")
    }
    cur_len := AnyBufferByteLength(&*env, buf_cur)
    if offset > cur_len {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "DataView byteOffset exceeds buffer bounds")
    }
    if has_explicit_len {
        if view_byte_len > (cur_len -% offset) {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "DataView byteLength exceeds buffer bounds")
        }
    } else if IsFixedLengthAnyBuffer(&*env, buf_cur) {
        view_byte_len = cur_len -% offset
    }
    // 15-17. Initialize internal slots [[ViewedArrayBuffer]], [[ByteOffset]], [[ByteLength]].
    if !InitDataViewSlots(env, t, 3, 1, offset, view_byte_len) {
        return runtime.InternalIn(env)
    }
    // 18. Return O.
    return t.Load(&*env.vs, 3)
}

InitDataViewSlots(env: mut runtime.Env, t: &runtime.Temps, dv_slot: u64, buf_slot: u64, offset: u64, byte_len: u64): bool {
    dv_idx0 := word.RefIndex(t.Load(&*env.vs, dv_slot))
    if !(env.s.bt.CellStoreValue(env.s.c, dv_idx0, DataViewCellBytes, OffDataViewByteOffset, offset) && env.s.bt.CellStoreValue(env.s.c, dv_idx0, DataViewCellBytes, OffDataViewByteLength, byte_len)) {
        return false
    }
    var h := runtime.HeapOf(mut *env.s)
    return h.StoreValue(word.RefIndex(t.Load(&*env.vs, dv_slot)), DataViewCellBytes, OffDataViewBuffer, t.Load(&*env.vs, buf_slot))
}

// ECMA-262 25.3.2.1 DataView (sec-dataview-buffer-byteoffset-bytelength)
/// The native of `new DataView(buffer[, byteOffset[, byteLength]])`.
export DataViewConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, 4, DataViewCtorBody)
}

// ECMA-262 25.3.4.1 get DataView.prototype.buffer (sec-get-dataview.prototype.buffer)
/// The getter of `DataView.prototype.buffer`.
export DataViewProtoBuffer(env: mut runtime.Env, fp: u64): word.Value {
    this := runtime.ThisArg(&*env, fp)
    if !IsDataViewObj(&*env, this) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "get DataView.prototype.buffer called on incompatible receiver")
    }
    return DataViewBufferOf(&*env, word.RefIndex(this))
}

// ECMA-262 25.3.4.2 get DataView.prototype.byteLength (sec-get-dataview.prototype.bytelength)
/// The getter of `DataView.prototype.byteLength`.
export DataViewProtoByteLength(env: mut runtime.Env, fp: u64): word.Value {
    this := runtime.ThisArg(&*env, fp)
    if !IsDataViewObj(&*env, this) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "get DataView.prototype.byteLength called on incompatible receiver")
    }
    w := MakeDataViewWithBufferWitnessRecord(&*env, word.RefIndex(this))
    if IsDataViewOutOfBounds(&w) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "DataView is detached or out of bounds")
    }
    return LenWord(DataViewWitnessByteLength(&w))
}

// ECMA-262 25.3.4.3 get DataView.prototype.byteOffset (sec-get-dataview.prototype.byteoffset)
/// The getter of `DataView.prototype.byteOffset`.
export DataViewProtoByteOffset(env: mut runtime.Env, fp: u64): word.Value {
    this := runtime.ThisArg(&*env, fp)
    if !IsDataViewObj(&*env, this) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "get DataView.prototype.byteOffset called on incompatible receiver")
    }
    w := MakeDataViewWithBufferWitnessRecord(&*env, word.RefIndex(this))
    if IsDataViewOutOfBounds(&w) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "DataView is detached or out of bounds")
    }
    return LenWord(w.view_offset)
}

/// Core of ECMA-262 25.3.1.4 GetViewValue: validates view, converts `byteOffset` via `ToIndex`, checks bounds, reads element.
GetViewValueBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps, kind: ElementKind): word.Value {
    // 1. Perform ? RequireInternalSlot(view, [[DataView]]).
    this := runtime.ThisArg(&*env, fp)
    if !IsDataViewObj(&*env, this) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "DataView method called on incompatible receiver")
    }
    t.Store(mut *env.vs, 0, this)
    // 2. Let getIndex be ? ToIndex(requestIndex).
    idx_arg := runtime.Arg(&*env, fp, 0)
    get_index := ToIndexU64(env, idx_arg) else {
        return word.Exc
    }
    // 3. Let isLittleEndian be ToBoolean(isLittleEndian).
    little_endian := runtime.ToBoolean(env, runtime.Arg(&*env, fp, 1)) == word.True
    // 4-9. Reload view, witness buffer length, check detached/OOB and element range.
    w := MakeDataViewWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    if IsDataViewOutOfBounds(&w) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "DataView is detached or out of bounds")
    }
    view_size := DataViewWitnessByteLength(&w)
    elem_size := ElementSize(kind)
    if get_index > view_size || elem_size > (view_size -% get_index) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Offset is outside the bounds of the DataView")
    }
    // 10-12. Read raw bytes from backing store (routing shared buffers via `shared_mem`) and convert to JS value.
    buf_pos := w.view_offset +% get_index
    if IsSharedArrayBufferCell(&*env, w.buf_idx) {
        sv := SharedBufferView(&*env, w.buf_idx)
        return ReadTypedFromShared(env, sv.offset, buf_pos, kind, little_endian)
    }
    store_idx := BufferStoreIdx(&*env, w.buf_idx)
    if store_idx == 0 {
        return runtime.InternalIn(env)
    }
    store_size := BufferStoreSize(&*env, store_idx)
    return ReadTypedFromStore(env, store_idx, store_size, buf_pos, kind, little_endian)
}

ReadTypedFromShared(
    env: mut runtime.Env,
    base_off: u64,
    pos: u64,
    kind: ElementKind,
    little_endian: bool,
): word.Value {
    return match kind {
        ElementKind.Int8 {
            b := ReadSharedByte(&*env, base_off, pos)
            word.BoxInt32(i32(Trunc[i8](b)))
        }
        ElementKind.Uint8 {
            b := ReadSharedByte(&*env, base_off, pos)
            word.BoxInt32(i32(b))
        }
        ElementKind.Int16 {
            u := ReadSharedU16(&*env, base_off, pos, little_endian)
            word.BoxInt32(i32(Trunc[i16](u)))
        }
        ElementKind.Uint16 {
            u := ReadSharedU16(&*env, base_off, pos, little_endian)
            word.BoxInt32(i32(u))
        }
        ElementKind.Int32 {
            u := ReadSharedU32(&*env, base_off, pos, little_endian)
            word.BoxInt32(bits.U32AsI32(u))
        }
        ElementKind.Uint32 {
            u := ReadSharedU32(&*env, base_off, pos, little_endian)
            w := Cast[u64](u)
            value.FromNumber(Cast[f64](w))
        }
        ElementKind.Float16 {
            u := ReadSharedU16(&*env, base_off, pos, little_endian)
            word.Box(Float16ToF64(u))
        }
        ElementKind.Float32 {
            u := ReadSharedU32(&*env, base_off, pos, little_endian)
            word.Box(f64(f32.FromBits(u)))
        }
        ElementKind.Float64 {
            u := ReadSharedU64(&*env, base_off, pos, little_endian)
            word.Box(f64.FromBits(u))
        }
        ElementKind.BigInt64 {
            u := ReadSharedU64(&*env, base_off, pos, little_endian)
            bigint.FromInt64(env, Trunc[i64](u))
        }
        ElementKind.BigUint64 {
            u := ReadSharedU64(&*env, base_off, pos, little_endian)
            bigint.FromUint64(env, u)
        }
    }
}

ReadTypedFromStore(
    env: mut runtime.Env,
    store_idx: u32,
    store_size: u64,
    pos: u64,
    kind: ElementKind,
    little_endian: bool,
): word.Value {
    return match kind {
        ElementKind.Int8 {
            b := ReadByte(&*env, store_idx, store_size, pos)
            word.BoxInt32(i32(Trunc[i8](b)))
        }
        ElementKind.Uint8 {
            b := ReadByte(&*env, store_idx, store_size, pos)
            word.BoxInt32(i32(b))
        }
        ElementKind.Int16 {
            u := ReadU16(&*env, store_idx, store_size, pos, little_endian)
            word.BoxInt32(i32(Trunc[i16](u)))
        }
        ElementKind.Uint16 {
            u := ReadU16(&*env, store_idx, store_size, pos, little_endian)
            word.BoxInt32(i32(u))
        }
        ElementKind.Int32 {
            u := ReadU32(&*env, store_idx, store_size, pos, little_endian)
            word.BoxInt32(bits.U32AsI32(u))
        }
        ElementKind.Uint32 {
            u := ReadU32(&*env, store_idx, store_size, pos, little_endian)
            w := Cast[u64](u)
            value.FromNumber(Cast[f64](w))
        }
        ElementKind.Float16 {
            u := ReadU16(&*env, store_idx, store_size, pos, little_endian)
            word.Box(Float16ToF64(u))
        }
        ElementKind.Float32 {
            u := ReadU32(&*env, store_idx, store_size, pos, little_endian)
            word.Box(f64(f32.FromBits(u)))
        }
        ElementKind.Float64 {
            u := ReadU64(&*env, store_idx, store_size, pos, little_endian)
            word.Box(f64.FromBits(u))
        }
        ElementKind.BigInt64 {
            u := ReadU64(&*env, store_idx, store_size, pos, little_endian)
            bigint.FromInt64(env, Trunc[i64](u))
        }
        ElementKind.BigUint64 {
            u := ReadU64(&*env, store_idx, store_size, pos, little_endian)
            bigint.FromUint64(env, u)
        }
    }
}

/// Core of ECMA-262 25.3.1.5 SetViewValue: converts `byteOffset` and `value` before checking detached/bounds.
SetViewValueBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps, kind: ElementKind): word.Value {
    // 1. Perform ? RequireInternalSlot(view, [[DataView]]).
    this := runtime.ThisArg(&*env, fp)
    if !IsDataViewObj(&*env, this) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "DataView method called on incompatible receiver")
    }
    t.Store(mut *env.vs, 0, this)
    // 2. Let getIndex be ? ToIndex(requestIndex).
    idx_arg := runtime.Arg(&*env, fp, 0)
    get_index := ToIndexU64(env, idx_arg) else {
        return word.Exc
    }
    // 3. Let numberValue be ? ToBigInt(value) (for BigInt64/BigUint64) or ? ToNumber(value).
    var bi_bits: u64 = 0
    var num_val: f64 = 0.0
    is_bigint := match kind {
        ElementKind.BigInt64 { true }
        ElementKind.BigUint64 { true }
        _ { false }
    }
    if is_bigint {
        u := bigint.ToBigUint64(env, runtime.Arg(&*env, fp, 1)) else {
            return word.Exc
        }
        bi_bits = u
    } else {
        n := object.ToNumber(env, runtime.Arg(&*env, fp, 1)) else {
            return word.Exc
        }
        num_val = n
    }
    // 4. Let isLittleEndian be ToBoolean(isLittleEndian).
    little_endian := match kind {
        ElementKind.Int8 { false }
        ElementKind.Uint8 { false }
        _ { runtime.ToBoolean(env, runtime.Arg(&*env, fp, 2)) == word.True }
    }
    // 5-10. Reload view, witness buffer length, check detached/OOB and element range.
    w := MakeDataViewWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    if IsDataViewOutOfBounds(&w) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "DataView is detached or out of bounds")
    }
    view_size := DataViewWitnessByteLength(&w)
    elem_size := ElementSize(kind)
    if get_index > view_size || elem_size > (view_size -% get_index) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Offset is outside the bounds of the DataView")
    }
    // 11-12. Write raw bytes to backing store (routing shared buffers via `shared_mem`) and return undefined.
    buf_pos := w.view_offset +% get_index
    if IsSharedArrayBufferCell(&*env, w.buf_idx) {
        sv := SharedBufferView(&*env, w.buf_idx)
        WriteTypedToShared(&*env, sv.offset, buf_pos, kind, little_endian, num_val, bi_bits)
        return word.Undefined
    }
    store_idx := BufferStoreIdx(&*env, w.buf_idx)
    if store_idx == 0 {
        return runtime.InternalIn(env)
    }
    store_size := BufferStoreSize(&*env, store_idx)
    if !WriteTypedToStore(&*env, store_idx, store_size, buf_pos, kind, little_endian, num_val, bi_bits) {
        return runtime.InternalIn(env)
    }
    return word.Undefined
}

WriteTypedToShared(
    env: &runtime.Env,
    base_off: u64,
    pos: u64,
    kind: ElementKind,
    little_endian: bool,
    num_val: f64,
    bi_bits: u64,
) {
    match kind {
        ElementKind.Int8 {
            WriteSharedByte(env, base_off, pos, Trunc[u8](object.Int32Of(num_val)))
        }
        ElementKind.Uint8 {
            WriteSharedByte(env, base_off, pos, Trunc[u8](object.Uint32Of(num_val)))
        }
        ElementKind.Int16 {
            WriteSharedU16(env, base_off, pos, Trunc[u16](object.Int32Of(num_val)), little_endian)
        }
        ElementKind.Uint16 {
            WriteSharedU16(env, base_off, pos, Trunc[u16](object.Uint32Of(num_val)), little_endian)
        }
        ElementKind.Int32 {
            WriteSharedU32(env, base_off, pos, bits.I32Bits(object.Int32Of(num_val)), little_endian)
        }
        ElementKind.Uint32 {
            WriteSharedU32(env, base_off, pos, object.Uint32Of(num_val), little_endian)
        }
        ElementKind.Float16 {
            WriteSharedU16(env, base_off, pos, F64ToFloat16(num_val), little_endian)
        }
        ElementKind.Float32 {
            WriteSharedU32(env, base_off, pos, F64ToF32Bits(num_val), little_endian)
        }
        ElementKind.Float64 {
            WriteSharedU64(env, base_off, pos, num_val.Bits(), little_endian)
        }
        ElementKind.BigInt64 {
            WriteSharedU64(env, base_off, pos, bi_bits, little_endian)
        }
        ElementKind.BigUint64 {
            WriteSharedU64(env, base_off, pos, bi_bits, little_endian)
        }
    }
}

WriteTypedToStore(
    env: &runtime.Env,
    store_idx: u32,
    store_size: u64,
    pos: u64,
    kind: ElementKind,
    little_endian: bool,
    num_val: f64,
    bi_bits: u64,
): bool {
    return match kind {
        ElementKind.Int8 {
            WriteByte(env, store_idx, store_size, pos, Trunc[u8](object.Int32Of(num_val)))
        }
        ElementKind.Uint8 {
            WriteByte(env, store_idx, store_size, pos, Trunc[u8](object.Uint32Of(num_val)))
        }
        ElementKind.Int16 {
            WriteU16(env, store_idx, store_size, pos, Trunc[u16](object.Int32Of(num_val)), little_endian)
        }
        ElementKind.Uint16 {
            WriteU16(env, store_idx, store_size, pos, Trunc[u16](object.Uint32Of(num_val)), little_endian)
        }
        ElementKind.Int32 {
            WriteU32(env, store_idx, store_size, pos, bits.I32Bits(object.Int32Of(num_val)), little_endian)
        }
        ElementKind.Uint32 {
            WriteU32(env, store_idx, store_size, pos, object.Uint32Of(num_val), little_endian)
        }
        ElementKind.Float16 {
            WriteU16(env, store_idx, store_size, pos, F64ToFloat16(num_val), little_endian)
        }
        ElementKind.Float32 {
            WriteU32(env, store_idx, store_size, pos, F64ToF32Bits(num_val), little_endian)
        }
        ElementKind.Float64 {
            WriteU64(env, store_idx, store_size, pos, num_val.Bits(), little_endian)
        }
        ElementKind.BigInt64 {
            WriteU64(env, store_idx, store_size, pos, bi_bits, little_endian)
        }
        ElementKind.BigUint64 {
            WriteU64(env, store_idx, store_size, pos, bi_bits, little_endian)
        }
    }
}

GetInt8Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return GetViewValueBody(env, fp, t, ElementKind.Int8) }
GetUint8Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return GetViewValueBody(env, fp, t, ElementKind.Uint8) }
GetInt16Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return GetViewValueBody(env, fp, t, ElementKind.Int16) }
GetUint16Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return GetViewValueBody(env, fp, t, ElementKind.Uint16) }
GetInt32Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return GetViewValueBody(env, fp, t, ElementKind.Int32) }
GetUint32Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return GetViewValueBody(env, fp, t, ElementKind.Uint32) }
GetFloat16Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return GetViewValueBody(env, fp, t, ElementKind.Float16) }
GetFloat32Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return GetViewValueBody(env, fp, t, ElementKind.Float32) }
GetFloat64Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return GetViewValueBody(env, fp, t, ElementKind.Float64) }
GetBigInt64Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return GetViewValueBody(env, fp, t, ElementKind.BigInt64) }
GetBigUint64Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return GetViewValueBody(env, fp, t, ElementKind.BigUint64) }

SetInt8Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return SetViewValueBody(env, fp, t, ElementKind.Int8) }
SetUint8Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return SetViewValueBody(env, fp, t, ElementKind.Uint8) }
SetInt16Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return SetViewValueBody(env, fp, t, ElementKind.Int16) }
SetUint16Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return SetViewValueBody(env, fp, t, ElementKind.Uint16) }
SetInt32Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return SetViewValueBody(env, fp, t, ElementKind.Int32) }
SetUint32Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return SetViewValueBody(env, fp, t, ElementKind.Uint32) }
SetFloat16Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return SetViewValueBody(env, fp, t, ElementKind.Float16) }
SetFloat32Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return SetViewValueBody(env, fp, t, ElementKind.Float32) }
SetFloat64Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return SetViewValueBody(env, fp, t, ElementKind.Float64) }
SetBigInt64Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return SetViewValueBody(env, fp, t, ElementKind.BigInt64) }
SetBigUint64Body(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return SetViewValueBody(env, fp, t, ElementKind.BigUint64) }

// ECMA-262 25.3.4.10 DataView.prototype.getInt8 (sec-dataview.prototype.getint8)
/// The native of `DataView.prototype.getInt8(byteOffset)`.
export DataViewProtoGetInt8(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, GetInt8Body) }

// ECMA-262 25.3.4.13 DataView.prototype.getUint8 (sec-dataview.prototype.getuint8)
/// The native of `DataView.prototype.getUint8(byteOffset)`.
export DataViewProtoGetUint8(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, GetUint8Body) }

// ECMA-262 25.3.4.11 DataView.prototype.getInt16 (sec-dataview.prototype.getint16)
/// The native of `DataView.prototype.getInt16(byteOffset[, littleEndian])`.
export DataViewProtoGetInt16(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, GetInt16Body) }

// ECMA-262 25.3.4.14 DataView.prototype.getUint16 (sec-dataview.prototype.getuint16)
/// The native of `DataView.prototype.getUint16(byteOffset[, littleEndian])`.
export DataViewProtoGetUint16(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, GetUint16Body) }

// ECMA-262 25.3.4.12 DataView.prototype.getInt32 (sec-dataview.prototype.getint32)
/// The native of `DataView.prototype.getInt32(byteOffset[, littleEndian])`.
export DataViewProtoGetInt32(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, GetInt32Body) }

// ECMA-262 25.3.4.15 DataView.prototype.getUint32 (sec-dataview.prototype.getuint32)
/// The native of `DataView.prototype.getUint32(byteOffset[, littleEndian])`.
export DataViewProtoGetUint32(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, GetUint32Body) }

// ECMA-262 25.3.4.7 DataView.prototype.getFloat16 (sec-dataview.prototype.getfloat16)
/// The native of `DataView.prototype.getFloat16(byteOffset[, littleEndian])`.
export DataViewProtoGetFloat16(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, GetFloat16Body) }

// ECMA-262 25.3.4.8 DataView.prototype.getFloat32 (sec-dataview.prototype.getfloat32)
/// The native of `DataView.prototype.getFloat32(byteOffset[, littleEndian])`.
export DataViewProtoGetFloat32(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, GetFloat32Body) }

// ECMA-262 25.3.4.9 DataView.prototype.getFloat64 (sec-dataview.prototype.getfloat64)
/// The native of `DataView.prototype.getFloat64(byteOffset[, littleEndian])`.
export DataViewProtoGetFloat64(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, GetFloat64Body) }

// ECMA-262 25.3.4.5 DataView.prototype.getBigInt64 (sec-dataview.prototype.getbigint64)
/// The native of `DataView.prototype.getBigInt64(byteOffset[, littleEndian])`.
export DataViewProtoGetBigInt64(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, GetBigInt64Body) }

// ECMA-262 25.3.4.6 DataView.prototype.getBigUint64 (sec-dataview.prototype.getbiguint64)
/// The native of `DataView.prototype.getBigUint64(byteOffset[, littleEndian])`.
export DataViewProtoGetBigUint64(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, GetBigUint64Body) }

// ECMA-262 25.3.4.21 DataView.prototype.setInt8 (sec-dataview.prototype.setint8)
/// The native of `DataView.prototype.setInt8(byteOffset, value)`.
export DataViewProtoSetInt8(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 3, 1, SetInt8Body) }

// ECMA-262 25.3.4.24 DataView.prototype.setUint8 (sec-dataview.prototype.setuint8)
/// The native of `DataView.prototype.setUint8(byteOffset, value)`.
export DataViewProtoSetUint8(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 3, 1, SetUint8Body) }

// ECMA-262 25.3.4.22 DataView.prototype.setInt16 (sec-dataview.prototype.setint16)
/// The native of `DataView.prototype.setInt16(byteOffset, value[, littleEndian])`.
export DataViewProtoSetInt16(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 3, 1, SetInt16Body) }

// ECMA-262 25.3.4.25 DataView.prototype.setUint16 (sec-dataview.prototype.setuint16)
/// The native of `DataView.prototype.setUint16(byteOffset, value[, littleEndian])`.
export DataViewProtoSetUint16(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 3, 1, SetUint16Body) }

// ECMA-262 25.3.4.23 DataView.prototype.setInt32 (sec-dataview.prototype.setint32)
/// The native of `DataView.prototype.setInt32(byteOffset, value[, littleEndian])`.
export DataViewProtoSetInt32(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 3, 1, SetInt32Body) }

// ECMA-262 25.3.4.26 DataView.prototype.setUint32 (sec-dataview.prototype.setuint32)
/// The native of `DataView.prototype.setUint32(byteOffset, value[, littleEndian])`.
export DataViewProtoSetUint32(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 3, 1, SetUint32Body) }

// ECMA-262 25.3.4.18 DataView.prototype.setFloat16 (sec-dataview.prototype.setfloat16)
/// The native of `DataView.prototype.setFloat16(byteOffset, value[, littleEndian])`.
export DataViewProtoSetFloat16(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 3, 1, SetFloat16Body) }

// ECMA-262 25.3.4.19 DataView.prototype.setFloat32 (sec-dataview.prototype.setfloat32)
/// The native of `DataView.prototype.setFloat32(byteOffset, value[, littleEndian])`.
export DataViewProtoSetFloat32(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 3, 1, SetFloat32Body) }

// ECMA-262 25.3.4.20 DataView.prototype.setFloat64 (sec-dataview.prototype.setfloat64)
/// The native of `DataView.prototype.setFloat64(byteOffset, value[, littleEndian])`.
export DataViewProtoSetFloat64(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 3, 1, SetFloat64Body) }

// ECMA-262 25.3.4.16 DataView.prototype.setBigInt64 (sec-dataview.prototype.setbigint64)
/// The native of `DataView.prototype.setBigInt64(byteOffset, value[, littleEndian])`.
export DataViewProtoSetBigInt64(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 3, 1, SetBigInt64Body) }

// ECMA-262 25.3.4.17 DataView.prototype.setBigUint64 (sec-dataview.prototype.setbiguint64)
/// The native of `DataView.prototype.setBigUint64(byteOffset, value[, littleEndian])`.
export DataViewProtoSetBigUint64(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 3, 1, SetBigUint64Body) }
