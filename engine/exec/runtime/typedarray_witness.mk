// Why: Numeric properties must observe detachment and the current buffer length.
// What: One TypedArray witness for generic and cached element access.
// How: Read the view and buffer once each. Distinguish shared lengths,
// page-scaled lengths and ordinary bytes before computing the usable range.

import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell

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
    buf_shape: u32
    backing: u64
    resizable: bool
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

DetachedTypedArrayWitness(inst_type: u16): TypedArrayWitness {
    return TypedArrayWitness(
        buf_shape: 0, backing: 0, resizable: false,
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
    ta := env.s.bt.ReadCell(env.s.c, ta_idx, TypedArrayCellBytes) else {
        return DetachedTypedArrayWitness(inst_type)
    }
    buf_val := ta.Value(OffTaBuffer)
    if !word.IsObject(buf_val) {
        return DetachedTypedArrayWitness(inst_type)
    }
    buf_idx := word.RefIndex(buf_val)
    buf := env.s.bt.ReadCell(env.s.c, buf_idx, ArrayBufferCellBytes) else {
        return DetachedTypedArrayWitness(inst_type)
    }
    sid := buf.U32(cage.OffShapeId)
    buf_inst := env.ss.GetShape(sid).instance_type
    byte_offset := ta.Value(OffTaByteOffset)
    raw_byte_len := ta.Value(OffTaByteLength)
    raw_array_len := ta.Value(OffTaArrayLength)
    if buf_inst == cell.InstanceSharedArrayBuffer {
        raw_store := buf.Value(OffBufferMeta)
        s_idx := trusted.StoreIndex(raw: Trunc[u32](raw_store & 0xFFFF_FFFF))
        cached_len := env.realm.SharedStoreByteLength(s_idx)
        return TypedArrayWitness(
            buf_shape: sid, backing: 0, resizable: false,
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
        return DetachedTypedArrayWitness(inst_type)
    }
    meta := buf.Value(OffBufferMeta)
    detached := (meta & FlagBufferDetached) != 0
    resizable := (meta & FlagBufferResizable) != 0
    raw_len := meta & BufferLenMask
    full := buf.Resize(ArrayBufferFullCellBytes) else {
        return DetachedTypedArrayWitness(inst_type)
    }
    ext := full.Value(OffBufferExt)
    cached_len := if detached {
        u64(0)
    } else if (ext & FlagBufferLenInWasmPages) != 0 {
        raw_len << 16
    } else {
        raw_len
    }
    return TypedArrayWitness(
        buf_shape: sid, backing: ext, resizable: resizable,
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

// ECMA-262 10.4.5.16 IsValidIntegerIndex (sec-isvalidintegerindex)
/// Convenience check of `IsValidIntegerIndex` for TypedArray `ta_idx` of `inst_type`.
export IsValidIntegerIndex(env: &Env, ta_idx: u32, inst_type: u16, index: f64): bool {
    w := MakeTypedArrayWitness(env, ta_idx, inst_type)
    return IsValidIntegerIndexWitness(&w, index).IsSome()
}
