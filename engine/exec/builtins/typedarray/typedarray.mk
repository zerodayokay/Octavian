// The TypedArray family of builtins (13-builtins.md section 12; ECMA-262 10.4.5, 23.2):
// %TypedArray% (abstract base), %TypedArray.prototype% (all getters and methods), %ArrayIteratorPrototype%,
// and all 12 concrete TypedArray constructors and prototypes (Int8Array through BigUint64Array, including
// Float16Array, BigInt64Array, and BigUint64Array).
//
// Cell layout (01-values-objects.md TA1, O9; engine/object/cell/cell.mk):
// Each TypedArray instance uses `cell.InstanceInt8Array..cell.InstanceBigUint64Array` (`31..42`) with
// `elements_kind = elements.KindTypedFirst + kind_offset` (`12..23`), `OffElements = 0` (`CheckO4` TA2),
// and 4 fixed internal words (`TypedArrayCellBytes = 48`):
// - word 2 (+16, `OffTaBuffer`, `FieldKindValue`): `[[ViewedArrayBuffer]]`
// - word 3 (+24, `OffTaByteOffset`, `FieldKindRaw`): `[[ByteOffset]]`
// - word 4 (+32, `OffTaByteLength`, `FieldKindRaw`): `[[ByteLength]]` (`AutoLength` for `AUTO`)
// - word 5 (+40, `OffTaArrayLength`, `FieldKindRaw`): `[[ArrayLength]]` (`AutoLength` for `AUTO`)

import builtins
import builtins.array
import builtins.bigint
import builtins.buffer
import builtins.object
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import runtime

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer() + array.Layer() + bigint.Layer() + buffer.Layer() + object.Layer()
}

/// Byte offset of `[[ViewedArrayBuffer]]` inside a TypedArray cell (word 2, Value).
export const OffTaBuffer: u64 = cage.ObjectHeaderBytes

/// Byte offset of `[[ByteOffset]]` inside a TypedArray cell (word 3, raw u64).
export const OffTaByteOffset: u64 = cage.ObjectHeaderBytes +% 8

/// Byte offset of `[[ByteLength]]` inside a TypedArray cell (word 4, raw u64; `AutoLength` for AUTO).
export const OffTaByteLength: u64 = cage.ObjectHeaderBytes +% 16

/// Byte offset of `[[ArrayLength]]` inside a TypedArray cell (word 5, raw u64; `AutoLength` for AUTO).
export const OffTaArrayLength: u64 = cage.ObjectHeaderBytes +% 24

/// Fixed byte size of an `Instance*Array` cell with 0 inline property slots (16 + 4 * 8 = 48).
export const TypedArrayCellBytes: u64 = cage.ObjectHeaderBytes +% 32

/// Sentinel value for `[[ByteLength]]` and `[[ArrayLength]]` on a length-tracking TypedArray (`AUTO`).
export const AutoLength: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// Poll cadence mask for TypedArray element loops (13-builtins.md section 1.4, BI3).
export const PollMask: u64 = 4095

/// All 12 concrete TypedArray kinds in ECMA-262 Table 71 / `cell.InstanceInt8Array..InstanceBigUint64Array` order.
export enum TypedArrayKind: u8 {
    Int8
    Uint8
    Uint8Clamped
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

/// Number of concrete TypedArray kinds.
export const TypedArrayKindCount: u64 = 12

/// Static metadata for one concrete TypedArray kind.
export struct TypedArraySpec {
    export kind: TypedArrayKind
    export instance_type: u16
    export elements_kind: u8
    export elem_size: u64
    export elem_shift: u64
    export is_bigint: bool
    export ctor_intrinsic: realm.IntrinsicId
    export proto_intrinsic: realm.IntrinsicId
    export name: str
}

/// Returns the `TypedArraySpec` metadata for `kind`.
export SpecOf(kind: TypedArrayKind): TypedArraySpec {
    return match kind {
        TypedArrayKind.Int8 {
            TypedArraySpec(kind: kind, instance_type: cell.InstanceInt8Array, elements_kind: elements.KindTypedFirst, elem_size: 1, elem_shift: 0, is_bigint: false, ctor_intrinsic: realm.IntrinsicId.Int8Array, proto_intrinsic: realm.IntrinsicId.Int8ArrayProto, name: "Int8Array")
        }
        TypedArrayKind.Uint8 {
            TypedArraySpec(kind: kind, instance_type: cell.InstanceUint8Array, elements_kind: elements.KindTypedFirst +% 1, elem_size: 1, elem_shift: 0, is_bigint: false, ctor_intrinsic: realm.IntrinsicId.Uint8Array, proto_intrinsic: realm.IntrinsicId.Uint8ArrayProto, name: "Uint8Array")
        }
        TypedArrayKind.Uint8Clamped {
            TypedArraySpec(kind: kind, instance_type: cell.InstanceUint8ClampedArray, elements_kind: elements.KindTypedFirst +% 2, elem_size: 1, elem_shift: 0, is_bigint: false, ctor_intrinsic: realm.IntrinsicId.Uint8ClampedArray, proto_intrinsic: realm.IntrinsicId.Uint8ClampedArrayProto, name: "Uint8ClampedArray")
        }
        TypedArrayKind.Int16 {
            TypedArraySpec(kind: kind, instance_type: cell.InstanceInt16Array, elements_kind: elements.KindTypedFirst +% 3, elem_size: 2, elem_shift: 1, is_bigint: false, ctor_intrinsic: realm.IntrinsicId.Int16Array, proto_intrinsic: realm.IntrinsicId.Int16ArrayProto, name: "Int16Array")
        }
        TypedArrayKind.Uint16 {
            TypedArraySpec(kind: kind, instance_type: cell.InstanceUint16Array, elements_kind: elements.KindTypedFirst +% 4, elem_size: 2, elem_shift: 1, is_bigint: false, ctor_intrinsic: realm.IntrinsicId.Uint16Array, proto_intrinsic: realm.IntrinsicId.Uint16ArrayProto, name: "Uint16Array")
        }
        TypedArrayKind.Int32 {
            TypedArraySpec(kind: kind, instance_type: cell.InstanceInt32Array, elements_kind: elements.KindTypedFirst +% 5, elem_size: 4, elem_shift: 2, is_bigint: false, ctor_intrinsic: realm.IntrinsicId.Int32Array, proto_intrinsic: realm.IntrinsicId.Int32ArrayProto, name: "Int32Array")
        }
        TypedArrayKind.Uint32 {
            TypedArraySpec(kind: kind, instance_type: cell.InstanceUint32Array, elements_kind: elements.KindTypedFirst +% 6, elem_size: 4, elem_shift: 2, is_bigint: false, ctor_intrinsic: realm.IntrinsicId.Uint32Array, proto_intrinsic: realm.IntrinsicId.Uint32ArrayProto, name: "Uint32Array")
        }
        TypedArrayKind.Float16 {
            TypedArraySpec(kind: kind, instance_type: cell.InstanceFloat16Array, elements_kind: elements.KindTypedFirst +% 7, elem_size: 2, elem_shift: 1, is_bigint: false, ctor_intrinsic: realm.IntrinsicId.Float16Array, proto_intrinsic: realm.IntrinsicId.Float16ArrayProto, name: "Float16Array")
        }
        TypedArrayKind.Float32 {
            TypedArraySpec(kind: kind, instance_type: cell.InstanceFloat32Array, elements_kind: elements.KindTypedFirst +% 8, elem_size: 4, elem_shift: 2, is_bigint: false, ctor_intrinsic: realm.IntrinsicId.Float32Array, proto_intrinsic: realm.IntrinsicId.Float32ArrayProto, name: "Float32Array")
        }
        TypedArrayKind.Float64 {
            TypedArraySpec(kind: kind, instance_type: cell.InstanceFloat64Array, elements_kind: elements.KindTypedFirst +% 9, elem_size: 8, elem_shift: 3, is_bigint: false, ctor_intrinsic: realm.IntrinsicId.Float64Array, proto_intrinsic: realm.IntrinsicId.Float64ArrayProto, name: "Float64Array")
        }
        TypedArrayKind.BigInt64 {
            TypedArraySpec(kind: kind, instance_type: cell.InstanceBigInt64Array, elements_kind: elements.KindTypedFirst +% 10, elem_size: 8, elem_shift: 3, is_bigint: true, ctor_intrinsic: realm.IntrinsicId.BigInt64Array, proto_intrinsic: realm.IntrinsicId.BigInt64ArrayProto, name: "BigInt64Array")
        }
        TypedArrayKind.BigUint64 {
            TypedArraySpec(kind: kind, instance_type: cell.InstanceBigUint64Array, elements_kind: elements.KindTypedFirst +% 11, elem_size: 8, elem_shift: 3, is_bigint: true, ctor_intrinsic: realm.IntrinsicId.BigUint64Array, proto_intrinsic: realm.IntrinsicId.BigUint64ArrayProto, name: "BigUint64Array")
        }
    }
}

/// Maps `instance_type` (`cell.InstanceInt8Array..InstanceBigUint64Array`) to `TypedArrayKind`, or `none`.
export KindFromInstanceType(inst: u16): ?TypedArrayKind {
    if !cell.IsTypedArrayType(inst) {
        return none
    }
    off := inst -% cell.InstanceInt8Array
    return match off {
        0 { some(TypedArrayKind.Int8) }
        1 { some(TypedArrayKind.Uint8) }
        2 { some(TypedArrayKind.Uint8Clamped) }
        3 { some(TypedArrayKind.Int16) }
        4 { some(TypedArrayKind.Uint16) }
        5 { some(TypedArrayKind.Int32) }
        6 { some(TypedArrayKind.Uint32) }
        7 { some(TypedArrayKind.Float16) }
        8 { some(TypedArrayKind.Float32) }
        9 { some(TypedArrayKind.Float64) }
        10 { some(TypedArrayKind.BigInt64) }
        11 { some(TypedArrayKind.BigUint64) }
        _ { none }
    }
}

/// Returns the `TypedArrayKind` of `v` when `v` is a TypedArray object, else `none`.
export TypedArrayKindOf(env: &runtime.Env, v: word.Value): ?TypedArrayKind {
    if !word.IsObject(v) {
        return none
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    return KindFromInstanceType(env.ss.GetShape(sid).instance_type)
}

/// Returns `true` when `v` is a TypedArray object.
export IsTypedArrayObj(env: &runtime.Env, v: word.Value): bool {
    return TypedArrayKindOf(env, v).IsSome()
}

/// Checks `RequireInternalSlot(v, [[TypedArrayName]])`, returning `(idx, kind)` or `none` with TypeError pending.
export RequireTypedArray(env: mut runtime.Env, v: word.Value, msg: str): ?(idx: u32, kind: TypedArrayKind) {
    k := TypedArrayKindOf(&*env, v) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    return some((idx: word.RefIndex(v), kind: k))
}

/// Reads `[[ViewedArrayBuffer]]` from TypedArray cell `ta_idx`.
export TypedArrayBufferOf(env: &runtime.Env, ta_idx: u32): word.Value {
    return env.s.bt.CellLoadValue(env.s.c, ta_idx, TypedArrayCellBytes, OffTaBuffer)
}

/// Reads `[[ByteOffset]]` from TypedArray cell `ta_idx`.
export TypedArrayByteOffsetOf(env: &runtime.Env, ta_idx: u32): u64 {
    return env.s.bt.CellLoadValue(env.s.c, ta_idx, TypedArrayCellBytes, OffTaByteOffset)
}

/// Reads `[[ByteLength]]` (`AutoLength` when AUTO) from TypedArray cell `ta_idx`.
export TypedArrayRawByteLengthOf(env: &runtime.Env, ta_idx: u32): u64 {
    return env.s.bt.CellLoadValue(env.s.c, ta_idx, TypedArrayCellBytes, OffTaByteLength)
}

/// Reads `[[ArrayLength]]` (`AutoLength` when AUTO) from TypedArray cell `ta_idx`.
export TypedArrayRawArrayLengthOf(env: &runtime.Env, ta_idx: u32): u64 {
    return env.s.bt.CellLoadValue(env.s.c, ta_idx, TypedArrayCellBytes, OffTaArrayLength)
}

/// Witness record caching a TypedArray's underlying buffer byte length (ECMA-262 10.4.5.10).
export struct TypedArrayWitness {
    export ta_idx: u32
    export buf_idx: u32
    export kind: TypedArrayKind
    export byte_offset: u64
    export raw_byte_len: u64
    export raw_array_len: u64
    export cached_buf_len: u64
    export detached: bool
}

// ECMA-262 10.4.5.10 MakeTypedArrayWithBufferWitnessRecord (sec-maketypedarraywithbufferwitnessrecord)
/// Captures a `TypedArrayWitness` snapshot of `ta_idx` against its underlying buffer's current length.
export MakeTypedArrayWithBufferWitnessRecord(env: &runtime.Env, ta_idx: u32, kind: TypedArrayKind): TypedArrayWitness {
    // 1. Let buffer be obj.[[ViewedArrayBuffer]].
    buf_val := TypedArrayBufferOf(env, ta_idx)
    buf_idx := word.RefIndex(buf_val)
    // 2-3. If IsSharedArrayBuffer(buffer), read SeqCst length; else if IsDetachedBuffer, DETACHED; else ArrayBufferByteLength.
    if buffer.IsSharedArrayBufferCell(env, buf_idx) {
        return TypedArrayWitness(
            ta_idx: ta_idx,
            buf_idx: buf_idx,
            kind: kind,
            byte_offset: TypedArrayByteOffsetOf(env, ta_idx),
            raw_byte_len: TypedArrayRawByteLengthOf(env, ta_idx),
            raw_array_len: TypedArrayRawArrayLengthOf(env, ta_idx),
            cached_buf_len: buffer.SharedBufferByteLength(env, buf_idx),
            detached: false,
        )
    }
    meta := buffer.ReadBufferMeta(env, buf_idx)
    detached := buffer.MetaDetached(meta)
    cached_len := if detached { u64(0) } else { buffer.ArrayBufferByteLength(env, buf_idx) }
    // 4. Return the TypedArray With Buffer Witness Record.
    return TypedArrayWitness(
        ta_idx: ta_idx,
        buf_idx: buf_idx,
        kind: kind,
        byte_offset: TypedArrayByteOffsetOf(env, ta_idx),
        raw_byte_len: TypedArrayRawByteLengthOf(env, ta_idx),
        raw_array_len: TypedArrayRawArrayLengthOf(env, ta_idx),
        cached_buf_len: cached_len,
        detached: detached,
    )
}

// ECMA-262 10.4.5.14 IsTypedArrayOutOfBounds (sec-istypedarrayoutofbounds)
/// Returns `true` when the TypedArray witnessed by `w` is detached or out of bounds.
export IsTypedArrayOutOfBounds(w: &TypedArrayWitness): bool {
    // 1-3. If cachedBufferByteLength is DETACHED, return true.
    if w.detached {
        return true
    }
    // 4. Let byteOffsetStart be O.[[ByteOffset]].
    if w.byte_offset > w.cached_buf_len {
        return true
    }
    // 5. If O.[[ArrayLength]] is AUTO, then byteOffsetEnd is empty -> only byteOffsetStart > bufferByteLength fails.
    if w.raw_array_len == AutoLength {
        return false
    }
    // 6. Else, byteOffsetEnd = byteOffsetStart + O.[[ByteLength]].
    return w.raw_byte_len > (w.cached_buf_len -% w.byte_offset)
}

// ECMA-262 10.4.5.13 TypedArrayLength (sec-typedarraylength)
/// Returns the element count of the in-bounds TypedArray witnessed by `w`.
export TypedArrayLength(w: &TypedArrayWitness): u64 {
    // 1-3. Assert: !IsTypedArrayOutOfBounds(taRecord) is false. If [[ArrayLength]] is not AUTO, return it.
    if w.raw_array_len != AutoLength {
        return w.raw_array_len
    }
    // 4-8. Return floor((cachedBufferByteLength - byteOffset) / elementSize).
    spec := SpecOf(w.kind)
    return (w.cached_buf_len -% w.byte_offset) >> spec.elem_shift
}

// ECMA-262 10.4.5.12 TypedArrayByteLength (sec-typedarraybytelength)
/// Returns the effective byte length of the in-bounds TypedArray witnessed by `w`.
export TypedArrayByteLength(w: &TypedArrayWitness): u64 {
    // 1. If IsTypedArrayOutOfBounds(taRecord) is true, return 0.
    if IsTypedArrayOutOfBounds(w) {
        return 0
    }
    // 2-3. Let length be TypedArrayLength(taRecord). If length = 0, return 0.
    // 4-6. If [[ByteLength]] is not AUTO, return it; else length * elementSize.
    if w.raw_byte_len != AutoLength {
        return w.raw_byte_len
    }
    spec := SpecOf(w.kind)
    return TypedArrayLength(w) << spec.elem_shift
}

// ECMA-262 10.4.5.15 IsTypedArrayFixedLength (sec-istypedarrayfixedlength)
/// Returns `true` when the TypedArray witnessed by `w` has fixed length (not `AUTO` and fixed-length buffer).
export IsTypedArrayFixedLength(env: &runtime.Env, w: &TypedArrayWitness): bool {
    // 1. If O.[[ArrayLength]] is AUTO, return false.
    if w.raw_array_len == AutoLength {
        return false
    }
    // 2. Return IsFixedLengthAnyBuffer(O.[[ViewedArrayBuffer]]).
    return buffer.IsFixedLengthAnyBuffer(env, w.buf_idx)
}

// ECMA-262 23.2.4.4 ValidateTypedArray (sec-validatetypedarray)
/// Validates `v` is a non-detached, in-bounds TypedArray, returning its witness record or `none` with TypeError pending.
export ValidateTypedArray(env: mut runtime.Env, v: word.Value, msg: str): ?TypedArrayWitness {
    // 1. Perform ? RequireInternalSlot(O, [[TypedArrayName]]).
    info := RequireTypedArray(env, v, msg) else {
        return none
    }
    // 2-4. MakeTypedArrayWithBufferWitnessRecord and check IsTypedArrayOutOfBounds.
    w := MakeTypedArrayWithBufferWitnessRecord(&*env, info.idx, info.kind)
    if IsTypedArrayOutOfBounds(&w) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "TypedArray is detached or out of bounds")
        return none
    }
    return some(w)
}

/// Reloads a `TypedArrayWitness` for an already-validated TypedArray stored in `t[ta_slot]`, returning `none` with
/// TypeError if detached/OOB.
export RevalidateTypedArray(env: mut runtime.Env, t: &runtime.Temps, ta_slot: u64, msg: str): ?TypedArrayWitness {
    return ValidateTypedArray(env, t.Load(&*env.vs, ta_slot), msg)
}
