// Why: TypedArray constructors allocate backing buffers and initialize views from lengths, TypedArrays, ArrayBuffers, or iterables.
//
// What: TypedArrayConstructor, TypedArraySpeciesGetter, AllocTypedArrayCell, AllocateTypedArray*, InitializeTypedArray*, all 12 concrete *ArrayConstructor entrypoints, TypedArrayCreate*, TypedArrayFrom, and TypedArrayOf.
//
// How: Dispatches all 12 concrete constructors through a shared helper parameterized by TypedArrayKind and roots cells/buffers across iterable and element conversions.

import builtins.array
import builtins.buffer
import oct_heap.word
import oct_object.closure
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime

// ECMA-262 23.2.1.1 %TypedArray% (sec-%typedarray%)
/// `%TypedArray%` abstract constructor: always throws a `TypeError`.
export TypedArrayConstructor(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    // 1. Throw a TypeError exception.
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Abstract class TypedArray not directly constructable")
}

// ECMA-262 23.2.2.4 get %TypedArray% [ %Symbol.species% ] (sec-get-%typedarray%-%symbol.species%)
/// The getter of `%TypedArray%[Symbol.species]`: returns `this`.
export TypedArraySpeciesGetter(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Return the this value.
    return runtime.ThisArg(&*env, fp)
}

/// Allocates an uninitialized TypedArray cell of `kind` with prototype in `t[proto_slot]` into `t[out_slot]`.
export AllocTypedArrayCell(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    proto_slot: u64,
    kind: TypedArrayKind,
): bool {
    spec := SpecOf(kind)
    proto := t.Load(&*env.vs, proto_slot)
    var key := realm.EncodeIntrinsicProto(spec.proto_intrinsic)
    var owner: u32 = 0
    if word.IsObject(proto) && proto != env.realm.GetIntrinsic(spec.proto_intrinsic) {
        var h := runtime.HeapOf(mut *env.s)
        info := runtime.PrototypeKey(mut h, env.ss, word.RefIndex(t.Load(&*env.vs, proto_slot))) else {
            _ = runtime.InternalIn(env)
            return false
        }
        key = info.key
        if info.private {
            owner = env.realm.AgentId()
        }
    }
    sid := env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(spec.instance_type, key, 0, 4, env.realm.Subspace(), owner)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, spec.elements_kind, closure.NoSlots[..]) else {
        _ = runtime.InternalIn(env)
        return false
    }
    if !h.InitValue(o.idx, o.size, OffTaBuffer, word.Undefined) || !h.StoreRaw64(o.idx, o.size, OffTaByteOffset, 0) || !h.StoreRaw64(o.idx, o.size, OffTaByteLength, 0) || !h.StoreRaw64(o.idx, o.size, OffTaArrayLength, 0) {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, out_slot, word.EncodeObjectUnchecked(o.idx))
    return true
}

/// Writes `[[ViewedArrayBuffer]]`, `[[ByteOffset]]`, `[[ByteLength]]`, and `[[ArrayLength]]` on `t[ta_slot]`.
InitTypedArraySlots(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ta_slot: u64,
    buf_slot: u64,
    byte_offset: u64,
    byte_len: u64,
    arr_len: u64,
): bool {
    ta_idx := word.RefIndex(t.Load(&*env.vs, ta_slot))
    if !env.s.bt.CellStoreValue(env.s.c, ta_idx, TypedArrayCellBytes, OffTaByteOffset, byte_offset) || !env.s.bt.CellStoreValue(env.s.c, ta_idx, TypedArrayCellBytes, OffTaByteLength, byte_len) || !env.s.bt.CellStoreValue(env.s.c, ta_idx, TypedArrayCellBytes, OffTaArrayLength, arr_len) {
        return false
    }
    var h := runtime.HeapOf(mut *env.s)
    return h.StoreValue(word.RefIndex(t.Load(&*env.vs, ta_slot)), TypedArrayCellBytes, OffTaBuffer, t.Load(&*env.vs, buf_slot))
}

// ECMA-262 23.2.5.1.5 AllocateTypedArrayBuffer (sec-allocatetypedarraybuffer)
/// Allocates an ArrayBuffer of `element_len << spec.elem_shift` bytes and attaches it to `t[ta_slot]`.
/// Uses `t[buf_slot]`, `t[tmp1_slot]`, and `t[tmp2_slot]` as GC roots.
export AllocateTypedArrayBuffer(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ta_slot: u64,
    buf_slot: u64,
    tmp1_slot: u64,
    tmp2_slot: u64,
    kind: TypedArrayKind,
    element_len: u64,
): word.Value {
    spec := SpecOf(kind)
    // 1-2. Let byteLength be elementSize * length (bounded by MaxBufferBytes).
    if element_len > (buffer.MaxBufferBytes >> spec.elem_shift) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "TypedArray length exceeds maximum supported buffer size")
    }
    byte_len := element_len << spec.elem_shift
    // 3. Let data be ? AllocateArrayBuffer(%ArrayBuffer%, byteLength).
    t.Store(mut *env.vs, tmp1_slot, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    ab := buffer.AllocateArrayBuffer(env, t, tmp1_slot, buf_slot, tmp2_slot, byte_len, false, 0)
    if word.IsSentinel(ab) {
        return ab
    }
    // 4-7. Set [[ViewedArrayBuffer]], [[ByteOffset]], [[ByteLength]], [[ArrayLength]].
    if !InitTypedArraySlots(env, t, ta_slot, buf_slot, 0, byte_len, element_len) {
        return runtime.InternalIn(env)
    }
    // 8. Return O.
    return t.Load(&*env.vs, ta_slot)
}

// ECMA-262 23.2.5.1.1 AllocateTypedArray (sec-allocatetypedarray)
/// Allocates a TypedArray of `kind` via `NewTarget` in `t[nt_slot]`, with optional `length`.
export AllocateTypedArray(
    env: mut runtime.Env,
    t: &runtime.Temps,
    nt_slot: u64,
    out_slot: u64,
    proto_slot: u64,
    buf_slot: u64,
    tmp_slot: u64,
    kind: TypedArrayKind,
    length: ?u64,
): word.Value {
    spec := SpecOf(kind)
    // 1. Let proto be ? GetPrototypeFromConstructor(newTarget, defaultProto).
    proto := buffer.GetProtoFromConstructor(env, t.Load(&*env.vs, nt_slot), spec.ctor_intrinsic)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, proto_slot, proto)
    // 2-5. Create TypedArray cell.
    if !AllocTypedArrayCell(env, t, out_slot, proto_slot, kind) {
        return word.Exc
    }
    // 6-7. If length is present, AllocateTypedArrayBuffer.
    if len := length {
        return AllocateTypedArrayBuffer(env, t, out_slot, buf_slot, proto_slot, tmp_slot, kind, len)
    }
    return t.Load(&*env.vs, out_slot)
}

// ECMA-262 23.2.5.1.2 InitializeTypedArrayFromTypedArray (sec-initializetypedarrayfromtypedarray)
/// Copies elements of `t[src_slot]` (`src_kind`) into newly allocated `t[out_slot]` (`dst_kind`).
export InitializeTypedArrayFromTypedArray(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    src_slot: u64,
    buf_slot: u64,
    tmp1_slot: u64,
    tmp2_slot: u64,
    dst_kind: TypedArrayKind,
    src_kind: TypedArrayKind,
): word.Value {
    // 1-4. Let srcRecord be MakeTypedArrayWithBufferWitnessRecord(srcArray, seq-cst); if OOB, throw TypeError.
    src_w0 := ValidateTypedArray(env, t.Load(&*env.vs, src_slot), "Source TypedArray is detached or out of bounds") else {
        return word.Exc
    }
    // 5. Let elementLength be TypedArrayLength(srcRecord).
    elem_len := TypedArrayLength(&src_w0)
    // 16.d. Check ContentType compatibility (Number vs BigInt) before allocating buffer if different types.
    dst_spec := SpecOf(dst_kind)
    src_spec := SpecOf(src_kind)
    if dst_spec.is_bigint != src_spec.is_bigint {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot mix BigInt and other types in TypedArray conversion")
    }
    // Allocate backing buffer for `O`.
    alloc_res := AllocateTypedArrayBuffer(env, t, out_slot, buf_slot, tmp1_slot, tmp2_slot, dst_kind, elem_len)
    if word.IsSentinel(alloc_res) {
        return alloc_res
    }
    if elem_len == 0 {
        return t.Load(&*env.vs, out_slot)
    }
    // Reload both TypedArrays after allocation.
    src_w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, src_slot)), src_kind)
    dst_w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, out_slot)), dst_kind)
    // 15. Same TypedArray kind: element-width copy (routes shared buffers via `shared_mem.Copy*` / element stubs).
    if dst_kind == src_kind {
        cp := CopyTypedElements(&*env, dst_w.buf_idx, dst_w.byte_offset, src_w.buf_idx, src_w.byte_offset, elem_len, dst_spec.elem_shift)
        if word.IsSentinel(cp) {
            return cp
        }
        return t.Load(&*env.vs, out_slot)
    }
    src_sr := OpenStoreRef(&*env, src_w.buf_idx) else {
        return runtime.InternalIn(env)
    }
    dst_sr := OpenStoreRef(&*env, dst_w.buf_idx) else {
        return runtime.InternalIn(env)
    }
    // 16. Cross-type element conversion with periodic termination polling (no JS allocation per element).
    for k in 0..elem_len {
        if (k & PollMask) == PollMask && runtime.TermPending(&*env) {
            return word.Term
        }
        src_pos := src_w.byte_offset +% (k << src_spec.elem_shift)
        dst_pos := dst_w.byte_offset +% (k << dst_spec.elem_shift)
        if dst_spec.is_bigint {
            raw64 := StoreReadU64(&*env, &src_sr, src_pos)
            if !StoreWriteU64(&*env, &dst_sr, dst_pos, raw64) {
                return runtime.InternalIn(env)
            }
        } else {
            num := ReadNumberElementFromStore(&*env, &src_sr, src_pos, src_kind)
            if !WriteTypedElementToStore(&*env, &dst_sr, dst_pos, dst_kind, num, 0) {
                return runtime.InternalIn(env)
            }
        }
    }
    return t.Load(&*env.vs, out_slot)
}

// ECMA-262 23.2.5.1.3 InitializeTypedArrayFromArrayBuffer (sec-initializetypedarrayfromarraybuffer)
/// Initializes `t[out_slot]` (`kind`) over ArrayBuffer `t[buf_slot]` with `byteOffset` and `length` arguments.
export InitializeTypedArrayFromArrayBuffer(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    buf_slot: u64,
    len_slot: u64,
    kind: TypedArrayKind,
    offset_arg: word.Value,
    len_arg: word.Value,
): word.Value {
    spec := SpecOf(kind)
    // Root len_arg in len_slot across offset ToIndex conversion.
    t.Store(mut *env.vs, len_slot, len_arg)
    // 2. Let offset be ? ToIndex(byteOffset).
    offset := buffer.ToIndexU64(env, offset_arg) else {
        return word.Exc
    }
    // 3. If offset modulo elementSize != 0, throw a RangeError exception.
    if (offset & (spec.elem_size -% 1)) != 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Start offset of TypedArray must be a multiple of element size")
    }
    // 4-5. Convert length if defined.
    var new_len: u64 = 0
    if !word.IsUndefined(t.Load(&*env.vs, len_slot)) {
        new_len = buffer.ToIndexU64(env, t.Load(&*env.vs, len_slot)) else {
            return word.Exc
        }
    }
    has_len := !word.IsUndefined(t.Load(&*env.vs, len_slot))
    // 6-7. Re-load buffer after ToIndex; if IsDetachedBuffer(buffer), throw TypeError.
    buf_idx := word.RefIndex(t.Load(&*env.vs, buf_slot))
    buf_is_fixed := buffer.IsFixedLengthAnyBuffer(&*env, buf_idx)
    if buffer.IsAnyBufferDetached(&*env, buf_idx) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot construct TypedArray over a detached ArrayBuffer")
    }
    // 8. Let bufferByteLength be ArrayBufferByteLength(buffer).
    buf_byte_len := buffer.AnyBufferByteLength(&*env, buf_idx)
    var byte_len: u64 = 0
    var arr_len: u64 = 0
    if !has_len && !buf_is_fixed {
        // 9. Resizable/growable buffer with length undefined -> AUTO length-tracking view.
        if offset > buf_byte_len {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "TypedArray byteOffset is outside the bounds of the buffer")
        }
        byte_len = AutoLength
        arr_len = AutoLength
    } else if !has_len {
        // 10.a. Fixed-length buffer with length undefined.
        if (buf_byte_len & (spec.elem_size -% 1)) != 0 {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ArrayBuffer byteLength must be a multiple of TypedArray element size")
        }
        if offset > buf_byte_len {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "TypedArray byteOffset is outside the bounds of the buffer")
        }
        byte_len = buf_byte_len -% offset
        arr_len = byte_len >> spec.elem_shift
    } else {
        // 10.b. Explicit element length.
        max_bytes := if buffer.IsSharedArrayBufferCell(&*env, buf_idx) { u64(4_294_967_296) } else { buffer.MaxBufferBytes }
        if new_len > (max_bytes >> spec.elem_shift) {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "TypedArray length exceeds maximum supported buffer size")
        }
        byte_len = new_len << spec.elem_shift
        if offset > buf_byte_len || byte_len > (buf_byte_len -% offset) {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "TypedArray length exceeds ArrayBuffer bounds")
        }
        arr_len = new_len
    }
    // 11-15. Store slots on O and return O.
    if !InitTypedArraySlots(env, t, out_slot, buf_slot, offset, byte_len, arr_len) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, out_slot)
}

// ECMA-262 23.2.5.1.4 InitializeTypedArrayFromElements (sec-initializetypedarrayfromelements)
/// Populates `t[out_slot]` (`kind`) from list Array `t[list_slot]` (or array-like when `is_list == false`).
export InitializeTypedArrayFromElements(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    src_slot: u64,
    buf_slot: u64,
    tmp1_slot: u64,
    tmp2_slot: u64,
    kind: TypedArrayKind,
    is_list: bool,
): word.Value {
    var len: u64 = 0
    if is_list {
        len = u64(array.ArrayLen(env, word.RefIndex(t.Load(&*env.vs, src_slot))))
    } else {
        len = array.LengthOf(env, t.Load(&*env.vs, src_slot)) else {
            return word.Exc
        }
    }
    if word.IsSentinel(AllocateTypedArrayBuffer(env, t, out_slot, buf_slot, tmp1_slot, tmp2_slot, kind, len)) {
        return word.Exc
    }
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        kv := array.GetIndex(env, t.Load(&*env.vs, src_slot), k)
        if word.IsSentinel(kv) {
            return kv
        }
        if !TypedArraySetElement(env, t, out_slot, k, kv) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, out_slot)
}

/// Temporaries for concrete TypedArray constructors:
/// 0=NewTarget, 1=out, 2=proto/tmp1, 3=buf/src, 4=iter/tmp2, 5=next/list, 6=val, 7=scratch.
const CtorNt: u64 = 0
const CtorOut: u64 = 1
const CtorProto: u64 = 2
const CtorSrc: u64 = 3
const CtorIter: u64 = 4
const CtorNext: u64 = 5
const CtorVal: u64 = 6
const CtorScratch: u64 = 7
const CtorCells: u64 = 8

// ECMA-262 23.2.5.1 _TypedArray_ (sec-typedarray)
/// Shared implementation of all 12 `%TypedArray%` subclass constructors for `kind`.
TypedArrayCtorBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps, kind: TypedArrayKind, argc: u32): word.Value {
    // 1. If NewTarget is undefined, throw a TypeError exception.
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "TypedArray constructor requires 'new'")
    }
    t.Store(mut *env.vs, CtorNt, nt)
    // 3-4. If numberOfArgs = 0, return ? AllocateTypedArray(constructorName, NewTarget, defaultProto, 0).
    if argc == 0 {
        return AllocateTypedArray(env, t, CtorNt, CtorOut, CtorProto, CtorSrc, CtorIter, kind, some(0))
    }
    first := runtime.Arg(&*env, fp, 0)
    // 6. If firstArgument is not an Object: let elementLength be ? ToIndex(firstArgument).
    if !word.IsObject(first) {
        elem_len := buffer.ToIndexU64(env, first) else {
            return word.Exc
        }
        return AllocateTypedArray(env, t, CtorNt, CtorOut, CtorProto, CtorSrc, CtorIter, kind, some(elem_len))
    }
    // 5.b. Let O be ? AllocateTypedArray(constructorName, NewTarget, defaultProto).
    if word.IsSentinel(AllocateTypedArray(env, t, CtorNt, CtorOut, CtorProto, CtorSrc, CtorIter, kind, none)) {
        return word.Exc
    }
    t.Store(mut *env.vs, CtorSrc, runtime.Arg(&*env, fp, 0))
    src_val := t.Load(&*env.vs, CtorSrc)
    // 5.c. If firstArgument has [[TypedArrayName]]:
    if src_kind := TypedArrayKindOf(&*env, src_val) {
        return InitializeTypedArrayFromTypedArray(env, t, CtorOut, CtorSrc, CtorIter, CtorProto, CtorNext, kind, src_kind)
    }
    // 5.d. If firstArgument has [[ArrayBufferData]]:
    if buffer.IsAnyBufferObj(&*env, src_val) {
        return InitializeTypedArrayFromArrayBuffer(env, t, CtorOut, CtorSrc, CtorScratch, kind, runtime.Arg(&*env, fp, 1), runtime.Arg(&*env, fp, 2))
    }
    // 5.e. Otherwise, check @@iterator then fall back to ArrayLike.
    if sym_iter := SymbolIteratorIndex(env) {
        method := GetMethodSymbol(env, t, CtorSrc, sym_iter, CtorScratch)
        if word.IsSentinel(method) {
            return method
        }
        if !word.IsUndefined(method) {
            t.Store(mut *env.vs, CtorScratch, method)
            if !GetIteratorFromMethod(env, t, CtorSrc, CtorScratch, CtorIter, CtorNext) {
                return word.Exc
            }
            drained := IteratorToListArray(env, t, CtorIter, CtorNext, CtorSrc, CtorVal, CtorScratch)
            if word.IsSentinel(drained) {
                return drained
            }
            return InitializeTypedArrayFromElements(env, t, CtorOut, CtorSrc, CtorIter, CtorProto, CtorNext, kind, true)
        }
    }
    return InitializeTypedArrayFromElements(env, t, CtorOut, CtorSrc, CtorIter, CtorProto, CtorNext, kind, false)
}

RunTypedArrayCtor(env: mut runtime.Env, fp: u64, kind: TypedArrayKind): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    t := runtime.Reserve(env, fp, 3, CtorCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return TypedArrayCtorBody(env, fp, &t, kind, argc)
}

/// The native of `new Int8Array(...)`.
export Int8ArrayConstructor(env: mut runtime.Env, fp: u64): word.Value { return RunTypedArrayCtor(env, fp, TypedArrayKind.Int8) }
/// The native of `new Uint8Array(...)`.
export Uint8ArrayConstructor(env: mut runtime.Env, fp: u64): word.Value { return RunTypedArrayCtor(env, fp, TypedArrayKind.Uint8) }
/// The native of `new Uint8ClampedArray(...)`.
export Uint8ClampedArrayConstructor(env: mut runtime.Env, fp: u64): word.Value { return RunTypedArrayCtor(env, fp, TypedArrayKind.Uint8Clamped) }
/// The native of `new Int16Array(...)`.
export Int16ArrayConstructor(env: mut runtime.Env, fp: u64): word.Value { return RunTypedArrayCtor(env, fp, TypedArrayKind.Int16) }
/// The native of `new Uint16Array(...)`.
export Uint16ArrayConstructor(env: mut runtime.Env, fp: u64): word.Value { return RunTypedArrayCtor(env, fp, TypedArrayKind.Uint16) }
/// The native of `new Int32Array(...)`.
export Int32ArrayConstructor(env: mut runtime.Env, fp: u64): word.Value { return RunTypedArrayCtor(env, fp, TypedArrayKind.Int32) }
/// The native of `new Uint32Array(...)`.
export Uint32ArrayConstructor(env: mut runtime.Env, fp: u64): word.Value { return RunTypedArrayCtor(env, fp, TypedArrayKind.Uint32) }
/// The native of `new Float16Array(...)`.
export Float16ArrayConstructor(env: mut runtime.Env, fp: u64): word.Value { return RunTypedArrayCtor(env, fp, TypedArrayKind.Float16) }
/// The native of `new Float32Array(...)`.
export Float32ArrayConstructor(env: mut runtime.Env, fp: u64): word.Value { return RunTypedArrayCtor(env, fp, TypedArrayKind.Float32) }
/// The native of `new Float64Array(...)`.
export Float64ArrayConstructor(env: mut runtime.Env, fp: u64): word.Value { return RunTypedArrayCtor(env, fp, TypedArrayKind.Float64) }
/// The native of `new BigInt64Array(...)`.
export BigInt64ArrayConstructor(env: mut runtime.Env, fp: u64): word.Value { return RunTypedArrayCtor(env, fp, TypedArrayKind.BigInt64) }
/// The native of `new BigUint64Array(...)`.
export BigUint64ArrayConstructor(env: mut runtime.Env, fp: u64): word.Value { return RunTypedArrayCtor(env, fp, TypedArrayKind.BigUint64) }

// ECMA-262 23.2.4.1 TypedArrayCreateFromConstructor (sec-typedarraycreatefromconstructor)
/// Constructs a TypedArray via `t[ctor_slot]` with `args` and validates it (checking length >= `args[0]` when single Number arg).
export TypedArrayCreateFromConstructor(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ctor_slot: u64,
    out_slot: u64,
    args: []word.Value,
): word.Value {
    // 1. Let newTypedArray be ? Construct(constructor, argumentList).
    ctor := t.Load(&*env.vs, ctor_slot)
    nt := runtime.Construct(env, ctor, args, ctor)
    if word.IsSentinel(nt) {
        return nt
    }
    t.Store(mut *env.vs, out_slot, nt)
    // 2. Let taRecord be ? ValidateTypedArray(newTypedArray, seq-cst).
    w := ValidateTypedArray(env, t.Load(&*env.vs, out_slot), "TypedArray constructor did not return a valid TypedArray") else {
        return word.Exc
    }
    // 3. If argumentList has a single element that is a Number, verify length >= element.
    if args.Len() == 1 && word.IsNumber(args[0]) {
        need := value.NumberValue(args[0])
        if Cast[f64](TypedArrayLength(&w)) < need {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Derived TypedArray constructor created an array that is too small")
        }
    }
    // 4. Return newTypedArray.
    return t.Load(&*env.vs, out_slot)
}

// ECMA-262 23.2.4.2 TypedArrayCreateSameType (sec-typedarray-create-same-type)
/// Allocates a new TypedArray of the same concrete kind as `exemplar_kind` with length `len`.
export TypedArrayCreateSameType(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    tmp1_slot: u64,
    tmp2_slot: u64,
    tmp3_slot: u64,
    exemplar_kind: TypedArrayKind,
    len: u64,
): word.Value {
    spec := SpecOf(exemplar_kind)
    t.Store(mut *env.vs, tmp1_slot, env.realm.GetIntrinsic(spec.ctor_intrinsic))
    return AllocateTypedArray(env, t, tmp1_slot, out_slot, tmp2_slot, tmp3_slot, tmp1_slot, exemplar_kind, some(len))
}

/// Resolves `SpeciesConstructor(O, defaultCtor)` for TypedArray `t[ta_slot]` into `t[ctor_slot]`.
ResolveTypedArraySpecies(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ta_slot: u64,
    ctor_slot: u64,
    scratch_slot: u64,
    default_kind: TypedArrayKind,
): bool {
    c := runtime.GenericGetNamed(env, t.Load(&*env.vs, ta_slot), env.names.constructor)
    if word.IsSentinel(c) {
        return false
    }
    if word.IsUndefined(c) {
        t.Store(mut *env.vs, ctor_slot, env.realm.GetIntrinsic(SpecOf(default_kind).ctor_intrinsic))
        return true
    }
    if !word.IsObject(c) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "TypedArray constructor property is not an object")
        return false
    }
    t.Store(mut *env.vs, ctor_slot, c)
    if sym_species := SymbolSpeciesIndex(env) {
        sp := GetMethodSymbol(env, t, ctor_slot, sym_species, scratch_slot)
        if word.IsSentinel(sp) {
            return false
        }
        if word.IsUndefined(sp) {
            t.Store(mut *env.vs, ctor_slot, env.realm.GetIntrinsic(SpecOf(default_kind).ctor_intrinsic))
            return true
        }
        // OCT: `@@species` on intrinsic %TypedArray% is an accessor getter returning `this`;
        // GetProperty in GetMethodSymbol already invoked the getter and returned `S`!
        t.Store(mut *env.vs, ctor_slot, sp)
    }
    if !IsConstructor(&*env, t.Load(&*env.vs, ctor_slot)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "TypedArray species is not a constructor")
        return false
    }
    return true
}

// ECMA-262 23.2.4.3 TypedArraySpeciesCreate (typedarray-species-create)
/// Creates a new TypedArray using `SpeciesConstructor(t[ta_slot], defaultCtor)` and validates matching ContentType.
export TypedArraySpeciesCreate(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ta_slot: u64,
    ctor_slot: u64,
    out_slot: u64,
    scratch_slot: u64,
    exemplar_kind: TypedArrayKind,
    args: []word.Value,
): word.Value {
    // Fast path: if `constructor` is the intrinsic constructor, skip JS Construct when creating by length.
    if !ResolveTypedArraySpecies(env, t, ta_slot, ctor_slot, scratch_slot, exemplar_kind) {
        return word.Exc
    }
    res := TypedArrayCreateFromConstructor(env, t, ctor_slot, out_slot, args)
    if word.IsSentinel(res) {
        return res
    }
    res_kind := TypedArrayKindOf(&*env, t.Load(&*env.vs, out_slot)) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Species constructor did not return a TypedArray")
    }
    if SpecOf(res_kind).is_bigint != SpecOf(exemplar_kind).is_bigint {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Derived TypedArray content type mismatch")
    }
    return t.Load(&*env.vs, out_slot)
}

// ---- %TypedArray%.from and %TypedArray%.of ----

const FromCtor: u64 = 0
const FromSrc: u64 = 1
const FromOut: u64 = 2
const FromIter: u64 = 3
const FromNext: u64 = 4
const FromList: u64 = 5
const FromVal: u64 = 6
const FromScratch: u64 = 7
const FromCells: u64 = 8

IsFromTypedArray(env: &runtime.Env, t: &runtime.Temps, slot: u64): bool {
    return IsTypedArrayObj(env, t.Load(&*env.vs, slot))
}

FromIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let C be the this value. 2. If IsConstructor(C) is false, throw TypeError.
    if !IsConstructor(&*env, runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "%TypedArray%.from requires a constructor")
    }
    t.Store(mut *env.vs, FromCtor, runtime.ThisArg(&*env, fp))
    // 3-4. Check mapfn.
    mapfn := runtime.Arg(&*env, fp, 1)
    mapping := !word.IsUndefined(mapfn)
    if mapping && !IsCallable(&*env, mapfn) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "%TypedArray%.from mapper is not a function")
    }
    t.Store(mut *env.vs, FromSrc, runtime.Arg(&*env, fp, 0))
    // 5-6. Check @@iterator on source.
    if sym_iter := SymbolIteratorIndex(env) {
        method := GetMethodSymbol(env, t, FromSrc, sym_iter, FromScratch)
        if word.IsSentinel(method) {
            return method
        }
        if !word.IsUndefined(method) {
            t.Store(mut *env.vs, FromScratch, method)
            if !GetIteratorFromMethod(env, t, FromSrc, FromScratch, FromIter, FromNext) {
                return word.Exc
            }
            drained := IteratorToListArray(env, t, FromIter, FromNext, FromList, FromVal, FromScratch)
            if word.IsSentinel(drained) {
                return drained
            }
            len := u64(array.ArrayLen(env, word.RefIndex(t.Load(&*env.vs, FromList))))
            args := [LenWord(len)]
            if word.IsSentinel(TypedArrayCreateFromConstructor(env, t, FromCtor, FromOut, args[..])) {
                return word.Exc
            }
            for k in 0..len {
                p := Poll(env, k)
                if word.IsSentinel(p) {
                    return p
                }
                t.Store(mut *env.vs, FromVal, array.GetIndex(env, t.Load(&*env.vs, FromList), k))
                if word.IsSentinel(t.Load(&*env.vs, FromVal)) {
                    return t.Load(&*env.vs, FromVal)
                }
                if mapping {
                    m_args := [t.Load(&*env.vs, FromVal), LenWord(k)]
                    t.Store(mut *env.vs, FromVal, runtime.Call(env, runtime.Arg(&*env, fp, 1), runtime.Arg(&*env, fp, 2), m_args[..]))
                    if word.IsSentinel(t.Load(&*env.vs, FromVal)) {
                        return t.Load(&*env.vs, FromVal)
                    }
                }
                if !TypedArraySetElement(env, t, FromOut, k, t.Load(&*env.vs, FromVal)) {
                    return word.Exc
                }
            }
            return t.Load(&*env.vs, FromOut)
        }
    }
    // 7-13. Array-like path (and direct TypedArray support if @@iterator is not wired).
    src_obj := runtime.ToObject(env, t.Load(&*env.vs, FromSrc))
    if word.IsSentinel(src_obj) {
        return src_obj
    }
    t.Store(mut *env.vs, FromSrc, src_obj)
    src_is_ta := IsFromTypedArray(&*env, t, FromSrc)
    var len: u64 = 0
    if src_is_ta {
        sw := RevalidateTypedArray(env, t, FromSrc, "Source TypedArray is detached or out of bounds") else {
            return word.Exc
        }
        len = TypedArrayLength(&sw)
    } else {
        len = array.LengthOf(env, t.Load(&*env.vs, FromSrc)) else {
            return word.Exc
        }
    }
    args := [LenWord(len)]
    if word.IsSentinel(TypedArrayCreateFromConstructor(env, t, FromCtor, FromOut, args[..])) {
        return word.Exc
    }
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        if src_is_ta {
            t.Store(mut *env.vs, FromVal, ReadRootedElement(env, t, FromSrc, k))
        } else {
            t.Store(mut *env.vs, FromVal, array.GetIndex(env, t.Load(&*env.vs, FromSrc), k))
        }
        if word.IsSentinel(t.Load(&*env.vs, FromVal)) {
            return t.Load(&*env.vs, FromVal)
        }
        if mapping {
            m_args := [t.Load(&*env.vs, FromVal), LenWord(k)]
            t.Store(mut *env.vs, FromVal, runtime.Call(env, runtime.Arg(&*env, fp, 1), runtime.Arg(&*env, fp, 2), m_args[..]))
            if word.IsSentinel(t.Load(&*env.vs, FromVal)) {
                return t.Load(&*env.vs, FromVal)
            }
        }
        if !TypedArraySetElement(env, t, FromOut, k, t.Load(&*env.vs, FromVal)) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, FromOut)
}

// ECMA-262 23.2.2.1 %TypedArray%.from (sec-%typedarray%.from)
/// The native of `%TypedArray%.from(source[, mapfn[, thisArg]])`.
export TypedArrayFrom(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, FromCells, FromIn)
}

OfIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, argc: u32): word.Value {
    // 2-3. Let C be the this value. If IsConstructor(C) is false, throw TypeError.
    if !IsConstructor(&*env, runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "%TypedArray%.of requires a constructor")
    }
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    len := u64(argc)
    args := [LenWord(len)]
    // 4. Let newObj be ? TypedArrayCreateFromConstructor(C, « 𝔽(len) »).
    if word.IsSentinel(TypedArrayCreateFromConstructor(env, t, 0, 1, args[..])) {
        return word.Exc
    }
    // 5-6. Set each item into newObj[k].
    for k in 0..argc {
        p := Poll(env, u64(k))
        if word.IsSentinel(p) {
            return p
        }
        if !TypedArraySetElement(env, t, 1, u64(k), runtime.Arg(&*env, fp, k)) {
            return word.Exc
        }
    }
    // 7. Return newObj.
    return t.Load(&*env.vs, 1)
}

// ECMA-262 23.2.2.2 %TypedArray%.of (sec-%typedarray%.of)
/// The native of `%TypedArray%.of(...items)`.
export TypedArrayOf(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return OfIn(env, fp, &t, argc)
}
