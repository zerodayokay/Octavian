// Why: per-type deserialization helpers keep the iterative decoder modular and enforce strict validation on untrusted wire records.
// What: DesReadStringInto, DesReadBigIntInto, DesReadDate, DesReadRegExp, DesReadArrayBuffer, DesReadPublicRef, DesReadSharedArrayBuffer, DesStartView, DesFinishView, DesReadError, DesReadPropertyKey, DesDefineProp, DesReadHostRecord, and DesReadHostTransferred.
// How: decodes each record tag into VM-stack-rooted objects via WireReader bounds checks, throwing DataCloneError on invalid lengths, indices, or cross-cluster refs.

import builtins.bigint
import builtins.buffer
import builtins.date
import builtins.errors
import builtins.object
import builtins.regexp
import builtins.typedarray
import prism_regexp = oct_front.prism.regexp
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.tuning
import oct_object.value
import regex
import runtime
import std.math

DesReadStringInto(env: mut runtime.Env, t: &runtime.Temps, r: mut WireReader, dst_slot: u64): bool {
    info := r.ReadStrBytes() else {
        _ = ThrowDataCloneError(env, "Invalid serialized string")
        return false
    }
    idx := env.s.NewFlat(info.bytes) else err {
        match err {
            string.InvalidWtf8 {
                _ = ThrowDataCloneError(env, "Invalid WTF-8 in serialized string")
            }
            string.StringTooLong {
                _ = ThrowDataCloneError(env, "Serialized string exceeds maximum length")
            }
            _ {
                _ = runtime.InternalIn(env)
            }
        }
        return false
    }
    t.Store(mut *env.vs, dst_slot, word.EncodeStringUnchecked(idx))
    return true
}

DesReadBigIntInto(env: mut runtime.Env, t: &runtime.Temps, r: mut WireReader, dst_slot: u64): bool {
    sign := r.ReadByte() else {
        _ = ThrowDataCloneError(env, "Truncated BigInt sign")
        return false
    }
    if sign > 1 {
        _ = ThrowDataCloneError(env, "Invalid BigInt sign")
        return false
    }
    n := r.ReadLebMax(tuning.BigIntMaxLimbs) else {
        _ = ThrowDataCloneError(env, "Invalid BigInt limb count")
        return false
    }
    if n == 0 && sign != 0 {
        _ = ThrowDataCloneError(env, "Invalid negative zero BigInt")
        return false
    }
    if n > r.RemU64() / 8 {
        _ = ThrowDataCloneError(env, "BigInt limbs exceed stream length")
        return false
    }
    var sc := env.scratch.Sub() else {
        _ = runtime.InternalIn(env)
        return false
    }
    defer sc.Free()
    var limbs := List[u64].New(&sc)
    var i: u64 = 0
    for i < n {
        if Poll(env, i) == word.Term {
            return false
        }
        w := r.ReadU64LE() else {
            _ = ThrowDataCloneError(env, "Truncated BigInt limb")
            return false
        }
        _ = limbs.Push(w) else {
            _ = runtime.InternalIn(env)
            return false
        }
        i = i +% 1
    }
    if n > 0 && limbs.Items()[Cast[int](n -% 1)] == 0 {
        _ = ThrowDataCloneError(env, "Non-canonical trailing zero limb in BigInt")
        return false
    }
    bi := bigint.NewBigIntWord(env, sign == 1, limbs.Items())
    if word.IsSentinel(bi) {
        return false
    }
    t.Store(mut *env.vs, dst_slot, bi)
    return true
}

AllocBigIntWrapper(env: mut runtime.Env, t: &runtime.Temps, bi_slot: u64, out_slot: u64): bool {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceBigIntWrapper, realm.EncodeIntrinsicProto(realm.IntrinsicId.BigIntProto), 0, 1, env.realm.Subspace(), 0)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        _ = runtime.InternalIn(env)
        return false
    }
    if !h.InitValue(o.idx, o.size, object.OffPrimitiveData, t.Load(&*env.vs, bi_slot)) {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, out_slot, word.EncodeObjectUnchecked(o.idx))
    return true
}

DesReadDate(env: mut runtime.Env, t: &runtime.Temps, r: mut WireReader, st: mut DesState): bool {
    tv := r.ReadF64() else {
        _ = ThrowDataCloneError(env, "Truncated Date payload")
        return false
    }
    if !math.IsNan(tv) {
        if !math.IsFinite(tv) || math.Abs(tv) > date.MaxTimeValue || math.RoundToZero(tv) != tv {
            _ = ThrowDataCloneError(env, "Invalid Date time value")
            return false
        }
    }
    clipped := date.TimeClip(tv)
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceDate, realm.EncodeIntrinsicProto(realm.IntrinsicId.DateProto), 4, 1, env.realm.Subspace(), 0)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        _ = runtime.InternalIn(env)
        return false
    }
    if !h.InitValue(o.idx, o.size, cage.ObjectHeaderBytes, value.FromNumber(clipped)) {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, DesTCurVal, word.EncodeObjectUnchecked(o.idx))
    _ = DesRegisterObj(env, t, st, DesTCurVal) else {
        return false
    }
    return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
}

DesReadRegExp(env: mut runtime.Env, t: &runtime.Temps, r: mut WireReader, st: mut DesState): bool {
    var sc := env.scratch.Sub() else {
        _ = runtime.InternalIn(env)
        return false
    }
    defer sc.Free()
    var src_copy := List[u8].New(&sc)
    src_info := r.ReadStrBytes() else {
        _ = ThrowDataCloneError(env, "Invalid RegExp source string")
        return false
    }
    for b in src_info.bytes {
        _ = src_copy.Push(b) else {
            _ = runtime.InternalIn(env)
            return false
        }
    }
    flags_info := r.ReadStrBytes() else {
        _ = ThrowDataCloneError(env, "Invalid RegExp flags string")
        return false
    }
    f_str := str.From(flags_info.bytes) else {
        _ = ThrowDataCloneError(env, "Invalid UTF-8 in RegExp flags")
        return false
    }
    parsed_flags := prism_regexp.ParseFlags(f_str) else err {
        _ = err
        _ = ThrowDataCloneError(env, "Invalid RegExp flags in serialized stream")
        return false
    }
    parsed := prism_regexp.ParseBytesWithFlags(&sc, src_copy.Items(), parsed_flags) else err {
        match err {
            OutOfMemory { _ = runtime.InternalIn(env) }
            _ { _ = ThrowDataCloneError(env, "Invalid RegExp pattern in serialized stream") }
        }
        return false
    }
    _ = regex.CompileBacktrack(&sc, &parsed) else err {
        match err {
            OutOfMemory { _ = runtime.InternalIn(env) }
            _ { _ = ThrowDataCloneError(env, "RegExp too large in serialized stream") }
        }
        return false
    }

    // Materialize source String word and RegExp object.
    src_idx := env.s.NewFlat(src_copy.Items()) else {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, DesTValTmp, word.EncodeStringUnchecked(src_idx))
    re_obj := regexp.RegExpAlloc(env, word.Undefined)
    if word.IsSentinel(re_obj) {
        return false
    }
    t.Store(mut *env.vs, DesTCurVal, re_obj)
    re_ref := regexp.ThisRegExp(env, t.Load(&*env.vs, DesTCurVal)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    mask := regexp.MaskOfFlags(parsed_flags, true)
    if !regexp.SetRegExpSlots(env, re_ref, t, DesTValTmp, mask) {
        _ = runtime.InternalIn(env)
        return false
    }
    _ = DesRegisterObj(env, t, st, DesTCurVal) else {
        return false
    }
    return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
}

DesReadArrayBuffer(env: mut runtime.Env, t: &runtime.Temps, r: mut WireReader, resizable: bool, st: mut DesState): bool {
    byte_len := r.ReadLebMax(buffer.MaxBufferBytes) else {
        _ = ThrowDataCloneError(env, "Invalid ArrayBuffer byteLength")
        return false
    }
    var max_len := byte_len
    if resizable {
        max_len = r.ReadLebMax(buffer.MaxBufferBytes) else {
            _ = ThrowDataCloneError(env, "Invalid ResizableArrayBuffer maxByteLength")
            return false
        }
        if byte_len > max_len {
            _ = ThrowDataCloneError(env, "ArrayBuffer byteLength exceeds maxByteLength")
            return false
        }
    }
    if byte_len > r.RemU64() {
        _ = ThrowDataCloneError(env, "ArrayBuffer bytes exceed stream length")
        return false
    }
    raw := r.ReadSlice(Cast[int](byte_len)) else {
        _ = ThrowDataCloneError(env, "Truncated ArrayBuffer bytes")
        return false
    }
    if !AllocAbWithBytes(env, t, DesTCurVal, byte_len, resizable, max_len, raw) {
        return false
    }
    _ = DesRegisterObj(env, t, st, DesTCurVal) else {
        return false
    }
    return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
}

DesReadPublicRef(env: mut runtime.Env, t: &runtime.Temps, r: mut WireReader, ctx: &SerializeContext, st: mut DesState): bool {
    // TagPublicRef is valid only within one Octavian cluster and never in storage data.
    if st.for_storage || !ctx.allow_public_refs || st.source_oct_cluster_id == 0 || st.source_oct_cluster_id != env.s.c.ClusterId() {
        _ = ThrowDataCloneError(env, "Public reference not allowed across cluster or storage boundary")
        return false
    }
    pub_u64 := r.ReadLebMax(0xFFFF_FFFF) else {
        _ = ThrowDataCloneError(env, "Invalid public cell index")
        return false
    }
    pub_idx := Trunc[u32](pub_u64)
    if !IsValidPublicRefCell(&*env, pub_idx, true, true) {
        _ = ThrowDataCloneError(env, "Public reference names an invalid or non-public cell")
        return false
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, pub_idx, cage.CellHeaderBytes)
    if sid == string.FormFlat || sid == string.FormSlice {
        t.Store(mut *env.vs, DesTCurVal, word.EncodeStringUnchecked(pub_idx))
        return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
    }
    t.Store(mut *env.vs, DesTCurVal, word.EncodeBigIntUnchecked(pub_idx))
    return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
}

DesReadSharedArrayBuffer(
    env: mut runtime.Env,
    t: &runtime.Temps,
    r: mut WireReader,
    growable: bool,
    retained_stores: mut List[u32],
    shared_buffers: []SharedBufferEntry,
    ctx: &SerializeContext,
    st: mut DesState,
): bool {
    // SharedArrayBuffer deserialization requires non-storage, same-cluster, cross-origin-isolated shared memory.
    if st.for_storage || st.shared_refs_released || !ctx.allow_shared {
        _ = ThrowDataCloneError(env, "SharedArrayBuffer cannot be deserialized in this context")
        return false
    }
    if st.source_oct_cluster_id == 0 || st.source_oct_cluster_id != env.s.c.ClusterId() {
        _ = ThrowDataCloneError(env, "SharedArrayBuffer cannot cross Octavian cluster boundary")
        return false
    }
    if !env.realm.SharedMemory() {
        _ = ThrowDataCloneError(env, "SharedArrayBuffer requires shared memory")
        return false
    }
    isolated := if iso := ctx.cross_origin_isolated { iso } else { env.realm.CrossOriginIsolated() }
    if !isolated {
        _ = ThrowDataCloneError(env, "SharedArrayBuffer requires cross-origin isolation")
        return false
    }

    xi := r.ReadLebMax(MaxSafeInt) else {
        _ = ThrowDataCloneError(env, "Invalid SharedArrayBuffer transfer index")
        return false
    }
    var wire_max_len: u64 = 0
    if growable {
        wire_max_len = r.ReadLebMax(MaxSafeInt) else {
            _ = ThrowDataCloneError(env, "Invalid GrowableSharedArrayBuffer maxByteLength")
            return false
        }
    }
    if xi < u64(st.xfer_count) {
        _ = ThrowDataCloneError(env, "Transfer index names a non-shared ArrayBuffer")
        return false
    }
    sb_idx := xi -% u64(st.xfer_count)
    if sb_idx >= Cast[u64](shared_buffers.Len()) {
        _ = ThrowDataCloneError(env, "SharedArrayBuffer transfer index out of range")
        return false
    }
    sb := shared_buffers[Cast[int](sb_idx)]
    if sb.growable != growable {
        _ = ThrowDataCloneError(env, "SharedArrayBuffer growable mismatch")
        return false
    }
    if growable && wire_max_len != sb.max_byte_len {
        _ = ThrowDataCloneError(env, "GrowableSharedArrayBuffer maxByteLength mismatch")
        return false
    }

    receiver_html_key := if tkey := ctx.target_html_cluster_key {
        tkey
    } else if ctx.html_cluster_key != 0 {
        ctx.html_cluster_key
    } else {
        env.realm.HtmlClusterKey()
    }
    if sb.html_cluster_key != receiver_html_key {
        _ = ThrowDataCloneError(env, "SharedArrayBuffer cannot cross HTML agent cluster boundary")
        return false
    }

    store_idx := trusted.StoreIndex(raw: sb.store_index)
    if !env.realm.IsValidLiveSharedStore(store_idx, sb.generation) {
        _ = ThrowDataCloneError(env, "SharedArrayBuffer backing store is stale or invalid")
        return false
    }
    if growable {
        flags := env.realm.SharedStoreFlags(store_idx)
        if (flags & trusted.StoreFlagResizable) == 0 || env.realm.SharedStoreMaxByteLength(store_idx) != wire_max_len {
            _ = ThrowDataCloneError(env, "GrowableSharedArrayBuffer store metadata mismatch")
            return false
        }
    }

    if !env.realm.RetainSharedStore(store_idx) {
        _ = ThrowDataCloneError(env, "Failed to retain SharedArrayBuffer backing store")
        return false
    }
    _ = retained_stores.Push(store_idx.raw) else {
        _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, store_idx)
        _ = runtime.InternalIn(env)
        return false
    }

    t.Store(mut *env.vs, DesTScratch, word.Undefined)
    if !buffer.AllocWithProto(env, t, DesTCurVal, DesTScratch, cell.InstanceSharedArrayBuffer, 1, realm.IntrinsicId.SharedArrayBufferProto) {
        return false
    }
    if !buffer.WriteSharedBufferStoreIdx(&*env, word.RefIndex(t.Load(&*env.vs, DesTCurVal)), store_idx) {
        _ = runtime.InternalIn(env)
        return false
    }
    _ = DesRegisterObj(env, t, st, DesTCurVal) else {
        return false
    }
    return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
}

AllocAbWithBytes(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    byte_len: u64,
    resizable: bool,
    max_len: u64,
    raw: []u8,
): bool {
    t.Store(mut *env.vs, DesTScratch, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    ab := buffer.AllocateArrayBuffer(env, t, DesTScratch, out_slot, DesTValTmp2, byte_len, resizable, max_len)
    if word.IsSentinel(ab) {
        return false
    }
    if byte_len > 0 {
        buf_idx := word.RefIndex(t.Load(&*env.vs, out_slot))
        store_idx := buffer.BufferStoreIdx(&*env, buf_idx)
        if store_idx == 0 {
            _ = runtime.InternalIn(env)
            return false
        }
        store_size := buffer.BufferStoreSize(&*env, store_idx)
        var i: u64 = 0
        for i < byte_len {
            if Poll(env, i) == word.Term {
                return false
            }
            if !buffer.WriteByte(&*env, store_idx, store_size, i, raw[Cast[int](i)]) {
                _ = runtime.InternalIn(env)
                return false
            }
            i = i +% 1
        }
    }
    return true
}

KindFromViewCtor(ctor: u8): ?typedarray.TypedArrayKind {
    return match ctor {
        0 { some(typedarray.TypedArrayKind.Int8) }
        1 { some(typedarray.TypedArrayKind.Uint8) }
        2 { some(typedarray.TypedArrayKind.Uint8Clamped) }
        3 { some(typedarray.TypedArrayKind.Int16) }
        4 { some(typedarray.TypedArrayKind.Uint16) }
        5 { some(typedarray.TypedArrayKind.Int32) }
        6 { some(typedarray.TypedArrayKind.Uint32) }
        7 { some(typedarray.TypedArrayKind.Float16) }
        8 { some(typedarray.TypedArrayKind.Float32) }
        9 { some(typedarray.TypedArrayKind.Float64) }
        10 { some(typedarray.TypedArrayKind.BigInt64) }
        11 { some(typedarray.TypedArrayKind.BigUint64) }
        _ { none }
    }
}

DesStartView(
    env: mut runtime.Env,
    t: &runtime.Temps,
    r: mut WireReader,
    work_stack: mut List[DesFrame],
    view_specs: mut List[DesViewSpec],
    st: mut DesState,
): bool {
    ctor := r.ReadByte() else {
        _ = ThrowDataCloneError(env, "Truncated ArrayBufferView constructor code")
        return false
    }
    if ctor > ViewCtorDataView {
        _ = ThrowDataCloneError(env, "Invalid ArrayBufferView constructor code")
        return false
    }
    auto_b := r.ReadByte() else {
        _ = ThrowDataCloneError(env, "Truncated ArrayBufferView length-tracking flag")
        return false
    }
    if auto_b > 1 {
        _ = ThrowDataCloneError(env, "Invalid ArrayBufferView length-tracking flag")
        return false
    }
    is_auto := auto_b == 1
    byte_offset := r.ReadLebMax(MaxSharedBufferViewBytes) else {
        _ = ThrowDataCloneError(env, "Invalid ArrayBufferView byteOffset")
        return false
    }
    var byte_len: u64 = 0
    var arr_len: u64 = 0
    if !is_auto {
        byte_len = r.ReadLebMax(MaxSharedBufferViewBytes) else {
            _ = ThrowDataCloneError(env, "Invalid ArrayBufferView byteLength")
            return false
        }
        if ctor < ViewCtorDataView {
            arr_len = r.ReadLebMax(MaxSharedBufferViewBytes) else {
                _ = ThrowDataCloneError(env, "Invalid TypedArray length")
                return false
            }
        }
    }
    if ctor < ViewCtorDataView {
        kind := KindFromViewCtor(ctor) else {
            _ = ThrowDataCloneError(env, "Invalid TypedArray constructor code")
            return false
        }
        spec := typedarray.SpecOf(kind)
        if (byte_offset & (spec.elem_size -% 1)) != 0 {
            _ = ThrowDataCloneError(env, "TypedArray byteOffset not aligned to element size")
            return false
        }
        if !is_auto {
            if arr_len > (MaxSharedBufferViewBytes >> spec.elem_shift) || (arr_len << spec.elem_shift) != byte_len {
                _ = ThrowDataCloneError(env, "TypedArray length inconsistent with byteLength")
                return false
            }
        }
        t.Store(mut *env.vs, DesTScratch, word.Undefined)
        if !typedarray.AllocTypedArrayCell(env, t, DesTCurVal, DesTScratch, kind) {
            return false
        }
    } else {
        t.Store(mut *env.vs, DesTScratch, word.Undefined)
        if !buffer.AllocWithProto(env, t, DesTCurVal, DesTScratch, cell.InstanceDataView, 3, realm.IntrinsicId.DataViewProto) {
            return false
        }
        // Initialize all 3 internal words before next safepoint (AL1).
        dv_idx0 := word.RefIndex(t.Load(&*env.vs, DesTCurVal))
        if !env.s.bt.CellStoreValue(env.s.c, dv_idx0, buffer.DataViewCellBytes, buffer.OffDataViewByteOffset, 0) || !env.s.bt.CellStoreValue(env.s.c, dv_idx0, buffer.DataViewCellBytes, buffer.OffDataViewByteLength, 0) {
            _ = runtime.InternalIn(env)
            return false
        }
        var h := runtime.HeapOf(mut *env.s)
        if !h.InitValue(word.RefIndex(t.Load(&*env.vs, DesTCurVal)), buffer.DataViewCellBytes, buffer.OffDataViewBuffer, word.Undefined) {
            _ = runtime.InternalIn(env)
            return false
        }
    }
    view_id := DesRegisterObj(env, t, st, DesTCurVal) else {
        return false
    }
    spec_idx := Cast[u64](view_specs.Len())
    _ = view_specs.Push(DesViewSpec(
        ctor: ctor,
        is_auto: is_auto,
        offset: byte_offset,
        byte_len: byte_len,
        arr_len: arr_len,
    )) else {
        _ = runtime.InternalIn(env)
        return false
    }
    if !PushDesFrame(env, work_stack, &*st, DesFrame(
        kind: DesFrameKind.FinishView,
        is_array: false,
        obj_id: view_id,
        remaining: spec_idx,
    )) {
        return false
    }
    return PushDesReadValue(env, work_stack, &*st)
}

DesFinishView(env: mut runtime.Env, t: &runtime.Temps, obj_id: u32, spec: &DesViewSpec, st: mut DesState): bool {
    if !DesPopValInto(env, t, st, DesTBufTmp) {
        return false
    }
    buf_val := t.Load(&*env.vs, DesTBufTmp)
    if !word.IsObject(buf_val) {
        _ = ThrowDataCloneError(env, "ArrayBufferView backing buffer is not an object")
        return false
    }
    buf_idx := word.RefIndex(buf_val)
    buf_inst := env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, buf_idx, cage.ObjectHeaderBytes)).instance_type
    if buf_inst != cell.InstanceArrayBuffer && buf_inst != cell.InstanceSharedArrayBuffer {
        _ = ThrowDataCloneError(env, "ArrayBufferView backing buffer is not an ArrayBuffer or SharedArrayBuffer")
        return false
    }
    if buffer.IsAnyBufferDetached(&*env, buf_idx) {
        _ = ThrowDataCloneError(env, "ArrayBufferView backing buffer is detached")
        return false
    }
    buf_len := buffer.AnyBufferByteLength(&*env, buf_idx)
    buf_res := !buffer.IsFixedLengthAnyBuffer(&*env, buf_idx)
    if spec.is_auto && !buf_res {
        _ = ThrowDataCloneError(env, "Length-tracking view requires resizable ArrayBuffer")
        return false
    }
    if spec.offset > buf_len {
        _ = ThrowDataCloneError(env, "ArrayBufferView byteOffset exceeds buffer length")
        return false
    }
    if !spec.is_auto && spec.byte_len > (buf_len -% spec.offset) {
        _ = ThrowDataCloneError(env, "ArrayBufferView byteLength exceeds buffer length")
        return false
    }

    view_val := runtime.ItemIn(env, t, DesTObjTable, obj_id)
    t.Store(mut *env.vs, DesTCurVal, view_val)
    view_idx := word.RefIndex(view_val)
    if spec.ctor < ViewCtorDataView {
        raw_bl := if spec.is_auto { typedarray.AutoLength } else { spec.byte_len }
        raw_al := if spec.is_auto { typedarray.AutoLength } else { spec.arr_len }
        if !env.s.bt.CellStoreValue(env.s.c, view_idx, typedarray.TypedArrayCellBytes, typedarray.OffTaByteOffset, spec.offset) || !env.s.bt.CellStoreValue(env.s.c, view_idx, typedarray.TypedArrayCellBytes, typedarray.OffTaByteLength, raw_bl) || !env.s.bt.CellStoreValue(env.s.c, view_idx, typedarray.TypedArrayCellBytes, typedarray.OffTaArrayLength, raw_al) {
            _ = runtime.InternalIn(env)
            return false
        }
        var h := runtime.HeapOf(mut *env.s)
        if !h.StoreValue(view_idx, typedarray.TypedArrayCellBytes, typedarray.OffTaBuffer, t.Load(&*env.vs, DesTBufTmp)) {
            _ = runtime.InternalIn(env)
            return false
        }
    } else {
        raw_bl := if spec.is_auto { buffer.AutoByteLength } else { spec.byte_len }
        if !env.s.bt.CellStoreValue(env.s.c, view_idx, buffer.DataViewCellBytes, buffer.OffDataViewByteOffset, spec.offset) || !env.s.bt.CellStoreValue(env.s.c, view_idx, buffer.DataViewCellBytes, buffer.OffDataViewByteLength, raw_bl) {
            _ = runtime.InternalIn(env)
            return false
        }
        var h := runtime.HeapOf(mut *env.s)
        if !h.StoreValue(view_idx, buffer.DataViewCellBytes, buffer.OffDataViewBuffer, t.Load(&*env.vs, DesTBufTmp)) {
            _ = runtime.InternalIn(env)
            return false
        }
    }
    return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
}

ProtoOfErrorCode(code: u8): ?realm.IntrinsicId {
    return match code {
        ErrCodeError { some(realm.IntrinsicId.ErrorProto) }
        ErrCodeEvalError { some(realm.IntrinsicId.EvalErrorProto) }
        ErrCodeRangeError { some(realm.IntrinsicId.RangeErrorProto) }
        ErrCodeReferenceError { some(realm.IntrinsicId.ReferenceErrorProto) }
        ErrCodeSyntaxError { some(realm.IntrinsicId.SyntaxErrorProto) }
        ErrCodeTypeError { some(realm.IntrinsicId.TypeErrorProto) }
        ErrCodeUriError { some(realm.IntrinsicId.UriErrorProto) }
        _ { none }
    }
}

DesReadError(env: mut runtime.Env, t: &runtime.Temps, r: mut WireReader, st: mut DesState): bool {
    code := r.ReadByte() else {
        _ = ThrowDataCloneError(env, "Truncated Error kind")
        return false
    }
    proto := ProtoOfErrorCode(code) else {
        _ = ThrowDataCloneError(env, "Invalid Error kind code")
        return false
    }
    has_msg := r.ReadByte() else {
        _ = ThrowDataCloneError(env, "Truncated Error message flag")
        return false
    }
    if has_msg > 1 {
        _ = ThrowDataCloneError(env, "Invalid Error message flag")
        return false
    }
    t.Store(mut *env.vs, DesTValTmp, word.Undefined)
    if has_msg == 1 && !DesReadStringInto(env, t, r, DesTValTmp) {
        return false
    }
    has_stack := r.ReadByte() else {
        _ = ThrowDataCloneError(env, "Truncated Error stack flag")
        return false
    }
    if has_stack > 1 {
        _ = ThrowDataCloneError(env, "Invalid Error stack flag")
        return false
    }
    t.Store(mut *env.vs, DesTValTmp2, word.Undefined)
    if has_stack == 1 && !DesReadStringInto(env, t, r, DesTValTmp2) {
        return false
    }

    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceError, realm.EncodeIntrinsicProto(proto), 3, 2, env.realm.Subspace(), 0)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedAny, closure.NoSlots[..]) else {
        _ = runtime.InternalIn(env)
        return false
    }
    if !h.StoreRaw64(o.idx, o.size, errors.OffErrorData, errors.ErrorStateUncaptured) || !h.InitValue(o.idx, o.size, errors.OffErrorValue, word.Undefined) {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, DesTCurVal, word.EncodeObjectUnchecked(o.idx))
    _ = DesRegisterObj(env, t, st, DesTCurVal) else {
        return false
    }
    if has_msg == 1 {
        mkey := prop.AtomPropertyKey(env.s.Cells(), env.names.message)
        res := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, DesTCurVal)), mkey, &runtime.DataDescriptor(t.Load(&*env.vs, DesTValTmp), errors.HiddenAttrs))
        if word.IsSentinel(res) {
            return false
        }
    }
    if has_stack == 1 {
        stack_atom := env.s.InternBytes(env.atoms, "stack".AsBytes()) else {
            _ = runtime.InternalIn(env)
            return false
        }
        t.Store(mut *env.vs, DesTKeyTmp, word.EncodeStringUnchecked(stack_atom))
        skey := prop.AtomPropertyKey(env.s.Cells(), word.RefIndex(t.Load(&*env.vs, DesTKeyTmp)))
        res := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, DesTCurVal)), skey, &runtime.DataDescriptor(t.Load(&*env.vs, DesTValTmp2), errors.HiddenAttrs))
        if word.IsSentinel(res) {
            return false
        }
    }
    return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
}

NewArrayWithLen(env: mut runtime.Env, len: u64): word.Value {
    if len > 0xFFFF_FFFF {
        return ThrowDataCloneError(env, "Invalid Array length")
    }
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto), 0, 1, env.realm.Subspace(), 0)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    a := exotic.ArrayCreate(mut h, sid, &rec, len) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(a)
}

DesReadPropertyKey(env: mut runtime.Env, t: &runtime.Temps, r: mut WireReader, st: mut DesState): bool {
    tag := r.ReadByte() else {
        _ = ThrowDataCloneError(env, "Truncated property key tag")
        return false
    }
    st.records_read = st.records_read +% 1
    if st.records_read > st.expected_records {
        _ = ThrowDataCloneError(env, "Serialized record count exceeded header")
        return false
    }
    if tag == TagInt32 {
        n := r.ReadSlebI32() else {
            _ = ThrowDataCloneError(env, "Invalid integer property key")
            return false
        }
        if n < 0 {
            _ = ThrowDataCloneError(env, "Negative integer property key")
            return false
        }
        return DesPushVal(env, t, st, word.BoxInt32(n))
    }
    if tag == TagString {
        if !DesReadStringInto(env, t, r, DesTKeyTmp) {
            return false
        }
        return DesPushVal(env, t, st, t.Load(&*env.vs, DesTKeyTmp))
    }
    _ = ThrowDataCloneError(env, "Invalid property key record tag")
    return false
}

DesDefineProp(env: mut runtime.Env, t: &runtime.Temps, obj_id: u32, is_array: bool): bool {
    obj := runtime.ItemIn(env, t, DesTObjTable, obj_id)
    t.Store(mut *env.vs, DesTCurVal, obj)
    kv := t.Load(&*env.vs, DesTKeyTmp)
    var pkey := prop.PropertyKey.Index(i: 0)
    if word.IsInt32(kv) {
        pkey = prop.PropertyKey.Index(i: Cast[u32](word.UnboxInt32(kv)))
    } else {
        pk := prop.ToPropertyKey(mut *env.s, env.atoms, kv) else {
            _ = runtime.InternalIn(env)
            return false
        }
        res := pk else {
            _ = runtime.InternalIn(env)
            return false
        }
        pkey = res
        if is_array {
            match pkey {
                .Named(k) {
                    if k.word == word.EncodeStringUnchecked(env.names.length) {
                        _ = ThrowDataCloneError(env, "Invalid enumerable length property on Array")
                        return false
                    }
                }
                _ {}
            }
        }
    }
    val := t.Load(&*env.vs, DesTValTmp)
    r := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, DesTCurVal)), pkey, &runtime.DataDescriptor(val, shape.AttrDefaultData))
    if word.IsSentinel(r) {
        return false
    }
    if r == word.False {
        _ = ThrowDataCloneError(env, "Failed to define property during deserialization")
        return false
    }
    return true
}

DesReadHostRecord(
    env: mut runtime.Env,
    t: &runtime.Temps,
    r: mut WireReader,
    hooks: &HostSerializeHooks,
    st: mut DesState,
): bool {
    des := hooks.deserialize else {
        _ = ThrowDataCloneError(env, "Host record deserialization hook unavailable")
        return false
    }
    var name_len := 0
    if name_info := r.ReadStrBytes() {
        name_len = name_info.bytes.Len()
    } else {
        _ = ThrowDataCloneError(env, "Invalid host record class name")
        return false
    }
    name_end := r.pos
    name_start := name_end - name_len
    ver := r.ReadLebMax(0xFFFF_FFFF) else {
        _ = ThrowDataCloneError(env, "Invalid host record version")
        return false
    }
    pay_len := r.ReadLebMax(MaxSafeInt) else {
        _ = ThrowDataCloneError(env, "Invalid host record payload length")
        return false
    }
    if pay_len > r.RemU64() {
        _ = ThrowDataCloneError(env, "Host record payload truncated")
        return false
    }
    pay_start := r.pos
    if r.ReadSlice(Cast[int](pay_len)).IsNone() {
        _ = ThrowDataCloneError(env, "Host record payload truncated")
        return false
    }
    pay_end := r.pos
    name_str := str.From(r.data[name_start..name_end]) else {
        _ = ThrowDataCloneError(env, "Invalid UTF-8 in host record class name")
        return false
    }
    obj := des(env, hooks.ctx, name_str, Trunc[u32](ver), r.data[pay_start..pay_end])
    if word.IsSentinel(obj) {
        return false
    }
    t.Store(mut *env.vs, DesTCurVal, obj)
    _ = DesRegisterObj(env, t, st, DesTCurVal) else {
        return false
    }
    return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
}

DesReadHostTransferred(
    env: mut runtime.Env,
    t: &runtime.Temps,
    r: mut WireReader,
    xfer_entries: []TransferEntry,
    xfer_bytes: []u8,
    st: mut DesState,
): bool {
    if st.for_storage || !st.allow_transfers {
        _ = ThrowDataCloneError(env, "Transferred host record not allowed in this stream")
        return false
    }
    var name_len := 0
    if name_info := r.ReadStrBytes() {
        name_len = name_info.bytes.Len()
    } else {
        _ = ThrowDataCloneError(env, "Invalid transferred host record class name")
        return false
    }
    name_end := r.pos
    name_start := name_end - name_len
    xi := r.ReadLebMax(MaxSafeInt) else {
        _ = ThrowDataCloneError(env, "Invalid transferred host index")
        return false
    }
    if xi >= u64(st.xfer_count) {
        _ = ThrowDataCloneError(env, "Transferred host index out of range")
        return false
    }
    te := xfer_entries[Cast[int](xi)]
    if te.kind != TransferKindHost {
        _ = ThrowDataCloneError(env, "Transfer entry kind mismatch for host record")
        return false
    }
    tb_len := Cast[u64](xfer_bytes.Len())
    if te.host_name_off > tb_len || te.host_name_len > (tb_len -% te.host_name_off) {
        _ = ThrowDataCloneError(env, "Transferred host name out of bounds")
        return false
    }
    ename := xfer_bytes[Cast[int](te.host_name_off)..Cast[int](te.host_name_off +% te.host_name_len)]
    if !DesBytesEq(r.data[name_start..name_end], ename) {
        _ = ThrowDataCloneError(env, "Transferred host class name mismatch")
        return false
    }
    obj := runtime.ItemIn(env, t, DesTXferArr, Trunc[u32](xi))
    t.Store(mut *env.vs, DesTCurVal, obj)
    _ = DesRegisterObj(env, t, st, DesTCurVal) else {
        return false
    }
    return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
}
