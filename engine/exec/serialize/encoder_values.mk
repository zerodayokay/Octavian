import builtins.buffer
import builtins.date
import builtins.object
import builtins.regexp
import builtins.typedarray
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.elements
import oct_object.prop
import oct_object.value
import runtime
import std.simd

AssignObjectId(env: mut runtime.Env, t: &runtime.Temps, st: mut SerState): bool {
    id := st.next_obj_id
    st.next_obj_id = st.next_obj_id +% 1
    return IdentityMapSet(env, t, SerTMemory, SerTCurVal, SerTValTmp, id)
}

SerializeObject(
    env: mut runtime.Env,
    a: &Arena,
    t: &runtime.Temps,
    ctx: &SerializeContext,
    hooks: &HostSerializeHooks,
    inst: u16,
    body: mut WireWriter,
    work_stack: mut List[SerFrame],
    shared_buffers: mut List[SharedBufferEntry],
    st: mut SerState,
): bool {
    // Check transferred host objects (`0x41`, `06-embedding.md` 10) before built-in/host-record fallbacks.
    if inst != cell.InstanceArrayBuffer {
        xfer := IdentityMapGet(env, t, SerTXferMap, SerTCurVal)
        if !xfer.ok {
            return false
        }
        if xfer.found {
            ct := hooks.can_transfer else {
                _ = ThrowDataCloneError(env, "Host transfer callback unavailable")
                return false
            }
            var name_buf := List[u8].New(a)
            if !ct(env, t.Load(&*env.vs, SerTCurVal), hooks.ctx, mut name_buf) {
                if !runtime.TermPending(&*env) && word.IsUndefined(env.s.agent_cx.pending) {
                    _ = ThrowDataCloneError(env, "Transferred host object no longer valid")
                }
                return false
            }
            if !AssignObjectId(env, t, st) {
                return false
            }
            st.has_host = true
            st.record_count = st.record_count +% 1
            nb := name_buf.Items()
            if !body.Byte(TagHostTransferred) || !body.StrHeaderAndBytes(nb, IsAllAscii(nb)) || !body.Leb(u64(xfer.id)) {
                _ = runtime.InternalIn(env)
                return false
            }
            return true
        }
        if hs := hooks.serialize {
            var name_buf := List[u8].New(a)
            var pay_buf := List[u8].New(a)
            cur_h := t.Load(&*env.vs, SerTCurVal)
            hres := hs(env, cur_h, hooks.ctx, mut name_buf, mut pay_buf)
            if hres.matched {
                if !hres.ok {
                    if !runtime.TermPending(&*env) && word.IsUndefined(env.s.agent_cx.pending) {
                        _ = ThrowDataCloneError(env, "Host object serialization failed")
                    }
                    return false
                }
                if !AssignObjectId(env, t, st) {
                    return false
                }
                st.has_host = true
                st.record_count = st.record_count +% 1
                nb := name_buf.Items()
                pb := pay_buf.Items()
                if !body.Byte(TagHostRecord) || !body.StrHeaderAndBytes(nb, IsAllAscii(nb)) || !body.Leb(u64(hres.version)) || !body.Leb(Cast[u64](pb.Len())) || !body.Bytes(pb) {
                    _ = runtime.InternalIn(env)
                    return false
                }
                return true
            }
            if runtime.TermPending(&*env) || !word.IsUndefined(env.s.agent_cx.pending) {
                return false
            }
        }
    }
    if inst == cell.InstanceBooleanWrapper {
        d := object.PrimitiveData(env, word.RefIndex(t.Load(&*env.vs, SerTCurVal)), cell.InstanceBooleanWrapper) else {
            _ = ThrowDataCloneError(env, "Invalid Boolean wrapper")
            return false
        }
        b_byte: u8 = if d == word.True { 1 } else { 0 }
        if !AssignObjectId(env, t, st) {
            return false
        }
        st.record_count = st.record_count +% 1
        if !body.Byte(TagBooleanObj) || !body.Byte(b_byte) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    if inst == cell.InstanceNumberWrapper {
        d := object.PrimitiveData(env, word.RefIndex(t.Load(&*env.vs, SerTCurVal)), cell.InstanceNumberWrapper) else {
            _ = ThrowDataCloneError(env, "Invalid Number wrapper")
            return false
        }
        num := value.NumberValue(d)
        if !AssignObjectId(env, t, st) {
            return false
        }
        st.record_count = st.record_count +% 1
        if !body.Byte(TagNumberObj) || !body.F64(num) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    if inst == cell.InstanceBigIntWrapper {
        d := object.PrimitiveData(env, word.RefIndex(t.Load(&*env.vs, SerTCurVal)), cell.InstanceBigIntWrapper) else {
            _ = ThrowDataCloneError(env, "Invalid BigInt wrapper")
            return false
        }
        if !word.IsBigInt(d) {
            _ = ThrowDataCloneError(env, "Invalid BigInt wrapper")
            return false
        }
        t.Store(mut *env.vs, SerTValTmp2, d)
        if !AssignObjectId(env, t, st) {
            return false
        }
        st.record_count = st.record_count +% 1
        if !body.Byte(TagBigIntObj) || !WriteBigIntWord(&*env, word.RefIndex(t.Load(&*env.vs, SerTValTmp2)), body) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    if inst == cell.InstanceStringWrapper {
        d := object.PrimitiveData(env, word.RefIndex(t.Load(&*env.vs, SerTCurVal)), cell.InstanceStringWrapper) else {
            _ = ThrowDataCloneError(env, "Invalid String wrapper")
            return false
        }
        if !word.IsString(d) {
            _ = ThrowDataCloneError(env, "Invalid String wrapper")
            return false
        }
        t.Store(mut *env.vs, SerTValTmp2, d)
        if !AssignObjectId(env, t, st) {
            return false
        }
        st.record_count = st.record_count +% 1
        if !body.Byte(TagStringObj) {
            _ = runtime.InternalIn(env)
            return false
        }
        return WriteStringWord(env, t, SerTValTmp2, body)
    }
    if inst == cell.InstanceDate {
        dr := date.ThisDate(env, t.Load(&*env.vs, SerTCurVal)) else {
            _ = ThrowDataCloneError(env, "Invalid Date object")
            return false
        }
        dv := date.DateValue(env, dr)
        if !AssignObjectId(env, t, st) {
            return false
        }
        st.record_count = st.record_count +% 1
        if !body.Byte(TagDate) || !body.F64(dv) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    if inst == cell.InstanceRegExp {
        return SerializeRegExp(env, t, body, st)
    }
    if inst == cell.InstanceArrayBuffer {
        return SerializeArrayBuffer(env, t, body, st)
    }
    if inst == cell.InstanceSharedArrayBuffer {
        return SerializeSharedArrayBuffer(env, t, ctx, body, shared_buffers, st)
    }
    if inst == cell.InstanceDataView {
        return SerializeDataView(env, t, body, work_stack, st)
    }
    if cell.IsTypedArrayType(inst) {
        return SerializeTypedArray(env, t, inst, body, work_stack, st)
    }
    if inst == cell.InstanceMap {
        return SerializeMap(env, t, body, work_stack, st)
    }
    if inst == cell.InstanceSet {
        return SerializeSet(env, t, body, work_stack, st)
    }
    if inst == cell.InstanceError {
        return SerializeError(env, t, body, st)
    }
    if inst == cell.InstanceArray {
        return SerializeArray(env, a, t, body, work_stack, st)
    }
    if inst == cell.InstanceOrdinary {
        return SerializeOrdinary(env, a, t, body, work_stack, st)
    }
    _ = ThrowDataCloneError(env, "Object could not be cloned")
    return false
}

SerializeRegExp(env: mut runtime.Env, t: &runtime.Temps, body: mut WireWriter, st: mut SerState): bool {
    re0 := regexp.ThisRegExp(env, t.Load(&*env.vs, SerTCurVal)) else {
        _ = ThrowDataCloneError(env, "Invalid RegExp object")
        return false
    }
    src := regexp.OriginalSource(env, re0)
    if !word.IsString(src) {
        t.Store(mut *env.vs, SerTValTmp2, word.EncodeStringUnchecked(env.names.empty))
    } else {
        t.Store(mut *env.vs, SerTValTmp2, src)
    }
    re := regexp.ThisRegExp(env, t.Load(&*env.vs, SerTCurVal)) else {
        _ = ThrowDataCloneError(env, "Invalid RegExp object")
        return false
    }
    mask := regexp.FlagsMask(env, re)
    if (mask & regexp.FlagInitialized) == 0 {
        t.Store(mut *env.vs, SerTKeyTmp, word.EncodeStringUnchecked(env.names.empty))
    } else {
        f := regexp.FormatCanonicalFlags(env, mask)
        if word.IsSentinel(f) {
            return false
        }
        t.Store(mut *env.vs, SerTKeyTmp, f)
    }
    if !AssignObjectId(env, t, st) {
        return false
    }
    st.record_count = st.record_count +% 1
    if !body.Byte(TagRegExp) || !WriteStringWord(env, t, SerTValTmp2, body) || !WriteStringWord(env, t, SerTKeyTmp, body) {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

SerializeArrayBuffer(env: mut runtime.Env, t: &runtime.Temps, body: mut WireWriter, st: mut SerState): bool {
    buf_idx := word.RefIndex(t.Load(&*env.vs, SerTCurVal))
    if buffer.IsDetachedBuffer(&*env, buf_idx) {
        _ = ThrowDataCloneError(env, "Cannot serialize a detached ArrayBuffer")
        return false
    }
    xfer := IdentityMapGet(env, t, SerTXferMap, SerTCurVal)
    if !xfer.ok {
        return false
    }
    if !AssignObjectId(env, t, st) {
        return false
    }
    st.record_count = st.record_count +% 1
    if xfer.found {
        if !body.Byte(TagTransferredArrayBuffer) || !body.Leb(u64(xfer.id)) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    cur_idx := word.RefIndex(t.Load(&*env.vs, SerTCurVal))
    meta := buffer.ReadBufferMeta(&*env, cur_idx)
    byte_len := buffer.ArrayBufferByteLength(&*env, cur_idx)
    max_len := buffer.ArrayBufferMaxByteLength(&*env, cur_idx)
    resizable := buffer.MetaResizable(meta)
    if resizable {
        if !body.Byte(TagResizableArrayBuffer) || !body.Leb(byte_len) || !body.Leb(max_len) {
            _ = runtime.InternalIn(env)
            return false
        }
    } else {
        if !body.Byte(TagArrayBuffer) || !body.Leb(byte_len) {
            _ = runtime.InternalIn(env)
            return false
        }
    }
    return WriteBufferRawBytes(env, cur_idx, byte_len, body)
}

SerializeSharedArrayBuffer(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ctx: &SerializeContext,
    body: mut WireWriter,
    shared_buffers: mut List[SharedBufferEntry],
    st: mut SerState,
): bool {
    // HTML 2.7.4 step 20 (SharedArrayBuffer) / 06-embedding.md SZ5.
    if st.for_storage {
        _ = ThrowDataCloneError(env, "SharedArrayBuffer cannot be serialized for storage")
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
    if !ctx.allow_shared {
        _ = ThrowDataCloneError(env, "SharedArrayBuffer is not allowed in this serialization context")
        return false
    }
    if ctx.target_oct_cluster_id != 0 && ctx.target_oct_cluster_id != u64(env.s.c.ClusterId()) {
        _ = ThrowDataCloneError(env, "SharedArrayBuffer cannot cross Octavian cluster boundary")
        return false
    }
    sender_html_key := if ctx.html_cluster_key != 0 { ctx.html_cluster_key } else { env.realm.HtmlClusterKey() }
    if tkey := ctx.target_html_cluster_key {
        if tkey != sender_html_key {
            _ = ThrowDataCloneError(env, "SharedArrayBuffer cannot cross HTML agent cluster boundary")
            return false
        }
    }

    sab_idx := word.RefIndex(t.Load(&*env.vs, SerTCurVal))
    store_idx := buffer.SharedBufferStoreIdx(&*env, sab_idx)
    if store_idx.raw == 0 {
        _ = ThrowDataCloneError(env, "Invalid SharedArrayBuffer backing store")
        return false
    }
    store_gen := env.realm.SharedStoreGeneration(store_idx)
    if !env.realm.IsValidLiveSharedStore(store_idx, store_gen) {
        _ = ThrowDataCloneError(env, "SharedArrayBuffer backing store is not live")
        return false
    }
    byte_len := env.realm.SharedStoreByteLength(store_idx)
    max_len := env.realm.SharedStoreMaxByteLength(store_idx)
    growable := buffer.IsGrowableSharedArrayBuffer(&*env, sab_idx)

    // Deduplicate backing store in transfer table (first-reference order).
    var sb_slot: i64 = -1
    for i in 0..shared_buffers.Len() {
        if shared_buffers.Items()[i].store_index == store_idx.raw {
            sb_slot = Cast[i64](i)
            break
        }
    }
    if sb_slot < 0 {
        if !env.realm.RetainSharedStore(store_idx) {
            _ = ThrowDataCloneError(env, "Failed to retain SharedArrayBuffer backing store")
            return false
        }
        sb_slot = Cast[i64](shared_buffers.Len())
        _ = shared_buffers.Push(SharedBufferEntry(
            store_index: store_idx.raw,
            generation: store_gen,
            byte_len: byte_len,
            max_byte_len: max_len,
            growable: growable,
            html_cluster_key: sender_html_key,
        )) else {
            _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, store_idx)
            _ = runtime.InternalIn(env)
            return false
        }
    }

    if !AssignObjectId(env, t, st) {
        return false
    }
    xfer_idx := u64(st.xfer_base) +% Cast[u64](sb_slot)
    st.record_count = st.record_count +% 1
    if growable {
        if !body.Byte(TagGrowableSharedArrayBuffer) || !body.Leb(xfer_idx) || !body.Leb(max_len) {
            _ = runtime.InternalIn(env)
            return false
        }
    } else {
        if !body.Byte(TagSharedArrayBuffer) || !body.Leb(xfer_idx) {
            _ = runtime.InternalIn(env)
            return false
        }
    }
    return true
}

WriteBufferRawBytes(env: mut runtime.Env, buf_idx: u32, byte_len: u64, body: mut WireWriter): bool {
    if byte_len == 0 {
        return true
    }
    if buffer.IsDataStoreBuffer(&*env, buf_idx) || buffer.IsExternalMemBuffer(&*env, buf_idx) {
        var tmp: [256]u8 = [0; 256]
        var done: u64 = 0
        for done < byte_len {
            if done != 0 && Poll(env, done) == word.Term {
                return false
            }
            rem := byte_len -% done
            step := if rem > 256 { u64(256) } else { rem }
            n := Cast[int](step)
            if !buffer.ReadArrayBufferSlice(&*env, buf_idx, done, mut tmp[0..n]) {
                _ = runtime.InternalIn(env)
                return false
            }
            for k in 0..n {
                if !body.Byte(tmp[k]) {
                    _ = runtime.InternalIn(env)
                    return false
                }
            }
            done = done +% step
        }
        return true
    }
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
        if !body.Byte(buffer.ReadByte(&*env, store_idx, store_size, i)) {
            _ = runtime.InternalIn(env)
            return false
        }
        i = i +% 1
    }
    return true
}

SerializeDataView(
    env: mut runtime.Env,
    t: &runtime.Temps,
    body: mut WireWriter,
    work_stack: mut List[SerFrame],
    st: mut SerState,
): bool {
    dv_idx0 := word.RefIndex(t.Load(&*env.vs, SerTCurVal))
    w0 := buffer.MakeDataViewWithBufferWitnessRecord(&*env, dv_idx0)
    if buffer.IsDataViewOutOfBounds(&w0) {
        _ = ThrowDataCloneError(env, "Cannot serialize an out-of-bounds or detached DataView")
        return false
    }
    if !AssignObjectId(env, t, st) {
        return false
    }
    dv_idx := word.RefIndex(t.Load(&*env.vs, SerTCurVal))
    w := buffer.MakeDataViewWithBufferWitnessRecord(&*env, dv_idx)
    is_auto := w.view_byte_len == buffer.AutoByteLength
    st.record_count = st.record_count +% 1
    if !body.Byte(TagArrayBufferView) || !body.Byte(ViewCtorDataView) || !body.Byte(if is_auto { u8(1) } else { u8(0) }) || !body.Leb(w.view_offset) {
        _ = runtime.InternalIn(env)
        return false
    }
    if !is_auto && !body.Leb(w.view_byte_len) {
        _ = runtime.InternalIn(env)
        return false
    }
    buf_val := env.s.bt.CellLoadValue(env.s.c, dv_idx, buffer.DataViewCellBytes, buffer.OffDataViewBuffer)
    if !PushValStack(env, t, st, buf_val) {
        return false
    }
    _ = work_stack.Push(SerFrame(kind: SerFrameKind.Value, start: 0, pos: 0, end: 0)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

SerializeTypedArray(
    env: mut runtime.Env,
    t: &runtime.Temps,
    inst: u16,
    body: mut WireWriter,
    work_stack: mut List[SerFrame],
    st: mut SerState,
): bool {
    kind := typedarray.KindFromInstanceType(inst) else {
        _ = ThrowDataCloneError(env, "Invalid TypedArray")
        return false
    }
    ta_idx0 := word.RefIndex(t.Load(&*env.vs, SerTCurVal))
    w0 := typedarray.MakeTypedArrayWithBufferWitnessRecord(&*env, ta_idx0, kind)
    if typedarray.IsTypedArrayOutOfBounds(&w0) {
        _ = ThrowDataCloneError(env, "Cannot serialize an out-of-bounds or detached TypedArray")
        return false
    }
    if !AssignObjectId(env, t, st) {
        return false
    }
    ta_idx := word.RefIndex(t.Load(&*env.vs, SerTCurVal))
    w := typedarray.MakeTypedArrayWithBufferWitnessRecord(&*env, ta_idx, kind)
    is_auto := w.raw_array_len == typedarray.AutoLength
    ctor_code := Trunc[u8](inst -% cell.InstanceInt8Array)
    st.record_count = st.record_count +% 1
    if !body.Byte(TagArrayBufferView) || !body.Byte(ctor_code) || !body.Byte(if is_auto { u8(1) } else { u8(0) }) || !body.Leb(w.byte_offset) {
        _ = runtime.InternalIn(env)
        return false
    }
    if !is_auto {
        if !body.Leb(w.raw_byte_len) || !body.Leb(w.raw_array_len) {
            _ = runtime.InternalIn(env)
            return false
        }
    }
    buf_val := typedarray.TypedArrayBufferOf(&*env, ta_idx)
    if !PushValStack(env, t, st, buf_val) {
        return false
    }
    _ = work_stack.Push(SerFrame(kind: SerFrameKind.Value, start: 0, pos: 0, end: 0)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

SerializeMap(
    env: mut runtime.Env,
    t: &runtime.Temps,
    body: mut WireWriter,
    work_stack: mut List[SerFrame],
    st: mut SerState,
): bool {
    if !IsRealCollection(&*env, t.Load(&*env.vs, SerTCurVal), cell.InstanceMap) {
        _ = ThrowDataCloneError(env, "MapIterator cannot be cloned")
        return false
    }
    if !AssignObjectId(env, t, st) {
        return false
    }
    start := st.val_top
    pushed := SnapshotCollectionEntries(env, t, SerTCurVal, SerTValStack, start, StrideMap) else {
        return false
    }
    entry_count := pushed / 2
    st.record_count = st.record_count +% 1
    if !body.Byte(TagMap) || !body.Leb(u64(entry_count)) {
        _ = runtime.InternalIn(env)
        return false
    }
    if pushed > 0 {
        st.val_top = start +% pushed
        _ = work_stack.Push(SerFrame(kind: SerFrameKind.Seq, start: start, pos: start, end: start +% pushed)) else {
            _ = runtime.InternalIn(env)
            return false
        }
    }
    return true
}

SerializeSet(
    env: mut runtime.Env,
    t: &runtime.Temps,
    body: mut WireWriter,
    work_stack: mut List[SerFrame],
    st: mut SerState,
): bool {
    if !IsRealCollection(&*env, t.Load(&*env.vs, SerTCurVal), cell.InstanceSet) {
        _ = ThrowDataCloneError(env, "SetIterator cannot be cloned")
        return false
    }
    if !AssignObjectId(env, t, st) {
        return false
    }
    start := st.val_top
    pushed := SnapshotCollectionEntries(env, t, SerTCurVal, SerTValStack, start, StrideSet) else {
        return false
    }
    st.record_count = st.record_count +% 1
    if !body.Byte(TagSet) || !body.Leb(u64(pushed)) {
        _ = runtime.InternalIn(env)
        return false
    }
    if pushed > 0 {
        st.val_top = start +% pushed
        _ = work_stack.Push(SerFrame(kind: SerFrameKind.Seq, start: start, pos: start, end: start +% pushed)) else {
            _ = runtime.InternalIn(env)
            return false
        }
    }
    return true
}

ClassifyErrorName(env: mut runtime.Env, t: &runtime.Temps, name_slot: u64): u8 {
    nv := t.Load(&*env.vs, name_slot)
    if !word.IsString(nv) {
        return ErrCodeError
    }
    flat := env.s.Flatten(word.RefIndex(nv)) else {
        return ErrCodeError
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return ErrCodeError
    }
    bs := cl.SpanBytes(span) else {
        return ErrCodeError
    }
    s := str.From(bs) else {
        return ErrCodeError
    }
    return match s {
        "EvalError" { ErrCodeEvalError }
        "RangeError" { ErrCodeRangeError }
        "ReferenceError" { ErrCodeReferenceError }
        "SyntaxError" { ErrCodeSyntaxError }
        "TypeError" { ErrCodeTypeError }
        "URIError" { ErrCodeUriError }
        _ { ErrCodeError }
    }
}

SerializeError(env: mut runtime.Env, t: &runtime.Temps, body: mut WireWriter, st: mut SerState): bool {
    if !AssignObjectId(env, t, st) {
        return false
    }
    // 1. Read name = ? Get(value, "name") (HTML 2.7.4 step 26).
    err_v := t.Load(&*env.vs, SerTCurVal)
    name_val := runtime.GetProperty(env, word.RefIndex(err_v), prop.AtomPropertyKey(env.s.Cells(), env.names.name), err_v)
    if word.IsSentinel(name_val) {
        return false
    }
    t.Store(mut *env.vs, SerTValTmp, name_val)
    err_code := ClassifyErrorName(env, t, SerTValTmp)

    // 2. Check own "message" property: if present, ? ToString(? Get(value, "message")).
    var has_message: u8 = 0
    t.Store(mut *env.vs, SerTValTmp, word.Undefined)
    msg_desc := runtime.GetOwnProperty(env, word.RefIndex(t.Load(&*env.vs, SerTCurVal)), prop.AtomPropertyKey(env.s.Cells(), env.names.message)) else err {
        _ = err
        return PropagateOrInternal(env)
    }
    if msg_desc.IsSome() {
        cur_err := t.Load(&*env.vs, SerTCurVal)
        raw_msg := runtime.GetProperty(env, word.RefIndex(cur_err), prop.AtomPropertyKey(env.s.Cells(), env.names.message), cur_err)
        if word.IsSentinel(raw_msg) {
            return false
        }
        msg_str := runtime.ToString(env, raw_msg)
        if word.IsSentinel(msg_str) {
            return false
        }
        t.Store(mut *env.vs, SerTValTmp, msg_str)
        has_message = 1
    }

    // 3. Read stack = ? Get(value, "stack") (if not undefined, ? ToString(stack)).
    var has_stack: u8 = 0
    t.Store(mut *env.vs, SerTValTmp2, word.Undefined)
    stack_atom := env.s.InternBytes(env.atoms, "stack".AsBytes()) else {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, SerTKeyTmp, word.EncodeStringUnchecked(stack_atom))
    cur_err2 := t.Load(&*env.vs, SerTCurVal)
    stack_key := prop.AtomPropertyKey(env.s.Cells(), word.RefIndex(t.Load(&*env.vs, SerTKeyTmp)))
    raw_stack := runtime.GetProperty(env, word.RefIndex(cur_err2), stack_key, cur_err2)
    if word.IsSentinel(raw_stack) {
        return false
    }
    if !word.IsUndefined(raw_stack) {
        stack_str := runtime.ToString(env, raw_stack)
        if word.IsSentinel(stack_str) {
            return false
        }
        t.Store(mut *env.vs, SerTValTmp2, stack_str)
        has_stack = 1
    }

    st.record_count = st.record_count +% 1
    if !body.Byte(TagError) || !body.Byte(err_code) || !body.Byte(has_message) {
        _ = runtime.InternalIn(env)
        return false
    }
    if has_message != 0 && !WriteStringWord(env, t, SerTValTmp, body) {
        return false
    }
    if !body.Byte(has_stack) {
        _ = runtime.InternalIn(env)
        return false
    }
    if has_stack != 0 && !WriteStringWord(env, t, SerTValTmp2, body) {
        return false
    }
    return true
}

CollectSerializableKeys(env: mut runtime.Env, a: &Arena, t: &runtime.Temps, obj_slot: u64, out_slot: u64): bool {
    var sc := a.Sub() else {
        _ = runtime.InternalIn(env)
        return false
    }
    defer sc.Free()
    var indexes := List[u32].New(&sc)
    var names := List[word.Value].New(&sc)
    runtime.OwnPropertyKeys(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), mut indexes, mut names) else {
        return PropagateOrInternal(env)
    }
    if !runtime.NewListIn(env, t, out_slot) {
        return false
    }
    var n: u32 = 0
    idx_items := indexes.Items()
    for i in 0..idx_items.Len() {
        if Poll(env, Cast[u64](i)) == word.Term {
            return false
        }
        k := idx_items[i]
        kv := if k <= 0x7FFF_FFFF { word.BoxInt32(Trunc[i32](k)) } else { object.IndexString(env, k) }
        if word.IsSentinel(kv) {
            return false
        }
        if !runtime.SetItemIn(env, t, out_slot, n, kv) {
            return false
        }
        n = n +% 1
    }
    // Root `names` in `SerTValTmp` across `SetItemIn`? Wait: non-symbol names are atoms (never move, T14),
    // and we copy them into `out_slot` immediately. Still, keep a simple scratch list of u32s? Actually `names`
    // holds atoms (never GC-moved) and symbols (skipped). To satisfy CS38 cleanly, copy strings to `out_slot`
    // via a temporary or note `names` in `sc` contains atoms. Wait: `SetItemIn` takes `mut Env`, so reading
    // `names` after `SetItemIn` could look like a raw `word.Value` across `mut Env` to `oct_lint`!
    // Copy non-symbol atom cage indexes (`u32`) into a `List[u32]` in `sc` first!
    var atom_ids := List[u32].New(&sc)
    name_items := names.Items()
    for j in 0..name_items.Len() {
        w := name_items[j]
        if word.IsString(w) {
            _ = atom_ids.Push(word.RefIndex(w)) else {
                _ = runtime.InternalIn(env)
                return false
            }
        }
    }
    atom_slice := atom_ids.Items()
    for j in 0..atom_slice.Len() {
        if Poll(env, Cast[u64](j)) == word.Term {
            return false
        }
        if !runtime.SetItemIn(env, t, out_slot, n, word.EncodeStringUnchecked(atom_slice[j])) {
            return false
        }
        n = n +% 1
    }
    return true
}

SerializeArray(
    env: mut runtime.Env,
    a: &Arena,
    t: &runtime.Temps,
    body: mut WireWriter,
    work_stack: mut List[SerFrame],
    st: mut SerState,
): bool {
    if !AssignObjectId(env, t, st) {
        return false
    }
    var h := runtime.HeapOf(mut *env.s)
    arr_len := elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, SerTCurVal)))
    st.record_count = st.record_count +% 1
    if !body.Byte(TagArray) || !body.Leb(u64(arr_len)) {
        _ = runtime.InternalIn(env)
        return false
    }
    return PushPropsFrame(env, a, t, work_stack, st)
}

SerializeOrdinary(
    env: mut runtime.Env,
    a: &Arena,
    t: &runtime.Temps,
    body: mut WireWriter,
    work_stack: mut List[SerFrame],
    st: mut SerState,
): bool {
    if !AssignObjectId(env, t, st) {
        return false
    }
    st.record_count = st.record_count +% 1
    if !body.Byte(TagObject) {
        _ = runtime.InternalIn(env)
        return false
    }
    return PushPropsFrame(env, a, t, work_stack, st)
}

PushPropsFrame(env: mut runtime.Env, a: &Arena, t: &runtime.Temps, work_stack: mut List[SerFrame], st: mut SerState): bool {
    if !CollectSerializableKeys(env, a, t, SerTCurVal, SerTKeysTmp) {
        return false
    }
    slot := st.frame_top
    base := slot *% 2
    if !runtime.SetItemIn(env, t, SerTFrameObjs, base, t.Load(&*env.vs, SerTCurVal)) || !runtime.SetItemIn(env, t, SerTFrameObjs, base +% 1, t.Load(&*env.vs, SerTKeysTmp)) {
        return false
    }
    var h := runtime.HeapOf(mut *env.s)
    key_count := elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, SerTKeysTmp)))
    st.frame_top = slot +% 1
    _ = work_stack.Push(SerFrame(kind: SerFrameKind.Props, start: slot, pos: 0, end: key_count)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

WriteStringWord(env: mut runtime.Env, t: &runtime.Temps, str_slot: u64, body: mut WireWriter): bool {
    flat := env.s.Flatten(word.RefIndex(t.Load(&*env.vs, str_slot))) else {
        _ = runtime.InternalIn(env)
        return false
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        _ = runtime.InternalIn(env)
        return false
    }
    bs := cl.SpanBytes(span) else {
        _ = runtime.InternalIn(env)
        return false
    }
    ascii := simd.IsAscii(bs)
    if !body.StrHeaderAndBytes(bs, ascii) {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

WriteBigIntWord(env: &runtime.Env, bi_idx: u32, body: mut WireWriter): bool {
    cl := bigint.Cells(c: env.s.c, bt: &*env.s.bt)
    n := cl.LimbCount(bi_idx)
    sign: u8 = if n > 0 && cl.IsNegative(bi_idx) { 1 } else { 0 }
    if !body.Byte(sign) || !body.Leb(n) {
        return false
    }
    var i: u64 = 0
    for i < n {
        if !body.U64LE(cl.Limb(bi_idx, n, i)) {
            return false
        }
        i = i +% 1
    }
    return true
}
