// Why: HTML StructuredSerializeInternal and StructuredSerializeWithTransfer must handle arbitrarily deep graphs without Mk call-stack recursion.
// What: SerFrameKind, SerFrame, SerState, and SerializeEntry, plus transfer-list validation and commit helpers.
// How: drives serialization via an explicit arena worklist and VM-stack-rooted value stack, transferring buffers only after graph encoding succeeds.

import builtins.buffer
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import runtime
import tuning

const SerTSrcVal: u64 = 0
const SerTXferList: u64 = 1
const SerTMemory: u64 = 2
const SerTXferMap: u64 = 3
const SerTXferObjs: u64 = 4
const SerTValStack: u64 = 5
const SerTFrameObjs: u64 = 6
const SerTCurVal: u64 = 7
const SerTKeyTmp: u64 = 8
const SerTValTmp: u64 = 9
const SerTValTmp2: u64 = 10
const SerTKeysTmp: u64 = 11
const SerTempCount: u64 = 12

enum SerFrameKind: u8 {
    Value
    Seq
    Props
}

struct SerFrame {
    kind: SerFrameKind
    start: u32
    pos: u32
    end: u32
}

struct SerState {
    next_obj_id: u32
    xfer_base: u32
    record_count: u64
    val_top: u32
    frame_top: u32
    iter_count: u64
    for_storage: bool
    has_host: bool
}

/// Entry point for StructuredSerializeInternal / StructuredSerializeWithTransfer.
SerializeEntry(
    env: mut runtime.Env,
    a: &Arena,
    value: word.Value,
    transfer_list: word.Value,
    for_storage: bool,
    ctx: &SerializeContext,
    hooks: &HostSerializeHooks,
): ?SerializedRecord from a {
    var init: [SerTempCount]word.Value = [word.Undefined; SerTempCount]
    init[SerTSrcVal] = value
    init[SerTXferList] = transfer_list
    t := runtime.ReserveTopWith(env, init[..]) else {
        return none
    }
    defer runtime.Release(env, t)
    if !AllocCollectionCell(env, &t, SerTMemory, cell.InstanceMap, realm.IntrinsicId.MapProto) {
        return none
    }
    if !AllocCollectionCell(env, &t, SerTXferMap, cell.InstanceMap, realm.IntrinsicId.MapProto) {
        return none
    }
    if !runtime.NewListIn(env, &t, SerTXferObjs) || !runtime.NewListIn(env, &t, SerTValStack) || !runtime.NewListIn(env, &t, SerTFrameObjs) {
        return none
    }
    // HTML 2.7.8 steps 1-4: validate transfer list before serializing `value`.
    if !CollectTransferList(env, a, &t, hooks) {
        return none
    }

    var h0 := runtime.HeapOf(mut *env.s)
    xfer_base := elements.ArrayLength(&h0, word.RefIndex(t.Load(&*env.vs, SerTXferObjs)))
    var body := WireWriter.New(a)
    var work_stack := List[SerFrame].New(a)
    var shared_buffers := List[SharedBufferEntry].New(a)
    var public_refs := List[u32].New(a)
    var st := SerState(
        next_obj_id: 0,
        xfer_base: xfer_base,
        record_count: 0,
        val_top: 0,
        frame_top: 0,
        iter_count: 0,
        for_storage: for_storage,
        has_host: false,
    )

    if !SerializeBody(env, a, &t, ctx, hooks, mut body, mut work_stack, mut shared_buffers, mut public_refs, mut st) {
        for sb in shared_buffers.Items() {
            _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb.store_index))
        }
        return none
    }

    // HTML 2.7.8 step 8 / SZ4: detach transferables ONLY after the entire value serialized cleanly.
    var transfers := List[TransferEntry].New(a)
    var transfer_bytes := List[u8].New(a)
    if !CommitTransfers(env, a, &t, hooks, mut transfers, mut transfer_bytes, mut st) {
        for sb in shared_buffers.Items() {
            _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb.store_index))
        }
        return none
    }

    // Append transfer table to wire stream (transferred buffers/host objects first, then shared buffers).
    total_xfer_count := Cast[u64](transfers.Len()) +% Cast[u64](shared_buffers.Len())
    if !body.Leb(total_xfer_count) {
        for sb in shared_buffers.Items() {
            _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb.store_index))
        }
        _ = runtime.InternalIn(env)
        return none
    }
    for ti in 0..transfers.Len() {
        e := transfers.Items()[ti]
        if e.kind == TransferKindHost {
            name_slice := transfer_bytes.Items()[Cast[int](e.host_name_off)..Cast[int](e.host_name_off +% e.host_name_len)]
            if !body.Byte(TransferKindHost) || !body.StrHeaderAndBytes(name_slice, IsAllAscii(name_slice)) || !body.Leb(u64(e.host_version)) || !body.Leb(e.byte_len) {
                for sb in shared_buffers.Items() {
                    _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb.store_index))
                }
                _ = runtime.InternalIn(env)
                return none
            }
        } else {
            if !body.Byte(TransferKindBuffer) || !body.Leb(e.byte_len) || !body.Byte(if e.resizable { u8(1) } else { u8(0) }) {
                for sb in shared_buffers.Items() {
                    _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb.store_index))
                }
                _ = runtime.InternalIn(env)
                return none
            }
            if e.resizable && !body.Leb(e.max_byte_len) {
                for sb in shared_buffers.Items() {
                    _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb.store_index))
                }
                _ = runtime.InternalIn(env)
                return none
            }
        }
    }
    for si in 0..shared_buffers.Len() {
        sb := shared_buffers.Items()[si]
        if !body.Byte(TransferKindSharedBuffer) || !body.U32LE(sb.store_index) || !body.U32LE(sb.generation) || !body.Leb(sb.byte_len) || !body.Byte(if sb.growable { u8(1) } else { u8(0) }) {
            for sb2 in shared_buffers.Items() {
                _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb2.store_index))
            }
            _ = runtime.InternalIn(env)
            return none
        }
        if sb.growable && !body.Leb(sb.max_byte_len) {
            for sb2 in shared_buffers.Items() {
                _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb2.store_index))
            }
            _ = runtime.InternalIn(env)
            return none
        }
        if !body.U64LE(sb.html_cluster_key) {
            for sb2 in shared_buffers.Items() {
                _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb2.store_index))
            }
            _ = runtime.InternalIn(env)
            return none
        }
    }

    // Build final header + body.
    var header := WireWriter.New(a)
    var flags: u16 = 0
    if for_storage {
        flags = flags | FlagForStorage
    }
    if transfers.Len() > 0 {
        flags = flags | FlagHasTransfers
    }
    if shared_buffers.Len() > 0 {
        flags = flags | FlagHasShared
    }
    if st.has_host {
        flags = flags | FlagHasHost
    }
    if !header.Byte(FormatMagic0) || !header.Byte(FormatMagic1) || !header.Byte(FormatMagic2) || !header.Byte(FormatMagic3) || !header.U16LE(FormatVersion) || !header.U16LE(flags) || !header.Leb(st.record_count) {
        for sb in shared_buffers.Items() {
            _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb.store_index))
        }
        _ = runtime.InternalIn(env)
        return none
    }
    var out_bytes := List[u8].New(a)
    for b in header.buf.Items() {
        _ = out_bytes.Push(b) else {
            for sb in shared_buffers.Items() {
                _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb.store_index))
            }
            _ = runtime.InternalIn(env)
            return none
        }
    }
    for b in body.buf.Items() {
        _ = out_bytes.Push(b) else {
            for sb in shared_buffers.Items() {
                _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb.store_index))
            }
            _ = runtime.InternalIn(env)
            return none
        }
    }
    return some(SerializedRecord(
        bytes: out_bytes,
        transfers: transfers,
        transfer_bytes: transfer_bytes,
        shared_buffers: shared_buffers,
        public_refs: public_refs,
        source_oct_cluster_id: env.s.c.ClusterId(),
        for_storage: for_storage,
        shared_refs_released: false,
    ))
}

SerializeBody(
    env: mut runtime.Env,
    a: &Arena,
    t: &runtime.Temps,
    ctx: &SerializeContext,
    hooks: &HostSerializeHooks,
    body: mut WireWriter,
    work_stack: mut List[SerFrame],
    shared_buffers: mut List[SharedBufferEntry],
    public_refs: mut List[u32],
    st: mut SerState,
): bool {
    if !PushValStack(env, t, st, t.Load(&*env.vs, SerTSrcVal)) {
        return false
    }
    _ = work_stack.Push(SerFrame(kind: SerFrameKind.Value, start: 0, pos: 0, end: 0)) else {
        _ = runtime.InternalIn(env)
        return false
    }

    // SZ2: explicit worklist loop, zero recursion on value depth.
    for work_stack.Len() > 0 {
        if Poll(env, st.iter_count) == word.Term {
            return false
        }
        st.iter_count = st.iter_count +% 1
        top_idx := work_stack.Len() - 1
        f := work_stack.Items()[top_idx]
        match f.kind {
            SerFrameKind.Value {
                _ = work_stack.Pop()
                if !PopValStackInto(env, t, st, SerTCurVal) {
                    return false
                }
                if !SerializeCurVal(env, a, t, ctx, hooks, body, work_stack, shared_buffers, public_refs, st) {
                    return false
                }
            }
            SerFrameKind.Seq {
                if f.pos >= f.end {
                    _ = work_stack.Pop()
                    ClearValStackRange(env, t, f.start, f.end)
                    st.val_top = f.start
                } else {
                    v := runtime.ItemIn(env, t, SerTValStack, f.pos)
                    t.Store(mut *env.vs, SerTCurVal, v)
                    mut_items := work_stack.ItemsMut()
                    mut_items[top_idx].pos = f.pos +% 1
                    if !SerializeCurVal(env, a, t, ctx, hooks, body, work_stack, shared_buffers, public_refs, st) {
                        return false
                    }
                }
            }
            SerFrameKind.Props {
                if f.pos >= f.end {
                    _ = work_stack.Pop()
                    if !body.Byte(TagPropEnd) {
                        _ = runtime.InternalIn(env)
                        return false
                    }
                    base := f.start *% 2
                    _ = runtime.SetItemIn(env, t, SerTFrameObjs, base, word.Undefined)
                    _ = runtime.SetItemIn(env, t, SerTFrameObjs, base +% 1, word.Undefined)
                    if f.start +% 1 == st.frame_top {
                        st.frame_top = f.start
                    }
                } else {
                    mut_items := work_stack.ItemsMut()
                    mut_items[top_idx].pos = f.pos +% 1
                    if !StepPropsFrame(env, a, t, ctx, hooks, f.start, f.pos, body, work_stack, shared_buffers, public_refs, st) {
                        return false
                    }
                }
            }
        }
    }
    return true
}

PushValStack(env: mut runtime.Env, t: &runtime.Temps, st: mut SerState, v: word.Value): bool {
    if !runtime.SetItemIn(env, t, SerTValStack, st.val_top, v) {
        return false
    }
    st.val_top = st.val_top +% 1
    return true
}

PopValStackInto(env: mut runtime.Env, t: &runtime.Temps, st: mut SerState, dst_slot: u64): bool {
    if st.val_top == 0 {
        _ = runtime.InternalIn(env)
        return false
    }
    st.val_top = st.val_top -% 1
    v := runtime.ItemIn(env, t, SerTValStack, st.val_top)
    t.Store(mut *env.vs, dst_slot, v)
    return runtime.SetItemIn(env, t, SerTValStack, st.val_top, word.Undefined)
}

ClearValStackRange(env: mut runtime.Env, t: &runtime.Temps, start: u32, end: u32) {
    var i := start
    for i < end {
        _ = runtime.SetItemIn(env, t, SerTValStack, i, word.Undefined)
        i = i +% 1
    }
}

IsAllAscii(bs: []u8): bool {
    for b in bs {
        if b >= 0x80 {
            return false
        }
    }
    return true
}

/// HTML 2.7.8 steps 1-4: validates transfer_list items and records them in `SerTXferMap` and `SerTXferObjs`.
CollectTransferList(env: mut runtime.Env, a: &Arena, t: &runtime.Temps, hooks: &HostSerializeHooks): bool {
    xl := t.Load(&*env.vs, SerTXferList)
    if word.IsUndefined(xl) {
        return true
    }
    if !word.IsObject(xl) {
        _ = ThrowDataCloneError(env, "Transfer list must be an Array")
        return false
    }
    x_idx := word.RefIndex(xl)
    if env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, x_idx, cage.ObjectHeaderBytes)).instance_type != cell.InstanceArray {
        _ = ThrowDataCloneError(env, "Transfer list must be an Array")
        return false
    }
    var h := runtime.HeapOf(mut *env.s)
    xlen := elements.ArrayLength(&h, x_idx)
    var name_probe := List[u8].New(a)
    var i: u32 = 0
    for i < xlen {
        if Poll(env, Cast[u64](i)) == word.Term {
            return false
        }
        cur_xl := t.Load(&*env.vs, SerTXferList)
        item := runtime.GetProperty(env, word.RefIndex(cur_xl), prop.PropertyKey.Index(i: i), cur_xl)
        if word.IsSentinel(item) {
            return false
        }
        t.Store(mut *env.vs, SerTCurVal, item)
        if !word.IsObject(t.Load(&*env.vs, SerTCurVal)) {
            _ = ThrowDataCloneError(env, "Value in transfer list is not an object")
            return false
        }
        cur_idx := word.RefIndex(t.Load(&*env.vs, SerTCurVal))
        inst := env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, cur_idx, cage.ObjectHeaderBytes)).instance_type
        if inst == cell.InstanceSharedArrayBuffer {
            _ = ThrowDataCloneError(env, "SharedArrayBuffer cannot be transferred")
            return false
        }
        if inst == cell.InstanceArrayBuffer {
            if buffer.IsDetachedBuffer(&*env, cur_idx) {
                _ = ThrowDataCloneError(env, "Cannot transfer an already detached ArrayBuffer")
                return false
            }
        } else {
            var is_host_xfer := false
            if ct := hooks.can_transfer {
                name_probe.Clear()
                is_host_xfer = ct(env, t.Load(&*env.vs, SerTCurVal), hooks.ctx, mut name_probe)
                if runtime.TermPending(&*env) || !word.IsUndefined(env.s.agent_cx.pending) {
                    return false
                }
            }
            if !is_host_xfer || hooks.transfer.IsNone() {
                _ = ThrowDataCloneError(env, "Object in transfer list is not transferable")
                return false
            }
        }
        dup := IdentityMapGet(env, t, SerTXferMap, SerTCurVal)
        if !dup.ok {
            return false
        }
        if dup.found {
            _ = ThrowDataCloneError(env, "Duplicate object in transfer list")
            return false
        }
        if !IdentityMapSet(env, t, SerTXferMap, SerTCurVal, SerTValTmp, i) {
            return false
        }
        if !runtime.SetItemIn(env, t, SerTXferObjs, i, t.Load(&*env.vs, SerTCurVal)) {
            return false
        }
        i = i +% 1
    }
    return true
}

/// Validates no transferred buffer was detached mid-serialization, snapshots their bytes, and detaches them.
CommitTransfers(
    env: mut runtime.Env,
    a: &Arena,
    t: &runtime.Temps,
    hooks: &HostSerializeHooks,
    transfers: mut List[TransferEntry],
    transfer_bytes: mut List[u8],
    st: mut SerState,
): bool {
    var i: u32 = 0
    for {
        var h := runtime.HeapOf(mut *env.s)
        if i >= elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, SerTXferObjs))) {
            break
        }
        buf_val := runtime.ItemIn(env, t, SerTXferObjs, i)
        if !word.IsObject(buf_val) {
            _ = ThrowDataCloneError(env, "Invalid object in transfer list")
            return false
        }
        bidx := word.RefIndex(buf_val)
        inst := env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, bidx, cage.ObjectHeaderBytes)).instance_type
        if inst == cell.InstanceArrayBuffer && buffer.IsDetachedBuffer(&*env, bidx) {
            _ = ThrowDataCloneError(env, "Transferred ArrayBuffer was detached during serialization")
            return false
        }
        i = i +% 1
    }
    var name_buf := List[u8].New(a)
    var pay_buf := List[u8].New(a)
    i = 0
    for {
        var h := runtime.HeapOf(mut *env.s)
        if i >= elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, SerTXferObjs))) {
            break
        }
        bval := runtime.ItemIn(env, t, SerTXferObjs, i)
        buf_idx := word.RefIndex(bval)
        inst := env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, buf_idx, cage.ObjectHeaderBytes)).instance_type
        if inst == cell.InstanceArrayBuffer {
            meta := buffer.ReadBufferMeta(&*env, buf_idx)
            byte_len := buffer.MetaByteLen(meta)
            max_len := buffer.MetaMaxByteLen(meta)
            resizable := buffer.MetaResizable(meta)
            off := Cast[u64](transfer_bytes.Len())
            if byte_len > 0 {
                store_idx := buffer.BufferStoreIdx(&*env, buf_idx)
                if store_idx == 0 {
                    _ = runtime.InternalIn(env)
                    return false
                }
                store_size := buffer.BufferStoreSize(&*env, store_idx)
                var bi: u64 = 0
                for bi < byte_len {
                    if Poll(env, bi) == word.Term {
                        return false
                    }
                    _ = transfer_bytes.Push(buffer.ReadByte(&*env, store_idx, store_size, bi)) else {
                        _ = runtime.InternalIn(env)
                        return false
                    }
                    bi = bi +% 1
                }
            }
            _ = transfers.Push(TransferEntry(
                kind: TransferKindBuffer,
                offset: off,
                byte_len: byte_len,
                max_byte_len: max_len,
                resizable: resizable,
                host_name_off: 0,
                host_name_len: 0,
                host_version: 0,
            )) else {
                _ = runtime.InternalIn(env)
                return false
            }
        } else {
            tf := hooks.transfer else {
                _ = ThrowDataCloneError(env, "Host transfer callback unavailable")
                return false
            }
            name_buf.Clear()
            pay_buf.Clear()
            host_val := runtime.ItemIn(env, t, SerTXferObjs, i)
            res := tf(env, host_val, hooks.ctx, mut name_buf, mut pay_buf)
            if !res.matched || !res.ok {
                if !runtime.TermPending(&*env) && word.IsUndefined(env.s.agent_cx.pending) {
                    _ = ThrowDataCloneError(env, "Host object transfer failed")
                }
                return false
            }
            st.has_host = true
            name_off := Cast[u64](transfer_bytes.Len())
            for nb in name_buf.Items() {
                _ = transfer_bytes.Push(nb) else {
                    _ = runtime.InternalIn(env)
                    return false
                }
            }
            pay_off := Cast[u64](transfer_bytes.Len())
            for pb in pay_buf.Items() {
                _ = transfer_bytes.Push(pb) else {
                    _ = runtime.InternalIn(env)
                    return false
                }
            }
            _ = transfers.Push(TransferEntry(
                kind: TransferKindHost,
                offset: pay_off,
                byte_len: Cast[u64](pay_buf.Len()),
                max_byte_len: 0,
                resizable: false,
                host_name_off: name_off,
                host_name_len: Cast[u64](name_buf.Len()),
                host_version: res.version,
            )) else {
                _ = runtime.InternalIn(env)
                return false
            }
        }
        i = i +% 1
    }
    i = 0
    for {
        var h := runtime.HeapOf(mut *env.s)
        if i >= elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, SerTXferObjs))) {
            break
        }
        buf_idx := word.RefIndex(runtime.ItemIn(env, t, SerTXferObjs, i))
        inst := env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, buf_idx, cage.ObjectHeaderBytes)).instance_type
        if inst == cell.InstanceArrayBuffer {
            if !buffer.DetachArrayBuffer(env, buf_idx) {
                _ = runtime.InternalIn(env)
                return false
            }
        }
        i = i +% 1
    }
    return true
}

PropagateOrInternal(env: mut runtime.Env): bool {
    if !runtime.TermPending(&*env) && word.IsUndefined(env.s.agent_cx.pending) {
        _ = runtime.InternalIn(env)
    }
    return false
}

/// Steps one property of the active `Props` frame (`frame_slot`, `key_idx`).
StepPropsFrame(
    env: mut runtime.Env,
    a: &Arena,
    t: &runtime.Temps,
    ctx: &SerializeContext,
    hooks: &HostSerializeHooks,
    frame_slot: u32,
    key_idx: u32,
    body: mut WireWriter,
    work_stack: mut List[SerFrame],
    shared_buffers: mut List[SharedBufferEntry],
    public_refs: mut List[u32],
    st: mut SerState,
): bool {
    base := frame_slot *% 2
    keys_arr := runtime.ItemIn(env, t, SerTFrameObjs, base +% 1)
    t.Store(mut *env.vs, SerTKeysTmp, keys_arr)
    key_val := runtime.ItemIn(env, t, SerTKeysTmp, key_idx)
    t.Store(mut *env.vs, SerTKeyTmp, key_val)
    pkey := KeyOfKeyVal(env, t, SerTKeyTmp) else {
        return false
    }
    obj_val := runtime.ItemIn(env, t, SerTFrameObjs, base)
    desc := runtime.GetOwnProperty(env, word.RefIndex(obj_val), pkey) else err {
        _ = err
        return PropagateOrInternal(env)
    }
    d := desc else {
        return true
    }
    if (d.attrs & shape.AttrEnumerable) == 0 {
        return true
    }
    // Recompute pkey and reload obj_val in case GetOwnProperty allocated (e.g. StringWrapper).
    pkey2 := KeyOfKeyVal(env, t, SerTKeyTmp) else {
        return false
    }
    cur_obj := runtime.ItemIn(env, t, SerTFrameObjs, base)
    prop_val := runtime.GetProperty(env, word.RefIndex(cur_obj), pkey2, cur_obj)
    if word.IsSentinel(prop_val) {
        return false
    }
    t.Store(mut *env.vs, SerTCurVal, prop_val)
    if !EmitKeyRecord(env, t, SerTKeyTmp, body, st) {
        return false
    }
    return SerializeCurVal(env, a, t, ctx, hooks, body, work_stack, shared_buffers, public_refs, st)
}

KeyOfKeyVal(env: mut runtime.Env, t: &runtime.Temps, key_slot: u64): ?prop.PropertyKey {
    kv := t.Load(&*env.vs, key_slot)
    if word.IsInt32(kv) {
        return some(prop.PropertyKey.Index(i: Cast[u32](word.UnboxInt32(kv))))
    }
    pk := prop.ToPropertyKey(mut *env.s, env.atoms, kv) else {
        _ = runtime.InternalIn(env)
        return none
    }
    res := pk else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(res)
}

EmitKeyRecord(env: mut runtime.Env, t: &runtime.Temps, key_slot: u64, body: mut WireWriter, st: mut SerState): bool {
    kv := t.Load(&*env.vs, key_slot)
    if word.IsInt32(kv) {
        st.record_count = st.record_count +% 1
        if !body.Byte(TagInt32) || !body.Sleb(i64(word.UnboxInt32(kv))) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    st.record_count = st.record_count +% 1
    if !body.Byte(TagString) {
        _ = runtime.InternalIn(env)
        return false
    }
    return WriteStringWord(env, t, key_slot, body)
}

/// Serializes `t[SerTCurVal]` (primitive immediately, or Object with cycle check + worklist push).
SerializeCurVal(
    env: mut runtime.Env,
    a: &Arena,
    t: &runtime.Temps,
    ctx: &SerializeContext,
    hooks: &HostSerializeHooks,
    body: mut WireWriter,
    work_stack: mut List[SerFrame],
    shared_buffers: mut List[SharedBufferEntry],
    public_refs: mut List[u32],
    st: mut SerState,
): bool {
    v := t.Load(&*env.vs, SerTCurVal)
    if !word.IsObject(v) {
        return SerializePrimitive(env, t, ctx, SerTCurVal, body, public_refs, st)
    }
    // Check memory record for existing object reference (SZ3).
    seen := IdentityMapGet(env, t, SerTMemory, SerTCurVal)
    if !seen.ok {
        return false
    }
    if seen.found {
        st.record_count = st.record_count +% 1
        if !body.Byte(TagBackRef) || !body.Leb(u64(seen.id)) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    idx := word.RefIndex(t.Load(&*env.vs, SerTCurVal))
    inst := env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)).instance_type
    return SerializeObject(env, a, t, ctx, hooks, inst, body, work_stack, shared_buffers, st)
}

TryPublishPublicRef(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ctx: &SerializeContext,
    val_slot: u64,
    is_string: bool,
): ?u32 {
    if !ctx.allow_public_refs {
        return none
    }
    if ctx.target_oct_cluster_id != 0 && ctx.target_oct_cluster_id != u64(env.s.c.ClusterId()) {
        return none
    }
    if pf := ctx.publish_fn {
        pub := pf(env, t.Load(&*env.vs, val_slot)) else {
            return none
        }
        if pub != 0 && IsValidPublicRefCell(&*env, pub, is_string, !is_string) {
            return some(pub)
        }
        return none
    }
    if env.realm.PublishHooks().publish_cell.IsSome() {
        pub := env.realm.PublishHooks().InvokePublishCell(word.RefIndex(t.Load(&*env.vs, val_slot)))
        if pub != 0 && IsValidPublicRefCell(&*env, pub, is_string, !is_string) {
            return some(pub)
        }
    }
    return none
}

SerializePrimitive(
    env: mut runtime.Env,
    t: &runtime.Temps,
    ctx: &SerializeContext,
    val_slot: u64,
    body: mut WireWriter,
    public_refs: mut List[u32],
    st: mut SerState,
): bool {
    v := t.Load(&*env.vs, val_slot)
    if word.IsUndefined(v) {
        st.record_count = st.record_count +% 1
        if !body.Byte(TagUndefined) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    if word.IsNull(v) {
        st.record_count = st.record_count +% 1
        if !body.Byte(TagNull) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    if v == word.False {
        st.record_count = st.record_count +% 1
        if !body.Byte(TagFalse) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    if v == word.True {
        st.record_count = st.record_count +% 1
        if !body.Byte(TagTrue) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    if word.IsInt32(v) {
        st.record_count = st.record_count +% 1
        if !body.Byte(TagInt32) || !body.Sleb(i64(word.UnboxInt32(v))) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    if word.IsDouble(v) {
        st.record_count = st.record_count +% 1
        if !body.Byte(TagNumber) || !body.F64(word.UnboxDouble(v)) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    if word.IsString(v) {
        if !st.for_storage && ctx.allow_public_refs {
            flat := env.s.Flatten(word.RefIndex(t.Load(&*env.vs, val_slot))) else {
                _ = runtime.InternalIn(env)
                return false
            }
            t.Store(mut *env.vs, val_slot, word.EncodeStringUnchecked(flat))
            if u64(env.s.Cells().ByteLen(flat)) > tuning.SerializePublicRefThresholdBytes {
                if pub_idx := TryPublishPublicRef(env, t, ctx, val_slot, true) {
                    st.record_count = st.record_count +% 1
                    _ = public_refs.Push(pub_idx) else {
                        _ = runtime.InternalIn(env)
                        return false
                    }
                    if !body.Byte(TagPublicRef) || !body.Leb(u64(pub_idx)) {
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
        st.record_count = st.record_count +% 1
        if !body.Byte(TagString) {
            _ = runtime.InternalIn(env)
            return false
        }
        return WriteStringWord(env, t, val_slot, body)
    }
    if word.IsBigInt(v) {
        if !st.for_storage && ctx.allow_public_refs {
            n := bigint.Cells(c: env.s.c, bt: &*env.s.bt).LimbCount(word.RefIndex(t.Load(&*env.vs, val_slot)))
            if (n << 3) > tuning.SerializePublicRefThresholdBytes {
                if pub_idx := TryPublishPublicRef(env, t, ctx, val_slot, false) {
                    st.record_count = st.record_count +% 1
                    _ = public_refs.Push(pub_idx) else {
                        _ = runtime.InternalIn(env)
                        return false
                    }
                    if !body.Byte(TagPublicRef) || !body.Leb(u64(pub_idx)) {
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
        st.record_count = st.record_count +% 1
        if !body.Byte(TagBigInt) || !WriteBigIntWord(&*env, word.RefIndex(t.Load(&*env.vs, val_slot)), body) {
            _ = runtime.InternalIn(env)
            return false
        }
        return true
    }
    if word.IsSymbol(v) {
        _ = ThrowDataCloneError(env, "Symbol cannot be cloned")
        return false
    }
    _ = ThrowDataCloneError(env, "Unsupported value cannot be cloned")
    return false
}
