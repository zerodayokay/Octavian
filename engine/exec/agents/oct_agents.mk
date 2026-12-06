// Why: the `"octavian:agents"` JS module needs Io-free helpers for host native offsets, message packing, and function isolation.
// What: Offset* native offsets, ReplySpawnDoneByte/ReplyAgentExitByte, CreateAgentTerminatedError, ThrowAgentTerminatedError, ReadUtf8, PostTransferExceedsBudget, ReleasePackedBlockSharedRefs, SerializeForPost, DeserializePayload, and IsolateFunction.
// How: keeps all execution Io-free inside oct_exec.agents while upper layers register thin HostNative wrappers and service-pipe dispatch.

import builtins.buffer
import oct_front.lumen
import oct_front.prism
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import runtime
import serialize

// Synthetic `"octavian:agents"` JS module implementation.
// Sits Io-free in `oct_exec.agents`; upper embedder layers register the thin HostNative entrypoints
// and run the `SvcPipe` host task bridging cluster state and `Io`.

/// Host native offset: `Agent.spawn`.
export const OffsetAgentSpawn: u32 = 4
/// Host native offset: `Agent.prototype.post`.
export const OffsetAgentPost: u32 = 5
/// Host native offset: `Agent.prototype.call`.
export const OffsetAgentCall: u32 = 6
/// Host native offset: `Agent.prototype.terminate`.
export const OffsetAgentTerminate: u32 = 7
/// Host native offset: `get Agent.prototype.closed`.
export const OffsetAgentClosedGet: u32 = 8
/// Host native offset: `self.close`.
export const OffsetSelfClose: u32 = 9
/// Host native offset: `get self.onmessage`.
export const OffsetSelfOnmessageGet: u32 = 10
/// Host native offset: `set self.onmessage`.
export const OffsetSelfOnmessageSet: u32 = 11
/// Host native offset: `hardwareConcurrency`.
export const OffsetHardwareConcurrency: u32 = 12
/// Host native offset: `isShared`.
export const OffsetIsShared: u32 = 13
/// Host native offset: `share`.
export const OffsetShare: u32 = 14
/// Host native offset: `isolated`.
export const OffsetIsolated: u32 = 15
/// Host native offset: `scope`.
export const OffsetScope: u32 = 16
/// Host native offset: `scope.run`.
export const OffsetScopeRun: u32 = 17
/// Host native offset: async `call` Promise resolve callback.
export const OffsetCallAsyncResolve: u32 = 18
/// Host native offset: async `call` Promise reject callback.
export const OffsetCallAsyncReject: u32 = 19
/// Host native offset: `scope` Promise resolve callback.
export const OffsetScopeThenResolve: u32 = 20
/// Host native offset: `scope` Promise reject callback.
export const OffsetScopeThenReject: u32 = 21
/// Host native offset: `scope.run` worker completion callback.
export const OffsetScopeRunDone: u32 = 22
/// Total number of `octavian:agents` host native entries registered.
export const OctAgentsNativeCount: u32 = 19

/// Call request target modes (`agent.call(fn, ...)` vs `agent.call("name", ...)`).
const CallTargetIsolatedFn: u8 = 1
const CallTargetNamedExport: u8 = 2

/// Reply sub-byte: child spawn evaluation completed.
export const ReplySpawnDoneByte: u8 = 10
/// Reply sub-byte: target agent exited (`terminate` / `closed`).
export const ReplyAgentExitByte: u8 = 11

/// Arg wire kinds in `InboxRecordKind.Call` payloads.
const CallArgPublicRef: u8 = 1
const CallArgSerialized: u8 = 2

/// Property attributes for non-enumerable internal metadata slots.
const HiddenAttrs: u8 = 0
/// Property attributes for exported module namespace properties.
const ExportAttrs: u8 = shape.AttrEnumerable | shape.AttrConfigurable
const MethodAttrs: u8 = shape.AttrWritable | shape.AttrConfigurable

InternStr(env: mut runtime.Env, text: str): ?u32 {
    atom := env.s.InternBytes(env.atoms, text.AsBytes()) else { return none }
    return some(atom)
}

JsStr(env: mut runtime.Env, text: str): word.Value {
    atom := env.s.InternBytes(env.atoms, text.AsBytes()) else { return runtime.InternalIn(env) }
    return word.EncodeStringUnchecked(atom)
}

MakeHostFn(env: mut runtime.Env, rel_offset: u32, name: str, arity: u32): word.Value {
    atom := InternStr(env, name) else { return runtime.InternalIn(env) }
    idx := env.jobs.NativeBase() +% rel_offset
    return runtime.NewBuiltinFunction(env, env.natives.Index(idx), atom, arity, false) else err {
        return runtime.Fault(env, err)
    }
}

DefineDataProp(env: mut runtime.Env, obj: word.Value, name: str, val: word.Value, attrs: u8): bool {
    if !word.IsObject(obj) {
        return false
    }
    t := runtime.ReserveTopWith(env, [obj, val][..]) else { return false }
    defer runtime.Release(env, t)
    atom := InternStr(env, name) else { return false }
    pk := prop.AtomPropertyKey(env.s.Cells(), atom)
    desc := runtime.DataDescriptor(t.Load(&*env.vs, 1), attrs)
    res := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), pk, &desc)
    return !word.IsSentinel(res)
}

DefineAccessorProp(env: mut runtime.Env, obj: word.Value, name: str, get_fn: word.Value, set_fn: word.Value): bool {
    if !word.IsObject(obj) {
        return false
    }
    t := runtime.ReserveTopWith(env, [obj, get_fn, set_fn][..]) else { return false }
    defer runtime.Release(env, t)
    atom := InternStr(env, name) else { return false }
    pk := prop.AtomPropertyKey(env.s.Cells(), atom)
    desc := runtime.AccessorDescriptor(
        t.Load(&*env.vs, 1),
        t.Load(&*env.vs, 2),
        shape.AttrEnumerable | shape.AttrConfigurable,
    )
    res := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), pk, &desc)
    return !word.IsSentinel(res)
}

/// Safe upward publish callback for `TagPublicRef`.
AgentsClusterPublish(env: mut runtime.Env, x: word.Value): ?u32 {
    pr := PublishToPublicRef(env, x) else {
        return none
    }
    return some(pr.Index())
}

/// Creates a JS `Error("Agent terminated")` with `.name = "AgentTerminatedError"`.
export CreateAgentTerminatedError(env: mut runtime.Env): word.Value {
    err_v := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ErrorProto)
    if word.IsSentinel(err_v) {
        return err_v
    }
    t := runtime.ReserveTopWith(env, [err_v][..]) else { return word.Exc }
    defer runtime.Release(env, t)
    nm := JsStr(env, "AgentTerminatedError")
    if word.IsSentinel(nm) {
        return nm
    }
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "name", nm, shape.AttrWritable | shape.AttrConfigurable)
    msg := JsStr(env, "Agent terminated")
    if word.IsSentinel(msg) {
        return msg
    }
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "message", msg, shape.AttrWritable | shape.AttrConfigurable)
    return t.Load(&*env.vs, 0)
}

/// Throws `AgentTerminatedError` on `env` and returns `word.Exc` (`04 12.2`, `04 6`).
export ThrowAgentTerminatedError(env: mut runtime.Env): word.Value {
    err_v := CreateAgentTerminatedError(env)
    if word.IsSentinel(err_v) {
        return err_v
    }
    env.s.agent_cx.pending = err_v
    return word.Exc
}

/// Throws `DataCloneError` / `TypeError` for serialization failures.
export ReadUtf8(env: mut runtime.Env, a: &Arena, v: word.Value): ?str from a {
    if !word.IsString(v) {
        return none
    }
    flat := env.s.Flatten(word.RefIndex(v)) else { return none }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else { return none }
    var buf := a.Slice[u8](Cast[int](span.len)) else { return none }
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[..])
    s := str.From(buf[..]) else { return none }
    return some(s)
}

WriteU8(b: mut List[u8], v: u8): bool {
    b.Push(v) else { return false }
    return true
}

WriteBytes(b: mut List[u8], slice: []u8): bool {
    for x in slice {
        b.Push(x) else { return false }
    }
    return true
}

WriteU32(b: mut List[u8], v: u32): bool {
    if !WriteU8(b, Trunc[u8](v & 0xFF)) { return false }
    if !WriteU8(b, Trunc[u8]((v >> 8) & 0xFF)) { return false }
    if !WriteU8(b, Trunc[u8]((v >> 16) & 0xFF)) { return false }
    return WriteU8(b, Trunc[u8]((v >> 24) & 0xFF))
}

WriteU64(b: mut List[u8], v: u64): bool {
    if !WriteU32(b, Trunc[u32](v & 0xFFFF_FFFF)) { return false }
    return WriteU32(b, Trunc[u32](v >> 32))
}

BufReadU8(bytes: []u8, off: mut int): ?u8 {
    cur := *off
    if cur >= bytes.Len() {
        return none
    }
    v := bytes[cur]
    *off = cur + 1
    return some(v)
}

BufReadU32(bytes: []u8, off: mut int): ?u32 {
    cur := *off
    if cur + 4 > bytes.Len() {
        return none
    }
    b0 := u32(bytes[cur])
    b1 := u32(bytes[cur + 1]) << 8
    b2 := u32(bytes[cur + 2]) << 16
    b3 := u32(bytes[cur + 3]) << 24
    *off = cur + 4
    return some(b0 | b1 | b2 | b3)
}

BufReadU64(bytes: []u8, off: mut int): ?u64 {
    lo := BufReadU32(bytes, off) else { return none }
    hi := BufReadU32(bytes, off) else { return none }
    return some(u64(lo) | (u64(hi) << 32))
}

/// Encodes a `serialize.SerializedRecord` into `out_bytes` + `out_refs` + `out_blocks` (`SZ5`, `SZ8`).
PackSerializedRecord(
    env: &runtime.Env,
    srec: &serialize.SerializedRecord,
    out_bytes: mut List[u8],
    out_refs: mut List[u64],
    out_blocks: mut List[u64],
): bool {
    if !WriteU32(out_bytes, srec.source_oct_cluster_id) { return false }
    if !WriteU8(out_bytes, if srec.for_storage { 1 } else { 0 }) { return false }
    if !WriteU32(out_bytes, Trunc[u32](srec.bytes.Len())) { return false }
    if !WriteBytes(out_bytes, srec.bytes.Items()) { return false }
    if !WriteU32(out_bytes, Trunc[u32](srec.transfers.Len())) { return false }
    for tr in srec.transfers.Items() {
        if !WriteU8(out_bytes, tr.kind) { return false }
        if !WriteU64(out_bytes, tr.offset) { return false }
        if !WriteU64(out_bytes, tr.byte_len) { return false }
        if !WriteU64(out_bytes, tr.max_byte_len) { return false }
        if !WriteU8(out_bytes, if tr.resizable { 1 } else { 0 }) { return false }
        if !WriteU64(out_bytes, tr.host_name_off) { return false }
        if !WriteU64(out_bytes, tr.host_name_len) { return false }
        if !WriteU32(out_bytes, tr.host_version) { return false }
    }
    if !WriteU32(out_bytes, Trunc[u32](srec.transfer_bytes.Len())) { return false }
    if !WriteBytes(out_bytes, srec.transfer_bytes.Items()) { return false }
    if !WriteU32(out_bytes, Trunc[u32](srec.shared_buffers.Len())) { return false }
    for sb in srec.shared_buffers.Items() {
        if !WriteU32(out_bytes, sb.store_index) { return false }
        if !WriteU32(out_bytes, sb.generation) { return false }
        if !WriteU64(out_bytes, sb.byte_len) { return false }
        if !WriteU64(out_bytes, sb.max_byte_len) { return false }
        if !WriteU8(out_bytes, if sb.growable { 1 } else { 0 }) { return false }
        if !WriteU64(out_bytes, sb.html_cluster_key) { return false }
        sb_flags := u64(1) | (if sb.growable { u64(2) } else { u64(0) })
        out_blocks.Push(Cast[u64](sb.store_index)) else { return false }
        out_blocks.Push(Cast[u64](sb.generation)) else { return false }
        out_blocks.Push(sb.byte_len) else { return false }
        out_blocks.Push(sb.max_byte_len) else { return false }
        out_blocks.Push(sb_flags) else { return false }
    }
    if !WriteU32(out_bytes, Trunc[u32](srec.public_refs.Len())) { return false }
    for r in srec.public_refs.Items() {
        if !WriteU32(out_bytes, r) { return false }
        sid := env.s.bt.CellLoadShapeId(env.s.c, r, cage.CellHeaderBytes)
        pw := if sid == string.FormFlat || sid == string.FormSlice {
            word.EncodeStringUnchecked(r)
        } else {
            word.EncodeBigIntUnchecked(r)
        }
        out_refs.Push(pw) else { return false }
    }
    return true
}

/// Unpacks a `SerializedRecord` packed by `PackSerializedRecord` (`SZ5`, `SZ8`).
UnpackSerializedRecord(a: &Arena, bytes: []u8, off: mut int): ?serialize.SerializedRecord from a {
    cid := BufReadU32(bytes, off) else { return none }
    for_st := (BufReadU8(bytes, off) else { 0 }) != 0
    blen := Cast[int](BufReadU32(bytes, off) else { return none })
    cur0 := *off
    if blen < 0 || cur0 + blen > bytes.Len() {
        return none
    }
    var b_list := List[u8].New(a)
    for i in 0..blen {
        b_list.Push(bytes[cur0 + i]) else { return none }
    }
    *off = cur0 + blen

    tlen := Cast[int](BufReadU32(bytes, off) else { return none })
    if tlen < 0 || Cast[u64](tlen) > Cast[u64](bytes.Len() - *off) / 46 {
        return none
    }
    var tr_list := List[serialize.TransferEntry].New(a)
    for _ in 0..tlen {
        tk := BufReadU8(bytes, off) else { return none }
        to := BufReadU64(bytes, off) else { return none }
        tb := BufReadU64(bytes, off) else { return none }
        tm := BufReadU64(bytes, off) else { return none }
        tr := (BufReadU8(bytes, off) else { 0 }) != 0
        hno := BufReadU64(bytes, off) else { return none }
        hnl := BufReadU64(bytes, off) else { return none }
        hv := BufReadU32(bytes, off) else { return none }
        tr_list.Push(serialize.TransferEntry(
            kind: tk,
            offset: to,
            byte_len: tb,
            max_byte_len: tm,
            resizable: tr,
            host_name_off: hno,
            host_name_len: hnl,
            host_version: hv,
        )) else { return none }
    }

    tblen := Cast[int](BufReadU32(bytes, off) else { return none })
    cur1 := *off
    if tblen < 0 || cur1 + tblen > bytes.Len() {
        return none
    }
    var tb_list := List[u8].New(a)
    for i in 0..tblen {
        tb_list.Push(bytes[cur1 + i]) else { return none }
    }
    *off = cur1 + tblen

    sblen := Cast[int](BufReadU32(bytes, off) else { return none })
    if sblen < 0 || Cast[u64](sblen) > Cast[u64](bytes.Len() - *off) / 29 {
        return none
    }
    var sb_list := List[serialize.SharedBufferEntry].New(a)
    for _ in 0..sblen {
        si := BufReadU32(bytes, off) else { return none }
        gen_ := BufReadU32(bytes, off) else { return none }
        sb_bl := BufReadU64(bytes, off) else { return none }
        sb_mbl := BufReadU64(bytes, off) else { return none }
        gr := (BufReadU8(bytes, off) else { 0 }) != 0
        hk := BufReadU64(bytes, off) else { return none }
        sb_list.Push(serialize.SharedBufferEntry(
            store_index: si,
            generation: gen_,
            byte_len: sb_bl,
            max_byte_len: sb_mbl,
            growable: gr,
            html_cluster_key: hk,
        )) else { return none }
    }

    prlen := Cast[int](BufReadU32(bytes, off) else { return none })
    if prlen < 0 || Cast[u64](prlen) > Cast[u64](bytes.Len() - *off) / 4 {
        return none
    }
    var pr_list := List[u32].New(a)
    for _ in 0..prlen {
        p := BufReadU32(bytes, off) else { return none }
        pr_list.Push(p) else { return none }
    }
    return some(serialize.SerializedRecord(
        bytes: b_list,
        transfers: tr_list,
        transfer_bytes: tb_list,
        shared_buffers: sb_list,
        public_refs: pr_list,
        source_oct_cluster_id: cid,
        for_storage: for_st,
        shared_refs_released: false,
    ))
}

FlatStringByteLen(env: mut runtime.Env, sidx: u32): u64 {
    flat := env.s.Flatten(sidx) else { return 0 }
    return Cast[u64](env.s.Cells().ByteLen(flat))
}

ReadFastTransferArrayInfo(env: mut runtime.Env, arr_idx: u32): ?u32 {
    var oh := runtime.HeapOf(mut *env.s)
    sid := oh.ShapeId(arr_idx)
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceArray || (rec.flags & shape.ShapeFlagDictionary) != 0 || rec.prop_count > 1 {
        return none
    }
    kind := elements.ReadStore(&oh, arr_idx).kind
    if kind != elements.KindPackedRef32 && kind != elements.KindPackedAny && kind != elements.KindHoleyRef32 && kind != elements.KindHoleyAny {
        return none
    }
    return some(elements.ArrayLength(&oh, arr_idx))
}

ReadFastTransferElem(env: mut runtime.Env, arr_idx: u32, i: u32): ?u32 {
    var oh := runtime.HeapOf(mut *env.s)
    el := elements.GetElement(&oh, arr_idx, i) else { return none }
    if !word.IsObject(el) {
        return none
    }
    el_idx := word.RefIndex(el)
    el_inst := env.ss.GetShape(oh.ShapeId(el_idx)).instance_type
    if el_inst != cell.InstanceArrayBuffer {
        return none
    }
    return some(el_idx)
}

/// Checks whether `post(val, tr)` exceeds `rem` bytes (`queueLimit`) BEFORE detaching transfer `ArrayBuffer`s (`04 6`).
export PostTransferExceedsBudget(env: mut runtime.Env, t: &runtime.Temps, val_slot: u64, tr_slot: u64, rem: u64): bool {
    tr := t.Load(&*env.vs, tr_slot)
    if !word.IsObject(tr) {
        return false
    }
    arr_idx := word.RefIndex(tr)
    n := ReadFastTransferArrayInfo(env, arr_idx) else {
        return false
    }
    if n == 0 {
        return false
    }
    var total_xfer: u64 = 0
    for i in 0..n {
        el_idx := ReadFastTransferElem(env, arr_idx, i) else {
            return false
        }
        if buffer.IsDetachedBuffer(&*env, el_idx) {
            return false
        }
        bl := buffer.MetaByteLen(buffer.ReadBufferMeta(&*env, el_idx))
        if bl > 0xFFFF_FFFF_FFFF_FFFF -% total_xfer {
            return true
        }
        total_xfer = total_xfer +% bl
    }
    if total_xfer > rem || (rem -% total_xfer) < 48 {
        return true
    }
    if rem < 1_048_576 {
        ctx := serialize.SerializeContext(
            allow_shared: true,
            allow_public_refs: true,
            cross_origin_isolated: none,
            html_cluster_key: env.realm.HtmlClusterKey(),
            target_html_cluster_key: none,
            target_oct_cluster_id: u64(env.s.c.ClusterId()),
            publish_fn: some(AgentsClusterPublish),
        )
        var sc := env.scratch.Sub() else {
            return false
        }
        defer sc.Free()
        var dry_srec := serialize.StructuredSerializeForCluster(env, &sc, t.Load(&*env.vs, val_slot), word.Undefined, false, &ctx) else {
            _ = runtime.TakePending(env)
            return false
        }
        sb_n := Cast[u64](dry_srec.shared_buffers.Len())
        pr_n := Cast[u64](dry_srec.public_refs.Len())
        b_n := Cast[u64](dry_srec.bytes.Len())
        dry_srec.ReleaseSharedRefs(env)
        base_packed := u64(21) +% b_n +% sb_n *% u64(33) +% pr_n *% u64(4) +% Cast[u64](n) *% u64(16)
        if base_packed > rem {
            return true
        }
        if b_n < total_xfer && (base_packed > rem -% total_xfer) {
            return true
        }
    }
    return false
}

/// Releases retained `SharedArrayBuffer` store refcounts recorded in packed `block_words` when a post/call fails (`A48`).
export ReleasePackedBlockSharedRefs(env: mut runtime.Env, block_words: []u64) {
    var i := 0
    for i + 4 < block_words.Len() {
        if (block_words[i + 4] & 1) != 0 {
            st_idx := trusted.StoreIndex(raw: Trunc[u32](block_words[i]))
            _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, st_idx)
        }
        i += 5
    }
}

/// Serializes `value` for `agent.post(value, transfer)` (`SZ8`), updating `PostSerializeStats` debug counters.
export SerializeForPost(
    env: mut runtime.Env,
    value: word.Value,
    transfer_list: word.Value,
    out_bytes: mut List[u8],
    out_refs: mut List[u64],
    out_blocks: mut List[u64],
): bool {
    t := runtime.ReserveTopWith(env, [value, transfer_list][..]) else { return false }
    defer runtime.Release(env, t)
    top_v := t.Load(&*env.vs, 0)
    is_top_str := word.IsString(top_v)
    var top_str_bytes: u64 = 0
    if is_top_str {
        top_str_bytes = FlatStringByteLen(env, word.RefIndex(t.Load(&*env.vs, 0)))
    }
    ctx := serialize.SerializeContext(
        allow_shared: true,
        allow_public_refs: true,
        cross_origin_isolated: none,
        html_cluster_key: env.realm.HtmlClusterKey(),
        target_html_cluster_key: none,
        target_oct_cluster_id: u64(env.s.c.ClusterId()),
        publish_fn: some(AgentsClusterPublish),
    )
    var sc := env.scratch.Sub() else {
        _ = runtime.InternalIn(env)
        return false
    }
    defer sc.Free()
    var srec := serialize.StructuredSerializeForCluster(env, &sc, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), false, &ctx) else {
        return false
    }
    pub_n := Cast[u64](srec.public_refs.Len())
    var copied_str_bytes: u64 = 0
    if is_top_str {
        if pub_n > 0 && srec.bytes.Len() < 64 {
            copied_str_bytes = 0
        } else {
            copied_str_bytes = top_str_bytes
        }
    }
    env.jobs.AddPostSerializeStats(copied_str_bytes, pub_n)
    if !PackSerializedRecord(&*env, &srec, out_bytes, out_refs, out_blocks) {
        srec.ReleaseSharedRefs(env)
        return false
    }
    return true
}

/// Deserializes a `post` payload received from `InboxRecord` into a JS value in `env`.
export DeserializePayload(env: mut runtime.Env, bytes: []u8): word.Value {
    var off := 0
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var srec := UnpackSerializedRecord(&sc, bytes, mut off) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Corrupt serialized message record")
    }
    ctx := serialize.SerializeContext(
        allow_shared: true,
        allow_public_refs: true,
        cross_origin_isolated: none,
        html_cluster_key: env.realm.HtmlClusterKey(),
        target_html_cluster_key: none,
        target_oct_cluster_id: u64(env.s.c.ClusterId()),
        publish_fn: some(AgentsClusterPublish),
    )
    res_t := runtime.ReserveTop(env, 1) else {
        srec.ReleaseSharedRefs(env)
        return word.Exc
    }
    defer runtime.Release(env, res_t)
    res_t.Store(mut *env.vs, 0, serialize.StructuredDeserializeWithTransferForCluster(env, &srec, &ctx).value)
    srec.ReleaseSharedRefs(env)
    return res_t.Load(&*env.vs, 0)
}

/// Isolates function `f` using script source lookup in `env.jobs`.
export IsolateFunction(env: mut runtime.Env, f: word.Value): word.Value {
    if !word.IsObject(f) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: argument is not a function")
    }
    t := runtime.ReserveTopWith(env, [f][..]) else { return word.Exc }
    defer runtime.Release(env, t)
    var oh := runtime.HeapOf(mut *env.s)
    f_idx := word.RefIndex(t.Load(&*env.vs, 0))
    sid := oh.ShapeId(f_idx)
    rec := env.ss.GetShape(sid)
    var stats := IsolatedStats(already_isolated: false, cache_hit: false, recompiled: false, capture_count: 0)
    var no_imports: [0]lumen.ImportBindingMapEntry = []
    if cell.IsFunctionType(rec.instance_type) {
        fn_idx := closure.FunctionIndex(&oh, f_idx)
        // Check script source map on env.jobs so normal/arrow script functions compile with FlagIsolated.
        var has_src := false
        var body_id: u32 = 0
        var iso_sc := env.scratch.Sub() else {
            return runtime.InternalIn(env)
        }
        defer iso_sc.Free()
        var src_bytes := List[u8].New(&iso_sc)
        if info := env.jobs.LookupFnBody(fn_idx) {
            body_id = info.body_id
            for b in info.source.AsBytes() {
                src_bytes.Push(b) else { break }
            }
            has_src = true
        }
        if has_src {
            src_str := str.From(src_bytes.Items()) else { "" }
            iso_res := IsolateFunctionFromInfo(env, t.Load(&*env.vs, 0), src_str, body_id, no_imports[..], mut stats)
            t.Store(mut *env.vs, 0, iso_res)
            if !word.IsSentinel(t.Load(&*env.vs, 0)) && word.IsObject(t.Load(&*env.vs, 0)) {
                if entry := env.jobs.FnBodyEntryOf(fn_idx) {
                    var oh_after := runtime.HeapOf(mut *env.s)
                    iso_fn_idx := closure.FunctionIndex(&oh_after, word.RefIndex(t.Load(&*env.vs, 0)))
                    env.jobs.RecordFnBodyEntry(iso_fn_idx, entry)
                }
            }
            return t.Load(&*env.vs, 0)
        }
    }
    return IsolatedWithSource(env, t.Load(&*env.vs, 0), none, none, 0, no_imports[..], mut stats)
}

IsolateFunctionFromInfo(
    env: mut runtime.Env,
    fn_val: word.Value,
    source: str,
    body_id: u32,
    imports: []lumen.ImportBindingMapEntry,
    stats: mut IsolatedStats,
): word.Value {
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    unit := prism.ParseScript(&sc, "<isolated>", source, prism.ParseOptions.Default()) else {
        return IsolatedWithSource(env, fn_val, none, none, 0, imports, stats)
    }
    var has_code := false
    var code_val := env.script
    if hs := code_val {
        code := hs.code
        has_code = true
        return IsolatedWithSource(env, fn_val, some(&code), some(&unit), body_id, imports, stats)
    }
    _ = has_code
    return IsolatedWithSource(env, fn_val, none, some(&unit), body_id, imports, stats)
}

/// Encodes `(isolated_fn, ...args)` into an `InboxRecordKind.Call` payload.
/// Shared (`isShared`) arguments pass by `PublicRef` so sibling/pool agents observe the same published reference.
