// Why: HTML StructuredDeserialize and StructuredDeserializeWithTransfer must decode untrusted or cross-realm records safely without call-stack recursion.
// What: DesFrameKind, DesViewSpec, DesFrame, DesState, and DeserializeEntry, plus header/allocation-cap validation and frame dispatch.
// How: validates magic, version, flags, and per-byte heap budget up front, then reconstructs graphs iteratively over an explicit frame stack and VM-stack value stack.

import builtins.buffer
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.value
import runtime

const DesTRootVal: u64 = 0
const DesTObjTable: u64 = 1
const DesTXferArr: u64 = 2
const DesTValStack: u64 = 3
const DesTCurVal: u64 = 4
const DesTKeyTmp: u64 = 5
const DesTValTmp: u64 = 6
const DesTValTmp2: u64 = 7
const DesTBufTmp: u64 = 8
const DesTScratch: u64 = 9
const DesTempCount: u64 = 10

const MaxSharedBufferViewBytes: u64 = 4_294_967_296

enum DesFrameKind: u8 {
    ReadValue
    FinishView
    MapKey
    MapVal
    MapCommit
    SetElem
    SetCommit
    PropsKey
    PropsVal
}

struct DesViewSpec {
    ctor: u8
    is_auto: bool
    offset: u64
    byte_len: u64
    arr_len: u64
}

struct DesFrame {
    kind: DesFrameKind
    is_array: bool
    obj_id: u32
    remaining: u64
}

struct DesState {
    obj_count: u32
    val_top: u32
    records_read: u64
    expected_records: u64
    iter_count: u64
    for_storage: bool
    allow_transfers: bool
    shared_refs_released: bool
    source_oct_cluster_id: u32
    xfer_count: u32
}

DesSentinel(env: &runtime.Env): (value: word.Value, transfers: word.Value) {
    v := if runtime.TermPending(env) { word.Term } else { word.Exc }
    return (value: v, transfers: v)
}

PushDesFrame(
    env: mut runtime.Env,
    work_stack: mut List[DesFrame],
    st: &DesState,
    f: DesFrame,
): bool {
    if Cast[u64](work_stack.Len()) > st.expected_records +% 2 {
        _ = ThrowDataCloneError(env, "Serialized nesting depth exceeds stream record count")
        return false
    }
    _ = work_stack.Push(f) else {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

/// Entry point for StructuredDeserialize / StructuredDeserializeWithTransfer / StructuredDeserializeBytes.
DeserializeEntry(
    env: mut runtime.Env,
    bytes: []u8,
    xfer_entries: []TransferEntry,
    xfer_bytes: []u8,
    shared_buffers: []SharedBufferEntry,
    source_oct_cluster_id: u32,
    shared_refs_released: bool,
    for_storage: bool,
    allow_transfers: bool,
    ctx: &SerializeContext,
    hooks: &HostSerializeHooks,
): (value: word.Value, transfers: word.Value) {
    var r := WireReader.New(bytes)
    // 1. Validate header ("OCTS", version, flags, record count) before allocating worklist arrays (`SX26`).
    expected_records := ValidateHeader(env, mut r, for_storage, allow_transfers, shared_buffers.Len(), source_oct_cluster_id, ctx, hooks) else {
        return (value: word.Exc, transfers: word.Exc)
    }

    t := runtime.ReserveTop(env, DesTempCount) else {
        return (value: word.Exc, transfers: word.Exc)
    }
    defer runtime.Release(env, t)
    if !runtime.NewListIn(env, &t, DesTObjTable) || !runtime.NewListIn(env, &t, DesTXferArr) || !runtime.NewListIn(env, &t, DesTValStack) {
        return (value: word.Exc, transfers: word.Exc)
    }

    // 2. HTML 2.7.9: resolve transfer table entries first in index order.
    if !ResolveTransferTable(env, &t, xfer_entries, xfer_bytes, hooks) {
        res_err := if runtime.TermPending(&*env) { word.Term } else { word.Exc }
        return (value: res_err, transfers: res_err)
    }

    var sc := env.scratch.Sub() else {
        err_v := runtime.InternalIn(env)
        return (value: err_v, transfers: err_v)
    }
    defer sc.Free()

    var retained_stores := List[u32].New(&sc)
    var committed := false
    // Roll back any SharedArrayBuffer store refcounts acquired during this deserialization on any error or Term (A48).
    defer {
        if !committed {
            for sr in retained_stores.Items() {
                _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sr))
            }
        }
    }

    var work_stack := List[DesFrame].New(&sc)
    var view_specs := List[DesViewSpec].New(&sc)
    var st := DesState(
        obj_count: 0,
        val_top: 0,
        records_read: 0,
        expected_records: expected_records,
        iter_count: 0,
        for_storage: for_storage,
        allow_transfers: allow_transfers,
        shared_refs_released: shared_refs_released,
        source_oct_cluster_id: source_oct_cluster_id,
        xfer_count: Trunc[u32](Cast[u64](xfer_entries.Len())),
    )

    if !PushDesFrame(env, mut work_stack, &st, DesFrame(
        kind: DesFrameKind.ReadValue,
        is_array: false,
        obj_id: 0,
        remaining: 0,
    )) {
        return DesSentinel(&*env)
    }

    // 3. Explicit worklist loop (SZ2).
    for work_stack.Len() > 0 {
        if Poll(env, st.iter_count) == word.Term {
            return (value: word.Term, transfers: word.Term)
        }
        st.iter_count = st.iter_count +% 1
        top_idx := work_stack.Len() - 1
        f := work_stack.Items()[top_idx]
        match f.kind {
            DesFrameKind.ReadValue {
                _ = work_stack.Pop()
                if !DesReadOneValue(env, &t, mut r, mut work_stack, mut view_specs, mut retained_stores, xfer_entries, xfer_bytes, shared_buffers, ctx, hooks, mut st) {
                    return DesSentinel(&*env)
                }
            }
            DesFrameKind.FinishView {
                _ = work_stack.Pop()
                spec := view_specs.Items()[Cast[int](f.remaining)]
                if !DesFinishView(env, &t, f.obj_id, &spec, mut st) {
                    return DesSentinel(&*env)
                }
            }
            DesFrameKind.MapKey {
                if f.remaining == 0 {
                    _ = work_stack.Pop()
                    m := runtime.ItemIn(env, &t, DesTObjTable, f.obj_id)
                    if !DesPushVal(env, &t, mut st, m) {
                        return DesSentinel(&*env)
                    }
                } else {
                    mut_items := work_stack.ItemsMut()
                    mut_items[top_idx].kind = DesFrameKind.MapVal
                    if !PushDesReadValue(env, mut work_stack, &st) {
                        return DesSentinel(&*env)
                    }
                }
            }
            DesFrameKind.MapVal {
                mut_items := work_stack.ItemsMut()
                mut_items[top_idx].kind = DesFrameKind.MapCommit
                if !PushDesReadValue(env, mut work_stack, &st) {
                    return DesSentinel(&*env)
                }
            }
            DesFrameKind.MapCommit {
                if !DesPopValInto(env, &t, mut st, DesTValTmp) || !DesPopValInto(env, &t, mut st, DesTKeyTmp) {
                    return DesSentinel(&*env)
                }
                m := runtime.ItemIn(env, &t, DesTObjTable, f.obj_id)
                t.Store(mut *env.vs, DesTCurVal, m)
                if !CollectionPut(env, &t, DesTCurVal, DesTKeyTmp, DesTValTmp, StrideMap) {
                    return DesSentinel(&*env)
                }
                next_rem := f.remaining -% 1
                if next_rem == 0 {
                    _ = work_stack.Pop()
                    m2 := runtime.ItemIn(env, &t, DesTObjTable, f.obj_id)
                    if !DesPushVal(env, &t, mut st, m2) {
                        return DesSentinel(&*env)
                    }
                } else {
                    mut_items := work_stack.ItemsMut()
                    mut_items[top_idx].remaining = next_rem
                    mut_items[top_idx].kind = DesFrameKind.MapKey
                }
            }
            DesFrameKind.SetElem {
                if f.remaining == 0 {
                    _ = work_stack.Pop()
                    s := runtime.ItemIn(env, &t, DesTObjTable, f.obj_id)
                    if !DesPushVal(env, &t, mut st, s) {
                        return DesSentinel(&*env)
                    }
                } else {
                    mut_items := work_stack.ItemsMut()
                    mut_items[top_idx].kind = DesFrameKind.SetCommit
                    if !PushDesReadValue(env, mut work_stack, &st) {
                        return DesSentinel(&*env)
                    }
                }
            }
            DesFrameKind.SetCommit {
                if !DesPopValInto(env, &t, mut st, DesTKeyTmp) {
                    return DesSentinel(&*env)
                }
                s := runtime.ItemIn(env, &t, DesTObjTable, f.obj_id)
                t.Store(mut *env.vs, DesTCurVal, s)
                if !CollectionPut(env, &t, DesTCurVal, DesTKeyTmp, DesTValTmp, StrideSet) {
                    return DesSentinel(&*env)
                }
                next_rem := f.remaining -% 1
                if next_rem == 0 {
                    _ = work_stack.Pop()
                    s2 := runtime.ItemIn(env, &t, DesTObjTable, f.obj_id)
                    if !DesPushVal(env, &t, mut st, s2) {
                        return DesSentinel(&*env)
                    }
                } else {
                    mut_items := work_stack.ItemsMut()
                    mut_items[top_idx].remaining = next_rem
                    mut_items[top_idx].kind = DesFrameKind.SetElem
                }
            }
            DesFrameKind.PropsKey {
                next_b := r.PeekByte() else {
                    _ = ThrowDataCloneError(env, "Unexpected end of serialized property list")
                    return (value: word.Exc, transfers: word.Exc)
                }
                if next_b == TagPropEnd {
                    _ = r.ReadByte()
                    _ = work_stack.Pop()
                    o := runtime.ItemIn(env, &t, DesTObjTable, f.obj_id)
                    if !DesPushVal(env, &t, mut st, o) {
                        return DesSentinel(&*env)
                    }
                } else {
                    if !DesReadPropertyKey(env, &t, mut r, mut st) {
                        return DesSentinel(&*env)
                    }
                    mut_items := work_stack.ItemsMut()
                    mut_items[top_idx].kind = DesFrameKind.PropsVal
                    if !PushDesReadValue(env, mut work_stack, &st) {
                        return DesSentinel(&*env)
                    }
                }
            }
            DesFrameKind.PropsVal {
                if !DesPopValInto(env, &t, mut st, DesTValTmp) || !DesPopValInto(env, &t, mut st, DesTKeyTmp) {
                    return DesSentinel(&*env)
                }
                if !DesDefineProp(env, &t, f.obj_id, f.is_array) {
                    return DesSentinel(&*env)
                }
                mut_items := work_stack.ItemsMut()
                mut_items[top_idx].kind = DesFrameKind.PropsKey
            }
        }
    }

    if st.val_top != 1 || st.records_read != expected_records {
        _ = ThrowDataCloneError(env, "Malformed serialized record stream")
        return (value: word.Exc, transfers: word.Exc)
    }

    // 4. Validate trailing transfer table and EOF (SZ6).
    if !ValidateTrailingTransferTable(env, mut r, xfer_entries, xfer_bytes, shared_buffers, for_storage, allow_transfers, ctx) {
        return (value: word.Exc, transfers: word.Exc)
    }
    if !r.AtEnd() {
        _ = ThrowDataCloneError(env, "Trailing bytes in serialized stream")
        return (value: word.Exc, transfers: word.Exc)
    }

    root_val := runtime.ItemIn(env, &t, DesTValStack, 0)
    t.Store(mut *env.vs, DesTRootVal, root_val)
    committed = true
    return (value: t.Load(&*env.vs, DesTRootVal), transfers: t.Load(&*env.vs, DesTXferArr))
}

ValidateHeader(
    env: mut runtime.Env,
    r: mut WireReader,
    for_storage: bool,
    allow_transfers: bool,
    shared_len: int,
    source_oct_cluster_id: u32,
    ctx: &SerializeContext,
    hooks: &HostSerializeHooks,
): ?u64 {
    m0 := r.ReadByte() else {
        _ = ThrowDataCloneError(env, "Truncated serialized header")
        return none
    }
    m1 := r.ReadByte() else {
        _ = ThrowDataCloneError(env, "Truncated serialized header")
        return none
    }
    m2 := r.ReadByte() else {
        _ = ThrowDataCloneError(env, "Truncated serialized header")
        return none
    }
    m3 := r.ReadByte() else {
        _ = ThrowDataCloneError(env, "Truncated serialized header")
        return none
    }
    if m0 != FormatMagic0 || m1 != FormatMagic1 || m2 != FormatMagic2 || m3 != FormatMagic3 {
        _ = ThrowDataCloneError(env, "Invalid serialized header magic")
        return none
    }
    ver := r.ReadU16LE() else {
        _ = ThrowDataCloneError(env, "Truncated serialized version")
        return none
    }
    if ver == 0 || ver > FormatVersion {
        _ = ThrowDataCloneError(env, "Unsupported serialized format version")
        return none
    }
    flags := r.ReadU16LE() else {
        _ = ThrowDataCloneError(env, "Truncated serialized flags")
        return none
    }
    if (flags & ~ValidFlagsMask) != 0 {
        _ = ThrowDataCloneError(env, "Unknown serialized header flags")
        return none
    }
    if for_storage && (flags & (FlagHasTransfers | FlagHasShared)) != 0 {
        _ = ThrowDataCloneError(env, "Storage data cannot contain transfers or shared buffers")
        return none
    }
    if !allow_transfers && (flags & FlagHasTransfers) != 0 {
        _ = ThrowDataCloneError(env, "Stream contains transfers")
        return none
    }
    if (flags & FlagHasShared) != 0 {
        isolated := if iso := ctx.cross_origin_isolated { iso } else { env.realm.CrossOriginIsolated() }
        if !ctx.allow_shared || !env.realm.SharedMemory() || !isolated || shared_len == 0 || source_oct_cluster_id == 0 || source_oct_cluster_id != env.s.c.ClusterId() {
            _ = ThrowDataCloneError(env, "SharedArrayBuffer stream is not permitted in this realm or cluster")
            return none
        }
    }
    if (flags & FlagHasHost) != 0 && hooks.deserialize.IsNone() && hooks.receive_transfer.IsNone() {
        _ = ThrowDataCloneError(env, "Host record stream requires host deserialization hooks")
        return none
    }
    rec_count := r.ReadLebMax(MaxSafeInt) else {
        _ = ThrowDataCloneError(env, "Invalid serialized record count")
        return none
    }
    // SX26: every record occupies at least 1 byte in the stream.
    if rec_count == 0 || rec_count > r.RemU64() {
        _ = ThrowDataCloneError(env, "Serialized record count exceeds stream length")
        return none
    }
    return some(rec_count)
}

DesBytesEq(a: []u8, b: []u8): bool {
    if a.Len() != b.Len() {
        return false
    }
    for i in 0..a.Len() {
        if a[i] != b[i] {
            return false
        }
    }
    return true
}

ResolveTransferTable(
    env: mut runtime.Env,
    t: &runtime.Temps,
    transfers: []TransferEntry,
    transfer_bytes: []u8,
    hooks: &HostSerializeHooks,
): bool {
    tb_len := Cast[u64](transfer_bytes.Len())
    for i in 0..transfers.Len() {
        e := transfers[i]
        if e.kind == TransferKindHost {
            recv := hooks.receive_transfer else {
                _ = ThrowDataCloneError(env, "Host transfer receive hook unavailable")
                return false
            }
            if e.host_name_off > tb_len || e.host_name_len > (tb_len -% e.host_name_off) {
                _ = ThrowDataCloneError(env, "Transferred host name out of bounds")
                return false
            }
            if e.offset > tb_len || e.byte_len > (tb_len -% e.offset) {
                _ = ThrowDataCloneError(env, "Transferred host payload out of bounds")
                return false
            }
            name_slice := transfer_bytes[Cast[int](e.host_name_off)..Cast[int](e.host_name_off +% e.host_name_len)]
            name_str := str.From(name_slice) else {
                _ = ThrowDataCloneError(env, "Invalid UTF-8 in transferred host class name")
                return false
            }
            pay_slice := transfer_bytes[Cast[int](e.offset)..Cast[int](e.offset +% e.byte_len)]
            obj := recv(env, hooks.ctx, name_str, e.host_version, pay_slice)
            if word.IsSentinel(obj) {
                return false
            }
            t.Store(mut *env.vs, DesTBufTmp, obj)
            if !runtime.SetItemIn(env, t, DesTXferArr, Trunc[u32](Cast[u64](i)), t.Load(&*env.vs, DesTBufTmp)) {
                return false
            }
        } else {
            if e.byte_len > buffer.MaxBufferBytes {
                _ = ThrowDataCloneError(env, "Transferred ArrayBuffer length exceeds limit")
                return false
            }
            if e.resizable && (e.max_byte_len > buffer.MaxBufferBytes || e.byte_len > e.max_byte_len) {
                _ = ThrowDataCloneError(env, "Invalid transferred ResizableArrayBuffer bounds")
                return false
            }
            if e.offset > tb_len || e.byte_len > (tb_len -% e.offset) {
                _ = ThrowDataCloneError(env, "Transferred ArrayBuffer data out of bounds")
                return false
            }
            if !AllocAbWithBytes(env, t, DesTBufTmp, e.byte_len, e.resizable, e.max_byte_len, transfer_bytes[Cast[int](e.offset)..Cast[int](e.offset +% e.byte_len)]) {
                return false
            }
            if !runtime.SetItemIn(env, t, DesTXferArr, Trunc[u32](Cast[u64](i)), t.Load(&*env.vs, DesTBufTmp)) {
                return false
            }
        }
    }
    return true
}

ValidateTrailingTransferTable(
    env: mut runtime.Env,
    r: mut WireReader,
    transfers: []TransferEntry,
    transfer_bytes: []u8,
    shared_buffers: []SharedBufferEntry,
    for_storage: bool,
    allow_transfers: bool,
    ctx: &SerializeContext,
): bool {
    count := r.ReadLebMax(MaxSafeInt) else {
        _ = ThrowDataCloneError(env, "Truncated transfer table count")
        return false
    }
    if for_storage && count != 0 {
        _ = ThrowDataCloneError(env, "Storage data cannot have transfer table entries")
        return false
    }
    if !allow_transfers && transfers.Len() != 0 {
        _ = ThrowDataCloneError(env, "Unexpected transfer table entries")
        return false
    }
    if !ctx.allow_shared && shared_buffers.Len() != 0 {
        _ = ThrowDataCloneError(env, "Unexpected shared buffer entries")
        return false
    }
    expected_count := Cast[u64](transfers.Len()) +% Cast[u64](shared_buffers.Len())
    if count != expected_count {
        _ = ThrowDataCloneError(env, "Transfer table count mismatch")
        return false
    }
    tb_len := Cast[u64](transfer_bytes.Len())
    for i in 0..transfers.Len() {
        e := transfers[i]
        kind := r.ReadByte() else {
            _ = ThrowDataCloneError(env, "Truncated transfer table entry")
            return false
        }
        if e.kind == TransferKindHost {
            if kind != TransferKindHost {
                _ = ThrowDataCloneError(env, "Expected host transfer table entry")
                return false
            }
            if e.host_name_off > tb_len || e.host_name_len > (tb_len -% e.host_name_off) {
                _ = ThrowDataCloneError(env, "Host transfer table name out of bounds")
                return false
            }
            ename := transfer_bytes[Cast[int](e.host_name_off)..Cast[int](e.host_name_off +% e.host_name_len)]
            wname := r.ReadStrBytes() else {
                _ = ThrowDataCloneError(env, "Invalid host transfer entry name")
                return false
            }
            if !DesBytesEq(wname.bytes, ename) {
                _ = ThrowDataCloneError(env, "Host transfer table name mismatch")
                return false
            }
            wver := r.ReadLebMax(0xFFFF_FFFF) else {
                _ = ThrowDataCloneError(env, "Invalid host transfer entry version")
                return false
            }
            wlen := r.ReadLebMax(MaxSafeInt) else {
                _ = ThrowDataCloneError(env, "Invalid host transfer entry byte length")
                return false
            }
            if Trunc[u32](wver) != e.host_version || wlen != e.byte_len {
                _ = ThrowDataCloneError(env, "Host transfer table metadata mismatch")
                return false
            }
        } else {
            if kind != TransferKindBuffer {
                _ = ThrowDataCloneError(env, "Unsupported transfer table entry kind")
                return false
            }
            bl := r.ReadLebMax(buffer.MaxBufferBytes) else {
                _ = ThrowDataCloneError(env, "Invalid transfer entry byte length")
                return false
            }
            res_b := r.ReadByte() else {
                _ = ThrowDataCloneError(env, "Truncated transfer entry resizable flag")
                return false
            }
            if res_b > 1 || bl != e.byte_len || (res_b == 1) != e.resizable {
                _ = ThrowDataCloneError(env, "Transfer table metadata mismatch")
                return false
            }
            if res_b == 1 {
                ml := r.ReadLebMax(buffer.MaxBufferBytes) else {
                    _ = ThrowDataCloneError(env, "Invalid transfer entry maxByteLength")
                    return false
                }
                if ml != e.max_byte_len {
                    _ = ThrowDataCloneError(env, "Transfer table maxByteLength mismatch")
                    return false
                }
            }
        }
    }
    for j in 0..shared_buffers.Len() {
        sb := shared_buffers[j]
        kind := r.ReadByte() else {
            _ = ThrowDataCloneError(env, "Truncated shared buffer table entry")
            return false
        }
        if kind != TransferKindSharedBuffer {
            _ = ThrowDataCloneError(env, "Expected SharedArrayBuffer transfer table entry")
            return false
        }
        s_idx := r.ReadU32LE() else {
            _ = ThrowDataCloneError(env, "Truncated shared buffer store index")
            return false
        }
        s_gen := r.ReadU32LE() else {
            _ = ThrowDataCloneError(env, "Truncated shared buffer generation")
            return false
        }
        bl := r.ReadLebMax(MaxSafeInt) else {
            _ = ThrowDataCloneError(env, "Invalid shared buffer entry byte length")
            return false
        }
        grow_b := r.ReadByte() else {
            _ = ThrowDataCloneError(env, "Truncated shared buffer growable flag")
            return false
        }
        if grow_b > 1 || s_idx != sb.store_index || s_gen != sb.generation || bl != sb.byte_len || (grow_b == 1) != sb.growable {
            _ = ThrowDataCloneError(env, "Shared buffer table metadata mismatch")
            return false
        }
        if grow_b == 1 {
            ml := r.ReadLebMax(MaxSafeInt) else {
                _ = ThrowDataCloneError(env, "Invalid shared buffer entry maxByteLength")
                return false
            }
            if ml != sb.max_byte_len {
                _ = ThrowDataCloneError(env, "Shared buffer maxByteLength mismatch")
                return false
            }
        }
        hkey := r.ReadU64LE() else {
            _ = ThrowDataCloneError(env, "Truncated shared buffer HTML cluster key")
            return false
        }
        if hkey != sb.html_cluster_key {
            _ = ThrowDataCloneError(env, "Shared buffer HTML cluster key mismatch")
            return false
        }
    }
    return true
}

DesPushVal(env: mut runtime.Env, t: &runtime.Temps, st: mut DesState, v: word.Value): bool {
    if !runtime.SetItemIn(env, t, DesTValStack, st.val_top, v) {
        return false
    }
    st.val_top = st.val_top +% 1
    return true
}

DesPopValInto(env: mut runtime.Env, t: &runtime.Temps, st: mut DesState, dst_slot: u64): bool {
    if st.val_top == 0 {
        _ = ThrowDataCloneError(env, "Malformed serialized value stack underflow")
        return false
    }
    st.val_top = st.val_top -% 1
    v := runtime.ItemIn(env, t, DesTValStack, st.val_top)
    t.Store(mut *env.vs, dst_slot, v)
    return runtime.SetItemIn(env, t, DesTValStack, st.val_top, word.Undefined)
}

DesRegisterObj(env: mut runtime.Env, t: &runtime.Temps, st: mut DesState, obj_slot: u64): ?u32 {
    id := st.obj_count
    if !runtime.SetItemIn(env, t, DesTObjTable, id, t.Load(&*env.vs, obj_slot)) {
        return none
    }
    st.obj_count = id +% 1
    return some(id)
}

PushDesReadValue(env: mut runtime.Env, work_stack: mut List[DesFrame], st: &DesState): bool {
    return PushDesFrame(env, work_stack, st, DesFrame(
        kind: DesFrameKind.ReadValue,
        is_array: false,
        obj_id: 0,
        remaining: 0,
    ))
}

DesReadOneValue(
    env: mut runtime.Env,
    t: &runtime.Temps,
    r: mut WireReader,
    work_stack: mut List[DesFrame],
    view_specs: mut List[DesViewSpec],
    retained_stores: mut List[u32],
    xfer_entries: []TransferEntry,
    xfer_bytes: []u8,
    shared_buffers: []SharedBufferEntry,
    ctx: &SerializeContext,
    hooks: &HostSerializeHooks,
    st: mut DesState,
): bool {
    tag := r.ReadByte() else {
        _ = ThrowDataCloneError(env, "Unexpected end of serialized stream")
        return false
    }
    st.records_read = st.records_read +% 1
    if st.records_read > st.expected_records {
        _ = ThrowDataCloneError(env, "Serialized record count exceeded header")
        return false
    }
    if tag == TagUndefined {
        return DesPushVal(env, t, st, word.Undefined)
    }
    if tag == TagNull {
        return DesPushVal(env, t, st, word.Null)
    }
    if tag == TagFalse {
        return DesPushVal(env, t, st, word.False)
    }
    if tag == TagTrue {
        return DesPushVal(env, t, st, word.True)
    }
    if tag == TagInt32 {
        n := r.ReadSlebI32() else {
            _ = ThrowDataCloneError(env, "Invalid serialized int32")
            return false
        }
        return DesPushVal(env, t, st, word.BoxInt32(n))
    }
    if tag == TagNumber {
        d := r.ReadF64() else {
            _ = ThrowDataCloneError(env, "Truncated serialized number")
            return false
        }
        return DesPushVal(env, t, st, value.FromNumber(d))
    }
    if tag == TagBigInt {
        if !DesReadBigIntInto(env, t, r, DesTCurVal) {
            return false
        }
        return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
    }
    if tag == TagString {
        if !DesReadStringInto(env, t, r, DesTCurVal) {
            return false
        }
        return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
    }
    if tag == TagBackRef {
        ref_id := r.ReadLebMax(MaxSafeInt) else {
            _ = ThrowDataCloneError(env, "Invalid back-reference")
            return false
        }
        if ref_id >= u64(st.obj_count) {
            _ = ThrowDataCloneError(env, "Out-of-range back-reference")
            return false
        }
        obj := runtime.ItemIn(env, t, DesTObjTable, Trunc[u32](ref_id))
        return DesPushVal(env, t, st, obj)
    }
    if tag == TagPublicRef {
        return DesReadPublicRef(env, t, r, ctx, st)
    }
    if tag == TagBooleanObj {
        b := r.ReadByte() else {
            _ = ThrowDataCloneError(env, "Truncated Boolean wrapper")
            return false
        }
        if b > 1 {
            _ = ThrowDataCloneError(env, "Invalid Boolean wrapper payload")
            return false
        }
        w := runtime.ToObject(env, word.BoxBool(b == 1))
        if word.IsSentinel(w) {
            return false
        }
        t.Store(mut *env.vs, DesTCurVal, w)
        _ = DesRegisterObj(env, t, st, DesTCurVal) else {
            return false
        }
        return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
    }
    if tag == TagNumberObj {
        d := r.ReadF64() else {
            _ = ThrowDataCloneError(env, "Truncated Number wrapper")
            return false
        }
        w := runtime.ToObject(env, value.FromNumber(d))
        if word.IsSentinel(w) {
            return false
        }
        t.Store(mut *env.vs, DesTCurVal, w)
        _ = DesRegisterObj(env, t, st, DesTCurVal) else {
            return false
        }
        return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
    }
    if tag == TagBigIntObj {
        if !DesReadBigIntInto(env, t, r, DesTValTmp) {
            return false
        }
        if !AllocBigIntWrapper(env, t, DesTValTmp, DesTCurVal) {
            return false
        }
        _ = DesRegisterObj(env, t, st, DesTCurVal) else {
            return false
        }
        return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
    }
    if tag == TagStringObj {
        if !DesReadStringInto(env, t, r, DesTValTmp) {
            return false
        }
        w := runtime.ToObject(env, t.Load(&*env.vs, DesTValTmp))
        if word.IsSentinel(w) {
            return false
        }
        t.Store(mut *env.vs, DesTCurVal, w)
        _ = DesRegisterObj(env, t, st, DesTCurVal) else {
            return false
        }
        return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
    }
    if tag == TagDate {
        return DesReadDate(env, t, r, st)
    }
    if tag == TagRegExp {
        return DesReadRegExp(env, t, r, st)
    }
    if tag == TagArrayBuffer {
        return DesReadArrayBuffer(env, t, r, false, st)
    }
    if tag == TagResizableArrayBuffer {
        return DesReadArrayBuffer(env, t, r, true, st)
    }
    if tag == TagTransferredArrayBuffer {
        if st.for_storage || !st.allow_transfers {
            _ = ThrowDataCloneError(env, "Transferred ArrayBuffer not allowed in this stream")
            return false
        }
        xi := r.ReadLebMax(MaxSafeInt) else {
            _ = ThrowDataCloneError(env, "Invalid transferred buffer index")
            return false
        }
        if xi >= u64(st.xfer_count) || xfer_entries[Cast[int](xi)].kind != TransferKindBuffer {
            _ = ThrowDataCloneError(env, "Transferred buffer index out of range or wrong kind")
            return false
        }
        ab := runtime.ItemIn(env, t, DesTXferArr, Trunc[u32](xi))
        t.Store(mut *env.vs, DesTCurVal, ab)
        _ = DesRegisterObj(env, t, st, DesTCurVal) else {
            return false
        }
        return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
    }
    if tag == TagSharedArrayBuffer {
        return DesReadSharedArrayBuffer(env, t, r, false, retained_stores, shared_buffers, ctx, st)
    }
    if tag == TagGrowableSharedArrayBuffer {
        return DesReadSharedArrayBuffer(env, t, r, true, retained_stores, shared_buffers, ctx, st)
    }
    if tag == TagArrayBufferView {
        return DesStartView(env, t, r, work_stack, view_specs, st)
    }
    if tag == TagMap {
        count := r.ReadLebMax(MaxSafeInt) else {
            _ = ThrowDataCloneError(env, "Invalid Map entry count")
            return false
        }
        if count > r.RemU64() / 2 {
            _ = ThrowDataCloneError(env, "Map entry count exceeds remaining stream bytes")
            return false
        }
        if !AllocCollectionCell(env, t, DesTCurVal, cell.InstanceMap, realm.IntrinsicId.MapProto) {
            return false
        }
        map_id := DesRegisterObj(env, t, st, DesTCurVal) else {
            return false
        }
        if count == 0 {
            return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
        }
        return PushDesFrame(env, work_stack, &*st, DesFrame(
            kind: DesFrameKind.MapKey,
            is_array: false,
            obj_id: map_id,
            remaining: count,
        ))
    }
    if tag == TagSet {
        count := r.ReadLebMax(MaxSafeInt) else {
            _ = ThrowDataCloneError(env, "Invalid Set entry count")
            return false
        }
        if count > r.RemU64() {
            _ = ThrowDataCloneError(env, "Set entry count exceeds remaining stream bytes")
            return false
        }
        if !AllocCollectionCell(env, t, DesTCurVal, cell.InstanceSet, realm.IntrinsicId.SetProto) {
            return false
        }
        set_id := DesRegisterObj(env, t, st, DesTCurVal) else {
            return false
        }
        if count == 0 {
            return DesPushVal(env, t, st, t.Load(&*env.vs, DesTCurVal))
        }
        return PushDesFrame(env, work_stack, &*st, DesFrame(
            kind: DesFrameKind.SetElem,
            is_array: false,
            obj_id: set_id,
            remaining: count,
        ))
    }
    if tag == TagArray {
        arr_len := r.ReadLebMax(0xFFFF_FFFF) else {
            _ = ThrowDataCloneError(env, "Invalid serialized Array length")
            return false
        }
        arr := NewArrayWithLen(env, arr_len)
        if word.IsSentinel(arr) {
            return false
        }
        t.Store(mut *env.vs, DesTCurVal, arr)
        arr_id := DesRegisterObj(env, t, st, DesTCurVal) else {
            return false
        }
        return PushDesFrame(env, work_stack, &*st, DesFrame(
            kind: DesFrameKind.PropsKey,
            is_array: true,
            obj_id: arr_id,
            remaining: 0,
        ))
    }
    if tag == TagObject {
        obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
        if word.IsSentinel(obj) {
            return false
        }
        t.Store(mut *env.vs, DesTCurVal, obj)
        obj_id := DesRegisterObj(env, t, st, DesTCurVal) else {
            return false
        }
        return PushDesFrame(env, work_stack, &*st, DesFrame(
            kind: DesFrameKind.PropsKey,
            is_array: false,
            obj_id: obj_id,
            remaining: 0,
        ))
    }
    if tag == TagError {
        return DesReadError(env, t, r, st)
    }
    if tag == TagHostRecord {
        return DesReadHostRecord(env, t, r, hooks, st)
    }
    if tag == TagHostTransferred {
        return DesReadHostTransferred(env, t, r, xfer_entries, xfer_bytes, st)
    }
    _ = ThrowDataCloneError(env, "Unknown or unsupported serialized record tag")
    return false
}
