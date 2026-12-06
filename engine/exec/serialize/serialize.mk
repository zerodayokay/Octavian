// Why: structured cloning, storage serialization, and cross-agent transfers need one public entry surface, wire format definition, and host/cluster hook contract.
// What: Layer, format/tag constants (FormatMagic0..TagPropEnd, ErrCode*, TransferKind*, MaxSafeInt, MaxStringBytes), TransferEntry, HostEncodeResult, HostSerializeHooks, SharedBufferEntry, SerializeContext, SerializedRecord, ThrowDataCloneError, StructuredSerialize*, StructuredDeserialize*, and StructuredClone.
// How: delegates to explicit-worklist encoder/decoder engines over VM-stack-rooted temporaries, polling for termination every 4,096 steps and rolling back transfers on error.

import oct_heap.cage
import oct_heap.image
import oct_heap.trusted
import oct_heap.word
import oct_object_bigint = oct_object.bigint
import oct_object.prop
import oct_object.string
import oct_object.tuning
import runtime
import builtins.errors

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + image.Layer() + runtime.Layer() + errors.Layer()
}

/// Wire format magic byte 0 (`'O'`).
export const FormatMagic0: u8 = 0x4F
/// Wire format magic byte 1 (`'C'`).
export const FormatMagic1: u8 = 0x43
/// Wire format magic byte 2 (`'T'`).
export const FormatMagic2: u8 = 0x54
/// Wire format magic byte 3 (`'S'`).
export const FormatMagic3: u8 = 0x53

/// Current wire format version (`SZ1`).
export const FormatVersion: u16 = 1

/// Header flag bit 0: serialized for persistent storage (no shared/transfer records).
export const FlagForStorage: u16 = 1 << 0
/// Header flag bit 1: stream includes transferred objects.
export const FlagHasTransfers: u16 = 1 << 1
/// Header flag bit 2: stream includes shared buffers.
export const FlagHasShared: u16 = 1 << 2
/// Header flag bit 3: stream includes host records.
export const FlagHasHost: u16 = 1 << 3
/// Mask of all recognized header flag bits.
export const ValidFlagsMask: u16 = FlagForStorage | FlagHasTransfers | FlagHasShared | FlagHasHost

/// Record tag: `undefined`.
export const TagUndefined: u8 = 0x00
/// Record tag: `null`.
export const TagNull: u8 = 0x01
/// Record tag: `false`.
export const TagFalse: u8 = 0x02
/// Record tag: `true`.
export const TagTrue: u8 = 0x03
/// Record tag: signed 32-bit integer (`sleb`).
export const TagInt32: u8 = 0x04
/// Record tag: IEEE-754 float64.
export const TagNumber: u8 = 0x05
/// Record tag: BigInt.
export const TagBigInt: u8 = 0x06
/// Record tag: WTF-8 string.
export const TagString: u8 = 0x07
/// Record tag: object back-reference (`ref` leb).
export const TagBackRef: u8 = 0x08
/// Record tag: cluster public string/BigInt reference (SZ8).
export const TagPublicRef: u8 = 0x09
/// Record tag: `Boolean` wrapper object.
export const TagBooleanObj: u8 = 0x10
/// Record tag: `Number` wrapper object.
export const TagNumberObj: u8 = 0x11
/// Record tag: `BigInt` wrapper object.
export const TagBigIntObj: u8 = 0x12
/// Record tag: `String` wrapper object.
export const TagStringObj: u8 = 0x13
/// Record tag: `Date` object.
export const TagDate: u8 = 0x14
/// Record tag: `RegExp` object.
export const TagRegExp: u8 = 0x15
/// Record tag: fixed-length `ArrayBuffer`.
export const TagArrayBuffer: u8 = 0x20
/// Record tag: `ResizableArrayBuffer`.
export const TagResizableArrayBuffer: u8 = 0x21
/// Record tag: transferred `ArrayBuffer`.
export const TagTransferredArrayBuffer: u8 = 0x22
/// Record tag: `SharedArrayBuffer`.
export const TagSharedArrayBuffer: u8 = 0x23
/// Record tag: growable `SharedArrayBuffer`.
export const TagGrowableSharedArrayBuffer: u8 = 0x24
/// Record tag: `ArrayBufferView` (`TypedArray` or `DataView`).
export const TagArrayBufferView: u8 = 0x25
/// Record tag: `Map`.
export const TagMap: u8 = 0x30
/// Record tag: `Set`.
export const TagSet: u8 = 0x31
/// Record tag: `Array`.
export const TagArray: u8 = 0x32
/// Record tag: ordinary `Object`.
export const TagObject: u8 = 0x33
/// Record tag: `Error`.
export const TagError: u8 = 0x34
/// Record tag: host native-class record.
export const TagHostRecord: u8 = 0x40
/// Record tag: transferred host native-class record.
export const TagHostTransferred: u8 = 0x41
/// End-of-property-list sentinel (`0xFF`).
export const TagPropEnd: u8 = 0xFF

/// `TagError` kind code for `Error`.
export const ErrCodeError: u8 = 0
/// `TagError` kind code for `EvalError`.
export const ErrCodeEvalError: u8 = 1
/// `TagError` kind code for `RangeError`.
export const ErrCodeRangeError: u8 = 2
/// `TagError` kind code for `ReferenceError`.
export const ErrCodeReferenceError: u8 = 3
/// `TagError` kind code for `SyntaxError`.
export const ErrCodeSyntaxError: u8 = 4
/// `TagError` kind code for `TypeError`.
export const ErrCodeTypeError: u8 = 5
/// `TagError` kind code for `URIError`.
export const ErrCodeUriError: u8 = 6

/// View constructor code for `DataView` (`0..11` are `TypedArrayKind`, `12` is `DataView`).
export const ViewCtorDataView: u8 = 12

/// Transfer-table entry kind byte: transferred `ArrayBuffer`.
export const TransferKindBuffer: u8 = 1
/// Transfer-table entry kind byte: shared `SharedArrayBuffer` (`SZ5`).
export const TransferKindSharedBuffer: u8 = 2
/// Transfer-table entry kind byte: transferred host native-class object.
export const TransferKindHost: u8 = 3

/// Maximum safe integer (2^53 - 1) for LEB128 count/length validation.
export const MaxSafeInt: u64 = 0x1F_FFFF_FFFF_FFFF

/// Maximum WTF-8 byte length of a serialized string (3 bytes per UTF-16 unit).
export const MaxStringBytes: u64 = tuning.StringMaxUnits *% 3

/// Interrupt poll cadence mask (every 4,096 loop iterations).
const PollMask: u64 = 4095

/// Metadata and byte slice coordinates for one transferred `ArrayBuffer` or host object in `SerializedRecord`.
export struct TransferEntry {
    export kind: u8
    export offset: u64
    export byte_len: u64
    export max_byte_len: u64
    export resizable: bool
    export host_name_off: u64
    export host_name_len: u64
    export host_version: u32
}

/// Outcome returned by a host object serializer/transfer hook (`TagHostRecord` / `TagHostTransferred`).
export struct HostEncodeResult {
    export matched: bool
    export ok: bool
    export version: u32
}

/// Embedder hooks for host native-class serialization (`0x40`) and transfer (`0x41`).
export struct HostSerializeHooks {
    export ctx: u64
    /// Serializes a host object: returns `matched: true` and writes UTF-8 class name into `out_name` and payload bytes into `out_payload`.
    export serialize: ?fn(mut runtime.Env, word.Value, u64, mut List[u8], mut List[u8]): HostEncodeResult
    /// Deserializes a `TagHostRecord` (`0x40`) given `(ctx, name, version, payload)`.
    export deserialize: ?fn(mut runtime.Env, u64, str, u32, []u8): word.Value
    /// Reports whether `val` is a transferable host object and writes its stable UTF-8 class name into `out_name` without detaching.
    export can_transfer: ?fn(mut runtime.Env, word.Value, u64, mut List[u8]): bool
    /// Detaches and transfers a host object in `CommitTransfers` (`SZ4`), writing stable name and transferred payload bytes.
    export transfer: ?fn(mut runtime.Env, word.Value, u64, mut List[u8], mut List[u8]): HostEncodeResult
    /// Reconstructs a transferred host object (`0x41`) given `(ctx, name, version, payload)`.
    export receive_transfer: ?fn(mut runtime.Env, u64, str, u32, []u8): word.Value
}

/// Default empty `HostSerializeHooks` (host records rejected with `DataCloneError`).
export const NoHostSerializeHooks: HostSerializeHooks = HostSerializeHooks(
    ctx: 0,
    serialize: none,
    deserialize: none,
    can_transfer: none,
    transfer: none,
    receive_transfer: none,
)

/// Metadata and retained backing-store identity for one `SharedArrayBuffer` in `SerializedRecord` (`SZ5`, `A48`).
export struct SharedBufferEntry {
    export store_index: u32
    export generation: u32
    export byte_len: u64
    export max_byte_len: u64
    export growable: bool
    export html_cluster_key: u64
}

/// Cluster/embedder context for structured serialization and deserialization.
export struct SerializeContext {
    export allow_shared: bool
    export allow_public_refs: bool
    export cross_origin_isolated: ?bool
    export html_cluster_key: u64
    export target_html_cluster_key: ?u64
    export target_oct_cluster_id: u64
    export publish_fn: ?fn(mut runtime.Env, word.Value): ?u32
}

/// Default context permitting same-cluster `SharedArrayBuffer` and `TagPublicRef` according to realm flags.
export DefaultSerializeContext(): SerializeContext {
    return SerializeContext(
        allow_shared: true,
        allow_public_refs: true,
        cross_origin_isolated: none,
        html_cluster_key: 0,
        target_html_cluster_key: none,
        target_oct_cluster_id: 0,
        publish_fn: none,
    )
}

/// Output of `StructuredSerializeInternal` / `StructuredSerializeWithTransfer`.
export view struct SerializedRecord {
    export bytes: List[u8]
    export transfers: List[TransferEntry]
    export transfer_bytes: List[u8]
    export shared_buffers: List[SharedBufferEntry]
    export public_refs: List[u32]
    export source_oct_cluster_id: u32
    export for_storage: bool
    export shared_refs_released: bool
}

/// Releases all `SharedArrayBuffer` backing-store references held by this `SerializedRecord` (`A48`).
/// Idempotent: calling more than once is a safe no-op.
export SerializedRecord.ReleaseSharedRefs(mut self, env: mut runtime.Env) {
    if self.shared_refs_released {
        return
    }
    self.shared_refs_released = true
    for sb in self.shared_buffers.Items() {
        _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: sb.store_index))
    }
}

/// Validates that `pub_idx` names a live, public `String` (flat/slice) or `BigInt` cell without panicking on forged indices.
IsValidPublicRefCell(env: &runtime.Env, pub_idx: u32, want_string: bool, want_bigint: bool): bool {
    if pub_idx == 0 {
        return false
    }
    if env.s.bt.CheckCellAccess(pub_idx, cage.OffShapeId, 4, cage.CellHeaderBytes) != cage.Hv4Status.Ok {
        return false
    }
    if env.s.bt.CheckCellAccess(pub_idx, cage.OffGc, 1, cage.CellHeaderBytes) != cage.Hv4Status.Ok {
        return false
    }
    bstate := env.s.bt.LoadState(pub_idx >> 12)
    if bstate != trusted.BlockStateMixed && bstate != trusted.BlockStatePublic && bstate != trusted.BlockStateImage {
        return false
    }
    if (env.s.bt.CellLoadGc(env.s.c, pub_idx, cage.CellHeaderBytes) & cage.GcPublic) == 0 {
        return false
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, pub_idx, cage.CellHeaderBytes)
    if want_string && (sid == string.FormFlat || sid == string.FormSlice) {
        if env.s.bt.CheckCellAccess(pub_idx, 0, 8, string.FixedCellBytes) != cage.Hv4Status.Ok {
            return false
        }
        if sid == string.FormFlat {
            cl := env.s.Cells()
            bl := u64(cl.ByteLen(pub_idx))
            if env.s.bt.CheckCellAccess(pub_idx, 0, 8, string.FlatCellSize(bl)) != cage.Hv4Status.Ok {
                return false
            }
        }
        return true
    }
    if want_bigint && sid == oct_object_bigint.FormBigInt {
        if env.s.bt.CheckCellAccess(pub_idx, 0, 8, oct_object_bigint.HeaderBytes) != cage.Hv4Status.Ok {
            return false
        }
        cl := oct_object_bigint.Cells(c: env.s.c, bt: &*env.s.bt)
        n := cl.LimbCount(pub_idx)
        if n > tuning.BigIntMaxLimbs {
            return false
        }
        if env.s.bt.CheckCellAccess(pub_idx, 0, 8, oct_object_bigint.CellSize(n)) != cage.Hv4Status.Ok {
            return false
        }
        return oct_object_bigint.CheckBigIntCell(env.s.c, &*env.s.bt, pub_idx) == oct_object_bigint.VerifyOk
    }
    return false
}

/// Polls the interrupt word every 4,096 iterations (BI3): `word.Term` on termination, else `word.Undefined`.
Poll(env: mut runtime.Env, i: u64): word.Value {
    if (i & PollMask) != PollMask {
        return word.Undefined
    }
    if runtime.TermPending(&*env) {
        return word.Term
    }
    return word.Undefined
}

/// Throws a `DataCloneError` (a `TypeError` with own non-enumerable `name = "DataCloneError"` per 06 section 10),
/// returning `word.Exc`.
export ThrowDataCloneError(env: mut runtime.Env, msg: str): word.Value {
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
    // `cx.pending` is traced by Halo GC (RT1), so interning `"DataCloneError"` cannot drop it.
    name_atom := env.s.InternBytes(env.atoms, "DataCloneError".AsBytes()) else {
        return word.Exc
    }
    if word.IsObject(env.s.agent_cx.pending) {
        err_idx := word.RefIndex(env.s.agent_cx.pending)
        key := prop.AtomPropertyKey(env.s.Cells(), env.names.name)
        _ = runtime.DefineOwnProperty(env, err_idx, key, &runtime.DataDescriptor(word.EncodeStringUnchecked(name_atom), errors.HiddenAttrs))
    }
    return word.Exc
}

// HTML 2.7.4 StructuredSerializeInternal (sec-structuredserializeinternal)
/// Serializes `value` into a `SerializedRecord` allocated in `a`, or `none` with `cx.pending` or `TermPending` set.
export StructuredSerializeInternal(env: mut runtime.Env, a: &Arena, value: word.Value, for_storage: bool): ?SerializedRecord from a {
    ctx := DefaultSerializeContext()
    return SerializeEntry(env, a, value, word.Undefined, for_storage, &ctx, &NoHostSerializeHooks)
}

// HTML 2.7.5 StructuredSerialize (sec-structuredserialize)
/// Serializes `value` for cross-realm/structured cloning without a transfer list.
export StructuredSerialize(env: mut runtime.Env, a: &Arena, value: word.Value): ?SerializedRecord from a {
    ctx := DefaultSerializeContext()
    return SerializeEntry(env, a, value, word.Undefined, false, &ctx, &NoHostSerializeHooks)
}

// HTML 2.7.6 StructuredSerializeForStorage (sec-structuredserializeforstorage)
/// Serializes `value` with `forStorage = true` (SZ1).
export StructuredSerializeForStorage(env: mut runtime.Env, a: &Arena, value: word.Value): ?SerializedRecord from a {
    ctx := DefaultSerializeContext()
    return SerializeEntry(env, a, value, word.Undefined, true, &ctx, &NoHostSerializeHooks)
}

// HTML 2.7.8 StructuredSerializeWithTransfer (sec-structuredserializewithtransfer)
/// Serializes `value` with `transfer_list` (an Array of transferable `ArrayBuffer`s or `undefined`), detaching
/// transferred buffers only after serialization succeeds without error (SZ4).
export StructuredSerializeWithTransfer(env: mut runtime.Env, a: &Arena, value: word.Value, transfer_list: word.Value): ?SerializedRecord from a {
    ctx := DefaultSerializeContext()
    return SerializeEntry(env, a, value, transfer_list, false, &ctx, &NoHostSerializeHooks)
}

/// Cluster-aware structured serialization.
export StructuredSerializeForCluster(
    env: mut runtime.Env,
    a: &Arena,
    value: word.Value,
    transfer_list: word.Value,
    for_storage: bool,
    ctx: &SerializeContext,
): ?SerializedRecord from a {
    return SerializeEntry(env, a, value, transfer_list, for_storage, ctx, &NoHostSerializeHooks)
}

/// Cluster-aware structured serialization with embedder `HostSerializeHooks` (`0x40`, `0x41`).
export StructuredSerializeForClusterWithHost(
    env: mut runtime.Env,
    a: &Arena,
    value: word.Value,
    transfer_list: word.Value,
    for_storage: bool,
    ctx: &SerializeContext,
    hooks: &HostSerializeHooks,
): ?SerializedRecord from a {
    return SerializeEntry(env, a, value, transfer_list, for_storage, ctx, hooks)
}

// HTML 2.7.7 StructuredDeserialize (sec-structureddeserialize)
/// Deserializes `rec` in the current realm of `env`, returning the JS value or a sentinel (`word.Exc`/`word.Term`).
export StructuredDeserialize(env: mut runtime.Env, rec: &SerializedRecord): word.Value {
    if rec.transfers.Len() > 0 {
        return ThrowDataCloneError(env, "Serialized record contains transfers; use StructuredDeserializeWithTransfer")
    }
    ctx := DefaultSerializeContext()
    return DeserializeEntry(
        env,
        rec.bytes.Items(),
        rec.transfers.Items(),
        rec.transfer_bytes.Items(),
        rec.shared_buffers.Items(),
        rec.source_oct_cluster_id,
        rec.shared_refs_released,
        rec.for_storage,
        false,
        &ctx,
        &NoHostSerializeHooks,
    ).value
}

/// Cluster-aware structured deserialization.
export StructuredDeserializeForCluster(
    env: mut runtime.Env,
    rec: &SerializedRecord,
    ctx: &SerializeContext,
): word.Value {
    if rec.transfers.Len() > 0 {
        return ThrowDataCloneError(env, "Serialized record contains transfers; use StructuredDeserializeWithTransfer")
    }
    return DeserializeEntry(
        env,
        rec.bytes.Items(),
        rec.transfers.Items(),
        rec.transfer_bytes.Items(),
        rec.shared_buffers.Items(),
        rec.source_oct_cluster_id,
        rec.shared_refs_released,
        rec.for_storage,
        false,
        ctx,
        &NoHostSerializeHooks,
    ).value
}

/// Cluster-aware structured deserialization supporting transferred `ArrayBuffer`s.
export StructuredDeserializeWithTransferForCluster(
    env: mut runtime.Env,
    rec: &SerializedRecord,
    ctx: &SerializeContext,
): (value: word.Value, transfers: word.Value) {
    return DeserializeEntry(
        env,
        rec.bytes.Items(),
        rec.transfers.Items(),
        rec.transfer_bytes.Items(),
        rec.shared_buffers.Items(),
        rec.source_oct_cluster_id,
        rec.shared_refs_released,
        rec.for_storage,
        true,
        ctx,
        &NoHostSerializeHooks,
    )
}

/// Cluster-aware structured deserialization with embedder `HostSerializeHooks` (`0x40`, `0x41`).
export StructuredDeserializeWithHost(
    env: mut runtime.Env,
    rec: &SerializedRecord,
    ctx: &SerializeContext,
    allow_transfers: bool,
    hooks: &HostSerializeHooks,
): (value: word.Value, transfers: word.Value) {
    if !allow_transfers && rec.transfers.Len() > 0 {
        err_v := ThrowDataCloneError(env, "Serialized record contains transfers; use StructuredDeserializeWithTransfer")
        return (value: err_v, transfers: err_v)
    }
    return DeserializeEntry(
        env,
        rec.bytes.Items(),
        rec.transfers.Items(),
        rec.transfer_bytes.Items(),
        rec.shared_buffers.Items(),
        rec.source_oct_cluster_id,
        rec.shared_refs_released,
        rec.for_storage,
        allow_transfers,
        ctx,
        hooks,
    )
}

/// Deserializes raw wire bytes `bytes` with untrusted-input validation (SZ6), returning a JS value or sentinel.
export StructuredDeserializeBytes(env: mut runtime.Env, bytes: []u8, for_storage: bool): word.Value {
    empty_t: [0]TransferEntry = []
    empty_b: [0]u8 = []
    empty_s: [0]SharedBufferEntry = []
    ctx := SerializeContext(
        allow_shared: false,
        allow_public_refs: false,
        cross_origin_isolated: none,
        html_cluster_key: 0,
        target_html_cluster_key: none,
        target_oct_cluster_id: 0,
        publish_fn: none,
    )
    return DeserializeEntry(env, bytes, empty_t[..], empty_b[..], empty_s[..], 0, false, for_storage, false, &ctx, &NoHostSerializeHooks).value
}

// HTML 2.7.9 StructuredDeserializeWithTransfer (sec-structureddeserializewithtransfer)
/// Deserializes `rec` along with its transferred `ArrayBuffer`s, returning `(value, transfers)` where `transfers`
/// is an Array of the received buffers in transfer-list order (or sentinels on error).
export StructuredDeserializeWithTransfer(env: mut runtime.Env, rec: &SerializedRecord): (value: word.Value, transfers: word.Value) {
    ctx := DefaultSerializeContext()
    return DeserializeEntry(
        env,
        rec.bytes.Items(),
        rec.transfers.Items(),
        rec.transfer_bytes.Items(),
        rec.shared_buffers.Items(),
        rec.source_oct_cluster_id,
        rec.shared_refs_released,
        rec.for_storage,
        true,
        &ctx,
        &NoHostSerializeHooks,
    )
}

SerializeCloneFromTemps(env: mut runtime.Env, a: &Arena, t: &runtime.Temps): ?SerializedRecord from a {
    ctx := DefaultSerializeContext()
    return SerializeEntry(env, a, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), false, &ctx, &NoHostSerializeHooks)
}

DeserializeWithTransferAndRelease(env: mut runtime.Env, rec: mut SerializedRecord): word.Value {
    ctx := DefaultSerializeContext()
    out := DeserializeEntry(
        env,
        rec.bytes.Items(),
        rec.transfers.Items(),
        rec.transfer_bytes.Items(),
        rec.shared_buffers.Items(),
        rec.source_oct_cluster_id,
        rec.shared_refs_released,
        rec.for_storage,
        true,
        &ctx,
        &NoHostSerializeHooks,
    ).value
    t := runtime.ReserveTopWith(env, [out][..]) else {
        rec.ReleaseSharedRefs(env)
        return word.Exc
    }
    defer runtime.Release(env, t)
    rec.ReleaseSharedRefs(env)
    return t.Load(&*env.vs, 0)
}

/// Convenience helper implementing `structuredClone(value, { transfer })` over `env`'s scratch arena.
export StructuredClone(env: mut runtime.Env, value: word.Value, transfer_list: word.Value): word.Value {
    t := runtime.ReserveTopWith(env, [value, transfer_list][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var rec := SerializeCloneFromTemps(env, &sc, &t) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    return DeserializeWithTransferAndRelease(env, mut rec)
}
