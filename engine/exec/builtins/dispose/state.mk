// Why: Defines heap cell layouts, resource-list operations, and GC-write-barriered closure capture accessors for `DisposableStack` and `AsyncDisposableStack`.
// What: `MagicSyncStack`, `MagicAsyncStack`, `StatePending`, `StateDisposed`, `KindSyncDispose`, `KindAsyncDispose`, `ClosureAdopt`..`FlagHasError`, `TagState`, `CreateStackInstance`, `MatchStackTag`, `RequireStackSlot`, `SetStackDisposed`, `LoadStackList`, `StoreStackList`, `ClearStackList`, `AppendResource`, `ResourceCount`, `LoadResource`, `NewDisposeClosure`, `CalleeCaptureSlot`, `RecordCapture`, `StoreRecordCaptureFrom`, `StoreRecordCaptureInt`, `ClearRecordCapture`.
// How: Packs stack tag/state in raw word 0 (`OffStackTag`, +16) and `[[DisposableResourceStack]]` in traced word 1 (`OffStackList`, +24) of `InstanceGenerator` cells, using `h.StoreValue` and `exotic.ArraySetIndex` so generational and marking write barriers hold across moving nursery GC.

import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import runtime

/// Instance type used for `DisposableStack` and `AsyncDisposableStack` objects.
const StackInstanceType: u16 = cell.InstanceGenerator

/// Fixed cell size in bytes for `StackInstanceType` with 0 inline property slots (`16 + 3 * 8 = 40`).
const StackCellBytes: u64 = 40

/// Byte offset of raw 64-bit magic + state word (internal word 0).
const OffStackTag: u64 = 16

/// Byte offset of `[[DisposableResourceStack]]` traced `Value` word (internal word 1).
const OffStackList: u64 = 24

/// Byte offset of unused internal `ref32` word (internal word 2 low).
const OffStackRef: u64 = 32

/// Byte offset of unused high 32 bits of internal word 2.
const OffStackAux32: u64 = 36

/// Magic prefix mask (high 32 bits of `OffStackTag`).
const MagicMask: u64 = 0xFFFF_FFFF_0000_0000

/// Magic tag for `DisposableStack` instances (`[[DisposableState]]`).
export const MagicSyncStack: u64 = 0x4C58_4453_0000_0000

/// Magic tag for `AsyncDisposableStack` instances (`[[AsyncDisposableState]]`).
export const MagicAsyncStack: u64 = 0x4C58_4144_0000_0000

/// Stack state: pending (`~pending~`).
export const StatePending: u8 = 0

/// Stack state: disposed (`~disposed~`).
export const StateDisposed: u8 = 1

/// Resource disposal kind: `~sync-dispose~`.
export const KindSyncDispose: i32 = 0

/// Resource disposal kind: `~async-dispose~`.
export const KindAsyncDispose: i32 = 1

/// Internal closure dispatch kind: `adopt` wrapper calling `onDispose(value)`.
export const ClosureAdopt: i32 = 1

/// Internal closure dispatch kind: `GetDisposeMethod` sync-to-async wrapper returning a Promise.
export const ClosureAsyncSyncWrap: i32 = 2

/// Internal record dispatch kind: async `DisposeResources` state machine record.
export const RecordAsyncDisposeState: i32 = 3

/// Internal closure dispatch kind: async `DisposeResources` `Await` fulfillment continuation.
export const ClosureAsyncResumeFulfill: i32 = 4

/// Internal closure dispatch kind: async `DisposeResources` `Await` rejection continuation.
export const ClosureAsyncResumeReject: i32 = 5

/// Capture index for internal record dispatch kind.
export const StateCapKind: u32 = 0
/// Capture index for `[[DisposableResourceStack]]` list in async disposal state.
export const StateCapList: u32 = 1
/// Capture index for reverse-iteration resource index in async disposal state.
export const StateCapIndex: u32 = 2
/// Capture index for bit flags (`FlagNeedsAwait` / `FlagHasAwaited` / `FlagHasError`).
export const StateCapFlags: u32 = 3
/// Capture index for pending error chained via `SuppressedError`.
export const StateCapError: u32 = 4
/// Capture index for outer `PromiseCapability.[[Promise]]`.
export const StateCapPromise: u32 = 5
/// Capture index for outer `PromiseCapability.[[Resolve]]`.
export const StateCapResolve: u32 = 6
/// Capture index for outer `PromiseCapability.[[Reject]]`.
export const StateCapReject: u32 = 7
/// Total capture count in `RecordAsyncDisposeState`.
export const AsyncStateCaptures: u32 = 8

/// Flag bit: a sync resource or `null`/`undefined` entry deferred an `Await(undefined)` tick.
export const FlagNeedsAwait: i32 = 1
/// Flag bit: at least one `Await` suspension has occurred during this `DisposeResources` run.
export const FlagHasAwaited: i32 = 2
/// Flag bit: at least one error has been recorded in `StateCapError`.
export const FlagHasError: i32 = 4

/// Encodes a stack tag word for `magic` and `state`.
EncodeStackTag(magic: u64, state: u8): u64 {
    return magic | u64(state)
}

/// Extracts state (`StatePending` or `StateDisposed`) from a stack tag word.
export TagState(tag: u64): u8 {
    return Trunc[u8](tag & 0xFF)
}

/// Allocates a `DisposableStack` or `AsyncDisposableStack` cell in `t[out_slot]` using prototype in `t[proto_slot]`
/// and initializes its `[[DisposableResourceStack]]` to a fresh empty Array (using `t[list_slot]` as temporary).
export CreateStackInstance(
    env: mut runtime.Env,
    t: &runtime.Temps,
    proto_slot: u64,
    magic: u64,
    out_slot: u64,
    list_slot: u64,
): word.Value {
    pk := RootProtoShapeKey(env, t, proto_slot, realm.IntrinsicId.ObjectProto) else {
        return runtime.InternalIn(env)
    }
    owner_agent := if pk.owner != 0 { env.agent } else { none }
    sid := env.ss.GetOrCreateRootShape(owner_agent, shape.MakeRootShapeKey(StackInstanceType, pk.key, 0, 3, env.realm.Subspace(), pk.owner)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return runtime.InternalIn(env)
    }
    if !h.StoreRaw64(o.idx, o.size, OffStackTag, EncodeStackTag(magic, StatePending)) || !h.InitValue(o.idx, o.size, OffStackList, word.Undefined) || !h.StoreRaw32(o.idx, o.size, OffStackRef, 0) || !h.StoreRaw32(o.idx, o.size, OffStackAux32, 0) {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, out_slot, word.EncodeObjectUnchecked(o.idx))
    if !runtime.NewListIn(env, t, list_slot) {
        return word.Exc
    }
    if !StoreStackList(env, t, out_slot, list_slot) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, out_slot)
}

/// Returns the stack tag if `v` is an object of `StackInstanceType` matching `magic`, else `none`.
export MatchStackTag(env: mut runtime.Env, v: word.Value, magic: u64): ?u64 {
    if !word.IsObject(v) {
        return none
    }
    idx := word.RefIndex(v)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != StackInstanceType {
        return none
    }
    tag := h.LoadValue(idx, StackCellBytes, OffStackTag)
    if (tag & MagicMask) != magic {
        return none
    }
    return some(tag)
}

/// Checks `[[DisposableState]]` / `[[AsyncDisposableState]]` on `t[self_slot]`; throws `TypeError` otherwise.
export RequireStackSlot(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64, magic: u64): ?u64 {
    tag := MatchStackTag(env, t.Load(&*env.vs, self_slot), magic) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver")
        return none
    }
    return some(tag)
}

/// Marks the stack in `t[self_slot]` as `StateDisposed`.
export SetStackDisposed(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64, magic: u64) {
    var h := runtime.HeapOf(mut *env.s)
    _ = h.StoreRaw64(word.RefIndex(t.Load(&*env.vs, self_slot)), StackCellBytes, OffStackTag, EncodeStackTag(magic, StateDisposed))
}

/// Loads `[[DisposableResourceStack]]` from `t[self_slot]`.
export LoadStackList(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    return h.LoadValue(word.RefIndex(t.Load(&*env.vs, self_slot)), StackCellBytes, OffStackList)
}

/// Stores `t[list_slot]` into `[[DisposableResourceStack]]` of `t[self_slot]` through the write barrier.
export StoreStackList(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64, list_slot: u64): bool {
    var h := runtime.HeapOf(mut *env.s)
    return h.StoreValue(word.RefIndex(t.Load(&*env.vs, self_slot)), StackCellBytes, OffStackList, t.Load(&*env.vs, list_slot))
}

/// Clears `[[DisposableResourceStack]]` of `t[self_slot]` to `undefined` through the write barrier.
export ClearStackList(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64): bool {
    var h := runtime.HeapOf(mut *env.s)
    return h.StoreValue(word.RefIndex(t.Load(&*env.vs, self_slot)), StackCellBytes, OffStackList, word.Undefined)
}

/// Appends resource `{ [[ResourceValue]]: t[val_slot], [[Kind]]: kind, [[DisposeMethod]]: t[method_slot] }`
/// to the Array in `t[list_slot]`.
export AppendResource(
    env: mut runtime.Env,
    t: &runtime.Temps,
    list_slot: u64,
    val_slot: u64,
    kind: i32,
    method_slot: u64,
): bool {
    var h0 := runtime.HeapOf(mut *env.s)
    n0 := elements.ArrayLength(&h0, word.RefIndex(t.Load(&*env.vs, list_slot)))
    if !runtime.SetItemIn(env, t, list_slot, n0, t.Load(&*env.vs, val_slot)) {
        return false
    }
    var h1 := runtime.HeapOf(mut *env.s)
    n1 := elements.ArrayLength(&h1, word.RefIndex(t.Load(&*env.vs, list_slot)))
    if !runtime.SetItemIn(env, t, list_slot, n1, word.BoxInt32(kind)) {
        return false
    }
    var h2 := runtime.HeapOf(mut *env.s)
    n2 := elements.ArrayLength(&h2, word.RefIndex(t.Load(&*env.vs, list_slot)))
    return runtime.SetItemIn(env, t, list_slot, n2, t.Load(&*env.vs, method_slot))
}

/// Returns the number of DisposableResource records stored in `t[list_slot]`.
export ResourceCount(env: mut runtime.Env, t: &runtime.Temps, list_slot: u64): u32 {
    if !word.IsObject(t.Load(&*env.vs, list_slot)) {
        return 0
    }
    var h := runtime.HeapOf(mut *env.s)
    return elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, list_slot))) / 3
}

/// Reads resource `idx` from `t[list_slot]` into `t[val_slot]` and `t[method_slot]`, returning its `kind`.
export LoadResource(
    env: mut runtime.Env,
    t: &runtime.Temps,
    list_slot: u64,
    idx: u32,
    val_slot: u64,
    method_slot: u64,
): i32 {
    base := idx *% 3
    t.Store(mut *env.vs, val_slot, runtime.ItemIn(env, t, list_slot, base))
    t.Store(mut *env.vs, method_slot, runtime.ItemIn(env, t, list_slot, base +% 2))
    return word.UnboxInt32(runtime.ItemIn(env, t, list_slot, base +% 1))
}

/// Creates a `DisposeInternalNative` function object (`length = 0`, `name = ""`, or raw 0-prop record when `exposed == false`)
/// with `k` captures (`capture 0 = kind`, `captures 1..k-1 = t[from..from+k-2]`).
export NewDisposeClosure(
    env: mut runtime.Env,
    kind: i32,
    k: u32,
    exposed: bool,
    t: &runtime.Temps,
    from: u64,
): word.Value {
    fn_idx := DisposeInternalIndex(env) else {
        return runtime.InternalIn(env)
    }
    inline: u8 = if exposed { 2 } else { 0 }
    root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceMethodFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), inline, Trunc[u8](closure.FunctionInternalWords(k)), env.realm.Subspace(), 0)) else {
        return runtime.InternalIn(env)
    }
    var sid := root
    if exposed {
        with_len := env.ss.AddDataProperty(root, env.names.length, shape.AttrConfigurable) else {
            return runtime.InternalIn(env)
        }
        sid = env.ss.AddDataProperty(with_len, env.names.name, shape.AttrConfigurable) else {
            return runtime.InternalIn(env)
        }
    }
    rec := env.ss.GetShape(sid)
    var undef: [8]word.Value = [word.Undefined; 8]
    if k == 0 || k > 8 {
        return runtime.InternalIn(env)
    }
    undef[0] = word.BoxInt32(kind)
    var h := runtime.HeapOf(mut *env.s)
    f := closure.NewFunction(mut h, sid, &rec, fn_idx, word.Undefined, undef[0..Cast[int](k)]) else {
        return runtime.InternalIn(env)
    }
    if exposed {
        words := closure.FunctionInternalWords(k)
        size := closure.FunctionCellSize(k, 2)
        if !h.InitValue(f, size, cell.InlineSlotOffset(words, 0), word.BoxInt32(0)) || !h.InitValue(f, size, cell.InlineSlotOffset(words, 1), word.EncodeStringUnchecked(env.names.empty)) {
            return runtime.InternalIn(env)
        }
    }
    size := closure.FunctionCellSize(k, u32(inline))
    for j in 1..k {
        if !closure.InitCapture(mut h, f, size, j, t.Load(&*env.vs, from +% u64(j -% 1))) {
            return runtime.InternalIn(env)
        }
    }
    return word.EncodeObjectUnchecked(f)
}

/// Reads capture `j` from the function cell rooted in `t[fn_slot]`.
export CalleeCaptureSlot(env: mut runtime.Env, t: &runtime.Temps, fn_slot: u64, j: u32): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    f := word.RefIndex(t.Load(&*env.vs, fn_slot))
    return closure.LoadCapture(&h, f, closure.CaptureCount(&h, f), j)
}

/// Reads capture `j` from internal record `t[rec_slot]`.
export RecordCapture(env: mut runtime.Env, t: &runtime.Temps, rec_slot: u64, j: u32): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    f := word.RefIndex(t.Load(&*env.vs, rec_slot))
    return closure.LoadCapture(&h, f, AsyncStateCaptures, j)
}

/// Stores `t[val_slot]` into capture `j` of internal record `t[rec_slot]` through the write barrier.
export StoreRecordCaptureFrom(env: mut runtime.Env, t: &runtime.Temps, rec_slot: u64, j: u32, val_slot: u64): bool {
    var h := runtime.HeapOf(mut *env.s)
    f := word.RefIndex(t.Load(&*env.vs, rec_slot))
    return h.StoreValue(f, closure.FunctionCellSize(AsyncStateCaptures, 0), closure.CaptureOffset(j), t.Load(&*env.vs, val_slot))
}

/// Stores boxed integer `v` into capture `j` of internal record `t[rec_slot]` through the write barrier.
export StoreRecordCaptureInt(env: mut runtime.Env, t: &runtime.Temps, rec_slot: u64, j: u32, v: i32): bool {
    var h := runtime.HeapOf(mut *env.s)
    f := word.RefIndex(t.Load(&*env.vs, rec_slot))
    return h.StoreValue(f, closure.FunctionCellSize(AsyncStateCaptures, 0), closure.CaptureOffset(j), word.BoxInt32(v))
}

/// Clears capture `j` of internal record `t[rec_slot]` to `undefined` through the write barrier.
export ClearRecordCapture(env: mut runtime.Env, t: &runtime.Temps, rec_slot: u64, j: u32): bool {
    var h := runtime.HeapOf(mut *env.s)
    f := word.RefIndex(t.Load(&*env.vs, rec_slot))
    return h.StoreValue(f, closure.FunctionCellSize(AsyncStateCaptures, 0), closure.CaptureOffset(j), word.Undefined)
}
