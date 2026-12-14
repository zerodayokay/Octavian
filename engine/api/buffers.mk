// Zero-copy binary I/O buffers for Velox / Node-free runtimes and WebGPU/Canvas hosts (`06-embedding.md` §2, `B9`, `O13`).
// Provides `BytesView` (zero-copy `BlockTable.CellBytes` or `ExternalBytesTable.ViewSlice`), `SharedBytesView`
// (tear-free `SharedBytes`), zero-copy `ExternalMem`-backed `AdoptBuffer` / `NewExternalArrayBuffer` /
// `NewExternalArrayBufferMut` / `NewExternalArrayBufferWithHost` with O(1) free-list slot compaction and
// exactly-once finalizer delivery on detach / Halo GC / teardown, plus bulk `WriteBufferBytes` — zero `unsafe` blocks.

import oct_exec.builtins.buffer
import oct_exec.builtins.collections
import oct_exec.builtins.typedarray
import oct_exec.runtime
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import std.dyn

/// Finalizer callback invoked exactly once when an external/adopted `ArrayBuffer` is detached, collected by Halo GC,
/// or released at agent teardown (`(host, ctx, byte_len)`).
export type BufferFinalizerFn = fn(?dyn.SharedRef, u64, u64): void

/// Host backing callbacks for `Inside.NewExternalArrayBufferWithHost`.
/// Every callback receives `EnterHooks.buffer_host` (`?dyn.SharedRef`) and the caller's `ctx: u64`.
export struct ExternalBufferHost {
    export read_fn: ?runtime.HostExtReadFn
    export write_fn: ?runtime.HostExtWriteFn
    export on_finalize: ?BufferFinalizerFn
}

const ExtKindSlice: u8 = 0
const ExtKindOwned: u8 = 1
const ExtKindCallback: u8 = 2
const ExtKindTrustedCopy: u8 = 3

linear view struct OwnedExtBuf {
    buf: HeapList[u8]
    alloc: &Alloc
}

OwnedExtBuf.Release(self) {
    OwnedExtBuf(buf, alloc) := self
    buf.Free(alloc)
}

plain view struct ExternalBufferEntry {
    weak_ref_pin: u32
    ext_id: u32
    kind: u8
    byte_len: u64
    host: ?dyn.SharedRef
    ctx: u64
    on_finalize: ?BufferFinalizerFn
    finalized: bool
}

/// Per-agent table tracking zero-copy `ExternalMem` host-backed `ArrayBuffer` storage and finalizers with O(1)
/// free-list slot compaction. Linear so every owned `HeapList[u8]` is released on teardown.
export linear view struct ExternalBufferTable {
    entries: List[ExternalBufferEntry]
    owned_bufs: HeapList[?OwnedExtBuf]
    free_slots: List[u32]
    live_count: u32
    default_host: ?dyn.SharedRef
    table_alloc: &Alloc
    copy_alloc: &trusted.AgentTrustedAlloc
}

/// Creates an `ExternalBufferTable` bound to `default_host` and off-GC-heap allocators.
export ExternalBufferTable.NewWithHostAndAlloc(
    a: &Arena,
    default_host: ?dyn.SharedRef,
    table_alloc: &Alloc,
    copy_alloc: &trusted.AgentTrustedAlloc,
): ExternalBufferTable from a, default_host, table_alloc, copy_alloc {
    return ExternalBufferTable(
        entries: List[ExternalBufferEntry].New(a),
        owned_bufs: HeapList[?OwnedExtBuf].New(table_alloc),
        free_slots: List[u32].New(a),
        live_count: 0,
        default_host: default_host,
        table_alloc: table_alloc,
        copy_alloc: copy_alloc,
    )
}

/// Returns the number of registered external buffers whose finalizer has not yet run (O(1)).
export ExternalBufferTable.LiveCount(&self): u32 {
    return self.live_count
}

/// Returns total allocated tracking slot capacity (active + recycled free-list slots) for compaction verification.
export ExternalBufferTable.TableCapacity(&self): u32 {
    return Trunc[u32](Cast[u64](self.entries.Len()))
}

// Unregisters external backing and frees any owned `HeapList[u8]` at `idx` (always Unregister BEFORE Free!).
ExternalBufferTable.ReleaseBackingAt(
    mut self,
    jobs: mut runtime.JobQueue,
    idx: int,
    ext_id: u32,
    kind: u8,
) {
    if kind == ExtKindCallback {
        _ = jobs.UnregisterHostExtCb(ext_id)
    } else if kind == ExtKindTrustedCopy {
        _ = jobs.ExtBytesMut().UnregisterWith(ext_id, some(self.copy_alloc))
    } else {
        _ = jobs.ExtBytesMut().Unregister(ext_id)
    }
    if idx < self.owned_bufs.Len() {
        prev := Replace(mut self.owned_bufs.ItemsMut()[idx], none)
        if o := prev {
            o.Release()
        }
    }
}

// Clears entry metadata at `idx` and pushes `idx` onto `free_slots` in O(1).
ExternalBufferTable.RecycleEntrySlot(mut self, idx: int) {
    self.entries.ItemsMut()[idx] = ExternalBufferEntry(
        weak_ref_pin: 0,
        ext_id: 0,
        kind: 0,
        byte_len: 0,
        host: none,
        ctx: 0,
        on_finalize: none,
        finalized: true,
    )
    _ = self.free_slots.Push(Trunc[u32](Cast[u64](idx))) else {}
}

/// Fires all remaining unfinalized buffer finalizers exactly once and frees all owned backing buffers (teardown).
export ExternalBufferTable.FinalizeAll(mut self, jobs: mut runtime.JobQueue) {
    def_h := self.default_host
    n := self.entries.Len()
    for i in 0..n {
        e := self.entries.Items()[i]
        if e.finalized {
            continue
        }
        ext_id := e.ext_id
        kind := e.kind
        ctx := e.ctx
        byte_len := e.byte_len
        h := if e.host.IsSome() { e.host } else { def_h }
        cb_opt := e.on_finalize
        if self.live_count > 0 {
            self.live_count = self.live_count -% 1
        }
        self.ReleaseBackingAt(jobs, i, ext_id, kind)
        self.RecycleEntrySlot(i)
        if cb := cb_opt {
            cb(h, ctx, byte_len)
        }
    }
}

/// Consumes `ExternalBufferTable`, running `FinalizeAll` and releasing its internal `owned_bufs` buffer (`0` leaks).
export ExternalBufferTable.Close(self, jobs: mut runtime.JobQueue) {
    var tab := self
    tab.FinalizeAll(jobs)
    ExternalBufferTable(
        entries: _,
        owned_bufs: ob,
        free_slots: _,
        live_count: _,
        default_host: _,
        table_alloc: ta,
        copy_alloc: _,
    ) := tab
    var ob_v := ob
    for {
        item := ob_v.Pop() else { break }
        if o := item {
            o.Release()
        }
    }
    ob_v.FreeEmpty(ta)
}

/// Allocates a Halo `InstanceWeakRef` cell referencing `target` without adding `target` to `KeptObjects`.
AllocTrackingWeakRef(env: mut runtime.Env, t: &runtime.Temps, target_slot: u64, wr_slot: u64): bool {
    key := realm.EncodeIntrinsicProto(realm.IntrinsicId.WeakRefProto)
    sid := env.ss.GetOrCreateRootShape(
        env.agent,
        shape.MakeRootShapeKey(cell.InstanceWeakRef, key, 0, 1, env.realm.Subspace(), 0),
    ) else {
        return false
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        return false
    }
    t.Store(mut *env.vs, wr_slot, word.EncodeObjectUnchecked(o.idx))
    // Store target into OffWeakRefTarget (+16) through write barrier (`WK3`/`WK4`).
    return h.StoreValue(o.idx, cage.ObjectHeaderBytes +% 8, cage.ObjectHeaderBytes, t.Load(&*env.vs, target_slot))
}

/// Returns a zero-copy, borrow-checked `[]u8` slice directly over the live backing store of an unshared, attached,
/// in-bounds `ArrayBuffer`, `TypedArray`, or `DataView` (`O13`, `B9`).
/// Works for both Halo-managed buffers (`BlockTable.CellBytes`) and slice/`HeapList`-backed host `ExternalMem`
/// buffers (`ExternalBytesTable.ViewSlice`). Returns `none` for non-buffers, detached buffers, OOB views,
/// `SharedArrayBuffer`s, callback-backed host buffers, and Wasm DataStore/ExternalMem buffers.
export Inside.BytesView(&self, val: word.Value): ?[]u8 from self {
    (err, buf_idx, store_idx, byte_off, byte_len) := ResolveUnsharedBytesVal(&self.env, val)
    if err != 0 {
        return none
    }
    if byte_len == 0 {
        return some(b"")
    }
    if buffer.IsHostExtBuffer(&self.env, buf_idx) {
        return self.env.HostExtViewSlice(buffer.BufferExternalMemId(&self.env, buf_idx), byte_off, byte_len)
    }
    if buffer.IsDataStoreBuffer(&self.env, buf_idx) || buffer.IsExternalMemBuffer(&self.env, buf_idx) {
        return none
    }
    if store_idx == 0 {
        return none
    }
    store_size := buffer.BufferStoreSize(&self.env, store_idx)
    return self.env.s.bt.CellBytes(self.env.s.c, store_idx, store_size, elements.StoreHeaderBytes +% byte_off, byte_len)
}

/// Returns a tear-free `SharedBytes` view over a `SharedArrayBuffer` (or a `TypedArray` / `DataView` over one),
/// or `none` if `val` is not backed by a `SharedArrayBuffer` (`B9`, `O13`).
export Inside.SharedBytesView(&self, val: word.Value): ?SharedBytes from self {
    return SyncBorrowSharedBytesVal(&self.env, val)
}

/// Bulk-copies `src` into an attached, unshared `ArrayBuffer`, `TypedArray`, or `DataView` at `offset` via
/// `buffer.WriteArrayBufferSlice` (DataStore / ExternalMem / HostExt) or `BlockTable.CellWriteBytes` (`O13`).
/// Returns `false` if detached, shared, non-buffer, or out of bounds.
export Inside.WriteBufferBytes(mut self, val: word.Value, offset: u64, src: []u8): bool {
    (err, buf_idx, store_idx, byte_off, byte_len) := ResolveUnsharedBytesVal(&self.env, val)
    if err != 0 {
        return false
    }
    slen := Cast[u64](src.Len())
    if offset > byte_len || slen > byte_len -% offset {
        return false
    }
    if slen == 0 {
        return true
    }
    if buffer.IsDataStoreBuffer(&self.env, buf_idx) || buffer.IsExternalMemBuffer(&self.env, buf_idx) {
        return buffer.WriteArrayBufferSlice(&self.env, buf_idx, byte_off +% offset, src)
    }
    if store_idx == 0 {
        return false
    }
    store_size := buffer.BufferStoreSize(&self.env, store_idx)
    return self.env.s.bt.CellWriteBytes(
        self.env.s.c,
        store_idx,
        store_size,
        elements.StoreHeaderBytes +% byte_off +% offset,
        src,
    )
}

FinishNewArrayBuffer(env: mut runtime.Env, t: &runtime.Temps, ab: word.Value): EvalError!word.Value {
    if ab == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if ab == word.Term {
        fail runtime.ScriptTerminated
    }
    return t.Load(&*env.vs, 1)
}

/// Allocates a zero-initialized JS `ArrayBuffer` of `byte_len` bytes (`O13`).
export Inside.NewArrayBuffer(mut self, byte_len: u64): EvalError!word.Value {
    t := runtime.ReserveTop(mut self.env, 3) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    t.Store(mut *self.env.vs, 0, self.env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    ab := buffer.AllocateArrayBuffer(mut self.env, &t, 0, 1, 2, byte_len, false, byte_len)
    return try FinishNewArrayBuffer(mut self.env, &t, ab)
}

/// Allocates a JS `ArrayBuffer` initialized with `data` using a single bulk copy without redundant zero-fill (`O13`).
export Inside.NewArrayBufferFromBytes(mut self, data: []u8): EvalError!word.Value {
    t := runtime.ReserveTop(mut self.env, 3) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    t.Store(mut *self.env.vs, 0, self.env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    ab := buffer.AllocateArrayBufferFromBytes(mut self.env, &t, 0, 1, 2, data)
    return try FinishNewArrayBuffer(mut self.env, &t, ab)
}

/// Allocates a JS `Uint8Array` of `byte_len` bytes (`O13`).
export Inside.NewUint8Array(mut self, byte_len: u64): EvalError!word.Value {
    t := runtime.ReserveTop(mut self.env, 5) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    t.Store(mut *self.env.vs, 0, self.env.realm.GetIntrinsic(realm.IntrinsicId.Uint8Array))
    ta := typedarray.AllocateTypedArray(mut self.env, &t, 0, 1, 2, 3, 4, typedarray.TypedArrayKind.Uint8, some(byte_len))
    if ta == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if ta == word.Term {
        fail runtime.ScriptTerminated
    }
    return t.Load(&*self.env.vs, 1)
}

/// Allocates a JS `SharedArrayBuffer` of `byte_len` bytes (`O13`, requires `shared_memory: true`).
export Inside.NewSharedArrayBuffer(mut self, byte_len: u64): EvalError!word.Value {
    t := runtime.ReserveTop(mut self.env, 3) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    t.Store(mut *self.env.vs, 0, self.env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer))
    sab := buffer.AllocateSharedArrayBuffer(mut self.env, &t, 0, 1, 2, byte_len, false, byte_len)
    if sab == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if sab == word.Term {
        fail runtime.ScriptTerminated
    }
    return t.Load(&*self.env.vs, 1)
}

// Pins temp slot `slot` into `env.jobs` and returns its non-GC pin handle (`O13`).
PinExtBufferTempSlot(env: mut runtime.Env, t: &runtime.Temps, slot: u64): ?u32 {
    return runtime.PinJobRoot(env, t.Load(&*env.vs, slot))
}

// Pops a recycled slot from `free_slots`, or appends one inactive slot to both `entries` and `owned_bufs` atomically.
Inside.ReserveExtBufferSlot(mut self): OutOfMemory!int {
    if free_idx := self.ext_buffers.free_slots.Pop() {
        return Cast[int](free_idx)
    }
    idx := self.ext_buffers.entries.Len()
    try self.ext_buffers.entries.Push(ExternalBufferEntry(
        weak_ref_pin: 0,
        ext_id: 0,
        kind: 0,
        byte_len: 0,
        host: none,
        ctx: 0,
        on_finalize: none,
        finalized: true,
    ))
    empty_slot: ?OwnedExtBuf = none
    self.ext_buffers.owned_bufs.Push(self.ext_buffers.table_alloc, empty_slot) else {
        if o := empty_slot {
            o.Release()
        }
        _ = self.ext_buffers.entries.Pop()
        fail OutOfMemory
    }
    return idx
}

Inside.ReleaseUnusedExtBufferSlot(mut self, slot_idx: int) {
    _ = self.ext_buffers.free_slots.Push(Trunc[u32](Cast[u64](slot_idx))) else {}
}

// Allocates the Halo `FlagBufferExternalMem | FlagBufferHostExt` `ArrayBuffer` + tracking `WeakRef` + root pin.
// Stores the rooted `ArrayBuffer` in `t[0]` and returns `wr_pin` on success.
Inside.AllocTrackedHostExtBuffer(
    mut self,
    t: &runtime.Temps,
    ext_id: u32,
    byte_len: u64,
): EvalError!u32 {
    ab := buffer.NewHostExternalArrayBuffer(mut self.env, ext_id, byte_len)
    if ab == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if ab == word.Term {
        fail runtime.ScriptTerminated
    }
    t.Store(mut *self.env.vs, 0, ab)
    if !AllocTrackingWeakRef(mut self.env, t, 0, 1) {
        fail OutOfMemory
    }
    wr_pin := PinExtBufferTempSlot(mut self.env, t, 1) else {
        fail OutOfMemory
    }
    return wr_pin
}

/// Adopts an owned `HeapList[u8]` buffer **zero-copy** into an `ExternalMem`-backed JS `ArrayBuffer`.
/// The JS `ArrayBuffer` reads and writes `buf`'s memory directly with zero Halo GC-heap byte copies.
/// On detach (host or JS `transfer()`), Halo GC collection, or agent teardown, the backing slot is unregistered
/// first, `buf` is freed via `alloc`, and `on_finalize(host, ctx, byte_len)` fires **exactly once**.
/// On error, `buf` remains owned by the caller per Mk's linear-on-failure rule.
export Inside.AdoptBuffer(
    mut self,
    buf: HeapList[u8] into self,
    alloc: &Alloc into self,
    host: ?dyn.SharedRef into self,
    ctx: u64,
    on_finalize: ?BufferFinalizerFn,
): EvalError!word.Value {
    n := Cast[u64](buf.Len())
    slot_idx := try self.ReserveExtBufferSlot()
    ext_id := self.env.jobs.ExtBytesMut().RegisterOwnedBytes(buf.Items()) else {
        self.ReleaseUnusedExtBufferSlot(slot_idx)
        fail OutOfMemory
    }
    t := runtime.ReserveTop(mut self.env, 2) else {
        _ = self.env.jobs.ExtBytesMut().Unregister(ext_id)
        self.ReleaseUnusedExtBufferSlot(slot_idx)
        fail OutOfMemory
    }
    defer runtime.Release(mut self.env, t)
    wr_pin := self.AllocTrackedHostExtBuffer(&t, ext_id, n) else err {
        _ = self.env.jobs.ExtBytesMut().Unregister(ext_id)
        self.ReleaseUnusedExtBufferSlot(slot_idx)
        fail err
    }
    // Infallible commit: store entry metadata first, then transfer linear `buf` ownership into `owned_bufs[slot_idx]`.
    self.ext_buffers.entries.ItemsMut()[slot_idx] = ExternalBufferEntry(
        weak_ref_pin: wr_pin,
        ext_id: ext_id,
        kind: ExtKindOwned,
        byte_len: n,
        host: host,
        ctx: ctx,
        on_finalize: on_finalize,
        finalized: false,
    )
    prev := Replace(mut self.ext_buffers.owned_bufs.ItemsMut()[slot_idx], some(OwnedExtBuf(buf: buf, alloc: alloc)))
    if p := prev {
        p.Release()
    }
    self.ext_buffers.live_count = self.ext_buffers.live_count +% 1
    return t.Load(&*self.env.vs, 0)
}

/// Creates a host `ExternalMem`-backed `ArrayBuffer` populated from read-only `data` (allocated off the Halo GC heap
/// in the agent's freeable `AgentTrustedAlloc`, supporting zero-copy `BytesView` and O(1) slot compaction) and
/// registers `on_finalize(host, ctx, byte_len)` to run **exactly once** on detach, Halo GC, or teardown (`O13`).
export Inside.NewExternalArrayBuffer(
    mut self,
    data: []u8,
    host: ?dyn.SharedRef into self,
    ctx: u64,
    on_finalize: ?BufferFinalizerFn,
): EvalError!word.Value {
    n := Cast[u64](data.Len())
    slot_idx := try self.ReserveExtBufferSlot()
    ext_id := self.env.jobs.ExtBytesMut().RegisterCopy(self.ext_buffers.copy_alloc, data) else {
        self.ReleaseUnusedExtBufferSlot(slot_idx)
        fail OutOfMemory
    }
    t := runtime.ReserveTop(mut self.env, 2) else {
        _ = self.env.jobs.ExtBytesMut().UnregisterWith(ext_id, some(self.ext_buffers.copy_alloc))
        self.ReleaseUnusedExtBufferSlot(slot_idx)
        fail OutOfMemory
    }
    defer runtime.Release(mut self.env, t)
    wr_pin := self.AllocTrackedHostExtBuffer(&t, ext_id, n) else err {
        _ = self.env.jobs.ExtBytesMut().UnregisterWith(ext_id, some(self.ext_buffers.copy_alloc))
        self.ReleaseUnusedExtBufferSlot(slot_idx)
        fail err
    }
    self.ext_buffers.entries.ItemsMut()[slot_idx] = ExternalBufferEntry(
        weak_ref_pin: wr_pin,
        ext_id: ext_id,
        kind: ExtKindTrustedCopy,
        byte_len: n,
        host: host,
        ctx: ctx,
        on_finalize: on_finalize,
        finalized: false,
    )
    self.ext_buffers.live_count = self.ext_buffers.live_count +% 1
    return t.Load(&*self.env.vs, 0)
}

/// Creates a **zero-copy** `ExternalMem`-backed `ArrayBuffer` directly over mutable host slice `data`.
/// JS `Uint8Array` / `DataView` / `BytesView` read and mutate `data` in place with zero copies and zero heap
/// allocations for payload bytes. `data` stays borrowed for the agent's lifetime (`into self`), and `on_finalize`
/// runs **exactly once** on detach, Halo GC, or teardown.
export Inside.NewExternalArrayBufferMut(
    mut self,
    data: mut []u8 into self,
    host: ?dyn.SharedRef into self,
    ctx: u64,
    on_finalize: ?BufferFinalizerFn,
): EvalError!word.Value {
    n := Cast[u64](data.Len())
    slot_idx := try self.ReserveExtBufferSlot()
    ext_id := self.env.jobs.ExtBytesMut().RegisterSlice(data) else {
        self.ReleaseUnusedExtBufferSlot(slot_idx)
        fail OutOfMemory
    }
    t := runtime.ReserveTop(mut self.env, 2) else {
        _ = self.env.jobs.ExtBytesMut().Unregister(ext_id)
        self.ReleaseUnusedExtBufferSlot(slot_idx)
        fail OutOfMemory
    }
    defer runtime.Release(mut self.env, t)
    wr_pin := self.AllocTrackedHostExtBuffer(&t, ext_id, n) else err {
        _ = self.env.jobs.ExtBytesMut().Unregister(ext_id)
        self.ReleaseUnusedExtBufferSlot(slot_idx)
        fail err
    }
    self.ext_buffers.entries.ItemsMut()[slot_idx] = ExternalBufferEntry(
        weak_ref_pin: wr_pin,
        ext_id: ext_id,
        kind: ExtKindSlice,
        byte_len: n,
        host: host,
        ctx: ctx,
        on_finalize: on_finalize,
        finalized: false,
    )
    self.ext_buffers.live_count = self.ext_buffers.live_count +% 1
    return t.Load(&*self.env.vs, 0)
}

/// Creates a **zero-copy** callback-backed `ExternalMem` `ArrayBuffer` of `byte_len` bytes delegating reads, writes,
/// and exact-once finalization to `backing` (`ExternalBufferHost`) with `EnterHooks.buffer_host` + `ctx`.
export Inside.NewExternalArrayBufferWithHost(
    mut self,
    byte_len: u64,
    backing: ExternalBufferHost,
    ctx: u64,
): EvalError!word.Value {
    slot_idx := try self.ReserveExtBufferSlot()
    ext_id := self.env.jobs.RegisterHostExtCb(ctx, byte_len, backing.read_fn, backing.write_fn) else {
        self.ReleaseUnusedExtBufferSlot(slot_idx)
        fail OutOfMemory
    }
    t := runtime.ReserveTop(mut self.env, 2) else {
        _ = self.env.jobs.UnregisterHostExtCb(ext_id)
        self.ReleaseUnusedExtBufferSlot(slot_idx)
        fail OutOfMemory
    }
    defer runtime.Release(mut self.env, t)
    wr_pin := self.AllocTrackedHostExtBuffer(&t, ext_id, byte_len) else err {
        _ = self.env.jobs.UnregisterHostExtCb(ext_id)
        self.ReleaseUnusedExtBufferSlot(slot_idx)
        fail err
    }
    self.ext_buffers.entries.ItemsMut()[slot_idx] = ExternalBufferEntry(
        weak_ref_pin: wr_pin,
        ext_id: ext_id,
        kind: ExtKindCallback,
        byte_len: byte_len,
        host: none,
        ctx: ctx,
        on_finalize: backing.on_finalize,
        finalized: false,
    )
    self.ext_buffers.live_count = self.ext_buffers.live_count +% 1
    return t.Load(&*self.env.vs, 0)
}

/// Detaches unshared `ArrayBuffer` `ab` and immediately fires its registered external finalizer (if any) once (`O13`).
export Inside.DetachArrayBuffer(mut self, ab: word.Value): bool {
    if !buffer.IsArrayBufferObj(&self.env, ab) {
        return false
    }
    buf_idx := word.RefIndex(ab)
    if buffer.IsSharedArrayBufferCell(&self.env, buf_idx) {
        return false
    }
    if !buffer.DetachArrayBuffer(mut self.env, buf_idx) {
        return false
    }
    _ = self.PollBufferFinalizers()
    return true
}

/// Polls all registered external `ArrayBuffer`s: any buffer collected by Halo GC (its `InstanceWeakRef` target cleared
/// to `undefined`) or detached (`IsDetachedBuffer`, including JS `ArrayBuffer.prototype.transfer`) unregisters its
/// `ExternalMem` backing, frees any adopted `HeapList[u8]`, recycles its tracking slot in O(1), and invokes its
/// finalizer **exactly once** (`O13`, `[B-5]`). Returns the count of finalizers settled.
export Inside.PollBufferFinalizers(mut self): u32 {
    var sc := self.env.scratch.Sub() else {
        return 0
    }
    defer sc.Free()
    var due := List[int].New(&sc)
    var fired: u32 = 0
    def_h := self.ext_buffers.default_host
    var i := 0
    for i < self.ext_buffers.entries.Len() {
        entry := self.ext_buffers.entries.Items()[i]
        if entry.finalized {
            i += 1
            continue
        }
        wr_val := runtime.GetPinnedJobRoot(&self.env, entry.weak_ref_pin)
        var should_finalize := true
        if word.IsObject(wr_val) {
            target := collections.WeakRefTargetOf(&self.env, word.RefIndex(wr_val))
            if word.IsObject(target) && !buffer.IsDetachedBuffer(&self.env, word.RefIndex(target)) {
                should_finalize = false
            }
        }
        if should_finalize {
            pin := entry.weak_ref_pin
            ext_id := entry.ext_id
            kind := entry.kind
            self.ext_buffers.entries.ItemsMut()[i].finalized = true
            if self.ext_buffers.live_count > 0 {
                self.ext_buffers.live_count = self.ext_buffers.live_count -% 1
            }
            runtime.UnpinJobRoot(mut self.env, pin)
            self.ext_buffers.ReleaseBackingAt(mut *self.env.jobs, i, ext_id, kind)
            due.Push(i) else {
                h := if entry.host.IsSome() { entry.host } else { def_h }
                cb_opt := entry.on_finalize
                ctx := entry.ctx
                byte_len := entry.byte_len
                self.ext_buffers.RecycleEntrySlot(i)
                if cb := cb_opt {
                    cb(h, ctx, byte_len)
                }
            }
            fired = fired +% 1
        }
        i += 1
    }
    for idx in due.Items() {
        if idx < self.ext_buffers.entries.Len() {
            e := self.ext_buffers.entries.Items()[idx]
            h := if e.host.IsSome() { e.host } else { def_h }
            cb_opt := e.on_finalize
            ctx := e.ctx
            byte_len := e.byte_len
            self.ext_buffers.RecycleEntrySlot(idx)
            if cb := cb_opt {
                cb(h, ctx, byte_len)
            }
        }
    }
    return fired
}

/// Returns how many external/adopted `ArrayBuffer`s currently await finalization (O(1)).
export Inside.LiveExternalBufferCount(&self): u32 {
    return self.ext_buffers.LiveCount()
}

/// Returns total allocated slot capacity of the external-buffer tracking table (active + recycled).
export Inside.ExternalBufferTableCapacity(&self): u32 {
    return self.ext_buffers.TableCapacity()
}

/// Returns total allocated slot capacity of the underlying `ExternalBytesTable` (active + recycled).
export Inside.ExternalBytesTableCapacity(&self): u32 {
    return self.env.jobs.ExtBytes().SlotCapacity()
}

/// Returns total allocated slot capacity of the callback-backed host buffer table (active + recycled).
export Inside.ExternalCallbackTableCapacity(&self): u32 {
    return self.env.jobs.HostExtCbCapacity()
}

/// Finalizes all remaining external buffers on this agent immediately (idempotent; also run by `Inside.Close`).
/// Detaches every live tracked `InstanceArrayBuffer` cell BEFORE unpinning and recycling its backing `ext_id`,
/// preventing both live-agent ABA slot aliasing and stale external backing references in captured app snapshots (`B-1`).
export Inside.FinalizeExternalBuffers(mut self) {
    n := self.ext_buffers.entries.Len()
    for i in 0..n {
        e := self.ext_buffers.entries.Items()[i]
        if !e.finalized {
            wr_val := runtime.GetPinnedJobRoot(&self.env, e.weak_ref_pin)
            if word.IsObject(wr_val) {
                target := collections.WeakRefTargetOf(&self.env, word.RefIndex(wr_val))
                if word.IsObject(target) && !buffer.IsDetachedBuffer(&self.env, word.RefIndex(target)) {
                    _ = buffer.DetachArrayBuffer(mut self.env, word.RefIndex(target))
                }
            }
            runtime.UnpinJobRoot(mut self.env, e.weak_ref_pin)
        }
    }
    self.ext_buffers.FinalizeAll(mut *self.env.jobs)
}
