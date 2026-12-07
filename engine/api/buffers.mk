// Zero-copy binary I/O buffers for Node/Bun/Deno runtimes and WebGPU/Canvas hosts (`06-embedding.md` §2, `B9`, `O13`).
// Provides `BytesView` (zero-copy `BlockTable.CellBytes`), `SharedBytesView` (tear-free `SharedBytes`),
// `NewExternalArrayBuffer`, `AdoptBuffer` with exactly-once finalizer delivery on detach / Halo GC / teardown,
// and bulk `WriteBufferBytes` — zero `unsafe` blocks.

import oct_exec.builtins.buffer
import oct_exec.builtins.collections
import oct_exec.builtins.typedarray
import oct_exec.runtime
import oct_heap.cage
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

plain view struct ExternalBufferEntry {
    weak_ref_pin: u32
    byte_len: u64
    host: ?dyn.SharedRef
    ctx: u64
    on_finalize: ?BufferFinalizerFn
    finalized: bool
}

/// Per-agent table tracking host-backed `ArrayBuffer` finalizers via Halo `InstanceWeakRef` cells (`0` unsafe).
export view struct ExternalBufferTable {
    entries: List[ExternalBufferEntry]
    default_host: ?dyn.SharedRef
}

/// Creates an empty `ExternalBufferTable` backed by arena `a` (with optional default host from `EnterHooks`).
export ExternalBufferTable.New(a: &Arena): ExternalBufferTable from a {
    return ExternalBufferTable(entries: List[ExternalBufferEntry].New(a), default_host: none)
}

/// Creates an `ExternalBufferTable` pre-bound to `default_host` from `EnterHooks.buffer_host` (`O13`).
export ExternalBufferTable.NewWithHost(a: &Arena, default_host: ?dyn.SharedRef into a): ExternalBufferTable from a {
    return ExternalBufferTable(entries: List[ExternalBufferEntry].New(a), default_host: default_host)
}

/// Returns the number of registered external buffers whose finalizer has not yet run.
export ExternalBufferTable.LiveCount(&self): u32 {
    var live: u32 = 0
    for e in self.entries.Items() {
        if !e.finalized {
            live = live +% 1
        }
    }
    return live
}

/// Fires all remaining unfinalized buffer finalizers exactly once (called on agent teardown).
export ExternalBufferTable.FinalizeAll(mut self) {
    def_h := self.default_host
    items := self.entries.ItemsMut()
    for i in 0..items.Len() {
        if !items[i].finalized {
            items[i].finalized = true
            if cb := items[i].on_finalize {
                h := if items[i].host.IsSome() { items[i].host } else { def_h }
                cb(h, items[i].ctx, items[i].byte_len)
            }
        }
    }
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
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return false
    }
    t.Store(mut *env.vs, wr_slot, word.EncodeObjectUnchecked(o.idx))
    // Store target into OffWeakRefTarget (+16) through write barrier (`WK3`/`WK4`).
    return h.StoreValue(o.idx, cage.ObjectHeaderBytes +% 8, cage.ObjectHeaderBytes, t.Load(&*env.vs, target_slot))
}

// Extracts the underlying `InstanceArrayBuffer` cell index for an attached unshared ArrayBuffer/TypedArray/DataView.
ResolveUnsharedBufIdx(env: &runtime.Env, val: word.Value): ?u32 {
    if buffer.IsArrayBufferObj(env, val) {
        return some(word.RefIndex(val))
    }
    if ta_kind := typedarray.TypedArrayKindOf(env, val) {
        w := typedarray.MakeTypedArrayWithBufferWitnessRecord(env, word.RefIndex(val), ta_kind)
        return some(w.buf_idx)
    }
    if buffer.IsDataViewObj(env, val) {
        w := buffer.MakeDataViewWithBufferWitnessRecord(env, word.RefIndex(val))
        return some(w.buf_idx)
    }
    return none
}

/// Returns a zero-copy, borrow-checked `[]u8` slice directly over the live backing store of an unshared, attached,
/// in-bounds `ArrayBuffer`, `TypedArray`, or `DataView` (`O13`, `B9`).
/// Returns `none` for non-buffers, detached buffers, out-of-bounds views, `SharedArrayBuffer`s, and non-moving
/// DataStore/ExternalMem Wasm buffers (`B9`, W1D).
export Inside.BytesView(&self, val: word.Value): ?[]u8 from self {
    (err, store_idx, byte_off, byte_len) := ResolveUnsharedBytesVal(&self.env, val)
    if err != 0 {
        return none
    }
    if byte_len == 0 {
        return some(b"")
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
/// `BlockTable.CellWriteBytes` or `buffer.WriteArrayBufferSlice` for DataStore/ExternalMem buffers (`O13`, W1D).
/// Returns `false` if detached, shared, non-buffer, or out of bounds.
export Inside.WriteBufferBytes(mut self, val: word.Value, offset: u64, src: []u8): bool {
    (err, store_idx, byte_off, byte_len) := ResolveUnsharedBytesVal(&self.env, val)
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
    if store_idx == 0 {
        buf_idx := ResolveUnsharedBufIdx(&self.env, val) else {
            return false
        }
        return buffer.WriteArrayBufferSlice(&self.env, buf_idx, byte_off +% offset, src)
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

/// Allocates a zero-initialized JS `ArrayBuffer` of `byte_len` bytes (`O13`).
export Inside.NewArrayBuffer(mut self, byte_len: u64): EvalError!word.Value {
    t := runtime.ReserveTop(mut self.env, 3) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    t.Store(mut *self.env.vs, 0, self.env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    ab := buffer.AllocateArrayBuffer(mut self.env, &t, 0, 1, 2, byte_len, false, byte_len)
    if ab == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if ab == word.Term {
        fail runtime.ScriptTerminated
    }
    return t.Load(&*self.env.vs, 1)
}

/// Allocates a JS `ArrayBuffer` initialized with `data` using a single bulk `CellWriteBytes` copy (`O13`).
export Inside.NewArrayBufferFromBytes(mut self, data: []u8): EvalError!word.Value {
    n := Cast[u64](data.Len())
    ab := try self.NewArrayBuffer(n)
    if n > 0 {
        ab_idx := word.RefIndex(ab)
        store_idx := buffer.BufferStoreIdx(&self.env, ab_idx)
        store_size := buffer.BufferStoreSize(&self.env, store_idx)
        _ = self.env.s.bt.CellWriteBytes(self.env.s.c, store_idx, store_size, elements.StoreHeaderBytes, data)
    }
    return ab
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

/// Creates an `ArrayBuffer` populated from host-supplied `data` and registers `on_finalize(host, ctx, byte_len)` to
/// run **exactly once** when the buffer is detached (by host or JS `transfer()`), collected by Halo GC, or at agent
/// teardown (`O13`).
export Inside.NewExternalArrayBuffer(
    mut self,
    data: []u8,
    host: ?dyn.SharedRef into self,
    ctx: u64,
    on_finalize: ?BufferFinalizerFn,
): EvalError!word.Value {
    n := Cast[u64](data.Len())
    t := runtime.ReserveTop(mut self.env, 5) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    t.Store(mut *self.env.vs, 0, self.env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    ab := buffer.AllocateArrayBuffer(mut self.env, &t, 0, 1, 2, n, false, n)
    if ab == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if ab == word.Term {
        fail runtime.ScriptTerminated
    }
    if n > 0 {
        ab_idx := word.RefIndex(t.Load(&*self.env.vs, 1))
        store_idx := buffer.BufferStoreIdx(&self.env, ab_idx)
        store_size := buffer.BufferStoreSize(&self.env, store_idx)
        _ = self.env.s.bt.CellWriteBytes(self.env.s.c, store_idx, store_size, elements.StoreHeaderBytes, data)
    }
    if !AllocTrackingWeakRef(mut self.env, &t, 1, 3) {
        fail OutOfMemory
    }
    wr_pin := PinExtBufferTempSlot(mut self.env, &t, 3) else { fail OutOfMemory }
    self.ext_buffers.entries.Push(ExternalBufferEntry(
        weak_ref_pin: wr_pin,
        byte_len: n,
        host: host,
        ctx: ctx,
        on_finalize: on_finalize,
        finalized: false,
    )) else {
        runtime.UnpinJobRoot(mut self.env, wr_pin)
        fail OutOfMemory
    }
    return t.Load(&*self.env.vs, 1)
}

/// Adopts an owned `HeapList[u8]` buffer into a JS `ArrayBuffer`, releasing `buf` via `alloc` on success
/// (on error, `buf` remains owned by the caller per Mk's linear-on-failure rule) and registering
/// `on_finalize(host, ctx, byte_len)` to run exactly once on detach, GC collection, or teardown (`O13`).
export Inside.AdoptBuffer(
    mut self,
    buf: HeapList[u8],
    alloc: &Alloc,
    host: ?dyn.SharedRef into self,
    ctx: u64,
    on_finalize: ?BufferFinalizerFn,
): EvalError!word.Value {
    res := try self.NewExternalArrayBuffer(buf.Items(), host, ctx, on_finalize)
    buf.Free(alloc)
    return res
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
/// to `undefined`) or detached (`IsDetachedBuffer`, including JS `ArrayBuffer.prototype.transfer`) has its finalizer
/// invoked exactly once and its weak-ref tracking slot recycled (`O13`, `[B-5]`). Returns the count of finalizers invoked.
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
            self.ext_buffers.entries.ItemsMut()[i].finalized = true
            pin := entry.weak_ref_pin
            runtime.UnpinJobRoot(mut self.env, pin)
            if entry.on_finalize.IsSome() {
                due.Push(i) else {
                    if cb := entry.on_finalize {
                        h := if entry.host.IsSome() { entry.host } else { def_h }
                        cb(h, entry.ctx, entry.byte_len)
                    }
                }
            }
            fired = fired +% 1
        }
        i += 1
    }
    for idx in due.Items() {
        items := self.ext_buffers.entries.Items()
        if idx < items.Len() {
            e := items[idx]
            if cb := e.on_finalize {
                h := if e.host.IsSome() { e.host } else { def_h }
                cb(h, e.ctx, e.byte_len)
            }
        }
    }
    return fired
}

/// Returns how many external/adopted `ArrayBuffer`s currently await finalization.
export Inside.LiveExternalBufferCount(&self): u32 {
    return self.ext_buffers.LiveCount()
}
