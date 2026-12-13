// `WebAssembly.Memory` constructor, `.buffer` getter, `.grow(delta)`, and linear-memory R/W helpers for `JsWasmHost`.
// Primary unshared backing prefers 10 GiB hardware-guarded `WasmLinearRegion` via `env.WasmHooks()` (`MemFlagGuardedExternal`)
// in non-lockdown JIT clusters, falling back seamlessly to non-moving `oct_heap.data.Stores` (`NewDataStoreArrayBuffer`,
// or `InstanceSharedArrayBuffer` for `shared: true`), and to a heap `ArrayBuffer` in minimal test fixtures where
// `data.Stores` is not attached.

import builtins.buffer
import front_wasm = oct_front.wasm
import oct_heap.barrier
import oct_heap.cage
import oct_heap.shared_mem
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import runtime

/// Fixed byte size of an `InstanceWasmMemory` cell with 0 inline property slots (16 + 16 = 32).
const WasmMemoryCellBytes: u64 = cage.ObjectHeaderBytes +% 16

const MemFlagHasMax: u32 = 1
const MemFlagShared: u32 = 2
const MemFlagDataStore: u32 = 4
const MemFlagHeapFallback: u32 = 8
const MemFlagGuardedExternal: u32 = 16
const MemHandleFlagGuardedExternal: u64 = u64(1) << 62

// Metadata word indices inside `InstanceWasmMemory.OffElements` (`LayoutInt32Store`, 4 u32 words).
const MemMetaPages: u64 = 0
const MemMetaMax: u64 = 4
const MemMetaFlags: u64 = 8
const MemMetaStoreId: u64 = 12
const MemMetaWords: u32 = 4

/// True iff `v` is a `WebAssembly.Memory` object (`cell.InstanceWasmMemory`).
IsWasmMemoryObj(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    return env.ss.GetShape(sid).instance_type == cell.InstanceWasmMemory
}

/// Checks `v` is a `WebAssembly.Memory`, returning its cage index or `none` with `TypeError` pending.
RequireWasmMemory(env: mut runtime.Env, v: word.Value, msg: str): ?u32 {
    if !IsWasmMemoryObj(&*env, v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    return some(word.RefIndex(v))
}

ReadMemMetaU32(env: &runtime.Env, mem_idx: u32, off: u64): u32 {
    store := env.s.bt.CellLoadRef32(env.s.c, mem_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store == 0 {
        return 0
    }
    size := elements.LatticeStoreBytes(elements.KindPackedInt32, MemMetaWords)
    return env.s.bt.CellLoadRef32(env.s.c, store, size, elements.StoreHeaderBytes +% off)
}

WriteMemMetaU32(env: &runtime.Env, mem_idx: u32, off: u64, val: u32): bool {
    store := env.s.bt.CellLoadRef32(env.s.c, mem_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store == 0 {
        return false
    }
    size := elements.LatticeStoreBytes(elements.KindPackedInt32, MemMetaWords)
    return env.s.bt.CellStoreRef32(env.s.c, store, size, elements.StoreHeaderBytes +% off, val)
}

WasmMemPages(env: &runtime.Env, mem_idx: u32): u32 {
    return ReadMemMetaU32(env, mem_idx, MemMetaPages)
}

WasmMemMax(env: &runtime.Env, mem_idx: u32): ?u32 {
    flags := ReadMemMetaU32(env, mem_idx, MemMetaFlags)
    if (flags & MemFlagHasMax) == 0 {
        return none
    }
    return some(ReadMemMetaU32(env, mem_idx, MemMetaMax))
}

WasmMemFlags(env: &runtime.Env, mem_idx: u32): u32 {
    return ReadMemMetaU32(env, mem_idx, MemMetaFlags)
}

WasmMemStoreId(env: &runtime.Env, mem_idx: u32): trusted.StoreIndex {
    return trusted.StoreIndex(raw: ReadMemMetaU32(env, mem_idx, MemMetaStoreId))
}

WasmMemCachedBuf(env: &runtime.Env, mem_idx: u32): word.Value {
    return env.s.bt.CellLoadValue(env.s.c, mem_idx, WasmMemoryCellBytes, cell.OffWasmRefSlot)
}

SetWasmMemCachedBuf(env: mut runtime.Env, mem_idx: u32, buf_w: word.Value): bool {
    return barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, mem_idx, WasmMemoryCellBytes, cell.OffWasmRefSlot, buf_w)
}

// Initial DataCage reservation target for an unshared Wasm memory (avoids blowing 1/8-cage uncommitted limit).
InitialDataStoreCap(init_bytes: u64, max_bytes: u64, has_max: bool): u64 {
    if has_max && max_bytes <= 67_108_864 {
        return max_bytes
    }
    floor := u64(16) << 16
    if init_bytes >= floor {
        return init_bytes
    }
    return if floor < max_bytes { floor } else { max_bytes }
}

/// Allocates a new `InstanceWasmMemory` in `t[out_slot]` with prototype `t[proto_slot]` (or `%WebAssembly.Memory.prototype%`).
AllocWasmMemory(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    proto_slot: u64,
    tmp_slot: u64,
    initial: u32,
    has_max: bool,
    max_pages: u32,
    shared: bool,
): word.Value {
    if initial > front_wasm.MaxMemoryPages || (has_max && (max_pages > front_wasm.MaxMemoryPages || initial > max_pages)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly.Memory limits out of range")
    }
    if shared {
        if !has_max {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Shared WebAssembly.Memory requires a maximum")
        }
        if !env.realm.SharedMemory() {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Shared WebAssembly.Memory requires shared_memory")
        }
    }

    init_bytes := u64(initial) << 16
    eff_max_pages := if has_max { max_pages } else { front_wasm.MaxMemoryPages }
    max_bytes := u64(eff_max_pages) << 16

    var store_id: u32 = 0
    var mode_flag: u32 = MemFlagDataStore

    var charged_bytes: u64 = 0
    var charged_realm := false

    if shared {
        if !runtime.TryReserveExternalMemory(env, max_bytes) {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly.Memory allocation exceeds agent memory limit")
        }
        s_flags := trusted.StoreFlagShared | trusted.StoreFlagResizable
        sidx := env.realm.AllocateSharedStore(env.s.c, env.s.tbl, init_bytes, max_bytes, s_flags) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly.Memory allocation failed")
        }
        runtime.ChargeExternalMemory(env, max_bytes, false)
        charged_bytes = max_bytes
        store_id = sidx.raw
    } else {
        var guarded_id: u32 = 0
        if hooks := env.WasmHooks() {
            if !runtime.TryReserveExternalMemory(env, init_bytes) {
                return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly.Memory allocation exceeds agent memory limit")
            }
            guarded_id = hooks.AllocMem(initial, eff_max_pages)
        }
        if guarded_id != 0 {
            mode_flag = MemFlagGuardedExternal
            store_id = guarded_id
            runtime.ChargeExternalMemory(env, init_bytes, true)
            charged_bytes = init_bytes
            charged_realm = true
        } else {
            var cap_bytes := InitialDataStoreCap(init_bytes, max_bytes, has_max)
            if cap_bytes > init_bytes && !runtime.TryReserveExternalMemory(env, cap_bytes) {
                cap_bytes = init_bytes
            }
            if !runtime.TryReserveExternalMemory(env, cap_bytes) {
                return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly.Memory allocation exceeds agent memory limit")
            }
            sidx := env.realm.AllocateSharedStore(env.s.c, env.s.tbl, init_bytes, cap_bytes, trusted.StoreFlagResizable) else err {
                match err {
                    _ {
                        // Fallback to heap ArrayBuffer when `data.Stores` is absent in minimal test fixtures.
                        if env.realm.SharedStores().IsNone() {
                            mode_flag = MemFlagHeapFallback
                            trusted.NoStore
                        } else {
                            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly.Memory allocation failed")
                        }
                    }
                }
            }
            if mode_flag != MemFlagHeapFallback {
                runtime.ChargeExternalMemory(env, cap_bytes, false)
                charged_bytes = cap_bytes
            }
            store_id = sidx.raw
        }
    }

    if !buffer.AllocWithProto(env, t, out_slot, proto_slot, cell.InstanceWasmMemory, 2, realm.IntrinsicId.WebAssemblyMemoryProto) {
        if charged_bytes > 0 {
            runtime.ReleaseExternalMemory(env, charged_bytes, charged_realm)
        }
        return runtime.FailSentinel(&*env)
    }
    // Initialize metadata store (`LayoutInt32Store` of 4 u32 words).
    var h := runtime.HeapOf(mut *env.s)
    sv := elements.NewLatticeStore(mut h, elements.KindPackedInt32, MemMetaWords, MemMetaWords, 0) else {
        return runtime.InternalIn(env)
    }
    mem_idx := word.RefIndex(t.Load(&*env.vs, out_slot))
    if !barrier.WriteBarrierRef32(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, mem_idx, cage.ObjectHeaderBytes, cage.OffElements, sv.idx) {
        return runtime.InternalIn(env)
    }
    var flags := mode_flag
    if has_max {
        flags = flags | MemFlagHasMax
    }
    if shared {
        flags = flags | MemFlagShared
    }
    _ = WriteMemMetaU32(&*env, mem_idx, MemMetaPages, initial)
    _ = WriteMemMetaU32(&*env, mem_idx, MemMetaMax, max_pages)
    _ = WriteMemMetaU32(&*env, mem_idx, MemMetaFlags, flags)
    _ = WriteMemMetaU32(&*env, mem_idx, MemMetaStoreId, store_id)
    handle_word := if mode_flag == MemFlagGuardedExternal { u64(store_id) | MemHandleFlagGuardedExternal } else { u64(store_id) }
    _ = env.s.bt.CellStoreValue(env.s.c, mem_idx, WasmMemoryCellBytes, cell.OffWasmHandle, handle_word)
    _ = SetWasmMemCachedBuf(env, mem_idx, word.Undefined)

    if mode_flag == MemFlagHeapFallback {
        t.Store(mut *env.vs, tmp_slot, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
        ab := buffer.AllocateArrayBuffer(env, t, tmp_slot, proto_slot, tmp_slot, init_bytes, false, 0)
        if word.IsSentinel(ab) {
            return ab
        }
        ab_idx := word.RefIndex(t.Load(&*env.vs, proto_slot))
        ext := buffer.ReadBufferExt(&*env, ab_idx) | buffer.FlagBufferFixedDetachKey | buffer.FlagBufferWasmOwned
        _ = buffer.WriteBufferExt(&*env, ab_idx, ext)
        _ = SetWasmMemCachedBuf(env, word.RefIndex(t.Load(&*env.vs, out_slot)), t.Load(&*env.vs, proto_slot))
    }

    return t.Load(&*env.vs, out_slot)
}

MemoryCtorBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Temps: 0 newTarget/proto, 1 descriptor, 2 out memory, 3 scratch.
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly.Memory must be invoked with 'new'")
    }
    desc := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(desc) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly.Memory descriptor must be an object")
    }
    t.Store(mut *env.vs, 0, nt)
    t.Store(mut *env.vs, 1, desc)

    init_w := GetNamedProp(env, t, 1, "initial")
    if word.IsSentinel(init_w) {
        return init_w
    }
    if word.IsUndefined(init_w) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly.Memory descriptor requires 'initial'")
    }
    initial := ToEnforceRangeU32(env, init_w, "WebAssembly.Memory initial must be a valid u32") else {
        return word.Exc
    }

    max_w := GetNamedProp(env, t, 1, "maximum")
    if word.IsSentinel(max_w) {
        return max_w
    }
    var has_max := false
    var max_pages: u32 = 0
    if !word.IsUndefined(max_w) {
        has_max = true
        max_pages = ToEnforceRangeU32(env, max_w, "WebAssembly.Memory maximum must be a valid u32") else {
            return word.Exc
        }
    }

    shared_w := GetNamedProp(env, t, 1, "shared")
    if word.IsSentinel(shared_w) {
        return shared_w
    }
    shared_b := runtime.ToBoolean(env, shared_w)
    shared := shared_b == word.True

    proto := runtime.IntrinsicConstructorPrototype(env, t.Load(&*env.vs, 0), realm.IntrinsicId.WebAssemblyMemory, realm.IntrinsicId.WebAssemblyMemoryProto)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, 0, proto)
    return AllocWasmMemory(env, t, 2, 0, 3, initial, has_max, max_pages, shared)
}

/// The native of `new WebAssembly.Memory(descriptor)`.
export WebAssemblyMemoryConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 4, MemoryCtorBody)
}

MemoryBufferBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Temps: 0 memory receiver, 1 buffer out, 2 proto scratch.
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    mem_idx := RequireWasmMemory(env, t.Load(&*env.vs, 0), "get WebAssembly.Memory.prototype.buffer called on incompatible receiver") else {
        return word.Exc
    }
    cached := WasmMemCachedBuf(&*env, mem_idx)
    flags := WasmMemFlags(&*env, mem_idx)
    is_shared := (flags & MemFlagShared) != 0
    if word.IsObject(cached) {
        if is_shared || !buffer.IsDetachedBuffer(&*env, word.RefIndex(cached)) {
            return cached
        }
    }
    pages := WasmMemPages(&*env, mem_idx)
    byte_len := u64(pages) << 16
    store_idx := WasmMemStoreId(&*env, mem_idx)

    if (flags & MemFlagGuardedExternal) != 0 {
        mem_id := ReadMemMetaU32(&*env, mem_idx, MemMetaStoreId)
        var ext_len := byte_len
        if hooks := env.WasmHooks() {
            h_len := hooks.MemByteLen(mem_id)
            if h_len > 0 || pages == 0 {
                ext_len = h_len
            }
        }
        ab := buffer.NewExternalWasmArrayBuffer(env, mem_id, ext_len, ext_len)
        if word.IsSentinel(ab) {
            return ab
        }
        t.Store(mut *env.vs, 1, ab)
        _ = SetWasmMemCachedBuf(env, word.RefIndex(t.Load(&*env.vs, 0)), t.Load(&*env.vs, 1))
        return t.Load(&*env.vs, 1)
    }

    if (flags & MemFlagDataStore) != 0 {
        if is_shared {
            t.Store(mut *env.vs, 2, word.Undefined)
            if !buffer.AllocWithProto(env, t, 1, 2, cell.InstanceSharedArrayBuffer, 1, realm.IntrinsicId.SharedArrayBufferProto) {
                return word.Exc
            }
            if !buffer.WriteSharedBufferStoreIdx(&*env, word.RefIndex(t.Load(&*env.vs, 1)), store_idx) {
                return runtime.InternalIn(env)
            }
            _ = SetWasmMemCachedBuf(env, word.RefIndex(t.Load(&*env.vs, 0)), t.Load(&*env.vs, 1))
            return t.Load(&*env.vs, 1)
        }
        ab := buffer.NewDataStoreArrayBuffer(env, store_idx, byte_len, byte_len, true, true)
        if word.IsSentinel(ab) {
            return ab
        }
        t.Store(mut *env.vs, 1, ab)
        _ = SetWasmMemCachedBuf(env, word.RefIndex(t.Load(&*env.vs, 0)), t.Load(&*env.vs, 1))
        return t.Load(&*env.vs, 1)
    }

    // Heap fallback path: create a fresh ArrayBuffer of `byte_len` if missing/detached.
    t.Store(mut *env.vs, 2, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    ab := buffer.AllocateArrayBuffer(env, t, 2, 1, 2, byte_len, false, 0)
    if word.IsSentinel(ab) {
        return ab
    }
    ab_idx := word.RefIndex(t.Load(&*env.vs, 1))
    ext := buffer.ReadBufferExt(&*env, ab_idx) | buffer.FlagBufferFixedDetachKey | buffer.FlagBufferWasmOwned
    _ = buffer.WriteBufferExt(&*env, ab_idx, ext)
    _ = SetWasmMemCachedBuf(env, word.RefIndex(t.Load(&*env.vs, 0)), t.Load(&*env.vs, 1))
    return t.Load(&*env.vs, 1)
}

/// The getter of `WebAssembly.Memory.prototype.buffer`.
export WebAssemblyMemoryBufferGetter(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 3, MemoryBufferBody)
}

/// Grows the `InstanceWasmMemory` rooted at `t[mem_slot]` by `delta` 64 KiB pages.
/// Detaches any cached unshared `.buffer` without decommitting pages and returns `some(old_pages)`, or `none` on limit/OOM.
GrowWasmMemoryObj(env: mut runtime.Env, t: &runtime.Temps, mem_slot: u64, delta: u32): ?u32 {
    mem_idx := word.RefIndex(t.Load(&*env.vs, mem_slot))
    old_pages := WasmMemPages(&*env, mem_idx)
    flags := WasmMemFlags(&*env, mem_idx)
    has_max := (flags & MemFlagHasMax) != 0
    is_shared := (flags & MemFlagShared) != 0
    eff_max := if has_max { ReadMemMetaU32(&*env, mem_idx, MemMetaMax) } else { front_wasm.MaxMemoryPages }
    if delta > eff_max -% old_pages {
        return none
    }
    new_pages := old_pages +% delta
    new_bytes := u64(new_pages) << 16
    old_bytes := u64(old_pages) << 16

    if (flags & MemFlagGuardedExternal) != 0 {
        delta_bytes := u64(delta) << 16
        if delta_bytes > 0 && !runtime.TryReserveExternalMemory(env, delta_bytes) {
            return none
        }
        mem_idx_g := word.RefIndex(t.Load(&*env.vs, mem_slot))
        mem_id := ReadMemMetaU32(&*env, mem_idx_g, MemMetaStoreId)
        hooks := env.WasmHooks() else {
            return none
        }
        old_res := hooks.GrowMem(mem_id, delta)
        if old_res < 0 {
            return none
        }
        if delta_bytes > 0 {
            runtime.ChargeExternalMemory(env, delta_bytes, true)
        }
        old_u32 := Trunc[u32](old_res)
        mem_idx_post := word.RefIndex(t.Load(&*env.vs, mem_slot))
        _ = WriteMemMetaU32(&*env, mem_idx_post, MemMetaPages, old_u32 +% delta)
        cached := WasmMemCachedBuf(&*env, mem_idx_post)
        if word.IsObject(cached) {
            buffer.DetachWasmArrayBuffer(env, cached)
        }
        _ = SetWasmMemCachedBuf(env, word.RefIndex(t.Load(&*env.vs, mem_slot)), word.Undefined)
        return some(old_u32)
    }

    if (flags & MemFlagDataStore) != 0 {
        store_idx := WasmMemStoreId(&*env, mem_idx)
        if delta > 0 {
            var resized := true
            env.realm.ResizeSharedStore(env.s.c, env.s.tbl, store_idx, new_bytes) else {
                resized = false
            }
            if !resized {
                if is_shared {
                    return none
                }
                // Unshared memory outgrew initial reservation cap: allocate larger DataStore, copy bytes, detach old store.
                max_bytes := u64(eff_max) << 16
                old_cap := env.realm.SharedStoreMaxByteLength(store_idx)
                dbl := old_cap *% 2
                var next_cap := if new_bytes > dbl { new_bytes } else { dbl }
                if next_cap > max_bytes {
                    next_cap = max_bytes
                }
                if next_cap > new_bytes && !runtime.TryReserveExternalMemory(env, next_cap) {
                    next_cap = new_bytes
                }
                if !runtime.TryReserveExternalMemory(env, next_cap) {
                    return none
                }
                mem_idx_r := word.RefIndex(t.Load(&*env.vs, mem_slot))
                store_idx_r := WasmMemStoreId(&*env, mem_idx_r)
                var chosen_cap := next_cap
                new_store := env.realm.AllocateSharedStore(env.s.c, env.s.tbl, new_bytes, next_cap, trusted.StoreFlagResizable) else {
                    chosen_cap = new_bytes
                    env.realm.AllocateSharedStore(env.s.c, env.s.tbl, new_bytes, new_bytes, trusted.StoreFlagResizable) else {
                        return none
                    }
                }
                runtime.ChargeExternalMemory(env, chosen_cap, false)
                if old_bytes > 0 {
                    old_sv := env.realm.SharedStoreView(store_idx_r)
                    new_sv := env.realm.SharedStoreView(new_store)
                    if !env.s.c.DataCopy(new_sv.offset, old_sv.offset, old_bytes) {
                        return none
                    }
                }
                if stores := env.realm.SharedStores() {
                    _ = stores.Detach(env.s.c, env.s.tbl, store_idx_r)
                }
                mem_idx_post := word.RefIndex(t.Load(&*env.vs, mem_slot))
                _ = WriteMemMetaU32(&*env, mem_idx_post, MemMetaStoreId, new_store.raw)
                _ = env.s.bt.CellStoreValue(env.s.c, mem_idx_post, WasmMemoryCellBytes, cell.OffWasmHandle, u64(new_store.raw))
            }
        }
        mem_idx_fin := word.RefIndex(t.Load(&*env.vs, mem_slot))
        _ = WriteMemMetaU32(&*env, mem_idx_fin, MemMetaPages, new_pages)
        cached := WasmMemCachedBuf(&*env, mem_idx_fin)
        if !is_shared && word.IsObject(cached) {
            buffer.DetachWasmArrayBuffer(env, cached)
        }
        _ = SetWasmMemCachedBuf(env, word.RefIndex(t.Load(&*env.vs, mem_slot)), word.Undefined)
        return some(old_pages)
    }

    // Heap fallback grow: allocate fresh ArrayBuffer, copy old bytes, detach old ArrayBuffer.
    tt := runtime.ReserveTop(env, 3) else {
        return none
    }
    defer runtime.Release(env, tt)
    tt.Store(mut *env.vs, 0, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    ab := buffer.AllocateArrayBuffer(env, &tt, 0, 1, 2, new_bytes, false, 0)
    if word.IsSentinel(ab) {
        env.s.agent_cx.pending = word.Undefined
        return none
    }
    m_now := word.RefIndex(t.Load(&*env.vs, mem_slot))
    old_ab := WasmMemCachedBuf(&*env, m_now)
    if word.IsObject(old_ab) && old_bytes > 0 {
        _ = buffer.CopyBufferBytes(&*env, word.RefIndex(tt.Load(&*env.vs, 1)), 0, word.RefIndex(old_ab), 0, old_bytes)
    }
    if word.IsObject(old_ab) {
        buffer.DetachWasmArrayBuffer(env, old_ab)
    }
    new_ab_idx := word.RefIndex(tt.Load(&*env.vs, 1))
    ext := buffer.ReadBufferExt(&*env, new_ab_idx) | buffer.FlagBufferFixedDetachKey | buffer.FlagBufferWasmOwned
    _ = buffer.WriteBufferExt(&*env, new_ab_idx, ext)
    m_now2 := word.RefIndex(t.Load(&*env.vs, mem_slot))
    _ = WriteMemMetaU32(&*env, m_now2, MemMetaPages, new_pages)
    _ = SetWasmMemCachedBuf(env, m_now2, tt.Load(&*env.vs, 1))
    return some(old_pages)
}

MemoryGrowBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    _ = RequireWasmMemory(env, t.Load(&*env.vs, 0), "WebAssembly.Memory.prototype.grow called on incompatible receiver") else {
        return word.Exc
    }
    delta := ToEnforceRangeU32(env, runtime.Arg(&*env, fp, 0), "WebAssembly.Memory.prototype.grow delta must be a valid u32") else {
        return word.Exc
    }
    old_pages := GrowWasmMemoryObj(env, t, 0, delta) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly.Memory.prototype.grow: unable to grow memory")
    }
    return word.BoxInt32(Cast[i32](old_pages))
}

/// The native of `WebAssembly.Memory.prototype.grow(delta)`.
export WebAssemblyMemoryGrow(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 1, MemoryGrowBody)
}

// ---- Direct Linear-Memory Byte Accessors for `JsWasmHost` ----

WasmMemByteLen(env: &runtime.Env, mem_idx: u32): u64 {
    flags := WasmMemFlags(env, mem_idx)
    if (flags & MemFlagGuardedExternal) != 0 {
        hooks := env.WasmHooks() else {
            return 0
        }
        return hooks.MemByteLen(ReadMemMetaU32(env, mem_idx, MemMetaStoreId))
    }
    return u64(WasmMemPages(env, mem_idx)) << 16
}

WasmMemLoadU8(env: &runtime.Env, mem_idx: u32, addr: u64): ?u8 {
    blen := WasmMemByteLen(env, mem_idx)
    if addr >= blen {
        return none
    }
    flags := WasmMemFlags(env, mem_idx)
    if (flags & MemFlagGuardedExternal) != 0 {
        hooks := env.WasmHooks() else {
            return none
        }
        var b: [1]u8 = [0]
        if !hooks.MemRead(ReadMemMetaU32(env, mem_idx, MemMetaStoreId), addr, mut b) {
            return none
        }
        return some(b[0])
    }
    if (flags & MemFlagDataStore) != 0 {
        sv := env.realm.SharedStoreView(WasmMemStoreId(env, mem_idx))
        if addr >= sv.byte_len {
            return none
        }
        if (flags & MemFlagShared) != 0 {
            return some(shared_mem.Load8(env.s.c, sv.offset +% addr))
        }
        return some(env.s.c.DataLoad8(sv.offset +% addr))
    }
    cached := WasmMemCachedBuf(env, mem_idx)
    if !word.IsObject(cached) {
        return none
    }
    return some(buffer.ReadArrayBufferByte(env, word.RefIndex(cached), addr))
}

WasmMemLoadU16(env: &runtime.Env, mem_idx: u32, addr: u64): ?u16 {
    blen := WasmMemByteLen(env, mem_idx)
    if addr > blen || 2 > (blen -% addr) {
        return none
    }
    flags := WasmMemFlags(env, mem_idx)
    if (flags & MemFlagGuardedExternal) != 0 {
        hooks := env.WasmHooks() else {
            return none
        }
        var b: [2]u8 = [0; 2]
        if !hooks.MemRead(ReadMemMetaU32(env, mem_idx, MemMetaStoreId), addr, mut b) {
            return none
        }
        return some(u16(b[0]) | (u16(b[1]) << 8))
    }
    if (flags & MemFlagDataStore) != 0 {
        sv := env.realm.SharedStoreView(WasmMemStoreId(env, mem_idx))
        if addr > sv.byte_len || 2 > (sv.byte_len -% addr) {
            return none
        }
        if (flags & MemFlagShared) != 0 {
            b0 := u16(shared_mem.Load8(env.s.c, sv.offset +% addr))
            b1 := u16(shared_mem.Load8(env.s.c, sv.offset +% addr +% 1))
            return some(b0 | (b1 << 8))
        }
        return some(env.s.c.DataLoad16(sv.offset +% addr))
    }
    cached := WasmMemCachedBuf(env, mem_idx)
    if !word.IsObject(cached) {
        return none
    }
    return some(buffer.ReadArrayBufferU16(env, word.RefIndex(cached), addr, true))
}

WasmMemLoadU32(env: &runtime.Env, mem_idx: u32, addr: u64): ?u32 {
    blen := WasmMemByteLen(env, mem_idx)
    if addr > blen || 4 > (blen -% addr) {
        return none
    }
    flags := WasmMemFlags(env, mem_idx)
    if (flags & MemFlagGuardedExternal) != 0 {
        hooks := env.WasmHooks() else {
            return none
        }
        var b: [4]u8 = [0; 4]
        if !hooks.MemRead(ReadMemMetaU32(env, mem_idx, MemMetaStoreId), addr, mut b) {
            return none
        }
        return some(u32(b[0]) | (u32(b[1]) << 8) | (u32(b[2]) << 16) | (u32(b[3]) << 24))
    }
    if (flags & MemFlagDataStore) != 0 {
        sv := env.realm.SharedStoreView(WasmMemStoreId(env, mem_idx))
        if addr > sv.byte_len || 4 > (sv.byte_len -% addr) {
            return none
        }
        if (flags & MemFlagShared) != 0 {
            return some(buffer.ReadSharedU32(env, sv.offset, addr, true))
        }
        return some(env.s.c.DataLoad32(sv.offset +% addr))
    }
    cached := WasmMemCachedBuf(env, mem_idx)
    if !word.IsObject(cached) {
        return none
    }
    return some(buffer.ReadArrayBufferU32(env, word.RefIndex(cached), addr, true))
}

WasmMemLoadU64(env: &runtime.Env, mem_idx: u32, addr: u64): ?u64 {
    blen := WasmMemByteLen(env, mem_idx)
    if addr > blen || 8 > (blen -% addr) {
        return none
    }
    flags := WasmMemFlags(env, mem_idx)
    if (flags & MemFlagGuardedExternal) != 0 {
        hooks := env.WasmHooks() else {
            return none
        }
        var b: [8]u8 = [0; 8]
        if !hooks.MemRead(ReadMemMetaU32(env, mem_idx, MemMetaStoreId), addr, mut b) {
            return none
        }
        var out: u64 = 0
        for k in 0..8 {
            out = out | (u64(b[k]) << (Cast[u64](k) << 3))
        }
        return some(out)
    }
    if (flags & MemFlagDataStore) != 0 {
        sv := env.realm.SharedStoreView(WasmMemStoreId(env, mem_idx))
        if addr > sv.byte_len || 8 > (sv.byte_len -% addr) {
            return none
        }
        if (flags & MemFlagShared) != 0 {
            return some(buffer.ReadSharedU64(env, sv.offset, addr, true))
        }
        return some(env.s.c.DataLoad64(sv.offset +% addr))
    }
    cached := WasmMemCachedBuf(env, mem_idx)
    if !word.IsObject(cached) {
        return none
    }
    return some(buffer.ReadArrayBufferU64(env, word.RefIndex(cached), addr, true))
}

WasmMemStoreU8(env: &runtime.Env, mem_idx: u32, addr: u64, v: u8): bool {
    blen := WasmMemByteLen(env, mem_idx)
    if addr >= blen {
        return false
    }
    flags := WasmMemFlags(env, mem_idx)
    if (flags & MemFlagGuardedExternal) != 0 {
        hooks := env.WasmHooks() else {
            return false
        }
        src: [1]u8 = [v]
        return hooks.MemWrite(ReadMemMetaU32(env, mem_idx, MemMetaStoreId), addr, &src)
    }
    if (flags & MemFlagDataStore) != 0 {
        sv := env.realm.SharedStoreView(WasmMemStoreId(env, mem_idx))
        if addr >= sv.byte_len {
            return false
        }
        if (flags & MemFlagShared) != 0 {
            shared_mem.Store8(env.s.c, sv.offset +% addr, v)
            return true
        }
        env.s.c.DataStore8(sv.offset +% addr, v)
        return true
    }
    cached := WasmMemCachedBuf(env, mem_idx)
    if !word.IsObject(cached) {
        return false
    }
    return buffer.WriteArrayBufferByte(env, word.RefIndex(cached), addr, v)
}

WasmMemStoreU16(env: &runtime.Env, mem_idx: u32, addr: u64, v: u16): bool {
    blen := WasmMemByteLen(env, mem_idx)
    if addr > blen || 2 > (blen -% addr) {
        return false
    }
    flags := WasmMemFlags(env, mem_idx)
    if (flags & MemFlagGuardedExternal) != 0 {
        hooks := env.WasmHooks() else {
            return false
        }
        src: [2]u8 = [Trunc[u8](v & 0xFF), Trunc[u8]((v >> 8) & 0xFF)]
        return hooks.MemWrite(ReadMemMetaU32(env, mem_idx, MemMetaStoreId), addr, &src)
    }
    if (flags & MemFlagDataStore) != 0 {
        sv := env.realm.SharedStoreView(WasmMemStoreId(env, mem_idx))
        if addr > sv.byte_len || 2 > (sv.byte_len -% addr) {
            return false
        }
        if (flags & MemFlagShared) != 0 {
            shared_mem.Store8(env.s.c, sv.offset +% addr, Trunc[u8](v & 0xFF))
            shared_mem.Store8(env.s.c, sv.offset +% addr +% 1, Trunc[u8](v >> 8))
            return true
        }
        env.s.c.DataStore16(sv.offset +% addr, v)
        return true
    }
    cached := WasmMemCachedBuf(env, mem_idx)
    if !word.IsObject(cached) {
        return false
    }
    return buffer.WriteArrayBufferU16(env, word.RefIndex(cached), addr, v, true)
}

WasmMemStoreU32(env: &runtime.Env, mem_idx: u32, addr: u64, v: u32): bool {
    blen := WasmMemByteLen(env, mem_idx)
    if addr > blen || 4 > (blen -% addr) {
        return false
    }
    flags := WasmMemFlags(env, mem_idx)
    if (flags & MemFlagGuardedExternal) != 0 {
        hooks := env.WasmHooks() else {
            return false
        }
        src: [4]u8 = [
            Trunc[u8](v & 0xFF),
            Trunc[u8]((v >> 8) & 0xFF),
            Trunc[u8]((v >> 16) & 0xFF),
            Trunc[u8]((v >> 24) & 0xFF),
        ]
        return hooks.MemWrite(ReadMemMetaU32(env, mem_idx, MemMetaStoreId), addr, &src)
    }
    if (flags & MemFlagDataStore) != 0 {
        sv := env.realm.SharedStoreView(WasmMemStoreId(env, mem_idx))
        if addr > sv.byte_len || 4 > (sv.byte_len -% addr) {
            return false
        }
        if (flags & MemFlagShared) != 0 {
            buffer.WriteSharedU32(env, sv.offset, addr, v, true)
            return true
        }
        env.s.c.DataStore32(sv.offset +% addr, v)
        return true
    }
    cached := WasmMemCachedBuf(env, mem_idx)
    if !word.IsObject(cached) {
        return false
    }
    return buffer.WriteArrayBufferU32(env, word.RefIndex(cached), addr, v, true)
}

WasmMemStoreU64(env: &runtime.Env, mem_idx: u32, addr: u64, v: u64): bool {
    blen := WasmMemByteLen(env, mem_idx)
    if addr > blen || 8 > (blen -% addr) {
        return false
    }
    flags := WasmMemFlags(env, mem_idx)
    if (flags & MemFlagGuardedExternal) != 0 {
        hooks := env.WasmHooks() else {
            return false
        }
        var src: [8]u8 = [0; 8]
        for k in 0..8 {
            src[k] = Trunc[u8]((v >> (Cast[u64](k) << 3)) & 0xFF)
        }
        return hooks.MemWrite(ReadMemMetaU32(env, mem_idx, MemMetaStoreId), addr, &src)
    }
    if (flags & MemFlagDataStore) != 0 {
        sv := env.realm.SharedStoreView(WasmMemStoreId(env, mem_idx))
        if addr > sv.byte_len || 8 > (sv.byte_len -% addr) {
            return false
        }
        if (flags & MemFlagShared) != 0 {
            buffer.WriteSharedU64(env, sv.offset, addr, v, true)
            return true
        }
        env.s.c.DataStore64(sv.offset +% addr, v)
        return true
    }
    cached := WasmMemCachedBuf(env, mem_idx)
    if !word.IsObject(cached) {
        return false
    }
    return buffer.WriteArrayBufferU64(env, word.RefIndex(cached), addr, v, true)
}

WasmMemCopyFromSlice(env: &runtime.Env, mem_idx: u32, dst: u64, src: []u8): bool {
    n := Cast[u64](src.Len())
    blen := WasmMemByteLen(env, mem_idx)
    if dst > blen || n > (blen -% dst) {
        return false
    }
    if n == 0 {
        return true
    }
    flags := WasmMemFlags(env, mem_idx)
    if (flags & MemFlagGuardedExternal) != 0 {
        hooks := env.WasmHooks() else {
            return false
        }
        return hooks.MemWrite(ReadMemMetaU32(env, mem_idx, MemMetaStoreId), dst, src)
    }
    if (flags & MemFlagDataStore) != 0 {
        sv := env.realm.SharedStoreView(WasmMemStoreId(env, mem_idx))
        if dst > sv.byte_len || n > (sv.byte_len -% dst) {
            return false
        }
        if (flags & MemFlagShared) != 0 {
            var k: u64 = 0
            for k < n {
                shared_mem.Store8(env.s.c, sv.offset +% dst +% k, src[Cast[int](k)])
                k = k +% 1
            }
            return true
        }
        return env.s.c.DataCopyIn(sv.offset +% dst, src)
    }
    cached := WasmMemCachedBuf(env, mem_idx)
    if !word.IsObject(cached) {
        return false
    }
    return buffer.WriteArrayBufferSlice(env, word.RefIndex(cached), dst, src)
}

WasmMemFillBytes(env: &runtime.Env, mem_idx: u32, dst: u64, val: u8, len: u64): bool {
    blen := WasmMemByteLen(env, mem_idx)
    if dst > blen || len > (blen -% dst) {
        return false
    }
    if len == 0 {
        return true
    }
    flags := WasmMemFlags(env, mem_idx)
    if (flags & MemFlagGuardedExternal) != 0 {
        hooks := env.WasmHooks() else {
            return false
        }
        mem_id := ReadMemMetaU32(env, mem_idx, MemMetaStoreId)
        var chunk: [256]u8 = [val; 256]
        var done: u64 = 0
        for done < len {
            rem := len -% done
            step := if rem > 256 { u64(256) } else { rem }
            if !hooks.MemWrite(mem_id, dst +% done, chunk[0..Cast[int](step)]) {
                return false
            }
            done = done +% step
        }
        return true
    }
    if (flags & MemFlagDataStore) != 0 {
        sv := env.realm.SharedStoreView(WasmMemStoreId(env, mem_idx))
        if dst > sv.byte_len || len > (sv.byte_len -% dst) {
            return false
        }
        if (flags & MemFlagShared) != 0 {
            var k: u64 = 0
            for k < len {
                shared_mem.Store8(env.s.c, sv.offset +% dst +% k, val)
                k = k +% 1
            }
            return true
        }
        return env.s.c.DataFill(sv.offset +% dst, val, len)
    }
    cached := WasmMemCachedBuf(env, mem_idx)
    if !word.IsObject(cached) {
        return false
    }
    ab_idx := word.RefIndex(cached)
    var k: u64 = 0
    for k < len {
        if !buffer.WriteArrayBufferByte(env, ab_idx, dst +% k, val) {
            return false
        }
        k = k +% 1
    }
    return true
}

WasmMemCopyBytes(env: &runtime.Env, dst_mem: u32, src_mem: u32, dst: u64, src: u64, len: u64): bool {
    dlen := WasmMemByteLen(env, dst_mem)
    slen := WasmMemByteLen(env, src_mem)
    if dst > dlen || len > (dlen -% dst) || src > slen || len > (slen -% src) {
        return false
    }
    if len == 0 || (dst_mem == src_mem && dst == src) {
        return true
    }
    if dst_mem == src_mem && dst > src && (dst -% src) < len {
        var rem := len
        for rem > 0 {
            rem = rem -% 1
            b := WasmMemLoadU8(env, src_mem, src +% rem) else { return false }
            if !WasmMemStoreU8(env, dst_mem, dst +% rem, b) {
                return false
            }
        }
        return true
    }
    var k: u64 = 0
    for k < len {
        b := WasmMemLoadU8(env, src_mem, src +% k) else { return false }
        if !WasmMemStoreU8(env, dst_mem, dst +% k, b) {
            return false
        }
        k = k +% 1
    }
    return true
}
