// Why: Implements `AddToKeptObjects`, `WeakRef`, `FinalizationRegistry`, their prototype methods, and Halo weak-sweep / cleanup-job seams.
// What: `AddToKeptObjects`, `WeakRefTargetOf`, `ClearDeadTarget`, `SweepWeakRefs`, `WeakRefConstructor`, `WeakRefDeref`, `WeakRefProtoDeref`, `FrPendingCount`, `FrActiveCount`, `FinalizationRegistryConstructor`, `FinalizationRegistryProtoRegister`, `FinalizationRegistryProtoUnregister`, `SweepFinalizationRegistry`, `CleanupFinalizationRegistry`, `CleanupFinalizationRegistryJob`.
// How: Stores `[[WeakRefTarget]]` in `InstanceWeakRef` (+16) and `[[CleanupCallback]]` + flags in `InstanceFinalizationRegistry` (+16/+24, with `FrCellRecord` tuples in `OffElements` `LayoutAnyStore`), coordinates `WeakRef.deref` with concurrent public GC phases so targets are neither torn nor falsely resurrected, and drains/re-queues `FinalizationRegistry` cleanup jobs.

import oct_base.sync
import oct_heap.cage
import oct_heap.halo
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import runtime

const OffWeakRefTarget: u64 = cage.ObjectHeaderBytes
const WeakRefCellBytes: u64 = 24

const OffFrCallback: u64 = cage.ObjectHeaderBytes
const OffFrMeta: u64 = cage.ObjectHeaderBytes +% 8
const FrCellBytes: u64 = 32

const FrSlotUsed: u32 = 0
const FrSlotActive: u32 = 1
const FrSlotEntries: u32 = 2
const FrStride: u32 = 4
const MinFrEntries: u32 = 4
const MaxFrEntries: u32 = 0x0200_0000

const FrStateFree: i32 = 0
const FrStateLive: i32 = 1
const FrStatePending: i32 = 2

const FrPendingMask: u64 = 0xFFFF_FFFF
const FrQueuedBit: u64 = u64(1) << 63

// ECMA-262 9.11 AddToKeptObjects (sec-addtokeptobjects)
/// Records `target` in the agent's kept-objects root list for the duration of the current job.
export AddToKeptObjects(env: mut runtime.Env, target: word.Value) {
    runtime.AddToKeptObjects(env, target)
}

/// Reads `WeakRef` `wr_idx`'s `[[WeakRefTarget]]` slot (`word.Undefined` when cleared).
export WeakRefTargetOf(env: &runtime.Env, wr_idx: u32): word.Value {
    return env.s.bt.CellLoadValue(env.s.c, wr_idx, WeakRefCellBytes, OffWeakRefTarget)
}

/// Halo GC seam: clears `WeakRef` `wr_idx`'s `[[WeakRefTarget]]` to `word.Undefined` through the write barrier.
export ClearDeadTarget(env: mut runtime.Env, wr_idx: u32): bool {
    var h := runtime.HeapOf(mut *env.s)
    return h.StoreValue(wr_idx, WeakRefCellBytes, OffWeakRefTarget, word.Undefined)
}

/// Halo GC seam: sweeps a slice of `WeakRef` cage indices, clearing any non-empty target where `is_alive` returns false.
export SweepWeakRefs(env: mut runtime.Env, wr_indices: []u32, is_alive: fn(&runtime.Env, word.Value): bool): u32 {
    var cleared: u32 = 0
    for i in 0..wr_indices.Len() {
        if Poll(env, Cast[u64](i)) == word.Term {
            return cleared
        }
        wr_idx := wr_indices[i]
        target := WeakRefTargetOf(&*env, wr_idx)
        if !word.IsUndefined(target) && !is_alive(&*env, target) {
            if ClearDeadTarget(env, wr_idx) {
                cleared = cleared +% 1
            }
        }
    }
    return cleared
}

// ECMA-262 26.1.1.1 WeakRef (sec-weak-ref-target)
/// `new WeakRef(target)`.
export WeakRefConstructor(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If NewTarget is undefined, throw a TypeError exception.
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor WeakRef requires 'new'")
    }
    // 2. If CanBeHeldWeakly(target) is false, throw a TypeError exception.
    if !CanBeHeldWeakly(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WeakRef target must be an object or unregistered symbol")
    }
    t := runtime.Reserve(env, fp, 1, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    // 3. Let weakRef be ? OrdinaryCreateFromConstructor(NewTarget, "%WeakRef.prototype%", « [[WeakRefTarget]] »).
    proto := runtime.IntrinsicConstructorPrototype(env, runtime.NewTargetArg(&*env, fp), realm.IntrinsicId.WeakRef, realm.IntrinsicId.WeakRefProto)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, 2, proto)
    if !NewWeakCell(env, &t, 1, 2, cell.InstanceWeakRef, 1, elements.KindPackedInt32, realm.IntrinsicId.WeakRefProto) {
        return word.Exc
    }
    // 4. Perform AddToKeptObjects(target).
    AddToKeptObjects(env, t.Load(&*env.vs, 0))
    // 5. Set weakRef.[[WeakRefTarget]] to target.
    var h := runtime.HeapOf(mut *env.s)
    if !h.StoreValue(word.RefIndex(t.Load(&*env.vs, 1)), WeakRefCellBytes, OffWeakRefTarget, t.Load(&*env.vs, 0)) {
        return runtime.InternalIn(env)
    }
    // 6. Return weakRef.
    return t.Load(&*env.vs, 1)
}

// ECMA-262 26.1.4.1 WeakRefDeref (sec-weakrefderef)
/// Dereferences `WeakRef` in `t[wr_slot]`, returning its target (and adding to `KeptObjects`) or `undefined`.
export WeakRefDeref(env: mut runtime.Env, t: &runtime.Temps, wr_slot: u64): word.Value {
    // 1. Let target be weakRef.[[WeakRefTarget]].
    target := WeakRefTargetOf(&*env, word.RefIndex(t.Load(&*env.vs, wr_slot)))
    // 2. If target is not empty, then a. Perform AddToKeptObjects(target). b. Return target.
    if !word.IsUndefined(target) {
        // Concurrent public-GC weak-clearing barrier:
        // - During PubPhaseWeakClear, final liveness is fixed: never resurrect a dead unmarked public target.
        // - During PubPhaseWeakWait, ephemeron convergence is still running: keep a dereferenced public
        //   target alive soundly under HelperEnter + MarkPublicRef (so the coordinator sees BusyHelpers /
        //   WorkSeq / PubMarkSeq before finishing convergence and WeakRef.deref remains monotonic).
        // - During PubPhaseSweeping, never treat a public target as dead via mark bits (fresh allocations
        //   and next-cycle resets would cause TOCTOU false-dead); dead clearing already ran in WeakClear.
        if pgc := env.cycle.PublicGC() {
            if halo.IsPublicWeakTarget(env.s.c, &*env.s.bt, target) {
                var sy := sync.EngineSync.New()
                ph := pgc.proto.Phase(mut sy)
                if ph == halo.PubPhaseWeakClear {
                    pub_cycle := pgc.proto.Cycle(mut sy)
                    if pub_cycle != 0 && !halo.IsPublicCellAlive(pgc, env.s.c, &*env.s.bt, word.RefIndex(target), pub_cycle) {
                        return word.Undefined
                    }
                } else if ph == halo.PubPhaseWeakWait {
                    if pgc.proto.HelperEnter(mut sy) {
                        defer pgc.proto.HelperExit(mut sy)
                        pub_cycle := pgc.proto.Cycle(mut sy)
                        if pub_cycle != 0 {
                            _ = pgc.MarkPublicRef(env.s.c, &*env.s.bt, word.RefIndex(target), pub_cycle)
                        }
                    } else if pgc.proto.Phase(mut sy) == halo.PubPhaseWeakClear {
                        pub_cycle := pgc.proto.Cycle(mut sy)
                        if pub_cycle != 0 && !halo.IsPublicCellAlive(pgc, env.s.c, &*env.s.bt, word.RefIndex(target), pub_cycle) {
                            return word.Undefined
                        }
                    }
                }
            }
        }
        t.Store(mut *env.vs, wr_slot, target)
        var h := runtime.HeapOf(mut *env.s)
        h.SatbLogValue(t.Load(&*env.vs, wr_slot))
        AddToKeptObjects(env, t.Load(&*env.vs, wr_slot))
        return t.Load(&*env.vs, wr_slot)
    }
    // 3. Return undefined.
    return word.Undefined
}

// ECMA-262 26.1.3.2 WeakRef.prototype.deref (sec-weak-ref.prototype.deref)
/// `WeakRef.prototype.deref()`.
export WeakRefProtoDeref(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let weakRef be the this value. 2. Perform ? RequireInternalSlot(weakRef, [[WeakRefTarget]]).
    _ = RequireWeakReceiver(env, fp, cell.InstanceWeakRef, "Method WeakRef.prototype.deref called on incompatible receiver") else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 3. Return WeakRefDeref(weakRef).
    return WeakRefDeref(env, &t, 0)
}

// ---- FinalizationRegistry (ECMA-262 26.2) ----

struct FrTableView {
    idx: u32
    ecap: u32
    size: u64
}

FrTableSlots(ecap: u32): u32 {
    return FrSlotEntries +% (FrStride *% ecap)
}

FrEntrySlot(i: u32): u32 {
    return FrSlotEntries +% (FrStride *% i)
}

FrSlotOff(s: u32): u64 {
    return elements.StoreHeaderBytes +% (u64(s) << 3)
}

FrTableRef(env: &runtime.Env, fr_idx: u32): u32 {
    return env.s.bt.CellLoadRef32(env.s.c, fr_idx, cage.ObjectHeaderBytes, cage.OffElements)
}

FrViewTable(env: &runtime.Env, tbl_idx: u32): FrTableView {
    slots := env.s.bt.CellLoadRef32(env.s.c, tbl_idx, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    ecap := if slots < FrSlotEntries { u32(0) } else { (slots -% FrSlotEntries) / FrStride }
    size := elements.LatticeStoreBytes(elements.KindPackedAny, slots)
    return FrTableView(idx: tbl_idx, ecap: ecap, size: size)
}

FrSlot(env: &runtime.Env, t: &FrTableView, s: u32): word.Value {
    return env.s.bt.CellLoadValue(env.s.c, t.idx, t.size, FrSlotOff(s))
}

SetFrSlot(env: &runtime.Env, t: &FrTableView, s: u32, v: word.Value): bool {
    return env.s.bt.CellStoreValue(env.s.c, t.idx, t.size, FrSlotOff(s), v)
}

FrUsed(env: &runtime.Env, t: &FrTableView): u32 {
    w := FrSlot(env, t, FrSlotUsed)
    if !word.IsInt32(w) {
        return 0
    }
    used := Cast[u32](word.UnboxInt32(w))
    return if used > t.ecap { t.ecap } else { used }
}

FrActive(env: &runtime.Env, t: &FrTableView): u32 {
    w := FrSlot(env, t, FrSlotActive)
    return if word.IsInt32(w) { Cast[u32](word.UnboxInt32(w)) } else { 0 }
}

FrEntryState(env: &runtime.Env, t: &FrTableView, i: u32): i32 {
    w := FrSlot(env, t, FrEntrySlot(i) +% 3)
    return if word.IsInt32(w) { word.UnboxInt32(w) } else { FrStateFree }
}

FrMeta(env: &runtime.Env, fr_idx: u32): u64 {
    return env.s.bt.CellLoadValue(env.s.c, fr_idx, FrCellBytes, OffFrMeta)
}

SetFrMeta(env: &runtime.Env, fr_idx: u32, meta: u64): bool {
    return env.s.bt.CellStoreValue(env.s.c, fr_idx, FrCellBytes, OffFrMeta, meta)
}

/// Number of pending dead-target cells waiting for cleanup on `FinalizationRegistry` `fr_idx`.
export FrPendingCount(env: &runtime.Env, fr_idx: u32): u32 {
    return Trunc[u32](FrMeta(env, fr_idx) & FrPendingMask)
}

/// Number of active (`Live` + `Pending`) cells registered on `FinalizationRegistry` `fr_idx`.
export FrActiveCount(env: &runtime.Env, fr_idx: u32): u32 {
    tbl_idx := FrTableRef(env, fr_idx)
    if tbl_idx == 0 {
        return 0
    }
    tv := FrViewTable(env, tbl_idx)
    return FrActive(env, &tv)
}

SetFrPendingCount(env: &runtime.Env, fr_idx: u32, count: u32): bool {
    old := FrMeta(env, fr_idx)
    next := (old & ~FrPendingMask) | u64(count)
    return SetFrMeta(env, fr_idx, next)
}

AllocFrTable(env: mut runtime.Env, ecap: u32): ?FrTableView {
    slots := FrTableSlots(ecap)
    var h := runtime.HeapOf(mut *env.s)
    sv := elements.NewLatticeStore(mut h, elements.KindPackedAny, slots, slots, 0) else {
        _ = runtime.InternalIn(env)
        return none
    }
    tv := FrTableView(idx: sv.idx, ecap: ecap, size: sv.size)
    if !h.InitValue(sv.idx, sv.size, FrSlotOff(FrSlotUsed), word.BoxInt32(0)) || !h.InitValue(sv.idx, sv.size, FrSlotOff(FrSlotActive), word.BoxInt32(0)) {
        _ = runtime.InternalIn(env)
        return none
    }
    var s := FrSlotEntries
    for s < slots {
        init_w := if ((s -% FrSlotEntries) & 3) == 3 { word.BoxInt32(FrStateFree) } else { word.Undefined }
        if !h.InitValue(sv.idx, sv.size, FrSlotOff(s), init_w) {
            _ = runtime.InternalIn(env)
            return none
        }
        s = s +% 1
    }
    return some(tv)
}

/// Compacts active (`FrStateLive` / `FrStatePending`) entries to the front of `t`.
FrCompactTable(env: mut runtime.Env, t: &FrTableView, used: u32): ?u32 {
    var dst: u32 = 0
    var src: u32 = 0
    for src < used {
        st := FrEntryState(&*env, t, src)
        if st != FrStateFree {
            if dst != src {
                ds := FrEntrySlot(dst)
                ss := FrEntrySlot(src)
                var h := runtime.HeapOf(mut *env.s)
                for off in 0..3 {
                    v := h.LoadValue(t.idx, t.size, FrSlotOff(ss +% Trunc[u32](Cast[u64](off))))
                    if !h.StoreValue(t.idx, t.size, FrSlotOff(ds +% Trunc[u32](Cast[u64](off))), v) || !h.StoreValue(t.idx, t.size, FrSlotOff(ss +% Trunc[u32](Cast[u64](off))), word.Undefined) {
                        _ = runtime.InternalIn(env)
                        return none
                    }
                }
                if !h.StoreValue(t.idx, t.size, FrSlotOff(ds +% 3), word.BoxInt32(st)) || !h.StoreValue(t.idx, t.size, FrSlotOff(ss +% 3), word.BoxInt32(FrStateFree)) {
                    _ = runtime.InternalIn(env)
                    return none
                }
            }
            dst = dst +% 1
        }
        src = src +% 1
    }
    if !SetFrSlot(&*env, t, FrSlotUsed, word.BoxInt32(Trunc[i32](u64(dst)))) || !SetFrSlot(&*env, t, FrSlotActive, word.BoxInt32(Trunc[i32](u64(dst)))) {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(dst)
}

/// Grows `temps[fr_slot]`'s `[[Cells]]` table to `new_ecap`, packing active entries.
FrGrowTable(env: mut runtime.Env, temps: &runtime.Temps, fr_slot: u64, new_ecap: u32): ?FrTableView {
    nt := AllocFrTable(env, new_ecap) else {
        return none
    }
    old_idx := FrTableRef(&*env, word.RefIndex(temps.Load(&*env.vs, fr_slot)))
    ot := FrViewTable(&*env, old_idx)
    used := FrUsed(&*env, &ot)
    var dst: u32 = 0
    var src: u32 = 0
    for src < used {
        st := FrEntryState(&*env, &ot, src)
        if st != FrStateFree {
            ds := FrEntrySlot(dst)
            ss := FrEntrySlot(src)
            var h := runtime.HeapOf(mut *env.s)
            for off in 0..3 {
                v := h.LoadValue(ot.idx, ot.size, FrSlotOff(ss +% Trunc[u32](Cast[u64](off))))
                if !h.InitValue(nt.idx, nt.size, FrSlotOff(ds +% Trunc[u32](Cast[u64](off))), v) {
                    _ = runtime.InternalIn(env)
                    return none
                }
            }
            if !h.InitValue(nt.idx, nt.size, FrSlotOff(ds +% 3), word.BoxInt32(st)) {
                _ = runtime.InternalIn(env)
                return none
            }
            dst = dst +% 1
        }
        src = src +% 1
    }
    _ = env.s.bt.CellStoreAux8(env.s.c, nt.idx, halo.StoreHeaderBytes, halo.WeakTableKindFr)
    _ = env.s.bt.CellStoreRef32(env.s.c, nt.idx, halo.StoreHeaderBytes, halo.OffTableOwner, word.RefIndex(temps.Load(&*env.vs, fr_slot)))
    var h := runtime.HeapOf(mut *env.s)
    if !h.InitValue(nt.idx, nt.size, FrSlotOff(FrSlotUsed), word.BoxInt32(Trunc[i32](u64(dst)))) || !h.InitValue(nt.idx, nt.size, FrSlotOff(FrSlotActive), word.BoxInt32(Trunc[i32](u64(dst)))) {
        _ = runtime.InternalIn(env)
        return none
    }
    if !h.StoreRef32(word.RefIndex(temps.Load(&*env.vs, fr_slot)), cage.ObjectHeaderBytes, cage.OffElements, nt.idx) {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(nt)
}

// ECMA-262 26.2.1.1 FinalizationRegistry (sec-finalization-registry-cleanup-callback)
/// `new FinalizationRegistry(cleanupCallback)`.
export FinalizationRegistryConstructor(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If NewTarget is undefined, throw a TypeError exception.
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor FinalizationRegistry requires 'new'")
    }
    // 2. If IsCallable(cleanupCallback) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "FinalizationRegistry cleanup callback must be callable")
    }
    t := runtime.Reserve(env, fp, 1, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    // 3. Let finalizationRegistry be ? OrdinaryCreateFromConstructor(NewTarget, "%FinalizationRegistry.prototype%", ...).
    proto := runtime.IntrinsicConstructorPrototype(env, runtime.NewTargetArg(&*env, fp), realm.IntrinsicId.FinalizationRegistry, realm.IntrinsicId.FinalizationRegistryProto)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, 2, proto)
    if !NewWeakCell(env, &t, 1, 2, cell.InstanceFinalizationRegistry, 2, elements.KindPackedAny, realm.IntrinsicId.FinalizationRegistryProto) {
        return word.Exc
    }
    // 4-6. Set [[CleanupCallback]] and empty [[Cells]].
    var h := runtime.HeapOf(mut *env.s)
    if !h.StoreValue(word.RefIndex(t.Load(&*env.vs, 1)), FrCellBytes, OffFrCallback, t.Load(&*env.vs, 0)) || !h.StoreRaw64(word.RefIndex(t.Load(&*env.vs, 1)), FrCellBytes, OffFrMeta, 0) {
        return runtime.InternalIn(env)
    }
    env.jobs.cleanup_fr = some(CleanupFinalizationRegistryJob)
    // 7. Return finalizationRegistry.
    return t.Load(&*env.vs, 1)
}

// ECMA-262 26.2.3.2 FinalizationRegistry.prototype.register (sec-finalization-registry.prototype.register)
/// `FinalizationRegistry.prototype.register(target, heldValue[, unregisterToken])`.
export FinalizationRegistryProtoRegister(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let finalizationRegistry be the this value. 2. Perform ? RequireInternalSlot(finalizationRegistry, [[Cells]]).
    _ = RequireWeakReceiver(env, fp, cell.InstanceFinalizationRegistry, "Method FinalizationRegistry.prototype.register called on incompatible receiver") else {
        return word.Exc
    }
    target := runtime.Arg(&*env, fp, 0)
    held := runtime.Arg(&*env, fp, 1)
    token := runtime.Arg(&*env, fp, 2)
    // 3. If CanBeHeldWeakly(target) is false, throw a TypeError exception.
    if !CanBeHeldWeakly(&*env, target) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "FinalizationRegistry target must be an object or unregistered symbol")
    }
    // 4. If SameValue(target, heldValue) is true, throw a TypeError exception.
    if target == held {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "FinalizationRegistry target and heldValue cannot be the same")
    }
    // 5. If unregisterToken is not undefined, then a. If CanBeHeldWeakly(unregisterToken) is false, throw TypeError.
    if !word.IsUndefined(token) && !CanBeHeldWeakly(&*env, token) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "FinalizationRegistry unregisterToken must be an object or unregistered symbol")
    }
    t := runtime.Reserve(env, fp, 3, 4) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))
    t.Store(mut *env.vs, 3, runtime.Arg(&*env, fp, 2))
    var tbl_idx := FrTableRef(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    if tbl_idx == 0 {
        nt := AllocFrTable(env, MinFrEntries) else {
            return word.Exc
        }
        _ = env.s.bt.CellStoreAux8(env.s.c, nt.idx, halo.StoreHeaderBytes, halo.WeakTableKindFr)
        _ = env.s.bt.CellStoreRef32(env.s.c, nt.idx, halo.StoreHeaderBytes, halo.OffTableOwner, word.RefIndex(t.Load(&*env.vs, 0)))
        var h := runtime.HeapOf(mut *env.s)
        if !h.StoreRef32(word.RefIndex(t.Load(&*env.vs, 0)), cage.ObjectHeaderBytes, cage.OffElements, nt.idx) {
            return runtime.InternalIn(env)
        }
        tbl_idx = nt.idx
    }
    var tv := FrViewTable(&*env, tbl_idx)
    var used := FrUsed(&*env, &tv)
    var active := FrActive(&*env, &tv)
    if used >= tv.ecap {
        if used > active && u64(active) *% 2 <= u64(tv.ecap) {
            used = FrCompactTable(env, &tv, used) else {
                return word.Exc
            }
        } else {
            if tv.ecap >= MaxFrEntries {
                return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "FinalizationRegistry capacity exceeded")
            }
            tv = FrGrowTable(env, &t, 0, tv.ecap *% 2) else {
                return word.Exc
            }
            used = active
        }
    }
    es := FrEntrySlot(used)
    var h := runtime.HeapOf(mut *env.s)
    if !h.StoreValue(tv.idx, tv.size, FrSlotOff(es), t.Load(&*env.vs, 1)) || !h.StoreValue(tv.idx, tv.size, FrSlotOff(es +% 1), t.Load(&*env.vs, 2)) || !h.StoreValue(tv.idx, tv.size, FrSlotOff(es +% 2), t.Load(&*env.vs, 3)) {
        return runtime.InternalIn(env)
    }
    if !SetFrSlot(&*env, &tv, es +% 3, word.BoxInt32(FrStateLive)) || !SetFrSlot(&*env, &tv, FrSlotUsed, word.BoxInt32(Trunc[i32](u64(used +% 1)))) || !SetFrSlot(&*env, &tv, FrSlotActive, word.BoxInt32(Trunc[i32](u64(active +% 1)))) {
        return runtime.InternalIn(env)
    }
    // 8. Return undefined.
    return word.Undefined
}

// ECMA-262 26.2.3.3 FinalizationRegistry.prototype.unregister (sec-finalization-registry.prototype.unregister)
/// `FinalizationRegistry.prototype.unregister(unregisterToken)`.
export FinalizationRegistryProtoUnregister(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let finalizationRegistry be the this value. 2. Perform ? RequireInternalSlot(finalizationRegistry, [[Cells]]).
    _ = RequireWeakReceiver(env, fp, cell.InstanceFinalizationRegistry, "Method FinalizationRegistry.prototype.unregister called on incompatible receiver") else {
        return word.Exc
    }
    // 3. If CanBeHeldWeakly(unregisterToken) is false, throw a TypeError exception.
    if !CanBeHeldWeakly(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "FinalizationRegistry unregisterToken must be an object or unregistered symbol")
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    tbl0 := FrTableRef(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    if tbl0 == 0 {
        return word.False
    }
    tv0 := FrViewTable(&*env, tbl0)
    used := FrUsed(&*env, &tv0)
    var active := FrActive(&*env, &tv0)
    var removed_pending: u32 = 0
    // 4. Let removed be false.
    var removed := false
    // 5. For each Record cell of finalizationRegistry.[[Cells]], remove all matching entries.
    var i: u32 = 0
    for i < used {
        if Poll(env, u64(i)) == word.Term {
            return word.Term
        }
        cur_tbl := FrTableRef(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
        cur_tv := FrViewTable(&*env, cur_tbl)
        st := FrEntryState(&*env, &cur_tv, i)
        if st != FrStateFree {
            es := FrEntrySlot(i)
            tok := FrSlot(&*env, &cur_tv, es +% 2)
            if !word.IsUndefined(tok) && tok == t.Load(&*env.vs, 1) {
                var h := runtime.HeapOf(mut *env.s)
                _ = h.StoreValue(cur_tv.idx, cur_tv.size, FrSlotOff(es), word.Undefined)
                _ = h.StoreValue(cur_tv.idx, cur_tv.size, FrSlotOff(es +% 1), word.Undefined)
                _ = h.StoreValue(cur_tv.idx, cur_tv.size, FrSlotOff(es +% 2), word.Undefined)
                _ = h.StoreValue(cur_tv.idx, cur_tv.size, FrSlotOff(es +% 3), word.BoxInt32(FrStateFree))
                if active > 0 {
                    active = active -% 1
                }
                if st == FrStatePending {
                    removed_pending = removed_pending +% 1
                }
                removed = true
            }
        }
        i = i +% 1
    }
    if removed {
        fr_idx := word.RefIndex(t.Load(&*env.vs, 0))
        cur_tbl := FrTableRef(&*env, fr_idx)
        cur_tv := FrViewTable(&*env, cur_tbl)
        _ = SetFrSlot(&*env, &cur_tv, FrSlotActive, word.BoxInt32(Trunc[i32](u64(active))))
        cur_pending := FrPendingCount(&*env, fr_idx)
        new_pending := if cur_pending > removed_pending { cur_pending -% removed_pending } else { 0 }
        _ = SetFrPendingCount(&*env, fr_idx, new_pending)
        if used >= 8 && u64(active) *% 2 <= u64(used) {
            _ = FrCompactTable(env, &cur_tv, used)
        }
    }
    // 6. Return removed.
    return word.BoxBool(removed)
}

/// Halo GC seam: marks dead targets in `FinalizationRegistry` `fr_val` as pending cleanup
/// (clearing `[[WeakRefTarget]]` to `undefined` while keeping `[[HeldValue]]` and `[[UnregisterToken]]`).
/// Returns the number of newly pending cells.
export SweepFinalizationRegistry(env: mut runtime.Env, fr_val: word.Value, is_alive: fn(&runtime.Env, word.Value): bool): u32 {
    if !word.IsObject(fr_val) {
        return 0
    }
    t := runtime.ReserveTopWith(env, &[fr_val]) else {
        return 0
    }
    defer runtime.Release(env, t)
    return SweepFinalizationRegistryIn(env, &t, 0, is_alive)
}

SweepFinalizationRegistryIn(env: mut runtime.Env, t: &runtime.Temps, fr_slot: u64, is_alive: fn(&runtime.Env, word.Value): bool): u32 {
    tbl0 := FrTableRef(&*env, word.RefIndex(t.Load(&*env.vs, fr_slot)))
    if tbl0 == 0 {
        return 0
    }
    tv0 := FrViewTable(&*env, tbl0)
    used := FrUsed(&*env, &tv0)
    var newly_pending: u32 = 0
    var i: u32 = 0
    for i < used {
        if Poll(env, u64(i)) == word.Term {
            if newly_pending > 0 {
                fr_idx := word.RefIndex(t.Load(&*env.vs, fr_slot))
                _ = SetFrPendingCount(&*env, fr_idx, FrPendingCount(&*env, fr_idx) +% newly_pending)
            }
            return newly_pending
        }
        cur_tbl := FrTableRef(&*env, word.RefIndex(t.Load(&*env.vs, fr_slot)))
        cur_tv := FrViewTable(&*env, cur_tbl)
        if FrEntryState(&*env, &cur_tv, i) == FrStateLive {
            es := FrEntrySlot(i)
            target := FrSlot(&*env, &cur_tv, es)
            if !word.IsUndefined(target) && !is_alive(&*env, target) {
                var h := runtime.HeapOf(mut *env.s)
                _ = h.StoreValue(cur_tv.idx, cur_tv.size, FrSlotOff(es), word.Undefined)
                _ = h.StoreValue(cur_tv.idx, cur_tv.size, FrSlotOff(es +% 3), word.BoxInt32(FrStatePending))
                newly_pending = newly_pending +% 1
            }
        }
        i = i +% 1
    }
    if newly_pending > 0 {
        fr_idx := word.RefIndex(t.Load(&*env.vs, fr_slot))
        _ = SetFrPendingCount(&*env, fr_idx, FrPendingCount(&*env, fr_idx) +% newly_pending)
    }
    return newly_pending
}

// ECMA-262 9.12 CleanupFinalizationRegistry (sec-cleanup-finalization-registry)
/// Drains pending dead-target cells of `FinalizationRegistry` `fr_val`, invoking `callback` (or its
/// `[[CleanupCallback]]` when `callback_opt` is `undefined`) with each `[[HeldValue]]`.
/// Re-entrant safe: pops each cell before calling the callback; stops and returns sentinel if callback throws.
export CleanupFinalizationRegistry(env: mut runtime.Env, fr_val: word.Value, callback_opt: word.Value): word.Value {
    if !word.IsObject(fr_val) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "CleanupFinalizationRegistry called on non-object")
    }
    t := runtime.ReserveTopWith(env, &[fr_val, callback_opt, word.Undefined]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return CleanupFinalizationRegistryIn(env, &t, 0, 1, 2)
}

CleanupFinalizationRegistryIn(env: mut runtime.Env, t: &runtime.Temps, fr_slot: u64, cb_slot: u64, held_slot: u64): word.Value {
    // 2. If callback is undefined, set callback to finalizationRegistry.[[CleanupCallback]].
    if word.IsUndefined(t.Load(&*env.vs, cb_slot)) {
        stored_cb := env.s.bt.CellLoadValue(env.s.c, word.RefIndex(t.Load(&*env.vs, fr_slot)), FrCellBytes, OffFrCallback)
        t.Store(mut *env.vs, cb_slot, stored_cb)
    }
    if !runtime.IsCallable(env, t.Load(&*env.vs, cb_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "FinalizationRegistry cleanup callback is not callable")
    }
    // 3-4. While there exists a pending cell in [[Cells]], pop it and call callback(undefined, heldValue).
    var poll_i: u64 = 0
    for {
        if Poll(env, poll_i) == word.Term {
            return word.Term
        }
        fr_idx := word.RefIndex(t.Load(&*env.vs, fr_slot))
        tbl_idx := FrTableRef(&*env, fr_idx)
        if tbl_idx == 0 {
            return word.Undefined
        }
        tv := FrViewTable(&*env, tbl_idx)
        used := FrUsed(&*env, &tv)
        var found := false
        var i: u32 = 0
        for i < used {
            if FrEntryState(&*env, &tv, i) == FrStatePending {
                es := FrEntrySlot(i)
                held := FrSlot(&*env, &tv, es +% 1)
                t.Store(mut *env.vs, held_slot, held)
                var h := runtime.HeapOf(mut *env.s)
                _ = h.StoreValue(tv.idx, tv.size, FrSlotOff(es), word.Undefined)
                _ = h.StoreValue(tv.idx, tv.size, FrSlotOff(es +% 1), word.Undefined)
                _ = h.StoreValue(tv.idx, tv.size, FrSlotOff(es +% 2), word.Undefined)
                _ = h.StoreValue(tv.idx, tv.size, FrSlotOff(es +% 3), word.BoxInt32(FrStateFree))
                active := FrActive(&*env, &tv)
                if active > 0 {
                    _ = SetFrSlot(&*env, &tv, FrSlotActive, word.BoxInt32(Trunc[i32](u64(active -% 1))))
                }
                pending := FrPendingCount(&*env, word.RefIndex(t.Load(&*env.vs, fr_slot)))
                if pending > 0 {
                    _ = SetFrPendingCount(&*env, word.RefIndex(t.Load(&*env.vs, fr_slot)), pending -% 1)
                }
                found = true
                break
            }
            i = i +% 1
        }
        if !found {
            active := FrActive(&*env, &tv)
            if used >= 8 && u64(active) *% 2 <= u64(used) {
                _ = FrCompactTable(env, &tv, used)
            }
            return word.Undefined
        }
        res := runtime.Call(env, t.Load(&*env.vs, cb_slot), word.Undefined, &[t.Load(&*env.vs, held_slot)])
        if word.IsSentinel(res) {
            return res
        }
        poll_i = poll_i +% 1
    }
}

/// Job-queue entry point for FinalizationRegistry cleanup jobs: clears `FrQueuedBit`, runs
/// `CleanupFinalizationRegistry`, and if a throwing callback leaves more pending cells, re-queues the registry
/// so subsequent checkpoints still drain them.
export CleanupFinalizationRegistryJob(env: mut runtime.Env, fr_val: word.Value): word.Value {
    if !word.IsObject(fr_val) {
        return word.Undefined
    }
    t := runtime.ReserveTopWith(env, &[fr_val]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    fr_idx := word.RefIndex(t.Load(&*env.vs, 0))
    meta := FrMeta(&*env, fr_idx)
    _ = SetFrMeta(&*env, fr_idx, meta & ~FrQueuedBit)
    res := CleanupFinalizationRegistry(env, t.Load(&*env.vs, 0), word.Undefined)
    if res == word.Exc {
        cur_fr := t.Load(&*env.vs, 0)
        cur_idx := word.RefIndex(cur_fr)
        if FrPendingCount(&*env, cur_idx) > 0 {
            cur_meta := FrMeta(&*env, cur_idx)
            if (cur_meta & FrQueuedBit) == 0 {
                _ = SetFrMeta(&*env, cur_idx, cur_meta | FrQueuedBit)
                runtime.EnqueueJob(env, cur_fr) else {}
            }
        }
        return word.Exc
    }
    return res
}
