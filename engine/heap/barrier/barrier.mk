// Why: concurrent SATB marking, generational write barriers, and incremental evacuation require per-agent fast-path checks and non-allocating slow-path state.
// What: barrier state/flag constants, `BarrierContext`, `BarrierSlow`, `MayCollect`, `SatbLogValue`, `WriteBarrierValue`, `WriteBarrierRef32`, `InitValueNoBarrier`, `InitRef32NoBarrier`, `InitOldValueBarrier`, `InitOldRef32Barrier`, `BarrierRangeValue`, and `BarrierRangeRef32`.
// How: keeps `BarrierContext` in safe Mk backed by pre-reserved trusted-space SATB/remembered/evacuation buffers and card arrays; slow paths set `FlagNoCollect` outside Release builds and never allocate or collect.

import cage
import cx
import oct_platform.vm
import std.build
import std.runtime
import trusted
import word

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cage.Layer() + cx.Layer() + trusted.Layer()
}

/// Cx.barrier_state idle value when neither marking nor evacuation is active (BR1, CT6.5).
export const BarrierStateIdle: u32 = 0

/// Cx.barrier_state bit 0: private old-space marking is in progress (BR1, OS2).
export const BarrierStatePrivateMark: u32 = 1 << 0

/// Cx.barrier_state bit 1: public cluster marking cycle is in progress (BR1, PC1).
export const BarrierStatePublicMark: u32 = 1 << 1

/// Mask of both SATB marking bits tested by the BR1 fast path (BR1, CT6.2).
export const BarrierStateMarkingMask: u32 = BarrierStatePrivateMark | BarrierStatePublicMark

/// Cx.barrier_state bit 2: evacuation slices in progress (excluded from MARKING, BR1, OS10).
export const BarrierStateEvacuating: u32 = 1 << 2

/// The `barrier-slow` stress mode's bit of `cx.stress`: the slow path keeps a cell's
/// `barrier` bit when it remembers it, and `BarrierBitsAtAlloc` gives every new cell the bit, so every reference store
/// takes the slow path. `oct_checking.stress`'s table names it.
export const StressBarrierSlow: u32 = 1 << 12

/// The `tiny-reserve` stress mode's bit of `cx.stress`: `BarrierContext.New` reserves one
/// SATB buffer and 1-entry remembered and evacuation sets, so every SATB/remset overflow fallback runs.
export const StressTinyReserve: u32 = 1 << 13

/// The `gc` bits a new cell starts with under `stress` (BR2, `barrier-slow`): `GcBarrier` when the mode is on, so the
/// allocator routes every store into the cell through the slow path; else none.
export BarrierBitsAtAlloc(stress: u32): u8 {
    return if (stress & StressBarrierSlow) != 0 { cage.GcBarrier } else { 0 }
}

/// Flag bit encoded in `off_and_flags` when calling BarrierSlow to flush a full SATB buffer (BR1, CT6.3).
export const BarrierFlagFlush: u64 = 1 << 0

/// Flag bit encoded in `off_and_flags` when BarrierSlow is called from a 4-byte ref32 store (BR1, CT6.3).
export const BarrierFlagRef32: u64 = 1 << 1

/// Per-agent barrier state owning pre-reserved SATB buffers, remembered set, and evacuation set (BR1..BR3, CT6.3).
/// Pure safe Mk; raw trusted-space buffers and atomic range copies are delegated to `oct_heap.trusted`.
export linear view struct BarrierContext {
    satb: trusted.SatbPool
    rem_set: trusted.RememberedSet
    evac_set: trusted.EvacuationSet
    cards: CardArrays
    backstop_enabled: bool
    public_cycle: bool
    overflow_flag: bool
    b_slow_calls: u64
    b_satb_flushes: u64
    b_rem_records: u64
    b_evac_records: u64
    b_visibility_violations: u64
}

/// Allocates a BarrierContext with custom buffer capacities (for unit tests and tiny-reserve mode, CT6.3).
export BarrierContext.NewWithCaps(
    a: &Arena,
    pool: &trusted.TrustedPool,
    satb_buffers: u32,
    rem_cap: u32,
    evac_cap: u32,
    agent_cx: mut cx.Cx,
): vm.Error!BarrierContext from a, pool {
    var satb := try trusted.SatbPool.New(a, pool, satb_buffers, mut *agent_cx)
    var rem_set := trusted.RememberedSet.New(pool, rem_cap) else err {
        satb.Release()
        fail err
    }
    evac_set := trusted.EvacuationSet.New(pool, evac_cap) else err {
        rem_set.Release()
        satb.Release()
        fail err
    }
    cards := CardArrays.New(DefaultCardStores, DefaultCardBytes) else err {
        evac_set.Release()
        rem_set.Release()
        satb.Release()
        fail err
    }
    return BarrierContext(
        satb: satb,
        rem_set: rem_set,
        evac_set: evac_set,
        cards: cards,
        backstop_enabled: false,
        public_cycle: false,
        overflow_flag: false,
        b_slow_calls: 0,
        b_satb_flushes: 0,
        b_rem_records: 0,
        b_evac_records: 0,
        b_visibility_violations: 0,
    )
}

/// Allocates a BarrierContext with default BR3 capacities (4 SATB buffers, 16 Ki remembered entries, 4 Ki evac slots),
/// or, under the `tiny-reserve` stress mode, one SATB buffer and 1-entry remembered and evacuation sets (CT6.3).
export BarrierContext.New(
    a: &Arena,
    pool: &trusted.TrustedPool,
    agent_cx: mut cx.Cx,
): vm.Error!BarrierContext from a, pool {
    if (agent_cx.stress & StressTinyReserve) != 0 {
        // OCT: an SATB buffer stays 1024 entries (oct_heap.trusted's SatbPool fixes its size); one buffer makes every
        // flush take BR3's rescan fallback, which is what the mode is for (coordinator delta in the status file).
        return try BarrierContext.NewWithCaps(a, pool, 1, 1, 1, mut *agent_cx)
    }
    return try BarrierContext.NewWithCaps(
        a,
        pool,
        4,
        trusted.DefaultRememberedSetCap,
        trusted.DefaultEvacSetCap,
        mut *agent_cx,
    )
}

/// Enables or disables the H9 / BR2 (d) public-to-private visibility backstop (CT6.1).
export BarrierContext.SetBackstop(mut self, enabled: bool) {
    self.backstop_enabled = enabled
}

/// Returns true when the H9 / BR2 (d) visibility backstop is enabled.
export BarrierContext.BackstopEnabled(&self): bool {
    return self.backstop_enabled
}

/// Sets whether a public marking cycle is active for SATB flush classification (PC1, BR3).
export BarrierContext.SetPublicCycle(mut self, active: bool) {
    self.public_cycle = active
}

/// Returns total slow-path invocations (CT6.2).
export BarrierContext.SlowCallCount(&self): u64 {
    return self.b_slow_calls
}

/// Returns total SATB buffer flushes handled by the slow path.
export BarrierContext.SatbFlushCount(&self): u64 {
    return self.b_satb_flushes
}

/// Returns total remembered-set entries recorded without overflow.
export BarrierContext.RememberedCount(&self): u64 {
    return self.b_rem_records
}

/// Returns total evacuation-set slot entries recorded without overflow.
export BarrierContext.EvacCount(&self): u64 {
    return self.b_evac_records
}

/// Returns total H9 visibility violations flagged on `cx.flags`.
export BarrierContext.VisibilityViolations(&self): u64 {
    return self.b_visibility_violations
}

/// Returns true iff remembered-set overflow occurred (requesting a nursery collection at the next safepoint, BR3).
export BarrierContext.HasOverflow(&self): bool {
    return self.overflow_flag
}

/// Clears the remembered-set overflow flag after a nursery collection.
export BarrierContext.ClearOverflow(mut self) {
    self.overflow_flag = false
}

/// Returns total SATB entries logged into the SATB pool.
export BarrierContext.SatbTotalLogged(&self): u64 {
    return self.satb.TotalLogged()
}

/// Returns number of SATB entries handled via BR3 rescan fallback.
export BarrierContext.SatbRescanFallbackCount(&self): u64 {
    return self.satb.RescanFallbackCount()
}

/// Returns current number of entries in the remembered set.
export BarrierContext.RememberedLen(&self): u32 {
    return self.rem_set.Len()
}

/// Returns current number of entries in the evacuation set.
export BarrierContext.EvacLen(&self): u32 {
    return self.evac_set.Len()
}

/// Drains all logged SATB cage indices into `out` and resets the SATB cursor (BR3).
export BarrierContext.DrainSatbInto(mut self, agent_cx: mut cx.Cx, out: mut List[u32]): OutOfMemory!u32 {
    return try self.satb.DrainInto(mut *agent_cx, mut *out)
}

/// Reads entry `idx` from the remembered set, or 0 if out of range.
export BarrierContext.GetRemembered(&self, idx: u32): u32 {
    return self.rem_set.Get(idx)
}

/// Reads entry `idx` from the evacuation set.
export BarrierContext.GetEvacSlot(&self, idx: u32): trusted.EvacSlot {
    return self.evac_set.Get(idx)
}

/// Releases all trusted-space buffers owned by this BarrierContext.
export BarrierContext.Release(self) {
    BarrierContext(
        satb,
        rem_set,
        evac_set,
        cards,
        backstop_enabled,
        public_cycle,
        overflow_flag,
        b_slow_calls,
        b_satb_flushes,
        b_rem_records,
        b_evac_records,
        b_visibility_violations,
    ) := self
    _ = backstop_enabled
    _ = public_cycle
    _ = overflow_flag
    _ = b_slow_calls
    _ = b_satb_flushes
    _ = b_rem_records
    _ = b_evac_records
    _ = b_visibility_violations
    satb.Release()
    rem_set.Release()
    evac_set.Release()
    cards.Release()
}

/// Write-barrier slow path: never collects and never runs script.
/// Performs in order: (a) SATB flush on FLUSH; (b) evacuation slot recording; (c) generational remember;
/// (d) visibility backstop check. Outside a Release build the agent's no-collect flag is set
/// for the slow path's duration, so a collector entered from it fails its `MayCollect` check.
export BarrierSlow(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_idx: u32,
    obj_size: u64,
    val_idx: u32,
    off_and_flags: u64,
) {
    if build.Profile == build.ProfileKind.Release {
        BarrierSlowDuties(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, val_idx, off_and_flags)
        return
    }
    held := agent_cx.flags & cx.FlagNoCollect
    agent_cx.flags = agent_cx.flags | cx.FlagNoCollect
    BarrierSlowDuties(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, val_idx, off_and_flags)
    agent_cx.flags = (agent_cx.flags & (0xFFFF_FFFF ^ cx.FlagNoCollect)) | held
}

/// CT6.3's check for the collector's entry: false while the agent is inside a path that must never collect, the
/// barrier's slow path among them (set outside Release builds only), and false for good once its integrity flag is
/// set: a heap that failed a check is not collected again, so no later collection trusts a broken one's
/// forwarding stubs; the agent ends at its next allocation slow path (BR2 (d)).
export MayCollect(agent_cx: &cx.Cx): bool {
    return (agent_cx.flags & (cx.FlagNoCollect | cx.FlagIntegrity)) == 0
}

BarrierSlowDuties(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_idx: u32,
    obj_size: u64,
    val_idx: u32,
    off_and_flags: u64,
) {
    bctx.b_slow_calls = bctx.b_slow_calls +% 1
    // (a) flush full SATB buffer to drain / rescan fallback (BR2 (a), BR3).
    if (off_and_flags & BarrierFlagFlush) != 0 {
        _ = bctx.satb.Flush(mut *bt, mut *agent_cx, bctx.public_cycle)
        bctx.b_satb_flushes = bctx.b_satb_flushes +% 1
    }
    if val_idx == 0 {
        return
    }
    field_off := off_and_flags & (0xFFFF_FFFF_FFFF_FFFF ^ (BarrierFlagFlush | BarrierFlagRef32))

    // Each duty reads obj and val block descriptors at most once (BR2): obj's state byte and val's state and flags
    // bytes in place, the flags field-wide since barriers and the collector set and clear its bits concurrently (QR8,
    // IM3, V8).
    obj_state := bt.LoadState(cage.Cage.BlockIndex(obj_idx))
    val := bt.LoadStateFlags(cage.Cage.BlockIndex(val_idx))

    // (b) evacuation: record (o, f) if referent lies in an evacuation candidate block (BR2 (b), OS9).
    if (val.flags & trusted.BlockFlagEvacCandidate) != 0 {
        if bctx.evac_set.Record(mut *bt, obj_idx, field_off, val_idx) {
            bctx.b_evac_records = bctx.b_evac_records +% 1
        }
    }

    // (c) generational: if o is old/mixed and val is nursery, remember o (BR2 (c)); a carded store (BR6) dirties the
    // written line instead of being scanned whole.
    if IsOldPrivateState(obj_state) && val.state == trusted.BlockStateNursery {
        RememberStore(c, mut *bt, mut *bctx, agent_cx.stress, obj_idx, obj_size, field_off)
    }

    // (d) visibility backstop (H9, BR2 (d)): public cell (including mixed-block public cells) receiving a non-public reference sets FlagIntegrity.
    obj_gc: u8 = if bctx.backstop_enabled && obj_state == trusted.BlockStateMixed {
        bt.CellLoadGc(c, obj_idx, obj_size)
    } else {
        0
    }
    BarrierBackstop(c, &*bt, mut *bctx, mut *agent_cx, obj_gc, obj_state, val_idx, val.state)
}

// BR2 (c) and BR6 for a store into byte `field_off` of `obj_idx`: a store over CardedStoreMin bytes with room in the
// card map dirties that line's card and keeps `barrier`, so its later stores dirty their own lines; any other cell is
// remembered whole and loses `barrier`, except under `barrier-slow`.
RememberStore(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    stress: u32,
    obj_idx: u32,
    obj_size: u64,
    field_off: u64,
) {
    gc := bt.CellLoadGc(c, obj_idx, obj_size)
    if obj_size > CardedStoreMin && bctx.cards.Dirty(obj_idx, obj_size, field_off) {
        BarrierRemember(c, mut *bt, mut *bctx, obj_idx, obj_size, gc, false)
        return
    }
    BarrierRemember(c, mut *bt, mut *bctx, obj_idx, obj_size, gc, (stress & StressBarrierSlow) == 0)
}

/// True for an object in an old private or mixed block, the generational barrier's source (BR2 (c)).
IsOldPrivateState(state: u8): bool {
    return state == trusted.BlockStateOldPrivate || state == trusted.BlockStateMixed
}

/// H9's backstop (BR2 (d)): when enabled, a public cell (in a `BlockStatePublic` block, or a `GcPublic` cell in a
/// `BlockStateMixed` block) that receives a reference that is not public (`BlockStatePublic`, `BlockStateImage`, or a
/// `GcPublic` cell in `BlockStateMixed`) sets FlagIntegrity and counts the violation.
BarrierBackstop(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_gc: u8,
    obj_state: u8,
    val_idx: u32,
    val_state: u8,
) {
    if !bctx.backstop_enabled {
        return
    }
    obj_is_public := obj_state == trusted.BlockStatePublic || (obj_state == trusted.BlockStateMixed && (obj_gc & cage.GcPublic) != 0)
    if !obj_is_public {
        return
    }
    val_is_public := val_state == trusted.BlockStatePublic || val_state == trusted.BlockStateImage || (val_state == trusted.BlockStateMixed && (bt.CellLoadGc(c, val_idx, cage.CellHeaderBytes) & cage.GcPublic) != 0)
    if !val_is_public {
        agent_cx.flags = agent_cx.flags | cx.FlagIntegrity
        bctx.b_visibility_violations = bctx.b_visibility_violations +% 1
    }
}

/// A range barrier's duties for one moved reference to `ref_idx` in slot `slot_off` of `obj_idx`, whose block state
/// is `obj_state` (BR8 steps 3 and 4): records the slot when the referent's block is an evacuation candidate and
/// checks H9's backstop, reading the referent's descriptor once (V8). Returns true for a nursery referent.
BarrierRangeReferent(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_idx: u32,
    obj_gc: u8,
    obj_state: u8,
    slot_off: u64,
    ref_idx: u32,
): bool {
    ref := bt.LoadStateFlags(cage.Cage.BlockIndex(ref_idx))
    if (ref.flags & trusted.BlockFlagEvacCandidate) != 0 {
        if bctx.evac_set.Record(mut *bt, obj_idx, slot_off, ref_idx) {
            bctx.b_evac_records = bctx.b_evac_records +% 1
        }
    }
    BarrierBackstop(c, &*bt, mut *bctx, mut *agent_cx, obj_gc, obj_state, ref_idx, ref.state)
    return ref.state == trusted.BlockStateNursery
}

/// Remembers `obj_idx`, an old private or mixed cell that now holds a nursery reference, unless `gc`'s GcRemembered
/// bit says it already is, and clears its GcBarrier bit when `clear_barrier` (BR2 (c), BR8 step 3). A full remembered
/// set takes BR3's fallback: the block's dirty flag and the agent's overflow flag.
BarrierRemember(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    obj_idx: u32,
    obj_size: u64,
    gc: u8,
    clear_barrier: bool,
) {
    if (gc & cage.GcRemembered) != 0 {
        return
    }
    if bctx.rem_set.Record(mut *bt, obj_idx) {
        bctx.b_rem_records = bctx.b_rem_records +% 1
    } else {
        bctx.overflow_flag = true
    }
    _ = bt.CellFetchOrGc(c, obj_idx, obj_size, cage.GcRemembered)
    if clear_barrier {
        _ = bt.CellFetchAndGc(c, obj_idx, obj_size, 0xFF ^ cage.GcBarrier)
    }
}

// BR8 step 3's remember after a range moved nursery references into an old cell: a carded store whose lines were
// dirtied keeps `barrier` (BR6), as `RememberStore` does for one store.
RememberRange(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    stress: u32,
    obj_idx: u32,
    obj_size: u64,
    gc: u8,
    carded: bool,
) {
    keep := (carded && bctx.cards.Has(obj_idx)) || (stress & StressBarrierSlow) != 0
    BarrierRemember(c, mut *bt, mut *bctx, obj_idx, obj_size, gc, !keep)
}

BarrierLogOldValue(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_idx: u32,
    obj_size: u64,
    field_off: u64,
) {
    old_val := bt.CellLoadValue(c, obj_idx, obj_size, field_off)
    if word.IsReference(old_val) {
        old_idx := word.RefIndex(old_val)
        if old_idx != 0 {
            res := bctx.satb.AppendInline(mut *agent_cx, old_idx)
            if !res.stored || res.needs_flush {
                runtime.Cold()
                BarrierSlow(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, 0, field_off | BarrierFlagFlush)
                if !res.stored {
                    _ = bctx.satb.AppendInline(mut *agent_cx, old_idx)
                }
            }
        }
    }
}

BarrierLogOldRef32(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_idx: u32,
    obj_size: u64,
    field_off: u64,
) {
    old_ref := bt.CellLoadRef32(c, obj_idx, obj_size, field_off)
    if old_ref != 0 {
        res := bctx.satb.AppendInline(mut *agent_cx, old_ref)
        if !res.stored || res.needs_flush {
            runtime.Cold()
            BarrierSlow(
                c,
                mut *bt,
                mut *bctx,
                mut *agent_cx,
                obj_idx,
                obj_size,
                0,
                field_off | BarrierFlagFlush | BarrierFlagRef32,
            )
            if !res.stored {
                _ = bctx.satb.AppendInline(mut *agent_cx, old_ref)
            }
        }
    }
}

/// BR1 SATB weak-read barrier (WK3, CT6.2): logs `val` into the SATB buffer when marking is active so a referent
/// exposed back to the mutator from a weak cell (`WeakRef.deref`, `WeakMap.get`) stays marked (BR5). Never collects.
export SatbLogValue(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    val: word.Value,
) {
    if runtime.Unlikely((agent_cx.barrier_state & BarrierStateMarkingMask) != 0) && word.IsReference(val) {
        runtime.Cold()
        idx := word.RefIndex(val)
        if idx != 0 {
            res := bctx.satb.AppendInline(mut *agent_cx, idx)
            if !res.stored || res.needs_flush {
                runtime.Cold()
                BarrierSlow(c, mut *bt, mut *bctx, mut *agent_cx, idx, cage.CellHeaderBytes, 0, BarrierFlagFlush)
                if !res.stored {
                    _ = bctx.satb.AppendInline(mut *agent_cx, idx)
                }
            }
        }
    }
}

/// Value-word write barrier:
/// 1. If `(cx.barrier_state & MARKING) != 0`, logs overwritten reference via SATB cursor (flushing when full).
/// 2. If `new_val` is a reference and `(gc_byte(o) & GcBarrier) != 0`, calls `BarrierSlow`.
/// 3. Stores `new_val` at `field_off` with relaxed 8-byte atomic store (V5).
/// `field_off` names a value word: 8 only in a layout without word 1, never an object's word 1, which only
/// the caller's layout tells; word 0 is refused.
export WriteBarrierValue(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_idx: u32,
    obj_size: u64,
    field_off: u64,
    new_val: word.Value,
): bool {
    if runtime.Unlikely((agent_cx.barrier_state & BarrierStateMarkingMask) != 0) {
        runtime.Cold()
        BarrierLogOldValue(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, field_off)
    }
    if word.IsReference(new_val) {
        gc := bt.CellLoadGc(c, obj_idx, obj_size)
        if runtime.Unlikely((gc & cage.GcBarrier) != 0) {
            runtime.Cold()
            // Word 0 is no value word and the store refuses it, so nothing is remembered for it; `CellLoadValue`
            // already refuses it on the marking path. The guard sits on this cold path only, so the fast path keeps its
            // shape.
            if field_off < cage.CellHeaderBytes {
                return false
            }
            BarrierSlow(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, word.RefIndex(new_val), field_off)
        }
    }
    return bt.CellStoreValue(c, obj_idx, obj_size, field_off, new_val)
}

/// 4-byte `ref32` write barrier:
/// 1. If `(cx.barrier_state & MARKING) != 0`, logs nonzero overwritten 32-bit cage index via SATB cursor.
/// 2. If `new_ref != 0` and `(gc_byte(o) & GcBarrier) != 0`, calls `BarrierSlow` with `BarrierFlagRef32`.
/// 3. Stores `new_ref` at `field_off` with relaxed 4-byte atomic store.
export WriteBarrierRef32(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_idx: u32,
    obj_size: u64,
    field_off: u64,
    new_ref: u32,
): bool {
    if runtime.Unlikely((agent_cx.barrier_state & BarrierStateMarkingMask) != 0) {
        runtime.Cold()
        BarrierLogOldRef32(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, field_off)
    }
    if new_ref != 0 {
        gc := bt.CellLoadGc(c, obj_idx, obj_size)
        if runtime.Unlikely((gc & cage.GcBarrier) != 0) {
            runtime.Cold()
            BarrierSlow(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, new_ref, field_off | BarrierFlagRef32)
        }
    }
    return bt.CellStoreRef32(c, obj_idx, obj_size, field_off, new_ref)
}

/// Initializing-store elision for a newly allocated nursery cell:
/// emits zero barrier check and zero barrier call, performing a plain store before publication.
export InitValueNoBarrier(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    obj_idx: u32,
    obj_size: u64,
    field_off: u64,
    val: word.Value,
): bool {
    return c.InitValueSlot(bounds, obj_idx, obj_size, field_off, val)
}

/// Initializing-store elision for a 4-byte `ref32` field on a newly allocated nursery cell.
/// Emits zero barrier check and zero barrier call.
export InitRef32NoBarrier(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    obj_idx: u32,
    obj_size: u64,
    field_off: u64,
    ref_idx: u32,
): bool {
    return c.StoreRef32(bounds, obj_idx, obj_size, field_off, ref_idx)
}

/// Initializing store into a newly allocated old-space cell:
/// elides the SATB old-value read (which would log stale unzeroed hole bytes) and runs only the generational/evacuation test.
export InitOldValueBarrier(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_idx: u32,
    obj_size: u64,
    field_off: u64,
    val: word.Value,
): bool {
    if word.IsReference(val) {
        gc := bt.CellLoadGc(c, obj_idx, obj_size)
        if runtime.Unlikely((gc & cage.GcBarrier) != 0) {
            runtime.Cold()
            BarrierSlow(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, word.RefIndex(val), field_off)
        }
    }
    return bt.CellInitValue(c, obj_idx, obj_size, field_off, val)
}

/// Initializing `ref32` store into a newly allocated old-space cell:
/// elides the SATB old-value read and runs only the generational/evacuation test.
export InitOldRef32Barrier(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_idx: u32,
    obj_size: u64,
    field_off: u64,
    ref_idx: u32,
): bool {
    if ref_idx != 0 {
        gc := bt.CellLoadGc(c, obj_idx, obj_size)
        if runtime.Unlikely((gc & cage.GcBarrier) != 0) {
            runtime.Cold()
            BarrierSlow(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, ref_idx, field_off | BarrierFlagRef32)
        }
    }
    return bt.CellStoreRef32(c, obj_idx, obj_size, field_off, ref_idx)
}

/// Range write barrier for 64-bit value words inside cell `obj_idx`:
/// 1. While marking, SATB-logs every reference word in `[to_off, to_off + count * 8)` before overwriting.
/// 2. Moves `count` 64-bit words from `from_off` to `to_off` via `trusted.CopyRelaxedWordsInCell` (`raw.AtomicCopy`, overlap-safe).
/// 3. If `GcBarrier` is set, remembers `obj_idx` at most once for nursery referents, records evacuation candidate slots,
///    and enforces the H9 visibility backstop when enabled. Never collects.
export BarrierRangeValue(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_idx: u32,
    obj_size: u64,
    from_off: u64,
    to_off: u64,
    count: u64,
): bool {
    if count == 0 {
        return bt.CheckCellAccess(obj_idx, cage.OffShapeId, 4, obj_size) == cage.Hv4Status.Ok
    }
    if from_off < cage.ObjectHeaderBytes || to_off < cage.ObjectHeaderBytes {
        return false
    }
    if (from_off & 7) != 0 || (to_off & 7) != 0 {
        return false
    }
    if count > (0x7FFF_FFFF_FFFF_FFFF / 8) {
        return false
    }
    byte_len := count *% 8
    if from_off > obj_size || byte_len > (obj_size -% from_off) {
        return false
    }
    if to_off > obj_size || byte_len > (obj_size -% to_off) {
        return false
    }

    // Step (1): while marking, SATB-log overwritten destination reference words before the move.
    if runtime.Unlikely((agent_cx.barrier_state & BarrierStateMarkingMask) != 0) {
        var i: u64 = 0
        for i < count {
            slot_off := to_off +% (i *% 8)
            BarrierLogOldValue(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, slot_off)
            i = i +% 1
        }
    }

    // Step (2): element-wise relaxed atomic copy handling forward, backward, and disjoint overlaps cleanly.
    if !trusted.CopyRelaxedWordsInCell(c, &*bt, obj_idx, obj_size, to_off, from_off, count) {
        return false
    }

    // Step (3) & (4): generational (at most once), evacuation slots, and H9 visibility check if GcBarrier is set.
    gc := bt.CellLoadGc(c, obj_idx, obj_size)
    if runtime.Unlikely((gc & cage.GcBarrier) != 0) {
        obj_state := bt.LoadState(cage.Cage.BlockIndex(obj_idx))
        carded := obj_size > CardedStoreMin && IsOldPrivateState(obj_state)
        var saw_nursery := false
        var j: u64 = 0
        for j < count {
            slot_off := to_off +% (j *% 8)
            moved := bt.CellLoadValue(c, obj_idx, obj_size, slot_off)
            if word.IsReference(moved) {
                ref_idx := word.RefIndex(moved)
                if ref_idx != 0 && BarrierRangeReferent(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, gc, obj_state, slot_off, ref_idx) {
                    saw_nursery = true
                    if carded {
                        _ = bctx.cards.Dirty(obj_idx, obj_size, slot_off)
                    }
                }
            }
            j = j +% 1
        }
        if saw_nursery && IsOldPrivateState(obj_state) {
            RememberRange(c, mut *bt, mut *bctx, agent_cx.stress, obj_idx, obj_size, gc, carded)
        }
    }
    return true
}

/// Range write barrier for 32-bit `ref32` elements inside cell `obj_idx`.
export BarrierRangeRef32(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_idx: u32,
    obj_size: u64,
    from_off: u64,
    to_off: u64,
    count: u64,
): bool {
    if count == 0 {
        return bt.CheckCellAccess(obj_idx, cage.OffShapeId, 4, obj_size) == cage.Hv4Status.Ok
    }
    if from_off < cage.CellHeaderBytes || to_off < cage.CellHeaderBytes {
        return false
    }
    if (from_off & 3) != 0 || (to_off & 3) != 0 {
        return false
    }
    if count > (0x7FFF_FFFF_FFFF_FFFF / 4) {
        return false
    }
    byte_len := count *% 4
    if from_off > obj_size || byte_len > (obj_size -% from_off) {
        return false
    }
    if to_off > obj_size || byte_len > (obj_size -% to_off) {
        return false
    }

    if runtime.Unlikely((agent_cx.barrier_state & BarrierStateMarkingMask) != 0) {
        var i: u64 = 0
        for i < count {
            slot_off := to_off +% (i *% 4)
            BarrierLogOldRef32(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, slot_off)
            i = i +% 1
        }
    }

    if !trusted.CopyRelaxedRef32InCell(c, &*bt, obj_idx, obj_size, to_off, from_off, count) {
        return false
    }

    gc := bt.CellLoadGc(c, obj_idx, obj_size)
    if runtime.Unlikely((gc & cage.GcBarrier) != 0) {
        obj_state := bt.LoadState(cage.Cage.BlockIndex(obj_idx))
        carded := obj_size > CardedStoreMin && IsOldPrivateState(obj_state)
        var saw_nursery := false
        var j: u64 = 0
        for j < count {
            slot_off := to_off +% (j *% 4)
            ref_idx := bt.CellLoadRef32(c, obj_idx, obj_size, slot_off)
            if ref_idx != 0 && BarrierRangeReferent(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, gc, obj_state, slot_off, ref_idx) {
                saw_nursery = true
                if carded {
                    _ = bctx.cards.Dirty(obj_idx, obj_size, slot_off)
                }
            }
            j = j +% 1
        }
        if saw_nursery && IsOldPrivateState(obj_state) {
            RememberRange(c, mut *bt, mut *bctx, agent_cx.stress, obj_idx, obj_size, gc, carded)
        }
    }
    return true
}
