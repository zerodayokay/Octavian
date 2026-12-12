// Why: cross-collector ephemerons with public keys and weak/ephemeron references inside nursery scavenges require coordinated WK7 barriers and nursery clearing.
// What: IsPublicWeakTarget and internal cross-collector weak clearing and nursery weak-finish helpers (StepWk7Wake, RunFinalPublicWeakClear, ClearDeadPublicWeakInHeap, RunNurseryWeakFinish).
// How: bridges local marking with PublicGC via PhaseWk7Wait wakeups, clears dead public-keyed entries across live and obsolete weak tables, and runs key-indexed fixed-point convergence and clearing during nursery collections.

import cage
import cx
import std.math
import trusted
import word

// Public weak-reference / cross-collector ephemeron handling (`IsPublicWeakTarget`, `StepWk7Wake`,
// (`IsPublicWeakTarget`, `StepWk7Wake`, `RunFinalPublicWeakClear` including obsolete `tracked_list`
// clearing, `ClearDeadPublicWeakInHeap`) and nursery weak & ephemeron copying (`CopierWeak`,
// `RunNurseryWeakFinish`).

/// True when `w` is a reference to a collectible public cell (`BlockStatePublic` or `BlockStateMixed` with `GcPublic`).
export IsPublicWeakTarget(c: &cage.Cage, bt: &trusted.BlockTable, w: word.Value): bool {
    if !word.IsReference(w) {
        return false
    }
    idx := word.RefIndex(w)
    b := idx >> 12
    if b >= bt.CommittedLen() {
        return false
    }
    st := bt.LoadState(b)
    if st == trusted.BlockStatePublic {
        return true
    }
    if st == trusted.BlockStateMixed {
        return (bt.CellLoadGc(c, idx, cage.CellHeaderBytes) & cage.GcPublic) != 0
    }
    return false
}

IsWeakKeyAliveForMark(c: &cage.Cage, bt: &trusted.BlockTable, owner: u32, pub_gc: ?&PublicGC, pub_cycle: u32, ek: word.Value): (alive: bool, defer_public: bool) {
    if IsPublicWeakTarget(c, bt, ek) {
        if pgc := pub_gc {
            if pub_cycle != 0 {
                if IsPublicCellAlive(pgc, c, bt, word.RefIndex(ek), pub_cycle) {
                    return (alive: true, defer_public: false)
                }
                return (alive: false, defer_public: true)
            }
        }
        return (alive: true, defer_public: false)
    }
    return (alive: IsAliveInOldCycle(c, bt, owner, ek), defer_public: false)
}

/// WK7: Checks deferred `wk7_pending` WeakMap entries against public mark bits for `pub_cycle`, marking woken
/// values (and any public refs reachable from them) via `m`. Returns count of newly woken edges.
StepWk7Wake(c: &cage.Cage, bt: &trusted.BlockTable, owner: u32, m: mut Marker, pgc: &PublicGC, pub_cycle: u32): u64 {
    var woken: u64 = 0
    var removed_any := false
    for {
        var round_woken: u64 = 0
        var i := 0
        for i < m.weak.wk7_pending.Len() {
            e := m.weak.wk7_pending.Items()[i]
            if IsPublicCellAlive(pgc, c, bt, e.key_idx, pub_cycle) {
                last := m.weak.wk7_pending.Pop() else {
                    break
                }
                if i < m.weak.wk7_pending.Len() {
                    m.weak.wk7_pending.ItemsMut()[i] = last
                }
                removed_any = true
                if word.IsReference(e.val) {
                    m.MarkRef(word.RefIndex(e.val))
                }
                round_woken = round_woken +% 1
            } else {
                i += 1
            }
        }
        _ = m.Drain(Unbounded)
        if m.refused != 0 {
            _ = m.Rescan(owner)
        }
        // Re-check private WeakMap chains unlocked by woken values.
        var wi := 0
        for wi < m.weak.weak_maps.Len() {
            wm := m.weak.weak_maps.Items()[wi]
            wi += 1
            tbl := bt.CellLoadRef32(c, wm, cage.ObjectHeaderBytes, cage.OffElements)
            td := ReadWeakTableDesc(c, bt, tbl, WStrideMap, OldLimit(bt, tbl)) else {
                continue
            }
            used := WeakUsedCount(c, bt, &td)
            var ei: u32 = 0
            for ei < used {
                es := WeakEntrySlot(td.ecap, WStrideMap, ei)
                ek := LoadWeakSlot(c, bt, &td, es)
                if word.IsReference(ek) {
                    ka := IsWeakKeyAliveForMark(c, bt, owner, some(pgc), pub_cycle, ek)
                    ev := LoadWeakSlot(c, bt, &td, es +% 1)
                    if ka.alive && word.IsReference(ev) && !IsWeakKeyAliveForMark(c, bt, owner, some(pgc), pub_cycle, ev).alive {
                        m.MarkRef(word.RefIndex(ev))
                        round_woken = round_woken +% 1
                    }
                }
                ei = ei +% 1
            }
        }
        _ = m.Drain(Unbounded)
        if m.refused != 0 {
            _ = m.Rescan(owner)
        }
        woken = woken +% round_woken
        if round_woken == 0 {
            break
        }
    }
    if removed_any {
        m.weak.RebuildWk7Index()
    }
    return woken
}

IsLiveWeakHolder(bt: &trusted.BlockTable, idx: u32): bool {
    if idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return false
    }
    b := idx >> 12
    if b >= bt.CommittedLen() {
        return false
    }
    st := bt.LoadState(b)
    if st == trusted.BlockStateFree {
        return false
    }
    return st == trusted.BlockStateNursery || bt.HasStartBit(idx)
}

ClearDeadPublicWeakRef(c: &cage.Cage, bt: &trusted.BlockTable, pgc: &PublicGC, pub_cycle: u32, wr_idx: u32): u64 {
    if !IsLiveWeakHolder(bt, wr_idx) {
        return 0
    }
    target := bt.CellLoadValue(c, wr_idx, WeakRefMinBytes, OffWeakRefTarget)
    if IsPublicWeakTarget(c, bt, target) && !IsPublicCellAlive(pgc, c, bt, word.RefIndex(target), pub_cycle) {
        _ = bt.CellStoreValue(c, wr_idx, WeakRefMinBytes, OffWeakRefTarget, word.Undefined)
        return 1
    }
    return 0
}

ClearDeadPublicWeakTable(c: &cage.Cage, bt: &trusted.BlockTable, pgc: &PublicGC, pub_cycle: u32, holder_idx: u32, stride: u32): u64 {
    if !IsLiveWeakHolder(bt, holder_idx) {
        return 0
    }
    tbl := bt.CellLoadRef32(c, holder_idx, cage.ObjectHeaderBytes, cage.OffElements)
    td := ReadWeakTableDesc(c, bt, tbl, stride, OldLimit(bt, tbl)) else {
        return 0
    }
    var used := WeakUsedCount(c, bt, &td)
    var live := WeakLiveCount(c, bt, &td)
    var local_cleared: u32 = 0
    var ei: u32 = 0
    for ei < used {
        es := WeakEntrySlot(td.ecap, stride, ei)
        ek := LoadWeakSlot(c, bt, &td, es)
        if !word.IsUndefined(ek) && IsPublicWeakTarget(c, bt, ek) && !IsPublicCellAlive(pgc, c, bt, word.RefIndex(ek), pub_cycle) {
            kh := WeakEntryHash(c, bt, &td, ei)
            TombstoneWeakBucket(c, bt, &td, ei, kh)
            _ = StoreWeakSlot(c, bt, &td, es, word.Undefined)
            _ = StoreWeakSlot(c, bt, &td, es +% 1, word.Undefined)
            if stride == WStrideMap {
                _ = StoreWeakSlot(c, bt, &td, es +% 2, word.Undefined)
            }
            if live > 0 {
                live = live -% 1
            }
            local_cleared = local_cleared +% 1
        }
        ei = ei +% 1
    }
    if local_cleared > 0 {
        _ = StoreWeakInt32(c, bt, &td, WSlotLive, Trunc[i32](u64(live)))
        if live == 0 || live > used || u64(used -% live) *% 2 >= u64(used) {
            _ = CompactWeakTableInHalo(c, bt, &td, used)
        }
    }
    return u64(local_cleared)
}

ClearDeadPublicFr(c: &cage.Cage, bt: &trusted.BlockTable, weak: mut WeakLists, pgc: &PublicGC, pub_cycle: u32, fr_idx: u32): u64 {
    if !IsLiveWeakHolder(bt, fr_idx) {
        return 0
    }
    tbl := bt.CellLoadRef32(c, fr_idx, cage.ObjectHeaderBytes, cage.OffElements)
    td := ReadFrTableDesc(c, bt, tbl, OldLimit(bt, tbl)) else {
        return 0
    }
    used := FrUsedCount(c, bt, &td)
    var newly_pending: u32 = 0
    var cleared: u64 = 0
    var i: u32 = 0
    for i < used {
        st := FrStateAt(c, bt, &td, i)
        if st != FrStateFree {
            es := FrEntrySlot(i)
            tok := LoadFrSlot(c, bt, &td, es +% 2)
            if IsPublicWeakTarget(c, bt, tok) && !IsPublicCellAlive(pgc, c, bt, word.RefIndex(tok), pub_cycle) {
                _ = StoreFrSlot(c, bt, &td, es +% 2, word.Undefined)
                cleared = cleared +% 1
            }
            if st == FrStateLive {
                target := LoadFrSlot(c, bt, &td, es)
                if IsPublicWeakTarget(c, bt, target) && !IsPublicCellAlive(pgc, c, bt, word.RefIndex(target), pub_cycle) {
                    _ = StoreFrSlot(c, bt, &td, es, word.Undefined)
                    _ = StoreFrSlot(c, bt, &td, es +% 3, word.BoxInt32(FrStatePending))
                    newly_pending = newly_pending +% 1
                    cleared = cleared +% 1
                }
            }
        }
        i = i +% 1
    }
    MarkFrPendingAndQueue(c, bt, mut *weak, fr_idx, newly_pending)
    return cleared
}

/// Clears dead public references inside an obsolete (grown-away) weak backing table during WK7 final clear.
/// For `WeakTableKindMap`/`WeakTableKindSet`, clears the entire entry (`key`, `value`, `meta`) when a dead public
/// key is removed so no stale paired value leaks; also sweeps any remaining dead public slot across the store.
ClearObsoletePublicOldTable(c: &cage.Cage, bt: &trusted.BlockTable, pgc: &PublicGC, pub_cycle: u32, tbl: u32): u64 {
    if !IsLiveWeakHolder(bt, tbl) {
        return 0
    }
    hdr := bt.ReadCell(c, tbl, StoreHeaderBytes) else {
        return 0
    }
    if hdr.U32(cage.OffShapeId) != AnyStoreLayout {
        return 0
    }
    kind := hdr.U8(cage.OffAux8)
    limit := OldLimit(bt, tbl)
    var cleared: u64 = 0
    if kind == WeakTableKindMap || kind == WeakTableKindSet {
        stride := if kind == WeakTableKindMap { WStrideMap } else { WStrideSet }
        if td := ReadWeakTableDesc(c, bt, tbl, stride, limit) {
            var e: u32 = 0
            for e < td.ecap {
                es := WeakEntrySlot(td.ecap, stride, e)
                key := LoadWeakSlot(c, bt, &td, es)
                if IsPublicWeakTarget(c, bt, key) && !IsPublicCellAlive(pgc, c, bt, word.RefIndex(key), pub_cycle) {
                    _ = StoreWeakSlot(c, bt, &td, es, word.Undefined)
                    if stride == WStrideMap {
                        _ = StoreWeakSlot(c, bt, &td, es +% 1, word.Undefined)
                        _ = StoreWeakSlot(c, bt, &td, es +% 2, word.BoxInt32(0))
                    } else {
                        _ = StoreWeakSlot(c, bt, &td, es +% 1, word.BoxInt32(0))
                    }
                    cleared = cleared +% 1
                }
                e = e +% 1
            }
        }
    }
    slots_n := hdr.U32(OffStoreCapacity)
    size := StoreHeaderBytes +% (u64(slots_n) << 3)
    if size -% 1 >= (u64(limit -% tbl) << 3) {
        return cleared
    }
    var s: u32 = 0
    for s < slots_n {
        off := WeakSlotOff(s)
        w := bt.CellLoadValue(c, tbl, size, off)
        if IsPublicWeakTarget(c, bt, w) && !IsPublicCellAlive(pgc, c, bt, word.RefIndex(w), pub_cycle) {
            _ = bt.CellStoreValue(c, tbl, size, off, word.Undefined)
            cleared = cleared +% 1
        }
        s = s +% 1
    }
    return cleared
}

/// WK7 final weak-clearing handshake: clears every remaining dead public target/key across this agent's tracked
/// `WeakRef`, `WeakMap`, `WeakSet`, `FinalizationRegistry`, and obsolete `tracked_list` tables for `pub_cycle`.
RunFinalPublicWeakClear(c: &cage.Cage, bt: &trusted.BlockTable, weak: mut WeakLists, pgc: &PublicGC, pub_cycle: u32): u64 {
    if pub_cycle == 0 {
        return 0
    }
    weak.ClearWk7Deferred()
    var cleared: u64 = 0

    for wr_idx in weak.weak_refs.Items() {
        cleared = cleared +% ClearDeadPublicWeakRef(c, bt, pgc, pub_cycle, wr_idx)
    }
    for wm_idx in weak.weak_maps.Items() {
        cleared = cleared +% ClearDeadPublicWeakTable(c, bt, pgc, pub_cycle, wm_idx, WStrideMap)
    }
    for ws_idx in weak.weak_sets.Items() {
        cleared = cleared +% ClearDeadPublicWeakTable(c, bt, pgc, pub_cycle, ws_idx, WStrideSet)
    }
    var fi := 0
    for fi < weak.frs.Len() {
        fr_idx := weak.frs.Items()[fi]
        fi += 1
        cleared = cleared +% ClearDeadPublicFr(c, bt, mut *weak, pgc, pub_cycle, fr_idx)
    }
    for tbl in weak.tracked_list.Items() {
        if !IsLiveWeakHolder(bt, tbl) {
            continue
        }
        raw_owner := bt.CellLoadRef32(c, tbl, StoreHeaderBytes, OffTableOwner)
        is_current := raw_owner != 0 && IsLiveWeakHolder(bt, raw_owner) && bt.CellLoadRef32(c, raw_owner, cage.ObjectHeaderBytes, cage.OffElements) == tbl
        if !is_current {
            cleared = cleared +% ClearObsoletePublicOldTable(c, bt, pgc, pub_cycle, tbl)
        }
    }
    return cleared
}

/// WK7 final weak-clearing handshake covering both tracked `weak` lists and live nursery (and optionally
/// `OldPrivate`/`Mixed` when `!in_wk7_wait`) weak objects so agents outside `PhaseWk7Wait` never retain dead
/// public targets/keys.
ClearDeadPublicWeakInHeap(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    layouts: Layouts,
    agent_cx: &cx.Cx,
    weak: mut WeakLists,
    owner: u32,
    pgc: &PublicGC,
    pub_cycle: u32,
    include_old: bool,
): u64 {
    if pub_cycle == 0 {
        return 0
    }
    var cleared := RunFinalPublicWeakClear(c, bt, mut *weak, pgc, pub_cycle)
    ob := NurseryOpenBoundary(agent_cx, c.ObjUsableSize())
    blocks := bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = bt.NextPlacedBlock(b, blocks)
        if b >= blocks {
            break
        }
        sf := bt.LoadStateFlags(b)
        if sf.state == trusted.BlockStateNursery && bt.GetDesc(b).owner == owner {
            base := b *% trusted.GranulesPerBlock
            limit := if ob.has_open && b == ob.open_block { ob.open_top } else { base +% trusted.GranulesPerBlock }
            var idx := base
            for idx < limit {
                hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) else {
                    break
                }
                plan := layouts.Plan(&hdr, idx, limit) else {
                    break
                }
                if plan.bytes == 0 {
                    break
                }
                if !plan.filler {
                    if plan.instance_type == WeakRefType {
                        cleared = cleared +% ClearDeadPublicWeakRef(c, bt, pgc, pub_cycle, idx)
                    } else if plan.instance_type == WeakMapType {
                        cleared = cleared +% ClearDeadPublicWeakTable(c, bt, pgc, pub_cycle, idx, WStrideMap)
                    } else if plan.instance_type == WeakSetType {
                        cleared = cleared +% ClearDeadPublicWeakTable(c, bt, pgc, pub_cycle, idx, WStrideSet)
                    } else if plan.instance_type == FinalizationRegistryType {
                        cleared = cleared +% ClearDeadPublicFr(c, bt, mut *weak, pgc, pub_cycle, idx)
                    } else if hdr.U32(cage.OffShapeId) == AnyStoreLayout && hdr.U8(cage.OffAux8) != WeakTableKindNone {
                        raw_owner := bt.CellLoadRef32(c, idx, StoreHeaderBytes, OffTableOwner)
                        is_current := raw_owner != 0 && IsLiveWeakHolder(bt, raw_owner) && bt.CellLoadRef32(c, raw_owner, cage.ObjectHeaderBytes, cage.OffElements) == idx
                        if !is_current {
                            cleared = cleared +% ClearObsoletePublicOldTable(c, bt, pgc, pub_cycle, idx)
                        }
                    }
                }
                idx = idx +% Trunc[u32](plan.bytes >> 3)
            }
        } else if include_old && (sf.state == trusted.BlockStateOldPrivate || sf.state == trusted.BlockStateMixed) && bt.GetDesc(b).owner == owner {
            base := b *% trusted.GranulesPerBlock
            var w: u32 = 0
            for w < trusted.BitmapWordsPerBlock {
                var starts := bt.StartBitsWord(b, w)
                for starts != 0 {
                    idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
                    starts = starts & (starts -% 1)
                    hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) else {
                        continue
                    }
                    if sf.state == trusted.BlockStateMixed && (hdr.U8(cage.OffGc) & cage.GcPublic) != 0 {
                        continue
                    }
                    plan := OldPlan(layouts, bt, &hdr, idx) else {
                        continue
                    }
                    if plan.filler {
                        continue
                    }
                    if plan.instance_type == WeakRefType {
                        cleared = cleared +% ClearDeadPublicWeakRef(c, bt, pgc, pub_cycle, idx)
                    } else if plan.instance_type == WeakMapType {
                        cleared = cleared +% ClearDeadPublicWeakTable(c, bt, pgc, pub_cycle, idx, WStrideMap)
                    } else if plan.instance_type == WeakSetType {
                        cleared = cleared +% ClearDeadPublicWeakTable(c, bt, pgc, pub_cycle, idx, WStrideSet)
                    } else if plan.instance_type == FinalizationRegistryType {
                        cleared = cleared +% ClearDeadPublicFr(c, bt, mut *weak, pgc, pub_cycle, idx)
                    } else if hdr.U32(cage.OffShapeId) == AnyStoreLayout && hdr.U8(cage.OffAux8) != WeakTableKindNone {
                        raw_owner := bt.CellLoadRef32(c, idx, StoreHeaderBytes, OffTableOwner)
                        is_current := raw_owner != 0 && IsLiveWeakHolder(bt, raw_owner) && bt.CellLoadRef32(c, raw_owner, cage.ObjectHeaderBytes, cage.OffElements) == idx
                        if !is_current {
                            cleared = cleared +% ClearObsoletePublicOldTable(c, bt, pgc, pub_cycle, idx)
                        }
                    }
                }
                w = w +% 1
            }
        }
        b = b +% 1
    }
    return cleared
}

// ---- Nursery Weak & Ephemeron Handling (WK4, WK6) ----

/// Per-nursery-collection weak lists, owned by `CollectWithMode`'s frame.
view struct CopierWeak {
    weak_refs: List[u32]
    weak_tables: List[u32]
    seen_refs: U32IntTable
    seen_tables: U32IntTable
    eph: EphemeronWaitIndex
    eph_active: bool
}

CopierWeak.New(a: &Arena): CopierWeak from a {
    return CopierWeak(
        weak_refs: List[u32].New(a),
        weak_tables: List[u32].New(a),
        seen_refs: U32IntTable.New(a),
        seen_tables: U32IntTable.New(a),
        eph: EphemeronWaitIndex.New(a),
        eph_active: false,
    )
}

CopierWeak.Done(self) {
    CopierWeak(weak_refs, weak_tables, seen_refs, seen_tables, eph, eph_active) := self
    _ = eph_active
    eph.Done()
    _ = weak_refs.Done()
    _ = weak_tables.Done()
    seen_refs.Done()
    seen_tables.Done()
}

CopierWeak.RecordWeakRef(mut self, wr_idx: u32) {
    if self.seen_refs.Has(wr_idx) {
        return
    }
    self.seen_refs.Set(wr_idx, 1)
    self.weak_refs.Push(wr_idx) else {}
}

CopierWeak.RecordWeakTable(mut self, tbl_idx: u32) {
    if tbl_idx == 0 || self.seen_tables.Has(tbl_idx) {
        return
    }
    self.seen_tables.Set(tbl_idx, 1)
    self.weak_tables.Push(tbl_idx) else {}
}

/// Returns the post-collection cage index of `from`-space cell `idx` if it survived (forwarded or pinned-marked),
/// or `none` if it died in this nursery collection.
Copier.SurvivedInFrom(&self, idx: u32): ?u32 {
    if !self.InFrom(idx) {
        return some(idx)
    }
    r := self.bt.ReadCell(self.c, idx, cage.CellHeaderBytes) else {
        return none
    }
    gc := r.U8(cage.OffGc)
    if (gc & cage.GcForwarded) != 0 {
        return some(r.U32(cage.OffShapeId))
    }
    if (gc & cage.GcPinned) != 0 && self.bt.HasMarkBit(idx) {
        return some(idx)
    }
    return none
}

/// True when `w` survives this nursery collection (either outside `from`-space or already forwarded/pinned-marked).
Copier.IsAliveWeakValue(&self, w: word.Value): bool {
    if !word.IsReference(w) {
        return true
    }
    return self.SurvivedInFrom(word.RefIndex(w)).IsSome()
}

/// Resolves the current owning collection object of weak table `tbl` (updating `+20` if the owner moved).
/// Returns `(owner_idx, is_current_table)`.
Copier.ResolveTableOwner(&self, tbl: u32): (owner: u32, current: bool) {
    raw_owner := self.bt.CellLoadRef32(self.c, tbl, StoreHeaderBytes, OffTableOwner)
    if raw_owner == 0 {
        return (owner: 0, current: false)
    }
    var owner := raw_owner
    if self.InFrom(raw_owner) {
        owner = self.SurvivedInFrom(raw_owner) else {
            return (owner: 0, current: false)
        }
        if owner != raw_owner {
            _ = self.bt.CellStoreRef32(self.c, tbl, StoreHeaderBytes, OffTableOwner, owner)
        }
    }
    cur_tbl := self.bt.CellLoadRef32(self.c, owner, cage.ObjectHeaderBytes, cage.OffElements)
    return (owner: owner, current: cur_tbl == tbl)
}

/// Copies or forwards `from`-space weak backing table `tbl` without queuing it for strong scanning (WK4).
Copier.ForwardWeakTable(mut self, tbl: u32): u32 {
    if tbl == 0 {
        return 0
    }
    if !self.InFrom(tbl) {
        self.lists.weak.RecordWeakTable(tbl)
        return tbl
    }
    r := self.bt.ReadCell(self.c, tbl, cage.CellHeaderBytes) else {
        self.Corrupt()
        return tbl
    }
    gc := r.U8(cage.OffGc)
    if (gc & cage.GcForwarded) != 0 {
        nt := r.U32(cage.OffShapeId)
        self.lists.weak.RecordWeakTable(nt)
        return nt
    }
    limit := (tbl | (trusted.GranulesPerBlock -% 1)) +% 1
    plan := self.layouts.Plan(&r, tbl, limit) else {
        self.Corrupt()
        return tbl
    }
    if plan.filler {
        self.Corrupt()
        return tbl
    }
    if (gc & cage.GcPinned) != 0 {
        self.KeepPinned(tbl, plan.bytes)
        self.lists.weak.RecordWeakTable(tbl)
        return tbl
    }
    bytes := plan.bytes
    var promoted := false
    var to: u32 = 0
    if (gc & cage.GcAged) != 0 || self.promote_all {
        to = self.AllocPromoted(bytes)
        promoted = to != 0
    }
    if to == 0 {
        to = self.BumpSurvivor(bytes)
    }
    if to == 0 && !promoted {
        to = self.AllocPromoted(bytes)
        promoted = to != 0
    }
    if to == 0 {
        self.KeepPinned(tbl, plan.bytes)
        self.lists.weak.RecordWeakTable(tbl)
        return tbl
    }
    if !self.CopyCell(tbl, to, &r, bytes, gc, promoted) {
        self.KeepPinned(tbl, plan.bytes)
        self.lists.weak.RecordWeakTable(tbl)
        return tbl
    }
    _ = self.bt.CellStoreShapeId(self.c, tbl, bytes, to)
    _ = self.bt.CellFetchOrGc(self.c, tbl, bytes, cage.GcForwarded)
    self.stats.survived_bytes = self.stats.survived_bytes +% bytes
    if promoted {
        self.stats.promoted = self.stats.promoted +% 1
    } else {
        self.stats.copied = self.stats.copied +% 1
    }
    if self.lists.weak.eph_active {
        self.lists.weak.eph.OnKeyLive(tbl)
    }
    self.lists.weak.RecordWeakTable(to)
    if promoted && r.U8(cage.OffAux8) == WeakTableKindFr {
        _ = self.ScanFrHeldValues(to, OldLimit(&*self.bt, to), 0, 0xFFFF_FFFF_FFFF_FFFF, true)
    }
    return to
}

/// Forwards only `heldValue` slots (and records YoungSlot / EvacSlots when `old`) inside `[from, to)` of FR table `tbl`.
Copier.ScanFrHeldValues(mut self, tbl: u32, limit: u32, from: u64, to: u64, old: bool): u32 {
    td := ReadFrTableDesc(self.c, &*self.bt, tbl, limit) else {
        return 0
    }
    used := FrUsedCount(self.c, &*self.bt, &td)
    var i: u32 = 0
    for i < used {
        st := FrStateAt(self.c, &*self.bt, &td, i)
        if st != FrStateFree {
            off := WeakSlotOff(FrEntrySlot(i) +% 1)
            if off >= from && off < to {
                w := self.bt.CellLoadValue(self.c, tbl, td.size, off)
                if word.IsReference(w) {
                    t := word.RefIndex(w)
                    nt := self.Forward(t)
                    if nt != t {
                        _ = self.bt.CellStoreValue(self.c, tbl, td.size, off, WithIndex(w, nt))
                    }
                    if old && self.InToSpace(nt) {
                        self.lists.young.Push(YoungSlot(cell: tbl, bytes: td.size, off_flags: off, target: nt)) else {
                            self.broken = true
                        }
                    }
                    if old {
                        self.slots.NoteIfCandidate(&*self.bt, tbl, off, nt)
                    }
                }
            }
        }
        i = i +% 1
    }
    return Trunc[u32](td.size >> 3)
}

RewriteCycleWeakList(cp: &Copier, list: mut List[u32], seen: mut U32IntTable) {
    var kept := 0
    items := list.ItemsMut()
    for j in 0..items.Len() {
        idx := items[j]
        if cp.InFrom(idx) {
            if n := cp.SurvivedInFrom(idx) {
                if n != idx && seen.Has(n) {
                    continue
                }
                if n != idx {
                    seen.Set(n, 1)
                }
                items[kept] = n
                kept += 1
            }
        } else {
            items[kept] = idx
            kept += 1
        }
    }
    list.Truncate(kept)
}

/// Runs WK4 nursery ephemeron fixed-point, dead weak clearing, compaction, forwarding, `YoungSlot`/`EvacSlots`
/// recording, and FinalizationRegistry cleanup queueing after Cheney `Drain` finishes.
RunNurseryWeakFinish(cp: mut Copier, cycle_weak: mut WeakLists, is_marking: bool, in_wk7_wait: bool) {
    // 1. WK4 ephemeron fixed-point over live WeakMap tables.
    var round := 0
    var need_index := false
    for round < MaxLinearEphemeronRounds {
        var changed := false
        var wi := 0
        for wi < cp.lists.weak.weak_tables.Len() {
            tbl := cp.lists.weak.weak_tables.Items()[wi]
            wi += 1
            if cp.bt.CellLoadAux8(cp.c, tbl, StoreHeaderBytes) != WeakTableKindMap {
                continue
            }
            res := cp.ResolveTableOwner(tbl)
            if !res.current {
                continue
            }
            td := ReadWeakTableDesc(cp.c, &*cp.bt, tbl, WStrideMap, OldLimit(&*cp.bt, tbl)) else {
                continue
            }
            used := WeakUsedCount(cp.c, &*cp.bt, &td)
            var ei: u32 = 0
            for ei < used {
                es := WeakEntrySlot(td.ecap, WStrideMap, ei)
                ek := LoadWeakSlot(cp.c, &*cp.bt, &td, es)
                if word.IsReference(ek) && cp.IsAliveWeakValue(ek) {
                    ev := LoadWeakSlot(cp.c, &*cp.bt, &td, es +% 1)
                    if word.IsReference(ev) && cp.InFrom(word.RefIndex(ev)) {
                        old_v := word.RefIndex(ev)
                        if cp.SurvivedInFrom(old_v).IsNone() {
                            nv := cp.Forward(old_v)
                            if nv != old_v {
                                _ = StoreWeakSlot(cp.c, &*cp.bt, &td, es +% 1, WithIndex(ev, nv))
                            }
                            changed = true
                        }
                    }
                }
                ei = ei +% 1
            }
        }
        if !changed {
            break
        }
        cp.Drain()
        round += 1
        if round == MaxLinearEphemeronRounds {
            need_index = true
        }
    }

    // WK4: key-indexed ephemeron loop if 4 linear rounds did not converge.
    if need_index {
        cp.lists.weak.eph.Clear()
        cp.lists.weak.eph_active = true
        var indexed := 0
        for {
            for indexed < cp.lists.weak.weak_tables.Len() {
                tbl := cp.lists.weak.weak_tables.Items()[indexed]
                indexed += 1
                if cp.bt.CellLoadAux8(cp.c, tbl, StoreHeaderBytes) != WeakTableKindMap {
                    continue
                }
                res := cp.ResolveTableOwner(tbl)
                if !res.current {
                    raw_owner := cp.bt.CellLoadRef32(cp.c, tbl, StoreHeaderBytes, OffTableOwner)
                    if raw_owner != 0 && cp.InFrom(raw_owner) && cp.SurvivedInFrom(raw_owner).IsNone() {
                        cp.lists.weak.seen_tables.ClearKey(tbl)
                    }
                    continue
                }
                td := ReadWeakTableDesc(cp.c, &*cp.bt, tbl, WStrideMap, OldLimit(&*cp.bt, tbl)) else {
                    continue
                }
                used := WeakUsedCount(cp.c, &*cp.bt, &td)
                var ei: u32 = 0
                for ei < used {
                    es := WeakEntrySlot(td.ecap, WStrideMap, ei)
                    ek := LoadWeakSlot(cp.c, &*cp.bt, &td, es)
                    ev := LoadWeakSlot(cp.c, &*cp.bt, &td, es +% 1)
                    if word.IsReference(ek) && word.IsReference(ev) && cp.InFrom(word.RefIndex(ev)) {
                        v_idx := word.RefIndex(ev)
                        if cp.SurvivedInFrom(v_idx).IsNone() {
                            if cp.IsAliveWeakValue(ek) {
                                nv := cp.Forward(v_idx)
                                if nv != v_idx {
                                    _ = StoreWeakSlot(cp.c, &*cp.bt, &td, es +% 1, WithIndex(ev, nv))
                                }
                            } else {
                                cp.lists.weak.eph.AddEdge(word.RefIndex(ek), v_idx)
                            }
                        }
                    }
                    ei = ei +% 1
                }
            }
            cp.Drain()
            if cp.lists.weak.eph.ready.Len() > 0 {
                var ri := 0
                for ri < cp.lists.weak.eph.ready.Len() {
                    v_idx := cp.lists.weak.eph.ready.Items()[ri]
                    ri += 1
                    _ = cp.Forward(v_idx)
                }
                cp.lists.weak.eph.ready.Clear()
                cp.Drain()
                continue
            }
            if indexed >= cp.lists.weak.weak_tables.Len() {
                break
            }
        }
        cp.lists.weak.eph_active = false
        cp.lists.weak.eph.Clear()
    }

    // 2. Process all surviving WeakRefs: clear dead from-space targets, rewrite surviving ones, note YoungSlot/EvacSlots.
    for wr_idx in cp.lists.weak.weak_refs.Items() {
        var cur_wr := wr_idx
        if cp.InFrom(cur_wr) {
            cur_wr = cp.SurvivedInFrom(cur_wr) else {
                continue
            }
        }
        wr_old := !cp.InToSpace(cur_wr) && !cp.InFrom(cur_wr)
        if (is_marking && wr_old && cp.bt.HasMarkBit(cur_wr)) || (in_wk7_wait && (!wr_old || cp.bt.HasMarkBit(cur_wr))) {
            cycle_weak.RecordWeakObject(WeakRefType, cur_wr)
        }
        target := cp.bt.CellLoadValue(cp.c, cur_wr, WeakRefMinBytes, OffWeakRefTarget)
        if !word.IsReference(target) {
            continue
        }
        t_idx := word.RefIndex(target)
        var nt := t_idx
        if cp.InFrom(t_idx) {
            nt = cp.SurvivedInFrom(t_idx) else {
                _ = cp.bt.CellStoreValue(cp.c, cur_wr, WeakRefMinBytes, OffWeakRefTarget, word.Undefined)
                continue
            }
            if nt != t_idx {
                _ = cp.bt.CellStoreValue(cp.c, cur_wr, WeakRefMinBytes, OffWeakRefTarget, WithIndex(target, nt))
            }
        }
        if wr_old {
            if cp.InToSpace(nt) {
                hdr := cp.bt.ReadCell(cp.c, cur_wr, cage.CellHeaderBytes) else {
                    continue
                }
                plan := cp.layouts.Plan(&hdr, cur_wr, OldLimit(&*cp.bt, cur_wr)) else {
                    continue
                }
                cp.lists.young.Push(YoungSlot(cell: cur_wr, bytes: plan.bytes, off_flags: OffWeakRefTarget, target: nt)) else {
                    cp.broken = true
                }
            }
            cp.slots.NoteIfCandidate(&*cp.bt, cur_wr, OffWeakRefTarget, nt)
        }
    }

    // 3. Process all weak backing tables: clear dead entries, compact, rewrite survivors, note YoungSlot/EvacSlots.
    var ti := 0
    for ti < cp.lists.weak.weak_tables.Len() {
        tbl := cp.lists.weak.weak_tables.Items()[ti]
        ti += 1
        var cur_tbl := tbl
        if cp.InFrom(cur_tbl) {
            cur_tbl = cp.SurvivedInFrom(cur_tbl) else {
                continue
            }
        }
        kind := cp.bt.CellLoadAux8(cp.c, cur_tbl, StoreHeaderBytes)
        res := cp.ResolveTableOwner(cur_tbl)
        tbl_old := !cp.InToSpace(cur_tbl) && !cp.InFrom(cur_tbl)
        owner_old := res.current && res.owner != 0 && !cp.InToSpace(res.owner) && !cp.InFrom(res.owner)
        if res.current && res.owner != 0 && ((is_marking && owner_old && cp.bt.HasMarkBit(res.owner)) || (in_wk7_wait && (!owner_old || cp.bt.HasMarkBit(res.owner)))) {
            inst: u16 = if kind == WeakTableKindMap { WeakMapType } else if kind == WeakTableKindSet { WeakSetType } else { FinalizationRegistryType }
            cycle_weak.RecordWeakObject(inst, res.owner)
            cycle_weak.RecordTrackedTable(cur_tbl)
        }
        if !res.current {
            FinishObsoleteNurseryTable(mut *cp, cur_tbl, tbl_old)
            continue
        }
        if kind == WeakTableKindMap || kind == WeakTableKindSet {
            stride: u32 = if kind == WeakTableKindMap { WStrideMap } else { WStrideSet }
            FinishNurseryWeakTable(mut *cp, cur_tbl, stride, tbl_old)
        } else if kind == WeakTableKindFr {
            FinishNurseryFrTable(mut *cp, cur_tbl, res.owner, tbl_old, mut cycle_weak.pending_cleanups)
        }
    }
    cp.Drain()

    // 4. Rewrite any pending_cleanups entries that moved during this nursery collection.
    var kept := 0
    items := cycle_weak.pending_cleanups.ItemsMut()
    for j in 0..items.Len() {
        fr_idx := items[j]
        if cp.InFrom(fr_idx) {
            if nfr := cp.SurvivedInFrom(fr_idx) {
                items[kept] = nfr
                kept += 1
            }
        } else {
            items[kept] = fr_idx
            kept += 1
        }
    }
    cycle_weak.pending_cleanups.Truncate(kept)

    // 5. While an old-space cycle is marking or held in `PhaseWk7Wait`, keep `cycle_weak` & `wk7_pending` synchronized
    // with any nursery weak holders/values relocated into to-space or promoted into old-space.
    if is_marking || in_wk7_wait {
        RewriteCycleWeakList(&*cp, mut cycle_weak.weak_refs, mut cycle_weak.seen_obj)
        RewriteCycleWeakList(&*cp, mut cycle_weak.weak_maps, mut cycle_weak.seen_obj)
        RewriteCycleWeakList(&*cp, mut cycle_weak.weak_sets, mut cycle_weak.seen_obj)
        RewriteCycleWeakList(&*cp, mut cycle_weak.frs, mut cycle_weak.seen_obj)
        RewriteCycleWeakList(&*cp, mut cycle_weak.tracked_list, mut cycle_weak.tracked_tables)
        var wkept := 0
        var wk7_changed := false
        witems := cycle_weak.wk7_pending.ItemsMut()
        for wi in 0..witems.Len() {
            var e := witems[wi]
            orig := e
            if cp.InFrom(e.wm_idx) {
                nw := cp.SurvivedInFrom(e.wm_idx) else {
                    wk7_changed = true
                    continue
                }
                e.wm_idx = nw
            }
            if word.IsReference(e.val) {
                v_idx := word.RefIndex(e.val)
                if cp.InFrom(v_idx) {
                    nv := cp.SurvivedInFrom(v_idx) else {
                        wk7_changed = true
                        continue
                    }
                    e.val = WithIndex(e.val, nv)
                }
            }
            if e.wm_idx != orig.wm_idx || e.val != orig.val || wkept != wi {
                wk7_changed = true
            }
            witems[wkept] = e
            wkept += 1
        }
        cycle_weak.wk7_pending.Truncate(wkept)
        if wk7_changed {
            cycle_weak.RebuildWk7Index()
        }
    }
}

/// Cleans an obsolete grown-away weak table in `rem_cells`/`rem_lines` so walk & CheckRemembered stay sound.
FinishObsoleteNurseryTable(cp: mut Copier, tbl: u32, tbl_old: bool) {
    hdr := cp.bt.ReadCell(cp.c, tbl, StoreHeaderBytes) else {
        return
    }
    if hdr.U32(cage.OffShapeId) != AnyStoreLayout {
        return
    }
    slots := hdr.U32(OffStoreCapacity)
    size := StoreHeaderBytes +% (u64(slots) << 3)
    if size -% 1 >= (u64(OldLimit(&*cp.bt, tbl) -% tbl) << 3) {
        return
    }
    var s: u32 = 0
    for s < slots {
        off := WeakSlotOff(s)
        w := cp.bt.CellLoadValue(cp.c, tbl, size, off)
        if word.IsReference(w) {
            t := word.RefIndex(w)
            var nt := t
            if cp.InFrom(t) {
                if st := cp.SurvivedInFrom(t) {
                    nt = st
                    if nt != t {
                        _ = cp.bt.CellStoreValue(cp.c, tbl, size, off, WithIndex(w, nt))
                    }
                } else {
                    _ = cp.bt.CellStoreValue(cp.c, tbl, size, off, word.Undefined)
                    s = s +% 1
                    continue
                }
            }
            if tbl_old && cp.InToSpace(nt) {
                cp.lists.young.Push(YoungSlot(cell: tbl, bytes: size, off_flags: off, target: nt)) else {
                    cp.broken = true
                }
            }
            if tbl_old {
                cp.slots.NoteIfCandidate(&*cp.bt, tbl, off, nt)
            }
        }
        s = s +% 1
    }
}

FinishNurseryWeakTable(cp: mut Copier, tbl: u32, stride: u32, tbl_old: bool) {
    limit := if tbl_old { OldLimit(&*cp.bt, tbl) } else { (tbl | (trusted.GranulesPerBlock -% 1)) +% 1 }
    td := ReadWeakTableDesc(cp.c, &*cp.bt, tbl, stride, limit) else {
        return
    }
    var used := WeakUsedCount(cp.c, &*cp.bt, &td)
    var live := WeakLiveCount(cp.c, &*cp.bt, &td)
    var cleared: u32 = 0
    meta_off: u32 = if stride == WStrideMap { 2 } else { 1 }
    var ei: u32 = 0
    for ei < used {
        es := WeakEntrySlot(td.ecap, stride, ei)
        ek := LoadWeakSlot(cp.c, &*cp.bt, &td, es)
        if !word.IsUndefined(ek) {
            if word.IsReference(ek) && cp.InFrom(word.RefIndex(ek)) {
                k_idx := word.RefIndex(ek)
                if nk := cp.SurvivedInFrom(k_idx) {
                    if nk != k_idx {
                        _ = StoreWeakSlot(cp.c, &*cp.bt, &td, es, WithIndex(ek, nk))
                    }
                } else {
                    kh := WeakEntryHash(cp.c, &*cp.bt, &td, ei)
                    TombstoneWeakBucket(cp.c, &*cp.bt, &td, ei, kh)
                    _ = StoreWeakSlot(cp.c, &*cp.bt, &td, es, word.Undefined)
                    if stride == WStrideMap {
                        _ = StoreWeakSlot(cp.c, &*cp.bt, &td, es +% 1, word.Undefined)
                    }
                    _ = StoreWeakSlot(cp.c, &*cp.bt, &td, es +% meta_off, word.Undefined)
                    if live > 0 {
                        live = live -% 1
                    }
                    cleared = cleared +% 1
                    ei = ei +% 1
                    continue
                }
            }
            if stride == WStrideMap {
                ev := LoadWeakSlot(cp.c, &*cp.bt, &td, es +% 1)
                if word.IsReference(ev) && cp.InFrom(word.RefIndex(ev)) {
                    v_idx := word.RefIndex(ev)
                    nv := cp.Forward(v_idx)
                    if nv != v_idx {
                        _ = StoreWeakSlot(cp.c, &*cp.bt, &td, es +% 1, WithIndex(ev, nv))
                    }
                }
            }
        }
        ei = ei +% 1
    }
    if cleared > 0 {
        _ = StoreWeakInt32(cp.c, &*cp.bt, &td, WSlotLive, Trunc[i32](u64(live)))
        if live == 0 || live > used || u64(used -% live) *% 2 >= u64(used) {
            used = CompactWeakTableInHalo(cp.c, &*cp.bt, &td, used)
        }
    }
    if !tbl_old {
        return
    }
    var si: u32 = 0
    for si < used {
        es := WeakEntrySlot(td.ecap, stride, si)
        ek := LoadWeakSlot(cp.c, &*cp.bt, &td, es)
        if word.IsReference(ek) {
            k_idx := word.RefIndex(ek)
            if cp.InToSpace(k_idx) {
                cp.lists.young.Push(YoungSlot(cell: tbl, bytes: td.size, off_flags: WeakSlotOff(es), target: k_idx)) else {
                    cp.broken = true
                }
            }
            cp.slots.NoteIfCandidate(&*cp.bt, tbl, WeakSlotOff(es), k_idx)
        }
        if stride == WStrideMap {
            ev := LoadWeakSlot(cp.c, &*cp.bt, &td, es +% 1)
            if word.IsReference(ev) {
                v_idx := word.RefIndex(ev)
                if cp.InToSpace(v_idx) {
                    cp.lists.young.Push(YoungSlot(cell: tbl, bytes: td.size, off_flags: WeakSlotOff(es +% 1), target: v_idx)) else {
                        cp.broken = true
                    }
                }
                cp.slots.NoteIfCandidate(&*cp.bt, tbl, WeakSlotOff(es +% 1), v_idx)
            }
        }
        si = si +% 1
    }
}

FinishNurseryFrTable(cp: mut Copier, tbl: u32, fr_idx: u32, tbl_old: bool, pending_cleanups: mut List[u32]) {
    limit := if tbl_old { OldLimit(&*cp.bt, tbl) } else { (tbl | (trusted.GranulesPerBlock -% 1)) +% 1 }
    td := ReadFrTableDesc(cp.c, &*cp.bt, tbl, limit) else {
        return
    }
    used := FrUsedCount(cp.c, &*cp.bt, &td)
    var newly_pending: u32 = 0
    var i: u32 = 0
    for i < used {
        st := FrStateAt(cp.c, &*cp.bt, &td, i)
        if st != FrStateFree {
            es := FrEntrySlot(i)
            held := LoadFrSlot(cp.c, &*cp.bt, &td, es +% 1)
            if word.IsReference(held) {
                h_idx := word.RefIndex(held)
                var nh := h_idx
                if cp.InFrom(h_idx) {
                    nh = cp.Forward(h_idx)
                    if nh != h_idx {
                        _ = StoreFrSlot(cp.c, &*cp.bt, &td, es +% 1, WithIndex(held, nh))
                    }
                }
                if tbl_old {
                    if cp.InToSpace(nh) {
                        cp.lists.young.Push(YoungSlot(cell: tbl, bytes: td.size, off_flags: WeakSlotOff(es +% 1), target: nh)) else {
                            cp.broken = true
                        }
                    }
                    cp.slots.NoteIfCandidate(&*cp.bt, tbl, WeakSlotOff(es +% 1), nh)
                }
            }
            tok := LoadFrSlot(cp.c, &*cp.bt, &td, es +% 2)
            if word.IsReference(tok) {
                tk_idx := word.RefIndex(tok)
                if cp.InFrom(tk_idx) {
                    if ntk := cp.SurvivedInFrom(tk_idx) {
                        if ntk != tk_idx {
                            _ = StoreFrSlot(cp.c, &*cp.bt, &td, es +% 2, WithIndex(tok, ntk))
                        }
                        if tbl_old {
                            if cp.InToSpace(ntk) {
                                cp.lists.young.Push(YoungSlot(cell: tbl, bytes: td.size, off_flags: WeakSlotOff(es +% 2), target: ntk)) else {
                                    cp.broken = true
                                }
                            }
                            cp.slots.NoteIfCandidate(&*cp.bt, tbl, WeakSlotOff(es +% 2), ntk)
                        }
                    } else {
                        _ = StoreFrSlot(cp.c, &*cp.bt, &td, es +% 2, word.Undefined)
                    }
                } else if tbl_old {
                    if cp.InToSpace(tk_idx) {
                        cp.lists.young.Push(YoungSlot(cell: tbl, bytes: td.size, off_flags: WeakSlotOff(es +% 2), target: tk_idx)) else {
                            cp.broken = true
                        }
                    }
                    cp.slots.NoteIfCandidate(&*cp.bt, tbl, WeakSlotOff(es +% 2), tk_idx)
                }
            }
            if st == FrStateLive {
                target := LoadFrSlot(cp.c, &*cp.bt, &td, es)
                if word.IsReference(target) {
                    t_idx := word.RefIndex(target)
                    if cp.InFrom(t_idx) {
                        if nt := cp.SurvivedInFrom(t_idx) {
                            if nt != t_idx {
                                _ = StoreFrSlot(cp.c, &*cp.bt, &td, es, WithIndex(target, nt))
                            }
                            if tbl_old {
                                if cp.InToSpace(nt) {
                                    cp.lists.young.Push(YoungSlot(cell: tbl, bytes: td.size, off_flags: WeakSlotOff(es), target: nt)) else {
                                        cp.broken = true
                                    }
                                }
                                cp.slots.NoteIfCandidate(&*cp.bt, tbl, WeakSlotOff(es), nt)
                            }
                        } else {
                            _ = StoreFrSlot(cp.c, &*cp.bt, &td, es, word.Undefined)
                            _ = StoreFrSlot(cp.c, &*cp.bt, &td, es +% 3, word.BoxInt32(FrStatePending))
                            newly_pending = newly_pending +% 1
                        }
                    } else if tbl_old {
                        if cp.InToSpace(t_idx) {
                            cp.lists.young.Push(YoungSlot(cell: tbl, bytes: td.size, off_flags: WeakSlotOff(es), target: t_idx)) else {
                                cp.broken = true
                            }
                        }
                        cp.slots.NoteIfCandidate(&*cp.bt, tbl, WeakSlotOff(es), t_idx)
                    }
                }
            }
        }
        i = i +% 1
    }
    if newly_pending > 0 && fr_idx != 0 {
        meta := cp.bt.CellLoadValue(cp.c, fr_idx, FrMinBytes, OffFrMeta)
        cur_pending := meta & FrPendingMask
        sum := cur_pending +% u64(newly_pending)
        new_pending := if sum > FrPendingMask { FrPendingMask } else { sum }
        already_queued := (meta & FrQueuedBit) != 0
        next_meta := (meta & ~FrPendingMask) | new_pending | FrQueuedBit
        _ = cp.bt.CellStoreValue(cp.c, fr_idx, FrMinBytes, OffFrMeta, next_meta)
        if !already_queued {
            pending_cleanups.Push(fr_idx) else {}
        }
    }
}
