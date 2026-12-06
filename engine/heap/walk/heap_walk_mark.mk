// Why: `HeapWalk` must trace live roots, strong cells, and `WeakMap` ephemerons read-only without mutating JS cells or allocating in the walked heap.
// What: module-private `WalkRootCollector`, `WalkMarkState`, `WalkEphemeronIndex`, and `DrainWalkMark`.
// How: uses arena-backed visited maps and queues, validates targets against block/nursery bounds, and switches from linear ephemeron rounds to a key-indexed wait table after 4 rounds.

import cage
import halo
import stack
import trusted
import word

const WalkMaxLinearEphemeronRounds: int = 4

struct RootEdgeRec {
    target_idx: u32
}

struct FrameGroup {
    id: u64
    frame_index: u32
    start: int
    len: int
}

/// Collects VM-stack and root-source references without mutating any word (HW3).
view struct WalkRootCollector {
    c: &cage.Cage
    bt: &trusted.BlockTable
    shapes: &trusted.ShapeTable
    types: &trusted.InstanceTypeTable
    nursery: &NurseryIndex
    open_top: u32
    open_block: u32
    include_public: bool
    seen: mut Map[u32, bool]
    queue: mut List[u32]
    order: mut List[u32]
    root_targets: mut List[RootEdgeRec]
    frames: mut List[FrameGroup]
    // Non-VM root groups: Handles, Globals, Pending, Realm, Trusted, MarkingOnly.
    gl_handles: mut List[u32]
    gl_globals: mut List[u32]
    gl_pending: mut List[u32]
    gl_realm: mut List[u32]
    gl_trusted: mut List[u32]
    gl_marking: mut List[u32]
    unsized: u32
    oom: bool
}

WalkRootCollector.MarkTarget(mut self, idx: u32): bool {
    if self.seen.Has(&idx) {
        return true
    }
    cls := ClassifyWalkTarget(self.c, self.bt, self.shapes, self.types, self.nursery, self.open_top, self.open_block, self.include_public, idx)
    if cls == WalkTarget.ExcludedPublic {
        return false
    }
    if cls != WalkTarget.Walkable {
        self.unsized = self.unsized +% 1
        return false
    }
    self.seen.Set(idx, true) else {
        self.oom = true
        return false
    }
    self.queue.Push(idx) else {
        self.oom = true
        return false
    }
    self.order.Push(idx) else {
        self.oom = true
        return false
    }
    return true
}

impl stack.RootVisitor for WalkRootCollector {
    VmCells(mut self, vs: mut stack.VmStack, lo: u64, hi: u64) {
        fidx := Trunc[u32](Cast[u64](self.frames.Len()))
        fid := RootIdFrameBase +% (u64(fidx) *% 2)
        start := self.root_targets.Len()
        var off := lo
        for off < hi {
            w := vs.ReadCell(off)
            if word.IsReference(w) {
                idx := word.RefIndex(w)
                if self.MarkTarget(idx) {
                    self.root_targets.Push(RootEdgeRec(target_idx: idx)) else {
                        self.oom = true
                    }
                }
            }
            off = off +% stack.VmStackCellBytes
        }
        len := self.root_targets.Len() - start
        self.frames.Push(FrameGroup(id: fid, frame_index: fidx, start: start, len: len)) else {
            self.oom = true
        }
    }
}

impl halo.RootWords for WalkRootCollector {
    Word(mut self, kind: halo.RootKind, w: word.Value): word.Value {
        if word.IsReference(w) {
            idx := word.RefIndex(w)
            if self.MarkTarget(idx) {
                if kind == halo.RootKind.Handles {
                    self.gl_handles.Push(idx) else {
                        self.oom = true
                    }
                } else if kind == halo.RootKind.Globals {
                    self.gl_globals.Push(idx) else {
                        self.oom = true
                    }
                } else if kind == halo.RootKind.Pending {
                    self.gl_pending.Push(idx) else {
                        self.oom = true
                    }
                } else if kind == halo.RootKind.Realm {
                    self.gl_realm.Push(idx) else {
                        self.oom = true
                    }
                } else if kind == halo.RootKind.Trusted {
                    self.gl_trusted.Push(idx) else {
                        self.oom = true
                    }
                } else if kind == halo.RootKind.MarkingOnly {
                    self.gl_marking.Push(idx) else {
                        self.oom = true
                    }
                }
            }
        }
        // HW3: Always return `w` unchanged so callers never write back.
        return w
    }
}

/// Target classification for a candidate cage index under `include_public`.
enum WalkTarget {
    Walkable
    ExcludedPublic
    Invalid
}

ClassifyWalkTarget(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    shapes: &trusted.ShapeTable,
    types: &trusted.InstanceTypeTable,
    nursery: &NurseryIndex,
    open_top: u32,
    open_block: u32,
    include_public: bool,
    idx: u32,
): WalkTarget {
    if !OutsideNullRegion(idx) {
        return WalkTarget.Invalid
    }
    b := idx >> 12
    if b >= bt.CommittedLen() {
        return WalkTarget.Invalid
    }
    sf := bt.LoadStateFlags(b)
    if !trusted.IsValidBlockState(sf.state) || sf.state == trusted.BlockStateFree {
        return WalkTarget.Invalid
    }
    if sf.state == trusted.BlockStateNursery {
        if !nursery.IsStart(idx) {
            return WalkTarget.Invalid
        }
    } else {
        if (sf.flags & trusted.BlockFlagLarge) != 0 && bt.LoadLargeRun(idx) == 0 {
            return WalkTarget.Invalid
        }
        if !bt.HasStartBit(idx) {
            return WalkTarget.Invalid
        }
    }
    hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) else {
        return WalkTarget.Invalid
    }
    gc := hdr.U8(cage.OffGc)
    if (gc & cage.GcForwarded) != 0 {
        return WalkTarget.Invalid
    }
    if hdr.U32(cage.OffShapeId) == trusted.InvalidShapeId {
        return WalkTarget.Invalid
    }
    limit := WalkCellLimitFromState(bt, sf.state, sf.flags, idx, open_top, open_block)
    if limit <= idx {
        return WalkTarget.Invalid
    }
    layouts := halo.Layouts(shapes: shapes, types: types)
    plan := layouts.Plan(&hdr, idx, limit) else {
        return WalkTarget.Invalid
    }
    if plan.filler {
        return WalkTarget.Invalid
    }
    if !include_public && (sf.state == trusted.BlockStatePublic || sf.state == trusted.BlockStateImage || (sf.state == trusted.BlockStateMixed && (gc & cage.GcPublic) != 0)) {
        return WalkTarget.ExcludedPublic
    }
    return WalkTarget.Walkable
}

/// Validates a large-object page run and returns its exclusive end granule, or 0 on corrupt spans (G1).
ValidatedLargeLimit(bt: &trusted.BlockTable, state: u8, idx: u32): u32 {
    if (idx & (trusted.GranulesPerPage -% 1)) != 0 {
        return 0
    }
    b := idx >> 12
    committed := bt.CommittedLen()
    if b >= committed {
        return 0
    }
    run := bt.LoadLargeRun(idx)
    if run == 0 {
        return 0
    }
    end_g64 := u64(idx) +% (u64(run) *% u64(trusted.GranulesPerPage))
    committed_g64 := u64(committed) *% u64(trusted.GranulesPerBlock)
    if end_g64 == 0 || end_g64 > committed_g64 {
        return 0
    }
    last_b := Trunc[u32]((end_g64 -% 1) >> 12)
    var cur_b := b
    for cur_b <= last_b {
        csf := bt.LoadStateFlags(cur_b)
        if csf.state != state || (csf.flags & trusted.BlockFlagLarge) == 0 {
            return 0
        }
        cur_b = cur_b +% 1
    }
    return Trunc[u32](end_g64)
}

/// Exclusive granule limit for a cell at `idx` using preloaded block `state` and `flags`.
WalkCellLimitFromState(bt: &trusted.BlockTable, state: u8, flags: u8, idx: u32, open_top: u32, open_block: u32): u32 {
    b := idx >> 12
    if b >= bt.CommittedLen() || !trusted.IsValidBlockState(state) || state == trusted.BlockStateFree {
        return 0
    }
    if state == trusted.BlockStateNursery {
        base := b *% trusted.GranulesPerBlock
        if b == open_block {
            if open_top -% base <= trusted.GranulesPerBlock {
                return open_top
            }
            if open_top < base {
                return base
            }
        }
        return base +% trusted.GranulesPerBlock
    }
    if (flags & trusted.BlockFlagLarge) != 0 {
        return ValidatedLargeLimit(bt, state, idx)
    }
    return (b +% 1) *% trusted.GranulesPerBlock
}

/// Exclusive granule limit for a cell at `idx` in block `idx >> 12`.
WalkCellLimit(bt: &trusted.BlockTable, idx: u32, open_top: u32, open_block: u32): u32 {
    if !OutsideNullRegion(idx) {
        return 0
    }
    b := idx >> 12
    if b >= bt.CommittedLen() {
        return 0
    }
    sf := bt.LoadStateFlags(b)
    return WalkCellLimitFromState(bt, sf.state, sf.flags, idx, open_top, open_block)
}

/// Edge in `WalkEphemeronIndex` linking a waiting key to a deferred value cell.
struct WalkEphEdge {
    val_idx: u32
    next: int
}

/// Key-indexed waiting table for O(N + E) ephemeron convergence after 4 linear rounds (HW1 / WK2).
linear view struct WalkEphemeronIndex {
    head: Map[u32, int]
    edges: List[WalkEphEdge]
    ready: List[u32]
    active: bool
}

WalkEphemeronIndex.New(a: &Arena): WalkEphemeronIndex from a {
    return WalkEphemeronIndex(
        head: Map[u32, int].New(a),
        edges: List[WalkEphEdge].New(a),
        ready: List[u32].New(a),
        active: false,
    )
}

WalkEphemeronIndex.AddEdge(mut self, key_idx: u32, val_idx: u32): bool {
    prev := if p := self.head.Get(&key_idx) { *p } else { -1 }
    edge_idx := self.edges.Len()
    self.edges.Push(WalkEphEdge(val_idx: val_idx, next: prev)) else {
        return false
    }
    self.head.Set(key_idx, edge_idx) else {
        return false
    }
    return true
}

WalkEphemeronIndex.OnKeyLive(mut self, key_idx: u32): bool {
    var cur := if p := self.head.Get(&key_idx) { *p } else { -1 }
    if cur < 0 {
        return true
    }
    self.head.Set(key_idx, -1) else {
        return false
    }
    for cur >= 0 {
        e := self.edges.Items()[cur]
        self.ready.Push(e.val_idx) else {
            return false
        }
        cur = e.next
    }
    return true
}

WalkEphemeronIndex.Close(self) {
    WalkEphemeronIndex(head, edges, ready, active) := self
    _ = head
    _ = active
    _ = edges.Done()
    _ = ready.Done()
}

/// Marking-phase field tracer using `halo.TraceCellWith` without mutating any heap state (HW1, HW3).
view struct WalkMarkState {
    c: &cage.Cage
    bt: &trusted.BlockTable
    shapes: &trusted.ShapeTable
    types: &trusted.InstanceTypeTable
    nursery: &NurseryIndex
    open_top: u32
    open_block: u32
    include_public: bool
    seen: mut Map[u32, bool]
    queue: mut List[u32]
    order: mut List[u32]
    weak_maps: mut List[u32]
    weak_refs: mut List[u32]
    weak_sets: mut List[u32]
    frs: mut List[u32]
    eph: mut WalkEphemeronIndex
    unsized: u32
    oom: bool
}

WalkMarkState.MarkStrong(mut self, idx: u32) {
    if self.seen.Has(&idx) {
        return
    }
    cls := ClassifyWalkTarget(self.c, self.bt, self.shapes, self.types, self.nursery, self.open_top, self.open_block, self.include_public, idx)
    if cls == WalkTarget.ExcludedPublic {
        return
    }
    if cls != WalkTarget.Walkable {
        self.unsized = self.unsized +% 1
        return
    }
    self.seen.Set(idx, true) else {
        self.oom = true
        return
    }
    self.queue.Push(idx) else {
        self.oom = true
        return
    }
    self.order.Push(idx) else {
        self.oom = true
        return
    }
    if self.eph.active {
        if !self.eph.OnKeyLive(idx) {
            self.oom = true
        }
    }
}

WalkMarkState.MarkTableOnly(mut self, tbl: u32) {
    if self.seen.Has(&tbl) {
        return
    }
    cls := ClassifyWalkTarget(self.c, self.bt, self.shapes, self.types, self.nursery, self.open_top, self.open_block, self.include_public, tbl)
    if cls == WalkTarget.ExcludedPublic {
        return
    }
    if cls != WalkTarget.Walkable {
        self.unsized = self.unsized +% 1
        return
    }
    self.seen.Set(tbl, true) else {
        self.oom = true
        return
    }
    self.order.Push(tbl) else {
        self.oom = true
        return
    }
}

WalkMarkState.MarkFrHeld(mut self, tbl: u32) {
    limit := WalkCellLimit(self.bt, tbl, self.open_top, self.open_block)
    td := halo.ReadFrTableDesc(self.c, self.bt, tbl, limit) else {
        return
    }
    used := halo.FrUsedCount(self.c, self.bt, &td)
    var i: u32 = 0
    for i < used {
        if halo.FrStateAt(self.c, self.bt, &td, i) != halo.FrStateFree {
            w := halo.LoadFrSlot(self.c, self.bt, &td, halo.FrEntrySlot(i) +% 1)
            if word.IsReference(w) {
                self.MarkStrong(word.RefIndex(w))
            }
        }
        i = i +% 1
    }
}

view struct WalkMarkTracer {
    ms: mut WalkMarkState
    cell: &trusted.CellReader
}

impl halo.CellTracer for WalkMarkTracer {
    StrongRange(mut self, plan: &halo.CellPlan, from: u64, to: u64) {
        var fv := WalkMarkFieldVisitor(ms: mut *self.ms, cell: self.cell)
        plan.Fields(from, to, mut fv)
    }

    WeakRefCell(mut self, idx: u32) {
        self.ms.weak_refs.Push(idx) else {
            self.ms.oom = true
        }
    }

    WeakCollectionCell(mut self, inst: u16, idx: u32, tbl: u32, is_fr: bool) {
        if inst == halo.WeakMapType {
            self.ms.weak_maps.Push(idx) else {
                self.ms.oom = true
            }
        } else if inst == halo.WeakSetType {
            self.ms.weak_sets.Push(idx) else {
                self.ms.oom = true
            }
        } else if inst == halo.FinalizationRegistryType {
            self.ms.frs.Push(idx) else {
                self.ms.oom = true
            }
        }
        if tbl != 0 {
            self.ms.MarkTableOnly(tbl)
            if is_fr {
                self.ms.MarkFrHeld(tbl)
            }
        }
    }

    WeakTableCell(mut self, idx: u32, kind: u8) {
        if kind == halo.WeakTableKindFr {
            self.ms.MarkFrHeld(idx)
        }
    }
}

view struct WalkMarkFieldVisitor {
    ms: mut WalkMarkState
    cell: &trusted.CellReader
}

impl halo.FieldVisitor for WalkMarkFieldVisitor {
    ValueField(mut self, off: u64) {
        w := self.cell.Value(off)
        if word.IsReference(w) {
            self.ms.MarkStrong(word.RefIndex(w))
        }
    }

    Ref32Field(mut self, off: u64) {
        t := self.cell.U32(off)
        if t != 0 {
            self.ms.MarkStrong(t)
        }
    }
}

DrainWalkQueue(ms: mut WalkMarkState, layouts: halo.Layouts, q_at: mut int) {
    for *q_at < ms.queue.Len() {
        idx := ms.queue.Items()[*q_at]
        *q_at += 1
        limit := WalkCellLimit(ms.bt, idx, ms.open_top, ms.open_block)
        hdr := ms.bt.ReadCell(ms.c, idx, cage.CellHeaderBytes) else {
            ms.unsized = ms.unsized +% 1
            continue
        }
        plan := layouts.Plan(&hdr, idx, limit) else {
            ms.unsized = ms.unsized +% 1
            continue
        }
        cell := hdr.Resize(plan.bytes) else {
            ms.unsized = ms.unsized +% 1
            continue
        }
        var tr := WalkMarkTracer(ms: mut *ms, cell: &cell)
        halo.TraceCellWith(&plan, &hdr, &cell, idx, mut tr)
        if ms.oom {
            return
        }
    }
}

IsWalkWeakKeyLive(ms: &WalkMarkState, ek_idx: u32): bool {
    if ms.seen.Has(&ek_idx) {
        return true
    }
    if !ms.include_public {
        return ClassifyWalkTarget(ms.c, ms.bt, ms.shapes, ms.types, ms.nursery, ms.open_top, ms.open_block, false, ek_idx) == WalkTarget.ExcludedPublic
    }
    return false
}

/// Drains strong queue and iterates WeakMap ephemeron fixed point in O(N + E) (WK2, HW1).
/// Uses up to 4 fast linear rounds, then switches to `WalkEphemeronIndex` so deep ephemeron chains stay O(N + E).
DrainWalkMark(ms: mut WalkMarkState) {
    layouts := halo.Layouts(shapes: ms.shapes, types: ms.types)
    var q_at := 0
    var round := 0
    var need_index := false

    for round < WalkMaxLinearEphemeronRounds {
        DrainWalkQueue(mut *ms, layouts, mut q_at)
        if ms.oom {
            return
        }
        before := ms.queue.Len()
        wm_len := ms.weak_maps.Len()
        var wmi := 0
        for wmi < wm_len {
            wm_idx := ms.weak_maps.Items()[wmi]
            wmi += 1
            hdr := ms.bt.ReadCell(ms.c, wm_idx, cage.ObjectHeaderBytes) else {
                continue
            }
            tbl := hdr.U32(cage.OffElements)
            if tbl == 0 {
                continue
            }
            tbl_limit := WalkCellLimit(ms.bt, tbl, ms.open_top, ms.open_block)
            td := halo.ReadWeakTableDesc(ms.c, ms.bt, tbl, halo.WStrideMap, tbl_limit) else {
                continue
            }
            used := halo.WeakUsedCount(ms.c, ms.bt, &td)
            var ei: u32 = 0
            for ei < used {
                es := halo.WeakEntrySlot(td.ecap, halo.WStrideMap, ei)
                ek := halo.LoadWeakSlot(ms.c, ms.bt, &td, es)
                if word.IsReference(ek) && IsWalkWeakKeyLive(&*ms, word.RefIndex(ek)) {
                    ev := halo.LoadWeakSlot(ms.c, ms.bt, &td, es +% 1)
                    if word.IsReference(ev) {
                        ms.MarkStrong(word.RefIndex(ev))
                    }
                }
                ei = ei +% 1
            }
        }
        if ms.oom || ms.queue.Len() == before {
            return
        }
        round += 1
        if round == WalkMaxLinearEphemeronRounds {
            need_index = true
        }
    }

    if !need_index {
        return
    }
    ms.eph.active = true
    var indexed := 0
    for {
        DrainWalkQueue(mut *ms, layouts, mut q_at)
        if ms.oom {
            ms.eph.active = false
            return
        }
        for indexed < ms.weak_maps.Len() {
            wm_idx := ms.weak_maps.Items()[indexed]
            indexed += 1
            hdr := ms.bt.ReadCell(ms.c, wm_idx, cage.ObjectHeaderBytes) else {
                continue
            }
            tbl := hdr.U32(cage.OffElements)
            if tbl == 0 {
                continue
            }
            tbl_limit := WalkCellLimit(ms.bt, tbl, ms.open_top, ms.open_block)
            td := halo.ReadWeakTableDesc(ms.c, ms.bt, tbl, halo.WStrideMap, tbl_limit) else {
                continue
            }
            used := halo.WeakUsedCount(ms.c, ms.bt, &td)
            var ei: u32 = 0
            for ei < used {
                es := halo.WeakEntrySlot(td.ecap, halo.WStrideMap, ei)
                ek := halo.LoadWeakSlot(ms.c, ms.bt, &td, es)
                ev := halo.LoadWeakSlot(ms.c, ms.bt, &td, es +% 1)
                if word.IsReference(ek) && word.IsReference(ev) {
                    ev_idx := word.RefIndex(ev)
                    if !ms.seen.Has(&ev_idx) {
                        ek_idx := word.RefIndex(ek)
                        if IsWalkWeakKeyLive(&*ms, ek_idx) {
                            ms.MarkStrong(ev_idx)
                        } else if !ms.eph.AddEdge(ek_idx, ev_idx) {
                            ms.oom = true
                            ms.eph.active = false
                            return
                        }
                    }
                }
                ei = ei +% 1
            }
        }
        if ms.eph.ready.Len() > 0 {
            var ri := 0
            for ri < ms.eph.ready.Len() {
                v_idx := ms.eph.ready.Items()[ri]
                ri += 1
                ms.MarkStrong(v_idx)
            }
            ms.eph.ready.Clear()
            continue
        }
        if q_at >= ms.queue.Len() && indexed >= ms.weak_maps.Len() {
            break
        }
    }
    ms.eph.active = false
}
