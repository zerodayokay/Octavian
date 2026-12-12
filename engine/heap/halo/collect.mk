import barrier
import cage
import cx
import oct_platform.vm
import stack
import trusted
import tuning
import word

// A nursery collection (02-heap.md NU1 to NU4, RT1, BR3, BR6, ML5; 11 CT3.1, CT3.5, CT6.3): a pause of the owning
// agent at one of its safepoints. In order: the CT6.3 check; the open block's tail filled and every nursery block
// condemned; the remembered set gathered (BR3: listed cells, carded stores' dirty lines, dirty blocks' remembered
// cells); then the roots of NU2 forwarded (the VM stack through the one walk, `cx.pending`, the source's handles and
// `Global`s, the trusted remembered list, the remembered cells) and Cheney's loop run to its end; the source's rewrite
// hook; pinned blocks promoted in place; NU4's rebuild of the remembered set and the trusted remembered list; the
// condemned blocks freed; the last survivor block left open for the mutator; NU1's size adapted.
// While the agent's old space is marking (L2-05), the pause first drains the SATB buffers into the marker (BR3), so
// no entry outlives the cell it names, and promoted cells are placed black (OS7, NU6).

/// HV2's `gc-every-alloc`: every allocation collects first (17 7.1; bit 0 of `oct_checking.stress`'s table).
export const StressGcEveryAlloc: u32 = 1 << 0
/// HV1 after every collection: the frame loop's safepoint runs the agent's verifier after each nursery collection it
/// runs (bit 1, `verify-heap`; `octavian`'s `Env.after_collect`).
export const StressVerifyHeap: u32 = 1 << 1
/// HV2's `gc-every-n`: every `tuning.GcEveryNAllocations`th allocation collects first (bit 9).
export const StressGcEveryN: u32 = 1 << 9
/// HV2's `nursery-every-safepoint`: every safepoint runs a nursery collection (bit 10).
export const StressNurseryEverySafepoint: u32 = 1 << 10
/// HV2's `evacuate-all`: in a nursery collection, every survivor is promoted, skipping aging (bit 11).
export const StressEvacuateAll: u32 = 1 << 11

/// The stress bits that make every allocation take the slow path, where they collect.
const StressAllocBits: u32 = StressGcEveryAlloc | StressGcEveryN

/// A collection asked for where none may run: inside the barrier's slow path or another no-collect window (CT6.3).
export error CannotCollect

/// The agent's heap parts a nursery collection reads and writes.
export view struct NurseryParts {
    export c: &cage.Cage
    export tbl: &vm.ReservationTable
    export pool: &trusted.TrustedPool
    export bt: mut trusted.BlockTable
    export chunks: mut ChunkPool
    export old: mut OldAllocator
    export bctx: mut barrier.BarrierContext
    export agent_cx: mut cx.Cx
    export layouts: Layouts
    /// The object-state record whose T13 cursor cache names strings by index; cleared by every collection.
    export state: ?&AgentObjectState
    /// The agent's old-space cycle (OS2, L2-05): its worklist takes the SATB drain at every pause's start (BR3).
    export cycle: mut OldCycle
    /// The agent's large-object allocator, whose unmarked cells the final pause frees (OS8, AL6).
    export large: mut LargeAllocator
}

/// The agent's roots of a nursery collection (NU2) beside the remembered set and `cx.pending`.
export view struct NurseryRoots[S: RootSource] {
    export vs: mut stack.VmStack
    export code_table: &trusted.CodeTable
    export source: mut S
    export trusted_rem: mut TrustedRemembered
}

/// The remembered set as gathered before the copy (BR3, BR6): cells to scan whole, and carded stores' dirty lines as
/// (store, from, to) triples.
view struct RemGather {
    cells: mut List[u32]
    lines: mut List[u64]
    broken: bool
}

impl barrier.RootVisitor for RemGather {
    VisitCell(mut self, cell: u32) {
        self.cells.Push(cell) else {
            self.broken = true
        }
    }

    VisitLines(mut self, store: u32, from: u64, to: u64) {
        self.lines.Push(u64(store)) else {
            self.broken = true
            return
        }
        self.lines.Push(from) else {
            self.broken = true
            return
        }
        self.lines.Push(to) else {
            self.broken = true
        }
    }
}

/// Sets NU1's capacity to `blocks` (held to 8..512) and fixes it (`--nursery=<blocks>`): no adaptation after.
export Nursery.FixCapacity(mut self, blocks: u32) {
    self.capacity = ClampBlocks(blocks)
    self.fixed = true
}

/// The collections this nursery has run.
export Nursery.CollectionCount(&self): u32 {
    return self.collections
}

/// NU1's capacity in blocks.
export Nursery.CapacityBlocks(&self): u32 {
    return self.capacity
}

/// True iff this nursery's block capacity was explicitly fixed (`--nursery` / `nursery_blocks`).
export Nursery.IsFixed(&self): bool {
    return self.fixed
}

ClampBlocks(blocks: u32): u32 {
    if blocks < tuning.NurseryMinBlocks {
        return tuning.NurseryMinBlocks
    }
    if blocks > tuning.NurseryMaxBlocks {
        return tuning.NurseryMaxBlocks
    }
    return blocks
}

/// Runs a nursery collection (NU2 to NU4) with scratch lists in `a`. Fails, having moved nothing, inside a no-collect
/// window (CT6.3) and once the agent's integrity flag is set ( (R5)). A broken VM stack or a failed scratch push
/// leaves from-space allocated and sets the flag, so no later collection runs and the agent ends at its next
/// allocation slow path (BR2 (d)); it is reported in `broken`.
export Nursery.Collect[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S]): CannotCollect!CollectStats {
    return try self.CollectWithDefault(a, mut *p, mut *r, false, none)
}

/// Runs a nursery collection while a Win64 default-entry Helios activation is live on the task stack,
/// walking and rewriting both the VM stack and the live Helios `[rbp - 24]` closure slot.
export Nursery.CollectWithLiveHelios[S: RootSource](
    mut self,
    a: &Arena,
    p: mut NurseryParts,
    r: mut NurseryRoots[S],
    live_helios: &stack.LiveHeliosFrames,
): CannotCollect!CollectStats {
    return try self.CollectWithDefault(a, mut *p, mut *r, false, some(live_helios))
}

/// Runs a nursery collection for H7 Step 3 (`PublishStep3`), relocating nursery cells in `pub_target.listed`
/// straight into `pub_target.pub_alloc` (`PC2` public blocks) with `GcPublic | GcPinned`.
export Nursery.CollectWithPublish[S: RootSource](
    mut self,
    a: &Arena,
    p: mut NurseryParts,
    r: mut NurseryRoots[S],
    promote_all: bool,
    live_helios: ?&stack.LiveHeliosFrames,
    pub_target: mut PublishCopyTarget,
): CannotCollect!CollectStats {
    return try self.CollectWithMode(a, mut *p, mut *r, promote_all, live_helios, mut *pub_target)
}

/// `Collect`, promoting every survivor when `promote_all` (the start pause's collection, NU6).
Nursery.CollectWith[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S], promote_all: bool): CannotCollect!CollectStats {
    return try self.CollectWithDefault(a, mut *p, mut *r, promote_all, none)
}

Nursery.CollectWithDefault[S: RootSource](
    mut self,
    a: &Arena,
    p: mut NurseryParts,
    r: mut NurseryRoots[S],
    promote_all: bool,
    live_helios: ?&stack.LiveHeliosFrames,
): CannotCollect!CollectStats {
    var empty_listed := Map[u32, bool].New(a)
    var dummy_pub := PublicBlockAllocator.New(a, 0)
    defer dummy_pub.Close()
    var dummy_moved := List[MovedPair].New(a)
    defer {
        _ = dummy_moved.Done()
    }
    var no_pub := PublishCopyTarget(active: false, listed: &empty_listed, pub_alloc: mut dummy_pub, moved: mut dummy_moved)
    return try self.CollectWithMode(a, mut *p, mut *r, promote_all, live_helios, mut no_pub)
}

Nursery.CollectWithMode[S: RootSource](
    mut self,
    a: &Arena,
    p: mut NurseryParts,
    r: mut NurseryRoots[S],
    promote_all: bool,
    live_helios: ?&stack.LiveHeliosFrames,
    pub_target: mut PublishCopyTarget,
): CannotCollect!CollectStats {
    if !barrier.MayCollect(&*p.agent_cx) {
        fail CannotCollect
    }
    p.chunks.BeginGcReserve()
    defer p.chunks.EndGcReserve()
    // BR3: the SATB buffers drained before any cell moves (a no-op unless marking).
    SafepointDrain(mut *p)
    if Flagged(&*p.agent_cx) {
        fail CannotCollect
    }
    // Every nursery block's cells parse to its end once the open block's tail has its filler (IM4).
    if self.sampling.enabled {
        bumped := self.FastPathBumped(p.c, &*p.agent_cx)
        self.sampling.has_cursor = false
        if bumped != 0 {
            self.sampling.RecordStep(&*p.agent_cx, bumped, 0, 0, 0)
        }
    }
    self.RestoreLimit(mut *p)
    if !CloseCursorBlock(p.c, mut *p.bt, &*p.agent_cx, self.open) {
        p.agent_cx.flags = p.agent_cx.flags | cx.FlagIntegrity
        fail CannotCollect
    }
    var from := List[u64].New(a)
    defer {
        _ = from.Done()
    }
    if !self.Condemn(&*p.bt, mut from) {
        p.agent_cx.flags = p.agent_cx.flags | cx.FlagIntegrity
        fail CannotCollect
    }
    var rem_cells := List[u32].New(a)
    defer {
        _ = rem_cells.Done()
    }
    var rem_lines := List[u64].New(a)
    defer {
        _ = rem_lines.Done()
    }
    var gather := RemGather(cells: mut rem_cells, lines: mut rem_lines, broken: false)
    _ = p.bctx.ScanRemembered(p.c, &*p.bt, mut gather)
    var broken := gather.broken
    var to_blocks := List[u32].New(a)
    defer {
        _ = to_blocks.Done()
    }
    var gray := List[u32].New(a)
    defer {
        _ = gray.Done()
    }
    var pinned := List[u32].New(a)
    defer {
        _ = pinned.Done()
    }
    var young := List[YoungSlot].New(a)
    defer {
        _ = young.Done()
    }
    var cp_weak := CopierWeak.New(a)
    defer cp_weak.Done()
    lists := CopyLists(to_blocks: mut to_blocks, gray: mut gray, pinned: mut pinned, young: mut young, weak: mut cp_weak)
    out := self.CopyAll(mut *p, mut *r, from.Items(), rem_cells.Items(), rem_lines.Items(), lists, promote_all, live_helios, mut *pub_target)
    if !out.started {
        p.agent_cx.flags = p.agent_cx.flags | cx.FlagIntegrity
        fail CannotCollect
    }
    broken = broken || out.broken
    var stats := out.stats
    stats.from_blocks = Trunc[u32](self.blocks.Len())
    // RT1's rewrite hook reads the forwarding words, so it runs before from-space is freed.
    fw := Forwarding.Of(p.c, &*p.bt)
    r.source.RewriteIndexes(&fw)
    p.cycle.walk_ids.Rewrite(&fw)
    in_wk7_wait := p.cycle.phases.Current() == PhaseWk7Wait
    if !PromotePinned(mut *p.bt, mut *p.old, p.c, self.owner, pinned.Items()) {
        broken = true
    }
    BlackenPinned(mut *p, pinned.Items(), in_wk7_wait)
    Rebuild(mut *p, rem_cells.Items(), rem_lines.Items(), young.Items())
    _ = r.trusted_rem.Rebuild(&*r.source, &*p.bt)
    if broken {
        p.agent_cx.flags = p.agent_cx.flags | cx.FlagIntegrity
    } else {
        self.FreeFromSpace(mut *p)
    }
    if st := p.state {
        st.ClearCursorCache()
    }
    if !self.TakeSurvivorBlocks(mut *p, to_blocks.Items(), out.to_top) {
        p.agent_cx.flags = p.agent_cx.flags | cx.FlagIntegrity
    }
    ClampForStress(mut *p.agent_cx)
    self.last_survived_bytes = stats.survived_bytes
    self.last_survival_per_mille = if stats.from_blocks == 0 {
        0
    } else {
        (stats.survived_bytes *% 1000) / (u64(stats.from_blocks) *% cage.BlockSize)
    }
    self.Adapt(stats.survived_bytes, stats.from_blocks)
    self.collections = self.collections +% 1
    p.agent_cx.collect_due = DueAfterCollection(p.agent_cx.stress)
    return stats
}

/// The copy's outcome: whether pin seeding allowed forwarding to start, its counts, to-space's open cursor,
/// whether an incomplete copy requires keeping from-space (`broken`), and the forwarded `cx.pending`.
struct CopyOut {
    stats: CollectStats
    started: bool
    to_top: u32
    broken: bool
    pending: word.Value
}

/// Builds the from-space bitmap, one bit per block number, from the nursery's blocks; false when a push failed.
Nursery.Condemn(&self, bt: &trusted.BlockTable, from: mut List[u64]): bool {
    words := (Cast[int](bt.CommittedLen()) + 63) >> 6
    from.Resize(words, 0) else {
        return false
    }
    bits := from.ItemsMut()
    for b in self.blocks.Items() {
        w := Cast[int](b >> 6)
        if w < bits.Len() {
            bits[w] = bits[w] | (u64(1) << u64(b & 63))
        }
    }
    return true
}

impl stack.RootVisitor for Copier {
    VmCells(mut self, vs: mut stack.VmStack, lo: u64, hi: u64) {
        var off := lo
        for off < hi {
            w := vs.ReadCell(off)
            nw := self.Word(RootKind.VmStack, w)
            if nw != w {
                vs.WriteCell(off, nw)
            }
            off = off +% stack.VmStackCellBytes
        }
    }
}

impl stack.HeliosRootVisitor for Copier {
    TaggedRoot(mut self, slot: mut word.Value) {
        *slot = self.Word(RootKind.VmStack, *slot)
    }
}

/// NU2 and NU3: forwards every root, then runs Cheney's loop to its end.
Nursery.CopyAll[S: RootSource](
    &self,
    p: mut NurseryParts,
    r: mut NurseryRoots[S],
    from: []u64,
    rem_cells: []u32,
    rem_lines: []u64,
    lists: CopyLists,
    promote_all: bool,
    live_helios: ?&stack.LiveHeliosFrames,
    pub_target: mut PublishCopyTarget,
): CopyOut {
    var cp := Copier(
        c: p.c,
        tbl: p.tbl,
        pool: p.pool,
        bt: mut *p.bt,
        chunks: mut *p.chunks,
        old: mut *p.old,
        agent_cx: &*p.agent_cx,
        layouts: p.layouts,
        slots: mut p.cycle.ev.slots,
        owner: self.owner,
        from: from,
        promote_all: promote_all || (p.agent_cx.stress & StressEvacuateAll) != 0,
        lists: lists,
        to_top: 0,
        to_end: 0,
        scan_block: 0,
        scan_granules: 0,
        gray_at: 0,
        broken: false,
        pending: word.Undefined,
        pub_target: mut *pub_target,
        stats: CollectStats(copied: 0, promoted: 0, pinned: 0, thin_shortcuts: 0, survived_bytes: 0, from_blocks: 0, to_blocks: 0, unsized: 0, traced: 0),
    )
    // Shape prototypes have no nursery root range. Seed their in-place cells before forwarding overwrites headers.
    if !cp.SeedPrototypePins(self.blocks.Items()) {
        return CopyOut(stats: cp.stats, started: false, to_top: 0, broken: true, pending: p.agent_cx.pending)
    }
    if lh := live_helios {
        _ = stack.WalkLiveHeliosRoots(&*p.agent_cx, mut *r.vs, r.code_table, lh, mut cp) else {
            cp.broken = true
        }
    } else {
        _ = ScanVmStack(&*p.agent_cx, mut *r.vs, r.code_table, mut cp) else {
            // A broken stack (L2-15's errors) was not walked to its end: some roots kept their from-space words.
            cp.broken = true
        }
    }
    // `cx.pending` is written back once the copier, which reads `cx`, is done.
    cp.pending = cp.Word(RootKind.Pending, p.agent_cx.pending)
    _ = ScanSource(mut *r.source, ScanScope.Nursery, mut cp)
    _ = r.trusted_rem.Scan(mut *r.source, mut cp)
    for cell in rem_cells {
        _ = cp.ScanCell(cell, OldLimit(&*cp.bt, cell), true)
    }
    var i := 0
    for i + 2 < rem_lines.Len() {
        store := Trunc[u32](rem_lines[i])
        _ = cp.ScanRange(store, OldLimit(&*cp.bt, store), rem_lines[i + 1], rem_lines[i + 2], true)
        i += 3
    }
    cp.Drain()
    is_marking := (p.agent_cx.barrier_state & barrier.BarrierStatePrivateMark) != 0
    in_wk7_wait := p.cycle.phases.Current() == PhaseWk7Wait
    RunNurseryWeakFinish(mut cp, mut p.cycle.weak, is_marking, in_wk7_wait)
    out := CopyOut(stats: cp.stats, started: true, to_top: cp.to_top, broken: cp.broken, pending: cp.pending)
    p.agent_cx.pending = out.pending
    return out
}

/// NU3's in-place promotion: each block holding a pinned survivor becomes old-private (IM2) and is registered in
/// `old.all_blocks` so later sweeps and agent teardown reclaim it, its live cells get start bits (IM4) and `barrier`
/// (O3), and its mark bitmap, which listed them, is cleared. Dead cells are holes for the sweeper (L2-06).
PromotePinned(bt: mut trusted.BlockTable, old: mut OldAllocator, c: &cage.Cage, owner: u32, pinned: []u32): bool {
    var ok := true
    for idx in pinned {
        b := idx >> 12
        if bt.LoadState(b) == trusted.BlockStateNursery {
            _ = AssertHv4BlockTransition(mut *bt, b, trusted.BlockStateOldPrivate, owner, 0, none)
            _ = bt.ClearMarkBitmap(b)
            old.all_blocks.Push(b) else {
                ok = false
            }
        }
        _ = bt.SetStartBit(idx)
        _ = bt.CellFetchOrGc(c, idx, cage.CellHeaderBytes, cage.GcBarrier)
    }
    return ok
}

/// NU4: every remembered cell loses `remembered` and gets `barrier` back (a carded store keeps it, BR6), the list is
/// cleared, then each slot that still names a survivor goes through the barrier's slow path, which re-remembers its
/// cell (or dirties its card line) and records it for an evacuation candidate, as a store would (BR2 (b), (c)).
Rebuild(p: mut NurseryParts, rem_cells: []u32, rem_lines: []u64, young: []YoungSlot) {
    for cell in rem_cells {
        gc := p.bt.CellLoadGc(p.c, cell, cage.CellHeaderBytes)
        _ = p.bt.CellFetchAndGc(p.c, cell, cage.CellHeaderBytes, 0xFF ^ cage.GcRemembered)
        if (gc & cage.GcPublic) == 0 && !p.bctx.HasCards(cell) {
            _ = p.bt.CellFetchOrGc(p.c, cell, cage.CellHeaderBytes, cage.GcBarrier)
        }
    }
    // A carded store was visited by its lines only; it keeps `barrier` (BR6).
    var i := 0
    for i + 2 < rem_lines.Len() {
        _ = p.bt.CellFetchAndGc(p.c, Trunc[u32](rem_lines[i]), cage.CellHeaderBytes, 0xFF ^ cage.GcRemembered)
        i += 3
    }
    p.bctx.ClearRemembered()
    // Promoted and pinned cells are old now with `remembered` clear, so their slots re-remember them the same way.
    for s in young {
        barrier.BarrierSlow(p.c, mut *p.bt, mut *p.bctx, mut *p.agent_cx, s.cell, s.bytes, s.target, s.off_flags)
    }
}

/// Frees every condemned block that is still a nursery block (a pinned one was promoted), keeping it committed for
/// reuse (NU1).
Nursery.FreeFromSpace(&self, p: mut NurseryParts) {
    for b in self.blocks.Items() {
        if p.bt.LoadState(b) == trusted.BlockStateNursery {
            _ = p.chunks.ReleaseBlock(p.c, p.tbl, mut *p.bt, b, false, none)
        }
    }
}

/// The survivor blocks become the nursery's blocks; the last stays open for the mutator at to-space's cursor, so its
/// tail needs no filler (HV1 reads the open block to its cursor). False when a push failed.
Nursery.TakeSurvivorBlocks(mut self, p: mut NurseryParts, to_blocks: []u32, to_top: u32): bool {
    self.blocks.Clear()
    for b in to_blocks {
        self.blocks.Push(b) else {
            return false
        }
    }
    if to_blocks.Len() == 0 {
        self.open = 0
        p.agent_cx.alloc_top = 0
        p.agent_cx.alloc_limit = 0
        self.sampling.has_cursor = false
        return true
    }
    self.open = to_blocks[to_blocks.Len() - 1]
    base := p.c.ObjBase()
    start := base +% (u64(self.open) *% cage.BlockSize)
    used := to_top -% (self.open *% trusted.GranulesPerBlock)
    if used > trusted.GranulesPerBlock {
        return false
    }
    p.agent_cx.cage_base = base
    p.agent_cx.alloc_top = Trunc[uint](start +% (u64(used) << 3))
    p.agent_cx.alloc_limit = Trunc[uint](start +% cage.BlockSize)
    self.SyncSampleCursor(p.c, mut *p.agent_cx)
    return true
}

/// Adaptive churn-growth ceiling (8 MiB): rapid low-survival allocation grows cleanly up to 256 blocks
/// while measured nursery pauses stay comfortably under the 1 ms target (`<= NurseryGrowHeadroomNs`).
const NurseryChurnMaxBlocks: u32 = 256

/// NU1's adaptation, by survival and pause headroom: doubles a nursery whose survivors passed 10% of its bytes,
/// grows up to 128 blocks (4 MiB) under rapid low-survival churn when pauses remain <= 0.5 ms, and halves an
/// oversized nursery whose survivors stayed under 1% (within 8..512 blocks); a fixed size stays.
Nursery.Adapt(mut self, survived: u64, from_blocks: u32) {
    if self.fixed || from_blocks == 0 {
        return
    }
    bytes := u64(from_blocks) *% cage.BlockSize
    per_mille := (survived *% 1000) / bytes
    fast_pause := self.pause_count >= 2 && self.ema_pause_ns <= NurseryGrowHeadroomNs && self.last_pause_ns <= NurseryGrowHeadroomNs
    if per_mille > tuning.NurseryGrowSurvivalPerMille {
        self.capacity = ClampBlocks(self.capacity *% 2)
    } else if self.capacity < tuning.NurseryDefaultBlocks {
        self.capacity = ClampBlocks(self.capacity *% 2)
    } else if fast_pause && self.capacity < NurseryChurnMaxBlocks {
        grown := ClampBlocks(self.capacity *% 2)
        self.capacity = if grown > NurseryChurnMaxBlocks { NurseryChurnMaxBlocks } else { grown }
    } else if per_mille < tuning.NurseryShrinkSurvivalPerMille && self.capacity > tuning.NurseryDefaultBlocks && !(fast_pause && self.capacity <= NurseryChurnMaxBlocks) {
        self.capacity = ClampBlocks(self.capacity >> 1)
    }
}

/// AL1 to AL3 for an agent that can collect: the bump, and on its slow path a fresh block while the nursery is under
/// its capacity, else a nursery collection first (NU1). HV2's `gc-every-alloc` and `gc-every-n` keep `alloc_limit` at
/// the cursor so every allocation takes the slow path, which collects (every allocation, or every Nth), and the fast
/// path stays a bump and a compare. A collection that cannot run here (CT6.3) takes a fresh block instead.
export Nursery.Alloc[S: RootSource](
    mut self,
    a: &Arena,
    p: mut NurseryParts,
    r: mut NurseryRoots[S],
    size_bytes: u64,
    shape_id: u32,
    aux8: u8,
    gc: u8,
): AllocError!u32 {
    if size_bytes < cage.CellHeaderBytes || (size_bytes & 7) != 0 || size_bytes > MediumMaxBytes {
        fail InvalidSize
    }
    gc_bits := gc | barrier.BarrierBitsAtAlloc(p.agent_cx.stress)
    if idx := BumpCheckedBounded(mut *p.agent_cx, size_bytes, p.c.ObjUsableSize()) {
        if !self.InitPlacement(p.c, &*p.bt, idx, size_bytes, shape_id, aux8, gc_bits, 0) {
            fail OutOfMemory
        }
        return idx
    }
    return try self.AllocSlow(a, mut *p, mut *r, size_bytes, shape_id, aux8, gc_bits)
}

/// AL3's slow path of `Alloc`. A flagged agent's fails ( (R5)): its heap is not collected again, and the agent
/// ends at this allocation.
Nursery.AllocSlow[S: RootSource](
    mut self,
    a: &Arena,
    p: mut NurseryParts,
    r: mut NurseryRoots[S],
    size_bytes: u64,
    shape_id: u32,
    aux8: u8,
    gc_bits: u8,
): AllocError!u32 {
    if Flagged(&*p.agent_cx) {
        fail OutOfMemory
    }
    bumped := self.FastPathBumped(p.c, &*p.agent_cx)
    self.sampling.has_cursor = false
    stress := p.agent_cx.stress & StressAllocBits
    self.RestoreLimit(mut *p)
    if stress != 0 && self.StressDue(stress) {
        _ = self.Collect(a, mut *p, mut *r) else {}
        // The collection clamped the limit again; this allocation bumps within the open block.
        self.RestoreLimit(mut *p)
    }
    // The old space's duties at the slow path: OS1's trigger, marking assists, on-demand sweeping (L2-05, L2-06).
    if self.DriveOldSpace(a, mut *p, mut *r) {
        self.RestoreLimit(mut *p)
    }
    var idx := BumpCheckedBounded(mut *p.agent_cx, size_bytes, p.c.ObjUsableSize())
    if idx.IsNone() {
        if Trunc[u32](self.blocks.Len()) >= self.capacity {
            _ = self.Collect(a, mut *p, mut *r) else {}
            self.RestoreLimit(mut *p)
            idx = BumpCheckedBounded(mut *p.agent_cx, size_bytes, p.c.ObjUsableSize())
        }
    }
    if idx.IsNone() {
        self.Refill(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, mut *p.agent_cx, none) else err {
            self.RecoverSampleCursor(p.c, mut *p.agent_cx, bumped)
            ClampForStress(mut *p.agent_cx)
            fail err
        }
        idx = BumpCheckedBounded(mut *p.agent_cx, size_bytes, p.c.ObjUsableSize())
    }
    got := idx else {
        self.RecoverSampleCursor(p.c, mut *p.agent_cx, bumped)
        ClampForStress(mut *p.agent_cx)
        fail OutOfMemory
    }
    if !self.InitPlacement(p.c, &*p.bt, got, size_bytes, shape_id, aux8, gc_bits, 0) {
        self.FinishSlowPathSample(p.c, mut *p.agent_cx, bumped, size_bytes, shape_id, 0)
        ClampForStress(mut *p.agent_cx)
        fail OutOfMemory
    }
    self.FinishSlowPathSample(p.c, mut *p.agent_cx, bumped, size_bytes, shape_id, got)
    ClampForStress(mut *p.agent_cx)
    return got
}

/// True once the agent's integrity flag is set (HV4, BR2 (d)): its heap failed a check.
export Flagged(agent_cx: &cx.Cx): bool {
    return (agent_cx.flags & cx.FlagIntegrity) != 0
}

/// Under `gc-every-alloc` or `gc-every-n`, holds `alloc_limit` at the cursor so the next allocation takes the slow
/// path again; after every allocation slow path and every collection, however it was entered.
ClampForStress(agent_cx: mut cx.Cx) {
    if (agent_cx.stress & StressAllocBits) != 0 {
        agent_cx.alloc_limit = agent_cx.alloc_top
    }
}

/// True when the stress bits ask for a collection at this allocation: every one, or every Nth.
Nursery.StressDue(mut self, stress: u32): bool {
    if (stress & StressGcEveryAlloc) != 0 {
        return true
    }
    self.since_forced = self.since_forced +% 1
    if self.since_forced >= tuning.GcEveryNAllocations {
        self.since_forced = 0
        return true
    }
    return false
}

/// Puts `alloc_limit` back at the open block's end after a stress mode held it at the cursor.
Nursery.RestoreLimit(&self, p: mut NurseryParts) {
    self.RestoreCursorLimit(p.c, mut *p.agent_cx)
}

/// `RestoreLimit` over the cage and the agent's context alone (the request path's view).
Nursery.RestoreCursorLimit(&self, c: &cage.Cage, agent_cx: mut cx.Cx) {
    if self.open != 0 {
        agent_cx.alloc_limit = Trunc[uint](c.ObjBase() +% ((u64(self.open) +% 1) *% cage.BlockSize))
    }
}

/// HV2's `nursery-every-safepoint`: a safepoint of a stressed agent runs a nursery collection (17 7.1). Returns
/// whether one ran.
export Nursery.Safepoint[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S]): bool {
    if (p.agent_cx.stress & StressNurseryEverySafepoint) == 0 {
        // BR3: the SATB drain runs at the agent's safepoints while it marks.
        SafepointDrain(mut *p)
        return false
    }
    _ = self.Collect(a, mut *p, mut *r) else {
        return false
    }
    // The stress mode's collection stands in for the slow path's, so it carries the slow path's old-space duties
    // (OS13 rule 1's assist, the final pause, the on-demand sweep, OS1's trigger) too.
    _ = self.DriveOldSpace(a, mut *p, mut *r)
    return true
}
