import cage
import cx
import oct_platform.vm
import roots
import trusted
import tuning

/// L2-23 / NU1 target p99 nursery collection pause budget (1 ms).
export const NurseryTargetPauseNs: u64 = 1_000_000
/// L2-23 / NU1 pause headroom below which a pause-shrunk nursery may step back up (0.5 ms).
export const NurseryGrowHeadroomNs: u64 = 500_000
/// / NU1: live survival floor (256 KiB) above which nursery pause duration is driven by copying live cells
/// rather than nursery block count, so `AdaptForPause` must not shrink capacity.
export const NurserySurvivalGuardBytes: u64 = 256 * 1024
/// / NU1: survival ratio floor (5%, 50 per-mille) above which shrinking multiplies GC frequency and
/// oscillates against `Nursery.Adapt`'s 10% growth threshold without reducing pause duration.
export const NurserySurvivalGuardPerMille: u64 = 50
const NurseryPauseWindow: int = 16

/// The agent's nursery (02-heap.md NU1, AL1 to AL3, IM2): a list of 32 KiB blocks that the `ChunkPool` hands out in
/// state nursery, so each one has a block descriptor naming the agent and HV1's walk reaches every nursery cell
/// (review Q-G). Allocation bumps `Cx.alloc_top` to `Cx.alloc_limit` in the open block; a cell that does not fit in
/// its rest takes a fresh block, and the old block's tail gets a filler so it stays parseable to its end (AL2, IM4).
/// `AllocCell` alone only adds blocks; `Alloc` (collect.mk) collects when the nursery holds its capacity (NU1, AL3);
/// `Request` (request.mk), the slow path of allocations reached from Mk code, only asks the frame loop to .
export linear view struct Nursery {
    owner: u32
    open: u32
    blocks: List[u32]
    /// NU1: the blocks the nursery may hold before `Alloc` collects.
    capacity: u32
    /// NU1: a size the shell fixed (`--nursery=<blocks>`), which the adaptation leaves alone.
    fixed: bool
    /// HV2's `gc-every-n`: allocations since the last forced collection.
    since_forced: u32
    /// Collections run, which a stressed run reports so that a pass is known to have collected.
    collections: u32
    /// : the agent's frame loop collects this nursery (`Attach`); before, `Request` never asks it to.
    attached: bool
    /// OS13: logical bytes of successful mutator placements into the nursery.
    n_allocated: u64
    /// HW4: allocation sampler active state (zero overhead when disabled).
    sampling: AllocSampler
    /// L2-23 / NU1: recent nursery pause durations (ns) for p99-bounded adaptive sizing.
    pause_samples: [16]u64
    pause_pos: u32
    pause_count: u32
    last_pause_ns: u64
    ema_pause_ns: u64
    pause_shrinks: u32
    /// Last nursery collection survival metrics fed into `AdaptForPause`.
    last_survived_bytes: u64
    last_survival_per_mille: u64
}

/// A nursery for the agent whose nonzero slot id is `owner` (IM2), with no block yet: the first allocation takes one.
/// It starts at NU1's small size.
export Nursery.New(a: &Arena, owner: u32): Nursery from a {
    return Nursery(
        owner: owner,
        open: 0,
        blocks: List[u32].New(a),
        capacity: tuning.NurseryStartBlocks,
        fixed: false,
        since_forced: 0,
        collections: 0,
        attached: false,
        n_allocated: 0,
        sampling: DisabledSampler(),
        pause_samples: [0; 16],
        pause_pos: 0,
        pause_count: 0,
        last_pause_ns: 0,
        ema_pause_ns: 0,
        pause_shrinks: 0,
        last_survived_bytes: 0,
        last_survival_per_mille: 0,
    )
}

/// L2-23 / NU1: adapts nursery block capacity based on measured nursery pause duration (ns) and survival metrics,
/// targeting `< 1 ms` p99 nursery pauses without shrinking on survival-dominated pauses
/// (`per_mille > 50` or `survived_bytes >= 256 KiB`) or below `min(NurseryMaxBlocks, max(NurseryDefaultBlocks, 16 * survived_blocks))`,
/// while honoring `--nursery=<fixed>`.
export Nursery.AdaptForPause(mut self, pause_ns: u64, survived_bytes: u64, per_mille: u64) {
    slot := Cast[int](self.pause_pos % Trunc[u32](NurseryPauseWindow))
    self.pause_samples[slot] = pause_ns
    self.pause_pos = self.pause_pos +% 1
    if self.pause_count < Trunc[u32](NurseryPauseWindow) {
        self.pause_count = self.pause_count +% 1
    }
    self.last_pause_ns = pause_ns
    if self.ema_pause_ns == 0 {
        self.ema_pause_ns = pause_ns
    } else {
        self.ema_pause_ns = ((self.ema_pause_ns *% 3) +% pause_ns) >> 2
    }
    if self.fixed {
        return
    }
    if pause_ns > NurseryTargetPauseNs || (self.pause_count >= 4 && self.ema_pause_ns > NurseryTargetPauseNs) {
        // Survival-dominated pause (> 5% survived or >= 256 KiB live working set): shrinking below the live working
        // set increases GC frequency and premature promotion without lowering live-cell copy time, so hold capacity.
        if per_mille > NurserySurvivalGuardPerMille || survived_bytes >= NurserySurvivalGuardBytes {
            return
        }
        // Halve capacity on > 1 ms overshoot (quarter on severe > 2 ms spikes), clamped to
        // `min(NurseryMaxBlocks, max(NurseryDefaultBlocks, 16 * survived_blocks))`.
        next := if pause_ns > (NurseryTargetPauseNs *% 2) {
            self.capacity >> 2
        } else {
            self.capacity >> 1
        }
        survived_blocks_u64 := (survived_bytes +% (cage.BlockSize -% 1)) / cage.BlockSize
        survived_blocks := if survived_blocks_u64 > u64(tuning.NurseryMaxBlocks) {
            tuning.NurseryMaxBlocks
        } else {
            Trunc[u32](survived_blocks_u64)
        }
        working_floor := survived_blocks *% 16
        var floor := if working_floor > tuning.NurseryDefaultBlocks {
            working_floor
        } else {
            tuning.NurseryDefaultBlocks
        }
        if floor > tuning.NurseryMaxBlocks {
            floor = tuning.NurseryMaxBlocks
        }
        clamped := if next < floor { floor } else { next }
        if clamped < self.capacity {
            self.capacity = clamped
            self.pause_shrinks = self.pause_shrinks +% 1
        }
        return
    }
    // Once sustained window pauses stay well under target (<= 0.5 ms), gently recover toward churn capacity.
    if self.pause_shrinks > 0 && self.pause_count >= 8 && self.capacity < NurseryChurnMaxBlocks {
        if self.WindowMaxPauseNs() <= NurseryGrowHeadroomNs {
            grown := self.capacity +% (self.capacity >> 1)
            next := if grown <= self.capacity {
                self.capacity +% 1
            } else if grown > NurseryChurnMaxBlocks {
                NurseryChurnMaxBlocks
            } else {
                grown
            }
            self.capacity = if next > tuning.NurseryMaxBlocks { tuning.NurseryMaxBlocks } else { next }
        }
    }
}

/// Returns the survived bytes recorded by the most recent nursery collection.
export Nursery.LastSurvivedBytes(&self): u64 {
    return self.last_survived_bytes
}

/// Returns the survival ratio in per-mille (`0..=1000`) recorded by the most recent nursery collection.
export Nursery.LastSurvivalPerMille(&self): u64 {
    return self.last_survival_per_mille
}

/// Returns the most recent measured nursery collection pause duration in nanoseconds.
export Nursery.LastPauseNs(&self): u64 {
    return self.last_pause_ns
}

/// Returns the exponential moving average of measured nursery collection pauses in nanoseconds.
export Nursery.EmaPauseNs(&self): u64 {
    return self.ema_pause_ns
}

/// Returns the maximum measured pause duration in the recent sliding window (nanoseconds).
export Nursery.WindowMaxPauseNs(&self): u64 {
    var mx: u64 = 0
    n := Cast[int](self.pause_count)
    for i in 0..n {
        if self.pause_samples[i] > mx {
            mx = self.pause_samples[i]
        }
    }
    return mx
}

/// Returns how many times pause-based adaptation shrank nursery capacity.
export Nursery.PauseShrinkCount(&self): u32 {
    return self.pause_shrinks
}

/// Number of blocks this nursery holds, the open one included.
export Nursery.BlockCount(&self): int {
    return self.blocks.Items().Len()
}

/// The open block's number, which `Cx.alloc_top` bumps through; 0 before the first allocation (block 0 is the null
/// region's, never a nursery block). HV1's `HeapView.open_block`.
export Nursery.OpenBlock(&self): u32 {
    return self.open
}

/// The cage index of the open block's bump cursor, below which its cells are parseable (HV1's `HeapView.open_top`).
/// 0 when there is no open block or the last block is full. An invalid cursor gives the open block's start.
export Nursery.OpenTop(&self, agent_cx: &cx.Cx): u32 {
    if self.open == 0 {
        return 0
    }
    start := u64(self.open) *% cage.BlockSize
    off := u64(agent_cx.alloc_top) -% agent_cx.cage_base
    if agent_cx.cage_base == 0 || u64(agent_cx.alloc_top) < agent_cx.cage_base || (off & 7) != 0 || off -% start > cage.BlockSize {
        return Trunc[u32](start >> 3)
    }
    return Trunc[u32](off >> 3)
}

/// HV4's bounds for an access to the nursery cell at `idx`: its block's allocated prefix, which is the whole block
/// for a block already closed and the bumped part of the open one. Empty bounds, which every access fails, when `idx`
/// lies in no block of this nursery. O(1): one descriptor read.
export Nursery.Bounds(&self, bt: &trusted.BlockTable, agent_cx: &cx.Cx, idx: u32): cage.NurseryBounds {
    b := idx >> 12
    if b == self.open && b != 0 {
        return self.OpenBounds(agent_cx)
    }
    start := b *% trusted.GranulesPerBlock
    end := start +% trusted.GranulesPerBlock
    // A block past the committed descriptors would read a masked alias of one (SX8), perhaps one of ours.
    if b < bt.CommittedLen() {
        d := bt.GetDesc(b)
        if d.state == trusted.BlockStateNursery && d.owner == self.owner && self.owner != 0 {
            return cage.NurseryBounds(start_index: start, top_index: end, limit_index: end)
        }
    }
    return cage.NurseryBounds(start_index: start, top_index: start, limit_index: start)
}

/// HV4's bounds of the open block, its bumped prefix, from the cursor alone (no descriptor read); empty bounds when
/// the cursor lies outside the open block.
export Nursery.OpenBounds(&self, agent_cx: &cx.Cx): cage.NurseryBounds {
    start := self.open *% trusted.GranulesPerBlock
    end := start +% trusted.GranulesPerBlock
    if self.open == 0 {
        return cage.NurseryBounds(start_index: start, top_index: start, limit_index: start)
    }
    return cage.NurseryBounds(start_index: start, top_index: self.OpenTop(agent_cx), limit_index: end)
}

/// Allocates a small or medium cell of `size_bytes` (a multiple of 8, from 8 through `MediumMaxBytes`) and initializes word 0 at its
/// field widths (AL1, O2); the caller initializes the rest before the next safepoint. A large size is `InvalidSize`:
/// large cells are never in the nursery (AL2, AL6). Exhaustion is `OutOfMemory`, never a panic (AL3, ML3).
export Nursery.AllocCell(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    agent_cx: mut cx.Cx,
    size_bytes: u64,
    shape_id: u32,
    aux8: u8,
    gc: u8,
    hook: ?Hv4FailHook,
): AllocError!u32 {
    if size_bytes < cage.CellHeaderBytes || (size_bytes & 7) != 0 || size_bytes > MediumMaxBytes {
        fail InvalidSize
    }
    if idx := BumpCheckedBounded(mut *agent_cx, size_bytes, c.ObjUsableSize()) {
        // The fresh cell lies in the open block: its bounds come from the cursor, with no block-table read (AL1).
        if !c.InitWord0(self.OpenBounds(&*agent_cx), idx, size_bytes, shape_id, aux8, gc, 0) {
            fail OutOfMemory
        }
        self.n_allocated = self.n_allocated +% size_bytes
        return idx
    }
    return try self.AllocCellSlow(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, size_bytes, shape_id, aux8, gc, hook)
}

/// Finishes a successful nursery bump by initializing word 0 and crediting its logical bytes to OS13.
/// The caller has checked the size and initializes the rest before the next safepoint (AL1).
export Nursery.InitPlacement(mut self, c: &cage.Cage, bt: &trusted.BlockTable, idx: u32, size_bytes: u64, shape_id: u32, aux8: u8, gc: u8, aux16: u16): bool {
    if !bt.CellInitWord0(c, idx, size_bytes, shape_id, aux8, gc, aux16) {
        return false
    }
    self.n_allocated = self.n_allocated +% size_bytes
    return true
}

/// `InitPlacement` for a cell the bump (`BumpAlloc`) just placed in the open block: its HV4 bounds come from the cursor,
/// with no block-table read, as `AllocCell`'s fast path takes them (AL1).
export Nursery.InitPlacementOpen(
    mut self,
    c: &cage.Cage,
    agent_cx: &cx.Cx,
    idx: u32,
    size_bytes: u64,
    shape_id: u32,
    aux8: u8,
    gc: u8,
    aux16: u16,
): bool {
    if !c.InitWord0(self.OpenBounds(agent_cx), idx, size_bytes, shape_id, aux8, gc, aux16) {
        return false
    }
    self.n_allocated = self.n_allocated +% size_bytes
    return true
}

/// Slow path of `AllocCell`: restores/re-syncs the sampling cursor, refills when needed, initializes word 0 before
/// emitting any sampling event, and accounts fast-path plus slow-path bytes cleanly even on OOM.
Nursery.AllocCellSlow(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    agent_cx: mut cx.Cx,
    size_bytes: u64,
    shape_id: u32,
    aux8: u8,
    gc: u8,
    hook: ?Hv4FailHook,
): AllocError!u32 {
    if self.sampling.enabled {
        bumped := self.FastPathBumped(c, &*agent_cx)
        self.sampling.has_cursor = false
        self.RestoreCursorLimit(c, mut *agent_cx)
        var got_opt := BumpCheckedBounded(mut *agent_cx, size_bytes, c.ObjUsableSize())
        if got_opt.IsNone() {
            self.Refill(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, hook) else err {
                self.RecoverSampleCursor(c, mut *agent_cx, bumped)
                fail err
            }
            got_opt = BumpCheckedBounded(mut *agent_cx, size_bytes, c.ObjUsableSize())
        }
        fresh := got_opt else {
            self.RecoverSampleCursor(c, mut *agent_cx, bumped)
            fail OutOfMemory
        }
        if !c.InitWord0(self.OpenBounds(&*agent_cx), fresh, size_bytes, shape_id, aux8, gc, 0) {
            self.FinishSlowPathSample(c, mut *agent_cx, bumped, size_bytes, shape_id, 0)
            fail OutOfMemory
        }
        self.n_allocated = self.n_allocated +% size_bytes
        self.FinishSlowPathSample(c, mut *agent_cx, bumped, size_bytes, shape_id, fresh)
        return fresh
    }
    try self.Refill(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, hook)
    fresh := BumpCheckedBounded(mut *agent_cx, size_bytes, c.ObjUsableSize()) else {
        fail OutOfMemory
    }
    if !c.InitWord0(self.OpenBounds(&*agent_cx), fresh, size_bytes, shape_id, aux8, gc, 0) {
        fail OutOfMemory
    }
    self.n_allocated = self.n_allocated +% size_bytes
    return fresh
}

/// AL2 and AL3: closes the open block with a filler over its unused tail (IM4), then takes a fresh nursery block
/// owned by the agent and points `Cx.alloc_top` and `Cx.alloc_limit` at it. A tail filler left behind when no block
/// is free is harmless: it lies past the cursor, which bounds the open block's walk, and the next bump overwrites it.
/// Callers enforcing HW4 sampling sync the sample limit only after bumping `size_bytes`.
Nursery.Refill(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    agent_cx: mut cx.Cx,
    hook: ?Hv4FailHook,
): AllocError!void {
    if self.owner == 0 {
        fail OutOfMemory
    }
    if !CloseCursorBlock(c, mut *bt, &*agent_cx, self.open) {
        fail OutOfMemory
    }
    blk := chunks.AcquireBlock(c, tbl, pool, mut *bt, trusted.BlockStateNursery, self.owner, 0, hook) else {
        if chunks.OomTriggered() {
            agent_cx.flags = agent_cx.flags | cx.FlagIntegrity
        }
        fail OutOfMemory
    }
    self.blocks.Push(blk) else {
        _ = chunks.ReleaseBlock(c, tbl, mut *bt, blk, true, hook)
        fail OutOfMemory
    }
    OpenCursorBlock(c, mut *agent_cx, blk)
    if chunks.GcRetryRequested() {
        agent_cx.collect_due = 1
    }
    self.open = blk
}

/// Writes a filler over the unused tail of nursery block `blk`, from `Cx.alloc_top` to the block's end, so a linear
/// walk parses the block to its end (AL2, IM4); true when no block is open (`blk` 0) or it has no tail. False when
/// the cursors are not `blk`'s (`Cx`'s fields are exported): the filler is bounded by `blk`, never by them alone.
CloseCursorBlock(c: &cage.Cage, bt: mut trusted.BlockTable, agent_cx: &cx.Cx, blk: u32): bool {
    if blk == 0 {
        return true
    }
    start := c.ObjBase() +% (u64(blk) *% cage.BlockSize)
    end := start +% cage.BlockSize
    top := u64(agent_cx.alloc_top)
    if agent_cx.cage_base != c.ObjBase() || u64(agent_cx.alloc_limit) != end || top < start || top > end {
        return false
    }
    if top == end {
        return true
    }
    return WriteFillerCell(c, mut *bt, blk *% trusted.GranulesPerBlock +% Trunc[u32]((top -% start) >> 3), end -% top, false)
}

/// Points the agent's bump cursors at the whole of nursery block `blk`.
OpenCursorBlock(c: &cage.Cage, agent_cx: mut cx.Cx, blk: u32) {
    start := c.ObjBase() +% (u64(blk) *% cage.BlockSize)
    agent_cx.cage_base = c.ObjBase()
    agent_cx.alloc_top = Trunc[uint](start)
    agent_cx.alloc_limit = Trunc[uint](start +% cage.BlockSize)
}

/// Returns every block to the pool, decommitted, and clears the agent's bump cursor; false if any block refused its
/// IM2 transition to free.
export Nursery.Release(
    self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    agent_cx: mut cx.Cx,
    hook: ?Hv4FailHook,
): bool {
    blocks := self.TakeBlocks()
    agent_cx.alloc_top = 0
    agent_cx.alloc_limit = 0
    var ok := true
    items := blocks.Items()
    for i in 0..items.Len() {
        if !chunks.ReleaseBlock(c, tbl, mut *bt, items[i], true, hook) {
            ok = false
        }
    }
    _ = blocks.Done()
    return ok
}

/// Drops the nursery's bookkeeping and leaves its blocks to whoever releases the cage they live in (the agent heap's
/// owner at L1, `LargeAllocator.Close`).
export Nursery.Forget(self) {
    blocks := self.TakeBlocks()
    _ = blocks.Done()
}

/// The block list, the rest of the record dropped.
Nursery.TakeBlocks(self): List[u32] {
    Nursery(owner, open, blocks, capacity, fixed, since_forced, collections, attached, n_allocated, sampling, pause_samples, pause_pos, pause_count, last_pause_ns, ema_pause_ns, pause_shrinks, last_survived_bytes, last_survival_per_mille) := self
    _ = owner
    _ = open
    _ = capacity
    _ = fixed
    _ = since_forced
    _ = collections
    _ = attached
    _ = n_allocated
    _ = sampling
    _ = pause_samples
    _ = pause_pos
    _ = pause_count
    _ = last_pause_ns
    _ = ema_pause_ns
    _ = pause_shrinks
    _ = last_survived_bytes
    _ = last_survival_per_mille
    return blocks
}

/// Allocates a nursery cell as `Nursery.AllocCell` does and returns it as a 4-byte `Local[T]` rooted in `sc` (AL1,
/// Ruling 1). A full `Roots` fails `OutOfMemory` before any bump, so no nursery space leaks.
export AllocLocal[T](
    n: mut Nursery,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    h: mut roots.Heap,
    sc: &roots.Roots,
    size_bytes: u64,
    shape_id: u32,
    aux8: u8,
    gc: u8,
): AllocError!roots.Local[T] from sc {
    if sc.Len() >= roots.MaxRootSlots {
        fail OutOfMemory
    }
    idx := try n.AllocCell(c, tbl, pool, mut *bt, mut *chunks, h.CxMut(), size_bytes, shape_id, aux8, gc, none)
    loc := sc.RootIndex[T](idx) else {
        fail OutOfMemory
    }
    return loc
}
