// Why: checking builds and generational tests need a single-pass, non-mutating heap walker that checks structural, layout, value, and remembered-set invariants.
// What: `Layer`, `Fault`, `Report`, `CleanReport`, `HeapView`, `RemScan`, `CheckObjectWithShape`, `Walk`, `WalkWithUnswept`, `WalkWithRemembered`, and `WalkWithRememberedFast`.
// How: precomputes per-block metadata and a `NurseryIndex`, walks committed blocks in address order verifying cells and optionally collecting non-dirty remembered-set summaries.

import cage
import cx
import halo
import std.math
import trusted

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + halo.Layer()
}

/// What a heap fact check found wrong, named for the invariant it breaks.
export enum Fault {
    /// Nothing found.
    None
    /// A block descriptor's state or owner breaks IM2 (an owned state with no owner, or an owner on a shared one), or a
    /// nursery or old-private block lies in a chunk with no side metadata in the agent's own table (IM3a).
    BlockState
    /// A block descriptor's flags do not fit its state (IM3: `large` on a non-large state, overflow or pinned-only
    /// on a block that is neither old-private nor mixed, any role flag on a nursery or free block).
    BlockFlags
    /// A nursery block carries an object-start bit (IM4: nursery blocks keep none).
    NurseryStart
    /// A cell that is not large runs past the end of its block (IM1), or past the open nursery cursor.
    CrossesBlock
    /// A cell carries `forwarded` outside a collection (O6).
    Forwarded
    /// Word 0 names no live shape, or the shape names no instance type of the right kind.
    BadShape
    /// The shape and the instance type size the cell differently (O1).
    SizeMismatch
    /// An object-start bit lies inside another cell: the next start disagrees with the cell's size (O1, IM4).
    StartInsideCell
    /// A cell's size class and its `large` bit or block disagree (AL2).
    SizeClass
    /// An overflow block holds a cell that is not medium (AL4).
    OverflowBlock
    /// A pinned-only block holds a cell without `pinned` (AL4).
    PinnedBlock
    /// A large cell is not page-aligned, or a block it spans does not name its owner (AL6).
    LargeCell
    /// The gc byte disagrees with the block: `public` outside public or mixed blocks, a private cell in a public
    /// block.
    GcBlock
    /// A value word is no valid encoding: a sentinel, a reserved tag, a special past 7 or a non-canonical NaN (V1, V7).
    BadValue
    /// A special 4 to 7 sits in a JavaScript-visible place, a property slot (V7).
    InternalSpecial
    /// A reference or `ref32` field names no cell start in a live block.
    DanglingRef
    /// An Object-tagged word names a cell that is not an object outside the places V7 allows.
    NonObjectRef
    /// `VerifyHooks.check_object` returned a failure code.
    ObjectCheck
    /// `VerifyHooks.check_shape` returned a failure code.
    ShapeCheck
    /// A published shape's immutable fields no longer match the checksum recorded at publication.
    Checksum
}

/// A walk's result: the number of facts that failed and the first one, with where it was found. A cell fault's `at`
/// is the cell's cage index, a block fault's the block number, a shape fault's the shape id; `detail` carries a
/// hook's failure code.
export struct Report {
    /// Facts that failed.
    export failures: u32
    /// The first fault found.
    export fault: Fault
    /// Where the first fault was found.
    export at: u32
    /// The failure code a hook returned for the first fault, else 0.
    export detail: u32
    /// Cells walked, fillers included.
    export cells: u32
}

/// A report with nothing found.
export const CleanReport: Report = Report(failures: 0, fault: Fault.None, at: 0, detail: 0, cells: 0)

/// Returns true when no fact failed.
export Report.Ok(&self): bool {
    return self.failures == 0
}

/// Counts a failed fact, keeping the first one's details.
export Report.Add(mut self, fault: Fault, at: u32, detail: u32) {
    if self.failures == 0 {
        self.fault = fault
        self.at = at
        self.detail = detail
    }
    self.failures = self.failures +% 1
}

/// What a heap walk reads: the cage, its block table, and the two tables that give every cell's layout (O1, O9).
export view struct HeapView {
    /// The object cage the cells live in.
    export c: &cage.Cage
    /// The block descriptors and side bitmaps (IM3, IM4).
    export bt: &trusted.BlockTable
    /// The cluster's shape table (01 3.1).
    export shapes: &trusted.ShapeTable
    /// The instance-type table.
    export types: &trusted.InstanceTypeTable
    /// Cage index of the open nursery block's bump cursor (`Cx.alloc_top`), whose tail holds no filler yet. 0 when
    /// no nursery block is open or the last block is full. Closed nursery blocks are parseable to their end (IM4).
    export open_top: u32
    /// The open nursery block's number, or 0 when no block is open. A cursor at a block boundary cannot name it.
    export open_block: u32
}

/// Generational BR3 summary collected during a single-pass heap walk: old-private/mixed live cells holding at least
/// one nursery reference, split into unremembered (`BitClear`) vs non-dirty needing `BarrierContext` lookup.
export view struct RemScan {
    export non_dirty_young: mut List[u32]
    export bit_clear_count: u32
    export first_bit_clear: u32
    export young_cells: u32
    export oom: bool
}

/// Builds an empty `RemScan` backed by `cells` (zero allocations until a non-dirty young-referencing cell is seen).
export RemScan.Of(cells: mut List[u32]): RemScan from cells {
    return RemScan(non_dirty_young: cells, bit_clear_count: 0, first_bit_clear: 0, young_cells: 0, oom: false)
}

/// Per-block summary built once at the start of a walk, avoiding repeated 64-byte `GetDesc` copies and `Map` lookups.
struct BlockMeta {
    state: u8
    flags: u8
    unswept: u8
    nursery_slot: i32
    owner: u32
}

/// Cell walk: one pass over every committed block descriptor and, in address order,
/// every cell, checking IM1, IM2, IM4, O1 through the instance-type table, the layouts' value and `ref32` fields
/// value/reference validity, size-class, block-role, and large-span rules, plus `hooks.check_object` on non-fillers. Nursery
/// blocks keep no start bits, so their cell starts are first indexed by a sizing pass over the nursery alone; `a`
/// holds that index, one bitmap per nursery block. Nothing is allocated per cell or in the heap walked.
export Walk(a: &Arena, v: &HeapView, hooks: &cx.VerifyHooks): OutOfMemory!Report {
    return try WalkWithUnswept(a, v, hooks, hooks, none)
}

/// HV1 while completed old marking awaits reclamation. Dead starts still need valid headers, layouts and tags.
/// Their referents may have been reclaimed, so only live holders are checked against other cells.
export WalkWithUnswept(a: &Arena, v: &HeapView, hooks: &cx.VerifyHooks, dead_hooks: &cx.VerifyHooks, unswept: ?&Map[u32, bool]): OutOfMemory!Report {
    var empty_cells := List[u32].New(a)
    var rem := RemScan.Of(mut empty_cells)
    rep := WalkWithRememberedMode(a, v, hooks, dead_hooks, none, none, unswept, mut rem, false) else err {
        _ = empty_cells.Done()
        fail err
    }
    _ = empty_cells.Done()
    return rep
}

/// Object-side check taking `(ctx, cell_idx, shape_id)` so callers can dispatch without re-reading word 0.
export type CheckObjectWithShape = fn(uint, u32, u32): u32

/// Single-pass HV1 cell walk + BR3 nursery-reference scan (populates `rem` in the same pass).
export WalkWithRemembered(
    a: &Arena,
    v: &HeapView,
    hooks: &cx.VerifyHooks,
    dead_hooks: &cx.VerifyHooks,
    unswept: ?&Map[u32, bool],
    rem: mut RemScan,
): OutOfMemory!Report {
    return try WalkWithRememberedMode(a, v, hooks, dead_hooks, none, none, unswept, mut *rem, true)
}

/// Single-pass HV1 cell walk + BR3 scan with shape-aware object-hook dispatch.
export WalkWithRememberedFast(
    a: &Arena,
    v: &HeapView,
    hooks: &cx.VerifyHooks,
    dead_hooks: &cx.VerifyHooks,
    check_live: CheckObjectWithShape,
    check_dead: CheckObjectWithShape,
    unswept: ?&Map[u32, bool],
    rem: mut RemScan,
): OutOfMemory!Report {
    return try WalkWithRememberedMode(a, v, hooks, dead_hooks, some(check_live), some(check_dead), unswept, mut *rem, true)
}

WalkWithRememberedMode(
    a: &Arena,
    v: &HeapView,
    hooks: &cx.VerifyHooks,
    dead_hooks: &cx.VerifyHooks,
    check_live: ?CheckObjectWithShape,
    check_dead: ?CheckObjectWithShape,
    unswept: ?&Map[u32, bool],
    rem: mut RemScan,
    track_rem: bool,
): OutOfMemory!Report {
    var nursery := NurseryIndex.New(a)
    var cache := EmptyShapeCache
    var block_list := List[BlockMeta].New(a)
    active_unswept: ?&Map[u32, bool] = if u := unswept {
        if u.Len() > 0 { some(u) } else { none }
    } else {
        none
    }
    n := v.bt.CommittedLen()
    var b: u32 = 0
    for b < n {
        sf := v.bt.LoadStateFlags(b)
        owner := v.bt.GetDesc(b).owner
        var is_unswept: u8 = 0
        if u := active_unswept {
            if u.Has(&b) {
                is_unswept = 1
            }
        }
        var n_slot: i32 = -1
        if sf.state == trusted.BlockStateNursery {
            slot := nursery.AddBlockCached(v, b, mut cache) else err {
                _ = block_list.Done()
                nursery.Close()
                fail err
            }
            n_slot = Cast[i32](slot)
        }
        block_list.Push(BlockMeta(state: sf.state, flags: sf.flags, unswept: is_unswept, nursery_slot: n_slot, owner: owner)) else err {
            _ = block_list.Done()
            nursery.Close()
            fail err
        }
        b = b +% 1
    }
    var w := Walker(
        v: v,
        hooks: hooks,
        dead_hooks: dead_hooks,
        check_live: check_live,
        check_dead: check_dead,
        nursery: &nursery,
        cache: mut cache,
        committed_len: n,
        blocks: block_list.Items(),
        rem: mut *rem,
        track_rem: track_rem,
        cell_has_young: false,
        report: CleanReport,
        cover_end: 0,
    )
    w.WalkBlocks()
    report := w.report
    _ = block_list.Done()
    nursery.Close()
    if track_rem && rem.oom {
        fail OutOfMemory
    }
    return report
}

/// The walk's state: the view, the hooks, the nursery index, the report, and the end of the last cell placed, which
/// a later start bit must not precede (O1).
view struct Walker {
    v: &HeapView
    hooks: &cx.VerifyHooks
    dead_hooks: &cx.VerifyHooks
    check_live: ?CheckObjectWithShape
    check_dead: ?CheckObjectWithShape
    nursery: &NurseryIndex
    cache: mut ShapeCache
    committed_len: u32
    blocks: []BlockMeta
    rem: mut RemScan
    track_rem: bool
    cell_has_young: bool
    report: Report
    cover_end: u64
}

Walker.WalkBlocks(mut self) {
    var b: u32 = 0
    for b < self.committed_len {
        bm := self.blocks[Cast[int](b)]
        if bm.state != trusted.BlockStateFree {
            if self.CheckBlockDesc(b, &bm) {
                if bm.state == trusted.BlockStateNursery {
                    self.WalkNurseryBlock(b, &bm)
                } else {
                    self.WalkStartBits(b, &bm)
                }
            }
        } else if bm.owner != 0 {
            self.report.Add(Fault.BlockState, b, 0)
        } else if (bm.flags & RoleFlags) != 0 {
            self.report.Add(Fault.BlockFlags, b, 0)
        }
        b = b +% 1
    }
}

/// The flags that give a block a role; the `dirty`, `rescan` and evacuation-candidate flags are the collector's.
const RoleFlags: u8 = trusted.BlockFlagLarge | trusted.BlockFlagOverflow | trusted.BlockFlagPinnedOnly

/// IM2's owner rule, IM3's flag rules and IM3a's placement rule for one live block; false when the walk must skip the
/// block's cells.
Walker.CheckBlockDesc(mut self, b: u32, d: &BlockMeta): bool {
    if !trusted.IsValidBlockState(d.state) {
        self.report.Add(Fault.BlockState, b, 0)
        return false
    }
    owned := d.state == trusted.BlockStateNursery || d.state == trusted.BlockStateOldPrivate || d.state == trusted.BlockStateMixed
    if owned != (d.owner != 0) {
        self.report.Add(Fault.BlockState, b, 0)
    }
    // IM3a: an agent places its nursery and old-private blocks only in chunks with side metadata in its own table;
    // the collector's own-block loops (`BlockTable.NextOwnBlock`) step over every other chunk.
    if (d.state == trusted.BlockStateNursery || d.state == trusted.BlockStateOldPrivate) && !self.v.bt.OwnChunkHasSideMeta(b) {
        self.report.Add(Fault.BlockState, b, 0)
    }
    role := d.flags & RoleFlags
    var flags_ok := true
    if role == trusted.BlockFlagLarge {
        flags_ok = d.state == trusted.BlockStateOldPrivate || d.state == trusted.BlockStatePublic
    } else if role == trusted.BlockFlagOverflow || role == trusted.BlockFlagPinnedOnly {
        flags_ok = d.state == trusted.BlockStateOldPrivate || d.state == trusted.BlockStateMixed
    } else if role != 0 {
        flags_ok = false
    }
    if !flags_ok {
        self.report.Add(Fault.BlockFlags, b, 0)
    }
    return true
}

/// Walks an old, mixed, public or image block by its start bitmap, a word of 64 starts at a time so empty stretches
/// cost one read: each set bit is a cell start, and none may lie inside the cell before it (O1's second sizing, IM4).
Walker.WalkStartBits(mut self, b: u32, d: &BlockMeta) {
    base := b *% trusted.GranulesPerBlock
    limit := base +% trusted.GranulesPerBlock
    var w: u32 = 0
    for w < trusted.BitmapWordsPerBlock {
        var starts := self.v.bt.StartBitsWord(b, w)
        for starts != 0 {
            idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
            starts = starts & (starts -% 1)
            if u64(idx) < self.cover_end {
                self.report.Add(Fault.StartInsideCell, idx, 0)
            }
            granules := self.CheckCell(idx, b, d, limit)
            self.cover_end = u64(idx) +% u64(if granules == 0 { 1 } else { granules })
        }
        w = w +% 1
    }
}

/// Walks a nursery block linearly from its first granule, each cell sized from its header (IM4); the open block
/// stops at the bump cursor. A cell that cannot be sized ends the block's walk, since nothing after it parses.
Walker.WalkNurseryBlock(mut self, b: u32, d: &BlockMeta) {
    base := b *% trusted.GranulesPerBlock
    end := NurseryEnd(self.v, b)
    if NurseryHasStartBit(self.v, b) {
        self.report.Add(Fault.NurseryStart, b, 0)
    }
    var idx := base
    for idx != end {
        granules := self.CheckCell(idx, b, d, end)
        if granules == 0 || granules > end -% idx {
            return
        }
        idx = idx +% granules
    }
}

/// The exclusive end of nursery block `b`'s parseable cells: the bump cursor for the open block, else the block's
/// end. A cursor past the block is held to it, so the walk never reads another block as this one's.
NurseryEnd(v: &HeapView, b: u32): u32 {
    base := b *% trusted.GranulesPerBlock
    if b == v.open_block {
        if v.open_top -% base <= trusted.GranulesPerBlock {
            return v.open_top
        }
        if v.open_top < base {
            return base
        }
    }
    return base +% trusted.GranulesPerBlock
}

/// Checks the cell at `idx` in block `b` (descriptor `d`) whose cells end by `limit`: its layout, its block, its
/// fields, then the object-side hook. Returns its size in granules, 0 when it cannot be sized.
Walker.CheckCell(mut self, idx: u32, b: u32, d: &BlockMeta, limit: u32): u32 {
    self.report.cells = self.report.cells +% 1
    failures := self.report.failures
    // AL6: a large block is committed only on its runs' pages, so a start that begins no run is reported unread.
    if (d.flags & trusted.BlockFlagLarge) != 0 && self.v.bt.LoadLargeRun(idx) == 0 {
        self.report.Add(Fault.LargeCell, idx, 0)
        return 0
    }
    r := ResolveLayoutCached(self.v, idx, limit, mut *self.cache)
    if r.fault != Fault.None {
        self.report.Add(r.fault, idx, 0)
        return 0
    }
    lay := r.layout
    if !self.CheckPlacement(idx, b, d, &lay, limit) {
        return lay.granules
    }
    if lay.filler {
        return lay.granules
    }
    dead := d.unswept != 0 && !self.v.bt.HasMarkBit(idx)
    check_rem := self.track_rem && !dead && (d.state == trusted.BlockStateOldPrivate || d.state == trusted.BlockStateMixed) && self.nursery.HasAny()
    if check_rem {
        self.cell_has_young = false
    }
    self.CheckFields(idx, &lay, dead)
    if check_rem && self.cell_has_young {
        self.rem.young_cells = self.rem.young_cells +% 1
        if (lay.gc & cage.GcRemembered) == 0 {
            if self.rem.bit_clear_count == 0 {
                self.rem.first_bit_clear = idx
            }
            self.rem.bit_clear_count = self.rem.bit_clear_count +% 1
        } else if (d.flags & trusted.BlockFlagDirty) == 0 {
            self.rem.non_dirty_young.Push(idx) else {
                self.rem.oom = true
            }
        }
    }
    // Object hooks consume the layout and can follow its fields, so run them only after that preflight passes.
    if self.report.failures != failures {
        return lay.granules
    }
    var code: u32 = cx.CheckPassed
    if dead {
        if f := self.check_dead {
            code = f(self.dead_hooks.ctx, idx, lay.sid)
        } else {
            code = self.dead_hooks.InvokeCheckObject(idx)
        }
    } else {
        if f := self.check_live {
            code = f(self.hooks.ctx, idx, lay.sid)
        } else {
            code = self.hooks.InvokeCheckObject(idx)
        }
    }
    if code != cx.CheckPassed {
        self.report.Add(Fault.ObjectCheck, idx, code)
    }
    return lay.granules
}
