// Why: after every nursery collection, verification must prove that every old cell holding a nursery reference is marked remembered and reachable via the remembered set or dirty blocks.
// What: `Unremembered`, `GenReport`, `WalkAndGenReport`, `CheckWalkAndRememberedWithUnswept`, `CheckWalkAndRememberedFastWithUnswept`, `CheckRemembered`, and `CheckRememberedWithUnswept`.
// How: pairs a single-pass `walk` with `BarrierContext` lookup over non-dirty young-referencing cells, or walks old blocks directly.

import barrier
import cage
import cx
import halo
import std.math
import trusted
import walk
import word

/// Why an old cell with a nursery reference is not remembered.
export enum Unremembered {
    /// Nothing found.
    None
    /// Its `remembered` bit is clear.
    BitClear
    /// The bit is set, but the cell is neither listed nor in a dirty block.
    NotListed
}

/// What the generational check found: old cells with a nursery reference, the failures, and the first one.
export struct GenReport {
    export young_cells: u32
    export failures: u32
    export first: u32
    export why: Unremembered
}

/// True when every old cell with a nursery reference was remembered.
export GenReport.Ok(&self): bool {
    return self.failures == 0
}

GenReport.Add(mut self, idx: u32, why: Unremembered) {
    if self.failures == 0 {
        self.first = idx
        self.why = why
    }
    self.failures = self.failures +% 1
}

/// Combined result of `CheckWalkAndRememberedWithUnswept`.
export struct WalkAndGenReport {
    export walk_report: walk.Report
    export gen_report: GenReport
}

/// Runs HV1's cell walk and BR3's remembered-set check in a single heap pass.
export CheckWalkAndRememberedWithUnswept(
    a: &Arena,
    v: &walk.HeapView,
    hooks: &cx.VerifyHooks,
    dead_hooks: &cx.VerifyHooks,
    bctx: &barrier.BarrierContext,
    unswept: ?&Map[u32, bool],
): OutOfMemory!WalkAndGenReport {
    return try CheckWalkAndRememberedMode(a, v, hooks, dead_hooks, none, none, bctx, unswept)
}

/// Runs HV1's cell walk and BR3's remembered-set check in a single heap pass with shape-aware object hooks.
export CheckWalkAndRememberedFastWithUnswept(
    a: &Arena,
    v: &walk.HeapView,
    hooks: &cx.VerifyHooks,
    dead_hooks: &cx.VerifyHooks,
    check_live: walk.CheckObjectWithShape,
    check_dead: walk.CheckObjectWithShape,
    bctx: &barrier.BarrierContext,
    unswept: ?&Map[u32, bool],
): OutOfMemory!WalkAndGenReport {
    return try CheckWalkAndRememberedMode(a, v, hooks, dead_hooks, some(check_live), some(check_dead), bctx, unswept)
}

CheckWalkAndRememberedMode(
    a: &Arena,
    v: &walk.HeapView,
    hooks: &cx.VerifyHooks,
    dead_hooks: &cx.VerifyHooks,
    check_live: ?walk.CheckObjectWithShape,
    check_dead: ?walk.CheckObjectWithShape,
    bctx: &barrier.BarrierContext,
    unswept: ?&Map[u32, bool],
): OutOfMemory!WalkAndGenReport {
    var non_dirty := List[u32].New(a)
    var rem := walk.RemScan.Of(mut non_dirty)
    var wrep := if cl := check_live {
        if cd := check_dead {
            walk.WalkWithRememberedFast(a, v, hooks, dead_hooks, cl, cd, unswept, mut rem) else err {
                _ = non_dirty.Done()
                fail err
            }
        } else {
            walk.WalkWithRemembered(a, v, hooks, dead_hooks, unswept, mut rem) else err {
                _ = non_dirty.Done()
                fail err
            }
        }
    } else {
        walk.WalkWithRemembered(a, v, hooks, dead_hooks, unswept, mut rem) else err {
            _ = non_dirty.Done()
            fail err
        }
    }
    var grep := GenReport(young_cells: rem.young_cells, failures: 0, first: 0, why: Unremembered.None)
    if rem.bit_clear_count > 0 {
        grep.first = rem.first_bit_clear
        grep.why = Unremembered.BitClear
        grep.failures = rem.bit_clear_count
    }
    if non_dirty.Len() > 0 {
        n := bctx.RememberedLen()
        if n == 0 {
            for idx in non_dirty.Items() {
                grep.Add(idx, Unremembered.NotListed)
            }
        } else if n <= 8 {
            var small: [8]u32 = [0; 8]
            var i: u32 = 0
            for i < n {
                small[Cast[int](i)] = bctx.GetRemembered(i)
                i = i +% 1
            }
            for idx in non_dirty.Items() {
                var found := false
                var j: u32 = 0
                for j < n {
                    if small[Cast[int](j)] == idx {
                        found = true
                        break
                    }
                    j = j +% 1
                }
                if !found {
                    grep.Add(idx, Unremembered.NotListed)
                }
            }
        } else {
            var listed := Map[u32, bool].New(a)
            var i: u32 = 0
            for i < n {
                listed.Set(bctx.GetRemembered(i), true) else err {
                    _ = non_dirty.Done()
                    fail err
                }
                i = i +% 1
            }
            for idx in non_dirty.Items() {
                if !listed.Has(&idx) {
                    grep.Add(idx, Unremembered.NotListed)
                }
            }
        }
    }
    _ = non_dirty.Done()
    CheckVisibilityWithUnswept(v, unswept, mut wrep)
    return WalkAndGenReport(walk_report: wrep, gen_report: grep)
}

/// Checks every old-private and mixed cell (by its start bits): one with a traced field naming a nursery cell must
/// have `remembered` and be listed in `bctx`'s remembered set or lie in a dirty block (BR3).
export CheckRemembered(a: &Arena, c: &cage.Cage, bt: &trusted.BlockTable, layouts: halo.Layouts, bctx: &barrier.BarrierContext): OutOfMemory!GenReport {
    return try CheckRememberedWithUnswept(a, c, bt, layouts, bctx, none)
}

/// Checks remembered references of live old holders while the final mark awaits sweep or evacuation.
export CheckRememberedWithUnswept(a: &Arena, c: &cage.Cage, bt: &trusted.BlockTable, layouts: halo.Layouts, bctx: &barrier.BarrierContext, unswept: ?&Map[u32, bool]): OutOfMemory!GenReport {
    blocks := bt.CommittedLen()
    bit_words := Cast[int]((blocks +% 63) >> 6)
    var nursery_bits := List[u64].New(a)
    for _ in 0..bit_words {
        nursery_bits.Push(0) else err {
            _ = nursery_bits.Done()
            fail err
        }
    }
    var has_nursery := false
    nb_mut := nursery_bits.ItemsMut()
    var b: u32 = 0
    for b < blocks {
        if bt.LoadState(b) == trusted.BlockStateNursery {
            nb_mut[Cast[int](b >> 6)] = nb_mut[Cast[int](b >> 6)] | (u64(1) << u64(b & 63))
            has_nursery = true
        }
        b = b +% 1
    }
    var report := GenReport(young_cells: 0, failures: 0, first: 0, why: Unremembered.None)
    if !has_nursery {
        _ = nursery_bits.Done()
        return report
    }
    var unswept_bits := List[u64].New(a)
    var has_unswept := false
    if u := unswept {
        if u.Len() > 0 {
            has_unswept = true
            for _ in 0..bit_words {
                unswept_bits.Push(0) else err {
                    _ = unswept_bits.Done()
                    _ = nursery_bits.Done()
                    fail err
                }
            }
            ub_mut := unswept_bits.ItemsMut()
            var it := u.Iter()
            for {
                entry := it.Next() else {
                    break
                }
                ub := *entry.key
                if ub < blocks {
                    ub_mut[Cast[int](ub >> 6)] = ub_mut[Cast[int](ub >> 6)] | (u64(1) << u64(ub & 63))
                }
            }
        }
    }
    var listed := Map[u32, bool].New(a)
    var listed_built := false
    nb_items := nursery_bits.Items()
    ub_items := unswept_bits.Items()
    b = 0
    for b < blocks {
        sf := bt.LoadStateFlags(b)
        if sf.state == trusted.BlockStateOldPrivate || sf.state == trusted.BlockStateMixed {
            dirty := (sf.flags & trusted.BlockFlagDirty) != 0
            large := (sf.flags & trusted.BlockFlagLarge) != 0
            block_unswept := has_unswept && (ub_items[Cast[int](b >> 6)] & (u64(1) << u64(b & 63))) != 0
            CheckBlockFast(a, c, bt, layouts, bctx, mut listed, mut listed_built, nb_items, blocks, b, dirty, large, block_unswept, mut report) else err {
                _ = unswept_bits.Done()
                _ = nursery_bits.Done()
                fail err
            }
        }
        b = b +% 1
    }
    _ = unswept_bits.Done()
    _ = nursery_bits.Done()
    return report
}

/// The old cells of block `b`, by their start bits.
CheckBlockFast(
    a: &Arena,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    layouts: halo.Layouts,
    bctx: &barrier.BarrierContext,
    listed: mut Map[u32, bool],
    listed_built: mut bool,
    nursery_bits: []u64,
    blocks: u32,
    b: u32,
    dirty: bool,
    large: bool,
    block_unswept: bool,
    report: mut GenReport,
): OutOfMemory!void {
    _ = a
    base := b *% trusted.GranulesPerBlock
    block_limit := base +% trusted.GranulesPerBlock
    var w: u32 = 0
    for w < trusted.BitmapWordsPerBlock {
        var starts := bt.StartBitsWord(b, w)
        for starts != 0 {
            idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
            starts = starts & (starts -% 1)
            if !block_unswept || bt.HasMarkBit(idx) {
                try CheckCellFast(c, bt, layouts, bctx, mut *listed, mut *listed_built, nursery_bits, blocks, idx, block_limit, dirty, large, mut *report)
            }
        }
        w = w +% 1
    }
}

/// One old cell: when a traced field names a nursery cell, the cell must be remembered.
CheckCellFast(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    layouts: halo.Layouts,
    bctx: &barrier.BarrierContext,
    listed: mut Map[u32, bool],
    listed_built: mut bool,
    nursery_bits: []u64,
    blocks: u32,
    idx: u32,
    block_limit: u32,
    dirty: bool,
    large: bool,
    report: mut GenReport,
): OutOfMemory!void {
    r := bt.ReadCell(c, idx, cage.CellHeaderBytes) else {
        return
    }
    lim := if large { halo.OldLimit(bt, idx) } else { block_limit }
    plan := layouts.Plan(&r, idx, lim) else {
        return
    }
    fr := r.Resize(plan.bytes) else {
        return
    }
    var young := YoungFinder(fr: &fr, nursery_bits: nursery_bits, blocks: blocks, found: false)
    plan.Fields(0, 0xFFFF_FFFF_FFFF_FFFF, mut young)
    if !young.found {
        return
    }
    report.young_cells = report.young_cells +% 1
    if (r.U8(cage.OffGc) & cage.GcRemembered) == 0 {
        report.Add(idx, Unremembered.BitClear)
    } else if !dirty {
        if !*listed_built {
            n := bctx.RememberedLen()
            var i: u32 = 0
            for i < n {
                try listed.Set(bctx.GetRemembered(i), true)
                i = i +% 1
            }
            *listed_built = true
        }
        if !listed.Has(&idx) {
            report.Add(idx, Unremembered.NotListed)
        }
    }
}

/// Finds a traced field naming a nursery cell.
view struct YoungFinder {
    fr: &trusted.CellReader
    nursery_bits: []u64
    blocks: u32
    found: bool
}

YoungFinder.IndexYoung(&self, idx: u32): bool {
    b := idx >> 12
    return idx != 0 && b < self.blocks && (self.nursery_bits[Cast[int](b >> 6)] & (u64(1) << u64(b & 63))) != 0
}

impl halo.FieldVisitor for YoungFinder {
    ValueField(mut self, off: u64) {
        if !self.found {
            w := self.fr.Value(off)
            if word.IsReference(w) {
                self.found = self.IndexYoung(word.RefIndex(w))
            }
        }
    }

    Ref32Field(mut self, off: u64) {
        if !self.found {
            self.found = self.IndexYoung(self.fr.U32(off))
        }
    }
}
