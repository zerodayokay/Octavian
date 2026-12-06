// Why: prototype chain invalidations, cycle rejection, prototype-cache generation checks, and field-feedback acquire/release ordering must hold across threads.
// What: tests for ProtoInfoTable subtree invalidation, cycle rejection on reparenting, ProtoLookupCache stamp expiry, and cross-carrier FieldFeedbackCells ordering.
// How: constructs a multi-level prototype hierarchy and runs concurrent writer/reader carrier tasks on FeedbackBytes.

import oct_platform.vm
import shape
import std.atomic
import std.runtime

/// A realm's prototype tree for the VC4 tests, by unique shape id: intrinsic O (number 0, shape 100) and, below it, A
/// (200) with B (300) and D (400) below A, B, and C (500) beside A. Each prototype's chain cell has one dependent code
/// object: code 1 for O, 2 for A, 3 for B, 4 for D, 5 for C.
BuildTree(infos: mut ProtoInfoTable, at: mut AssumptionTable, deps: mut DepTable): vm.Error!void {
    _ = try infos.RegisterIntrinsic(0, 100, 0)
    _ = try infos.MakePrototype(200, 100, at)
    _ = try infos.MakePrototype(300, 200, at)
    _ = try infos.MakePrototype(400, 300, at)
    _ = try infos.MakePrototype(500, 100, at)
    shapes: [5]u32 = [100, 200, 300, 400, 500]
    for i in 0..5 {
        cell := [try infos.ChainCell(shapes[i], at) else { InvalidCellId }]
        if !(try at.ValidateCode(deps, Trunc[u32](i) +% 1, 1, cell[0..1])) {
            fail vm.RangeError
        }
    }
}

test "L3-11 VC4: each layout change of a prototype invalidates its chain cell and every chain cell below it" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var deps := try DepTable.New(1024, 64)
    defer deps.Release()
    var at := try AssumptionTable.New(&a, 1024, 512)
    defer at.Release()
    var infos := ProtoInfoTable.New(&a)
    defer infos.Release()
    try BuildTree(mut infos, mut at, mut deps)
    Assert(infos.CellOf(infos.InfoOf(100) else { 99 }) == ChainCellBase)
    cell_a := try infos.ChainCell(200, mut at) else { InvalidCellId }
    cell_c := try infos.ChainCell(500, mut at) else { InvalidCellId }

    // A changes layout (200 -> 210): A, B and D break, O and C hold; the info follows A to its new shape.
    Assert(try infos.OnLayoutChange(200, 210, mut at, &deps, 1) == 3)
    Assert(deps.Get(2) == DepInvalid && deps.Get(3) == DepInvalid && deps.Get(4) == DepInvalid)
    Assert(deps.Get(1) == DepValid && deps.Get(5) == DepValid && at.IsValid(cell_c))
    Assert(infos.InfoOf(200).IsNone() && infos.InfoOf(210).IsSome())
    // The cell is re-made lazily, a fresh number (VC1).
    fresh_a := try infos.ChainCell(210, mut at) else { InvalidCellId }
    Assert(fresh_a != cell_a && at.IsValid(fresh_a) && !at.IsValid(cell_a))

    // Each further change breaks again: D alone (a leaf), then O, the whole tree, the fixed cell included.
    _ = try infos.ChainCell(400, mut at)
    Assert(try infos.OnLayoutChange(400, 410, mut at, &deps, 2) == 1)
    Assert(try infos.OnLayoutChange(100, 110, mut at, &deps, 3) == 3)
    Assert(!at.IsValid(ChainCellBase) && !at.IsValid(cell_c) && deps.Get(1) == DepInvalid && deps.Get(5) == DepInvalid)
    // A broken intrinsic chain cell is never valid again; its info re-makes a dynamic one.
    o_cell := try infos.ChainCell(110, mut at) else { InvalidCellId }
    Assert(o_cell >= DynamicCellBase && at.IsValid(o_cell))
    // A shape that names no prototype of the realm changes nothing.
    Assert(try infos.OnLayoutChange(999, 998, mut at, &deps, 4) == 0)
}

test "L3-11 VC4: [[SetPrototypeOf]] moves a prototype's subtree and refuses a cycle" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var deps := try DepTable.New(1024, 64)
    defer deps.Release()
    var at := try AssumptionTable.New(&a, 1024, 512)
    defer at.Release()
    var infos := ProtoInfoTable.New(&a)
    defer infos.Release()
    try BuildTree(mut infos, mut at, mut deps)

    // B moves under C: B and D break; afterwards a change of C reaches them and a change of A does not.
    Assert(try infos.OnSetPrototype(300, 310, 500, mut at, &deps, 1) == 2)
    b_cell := try infos.ChainCell(310, mut at) else { InvalidCellId }
    d_cell := try infos.ChainCell(400, mut at) else { InvalidCellId }
    Assert(try infos.OnLayoutChange(200, 210, mut at, &deps, 2) == 1)
    Assert(at.IsValid(b_cell) && at.IsValid(d_cell))
    Assert(try infos.OnLayoutChange(500, 510, mut at, &deps, 3) == 3)
    Assert(!at.IsValid(b_cell) && !at.IsValid(d_cell))

    // C under D, its own user's user, is a cycle: refused, and nothing changes.
    c_cell := try infos.ChainCell(510, mut at) else { InvalidCellId }
    Assert((infos.OnSetPrototype(510, 520, 400, mut at, &deps, 4) else { u32(0xFFFF_FFFF) }) == 0xFFFF_FFFF)
    Assert(at.IsValid(c_cell) && infos.InfoOf(510).IsSome())
    // To null: C leaves O's users, so a change of O no longer reaches it.
    Assert(try infos.OnSetPrototype(510, 520, 0, mut at, &deps, 5) == 1)
    c2 := try infos.ChainCell(520, mut at) else { InvalidCellId }
    a_cell := try infos.ChainCell(210, mut at) else { InvalidCellId }
    Assert(try infos.OnLayoutChange(100, 110, mut at, &deps, 6) == 2)
    Assert(!at.IsValid(a_cell) && at.IsValid(c2))
}

test "L3-11 S15: a cache entry dies with its chain cell, and stays dead when the number is given out again" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var deps := try DepTable.New(1024, 64)
    defer deps.Release()
    var at := try AssumptionTable.New(&a, 1024, 512)
    defer at.Release()
    var infos := ProtoInfoTable.New(&a)
    defer infos.Release()
    try BuildTree(mut infos, mut at, mut deps)
    var cache := try ProtoLookupCache.New(&a, 64)
    defer cache.Release()

    // A receiver of shape 7000 whose prototype is B (300): key 41 found on A, one hop up; key 42 absent.
    b_cell := try infos.ChainCell(300, mut at) else { InvalidCellId }
    o_cell := ChainCellBase
    cache.Store(7000, 41, &at, b_cell, ProtoCacheHit(found: true, holder_depth: 2, desc_idx: 5))
    cache.Store(7000, 42, &at, b_cell, ProtoCacheHit(found: false, holder_depth: 0, desc_idx: 0))
    cache.Store(7100, 41, &at, o_cell, ProtoCacheHit(found: true, holder_depth: 1, desc_idx: 1))
    hit := cache.Lookup(7000, 41, &at) else {
        Assert(false)
        return
    }
    Assert(hit.found && hit.holder_depth == 2 && hit.desc_idx == 5)
    Assert(!(cache.Lookup(7000, 42, &at) else { ProtoCacheHit(found: true, holder_depth: 0, desc_idx: 0) }).found)
    Assert(cache.Lookup(7000, 43, &at).IsNone() && cache.Lookup(7001, 41, &at).IsNone())

    // A's layout changes: B's cell breaks, so both entries under it die; the one under O's cell lives.
    _ = try infos.OnLayoutChange(200, 210, mut at, &deps, 1)
    Assert(cache.Lookup(7000, 41, &at).IsNone() && cache.Lookup(7000, 42, &at).IsNone())
    Assert(cache.Lookup(7100, 41, &at).IsSome())

    // Once the epoch passes, B's old number is given out again, valid; the stale entries still miss.
    Assert(try at.ReclaimRetired(2) >= 1)
    var reused := try at.AllocCell()
    for reused != b_cell {
        reused = try at.AllocCell()
    }
    Assert(at.IsValid(b_cell) && cache.Lookup(7000, 41, &at).IsNone() && cache.Lookup(7000, 42, &at).IsNone())
    // B's info does not take the reused number for its own: its chain cell is re-made, a fresh one.
    Assert((try infos.ChainCell(300, mut at) else { InvalidCellId }) != b_cell)
}

/// Two realms' dependency tables, routed by realm id 1 and 2 (the cluster's router in small).
linear view struct TwoRealms {
    d1: DepTable
    d2: DepTable
}

impl DepRouter for TwoRealms {
    MarkInvalid(&self, realm_id: u32, code_index: u32) {
        if realm_id == 1 {
            _ = self.d1.Set(code_index, DepInvalid)
        } else if realm_id == 2 {
            _ = self.d2.Set(code_index, DepInvalid)
        }
    }
}

NewTwoRealms(): vm.Error!TwoRealms {
    d1 := try DepTable.New(4096, 1024)
    onerr d1.Release()
    d2 := try DepTable.New(4096, 1024)
    return TwoRealms(d1: d1, d2: d2)
}

TwoRealms.Release(self) {
    TwoRealms(d1, d2) := self
    d1.Release()
    d2.Release()
}

test "L3-11 S17: generalizing an entry breaks its cluster cell in every realm, then publishes it" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var rs := try NewTwoRealms()
    defer rs.Release()
    var cluster := try AssumptionTable.New(&a, 1024, 512)
    defer cluster.Release()
    var fb := try shape.FeedbackBytes.New()
    defer fb.Release()
    var fc := try FieldFeedbackCells.New()
    defer fc.Release()

    run := try fb.AllocRun(8)
    Assert(try fb.AllocRun(4) == run +% 8)
    Assert(fb.Read(run) == 0 && fb.NeedsGeneralize(run, FeedbackInt32))
    // The initializing store of an int32: no code relies on the entry yet.
    Assert(try fc.Generalize(&fb, run, FeedbackInt32, mut cluster, &rs, 1))
    Assert(!fb.NeedsGeneralize(run, FeedbackInt32) && !(try fc.Generalize(&fb, run, FeedbackInt32, mut cluster, &rs, 1)))

    // Code 7, compiled on "x is int32 and const", is validated in both realms on the entry's cluster cell.
    cell := try fc.CellFor(&fb, run, mut cluster)
    Assert(cell >= DynamicCellBase && try fc.CellFor(&fb, run, mut cluster) == cell)
    cells := [cell]
    Assert(try cluster.ValidateCode(mut rs.d1, 7, 1, cells[0..1]))
    Assert(try cluster.ValidateCode(mut rs.d2, 7, 2, cells[0..1]))

    // A double stored after initialization generalizes it: both realms' bytes are set, the cell is gone, and the next
    // reliance gets a fresh one.
    Assert(fb.NeedsGeneralize(run, FeedbackDouble | FeedbackMutated))
    Assert(try fc.Generalize(&fb, run, FeedbackDouble | FeedbackMutated, mut cluster, &rs, 2))
    Assert(fb.Read(run) == (FeedbackInt32 | FeedbackDouble | FeedbackMutated))
    Assert(rs.d1.Get(7) == DepInvalid && rs.d2.Get(7) == DepInvalid && !cluster.IsValid(cell))
    Assert(try fc.CellFor(&fb, run, mut cluster) != cell)
    // A neighbouring entry is untouched, and an entry past the table is refused.
    Assert(fb.Read(run +% 1) == 0)
    Assert(fc.Generalize(&fb, 0x00FF_FFFF, FeedbackInt32, mut cluster, &rs, 3) else { true })
}

/// Entries the order test generalizes, one dependent code object each.
const OrderEntries: u32 = 1024

/// Waits for each entry to read generalized with acquire order, as agent A's store path does, then checks that the
/// dependency byte of its dependent is already set in both realms (S17's guarantee).
ObserveTask(fb: &shape.FeedbackBytes, rs: &TwoRealms, base: u32, errors: &atomic.Atomic[u32]) {
    for i in 0..OrderEntries {
        var spins: u64 = 0
        for (fb.Read(base +% i) & FeedbackDouble) == 0 {
            // A writer that failed never publishes: give up rather than hang the test.
            spins = spins +% 1
            if spins > 1_000_000_000 {
                // acq_rel; as above
                _ = errors.FetchAdd(1, atomic.AcqRel)
                return
            }
            atomic.Pause()
        }
        if rs.d1.Get(i) != DepInvalid || rs.d2.Get(i) != DepInvalid {
            // acq_rel; as above
            _ = errors.FetchAdd(1, atomic.AcqRel)
        }
    }
}

ObserveCarrier(d_io: Io, fb: &shape.FeedbackBytes, rs: &TwoRealms, base: u32, errors: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go ObserveTask(fb, rs, base, errors)
    }
}

test "L3-11 S17: an acquire reader that sees a generalized entry also sees its dependency bytes set" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var rs := try NewTwoRealms()
    defer rs.Release()
    var cluster := try AssumptionTable.New(&a, 4096, 512)
    defer cluster.Release()
    var fb := try shape.FeedbackBytes.New()
    defer fb.Release()
    var fc := try FieldFeedbackCells.New()
    defer fc.Release()

    // Entry base + i holds int32s, and code i, validated in both realms, relies on it.
    base := try fb.AllocRun(OrderEntries)
    for i in 0..OrderEntries {
        _ = try fc.Generalize(&fb, base +% i, FeedbackInt32, mut cluster, &rs, 0)
        cells := [try fc.CellFor(&fb, base +% i, mut cluster)]
        Assert(try cluster.ValidateCode(mut rs.d1, i, 1, cells[0..1]))
        Assert(try cluster.ValidateCode(mut rs.d2, i, 2, cells[0..1]))
    }
    errors := atomic.Atomic[u32].New(0)
    // The observer runs on a carrier of its own while this task, as agent B, generalizes the entries in order under
    // the code lock its `mut` cluster table stands for.
    var refused: u32 = 0
    scope sh := sys.io.Scope() {
        sh.go ObserveCarrier(runtime.Dedicated(sys.io), &fb, &rs, base, &errors)
        for i in 0..OrderEntries {
            changed := fc.Generalize(&fb, base +% i, FeedbackDouble, mut cluster, &rs, 1) else {
                false
            }
            if !changed {
                refused = refused +% 1
            }
        }
    }
    Assert(refused == 0)
    // acquire; pairs with the AcqRel FetchAdds in the tasks
    Assert(errors.Load(atomic.Acquire) == 0)
}
