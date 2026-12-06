// Why: committed dependency leaf validation must prevent bounds aliasing, enforce acquire visibility, and roll back cleanly on allocation errors.
// What: tests for ReadCommittedDep bounds, ValidateCommittedRealmLeaf ordering, OOM rollback preserving prior code heads, and ValidatePendingNoDebugLeaf.
// How: verifies both single-threaded rollback state and cross-carrier Acquire/Release dependency publication.

import oct_base.hash
import oct_platform.vm
import std.atomic
import std.runtime

DepTestRead(deps: &DepTable, index: u32): u8 {
    return deps.ReadCommittedDep(index) else { 0xFF }
}

test "JR1b J38 committed realm leaf does not alias or grow and never resurrects" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    deps := try DepTable.New(128, 64)
    defer deps.Release()
    var cells := try AssumptionTable.New(&a, 512, 256)
    defer cells.Release()
    empty: [0]u64 = []

    Assert((try cells.ValidateCommittedRealmLeaf(&deps, 7, 1, empty[..])))
    Assert(!(try cells.ValidateCommittedRealmLeaf(&deps, 71, 1, empty[..])))
    Assert(!(try cells.ValidateCommittedRealmLeaf(&deps, 0xFFFF_FFFF, 1, empty[..])))
    Assert(deps.ReadCommittedDep(71).IsNone() && deps.CommittedLen() == 64)
    Assert(DepTestRead(&deps, 7) == DepValid)
    Assert(!(try cells.ValidateCommittedRealmLeaf(&deps, 7, 1, empty[..])))
    Assert(DepTestRead(&deps, 7) == DepValid)

    old := try cells.AllocCell()
    stale := [cells.Stamp(old)]
    Assert(cells.BreakCommittedRealmCell(&deps, 1, stale[0], 1))
    Assert((try cells.ReclaimRetired(2)) == 1)
    Assert((try cells.AllocCell()) == old)
    Assert(!(try cells.ValidateCommittedRealmLeaf(&deps, 9, 1, stale[..])))
    Assert(DepTestRead(&deps, 9) == DepInvalid)
    fresh := [cells.Stamp(old)]
    Assert(!cells.BreakCommittedRealmCell(&deps, 1, stale[0], 3))
    Assert(cells.IsValidStamp(fresh[0]))
    Assert(!(try cells.ValidateCommittedRealmLeaf(&deps, 9, 1, fresh[..])))
    Assert(DepTestRead(&deps, 9) == DepInvalid)
}

test "JR1b CT12.2 leaf registers real realm dependents before publishing VALID" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    d1 := try DepTable.New(128, 64)
    defer d1.Release()
    d2 := try DepTable.New(128, 64)
    defer d2.Release()
    var r1 := try AssumptionTable.New(&a, 512, 256)
    defer r1.Release()
    var r2 := try AssumptionTable.New(&a, 512, 256)
    defer r2.Release()

    c1 := ProtectorArrayIterator
    c2 := ProtectorNoElements
    in_r1 := [r1.Stamp(c1), r1.Stamp(c2), r1.Stamp(c1)]
    in_r2 := [r2.Stamp(c1), r2.Stamp(c2)]
    unrelated := [r1.Stamp(c2)]
    Assert(try r1.ValidateCommittedRealmLeaf(&d1, 10, 1, in_r1[..]))
    Assert(try r2.ValidateCommittedRealmLeaf(&d2, 10, 2, in_r2[..]))
    Assert(try r1.ValidateCommittedRealmLeaf(&d1, 20, 1, unrelated[..]))
    Assert(DepTestRead(&d1, 10) == DepValid && DepTestRead(&d2, 10) == DepValid)

    Assert(r1.BreakCommittedRealmCell(&d1, 1, in_r1[0], 1))
    Assert(DepTestRead(&d1, 10) == DepInvalid)
    Assert(DepTestRead(&d1, 20) == DepValid && DepTestRead(&d2, 10) == DepValid)
    Assert(!(try r1.ValidateCommittedRealmLeaf(&d1, 30, 1, in_r1[..])))
    Assert(DepTestRead(&d1, 30) == DepInvalid)
    Assert(r1.BreakCommittedRealmCell(&d1, 1, in_r1[1], 2))
    Assert(DepTestRead(&d1, 20) == DepInvalid && DepTestRead(&d2, 10) == DepValid)
}

DepExpectOutOfMemory(cells: mut AssumptionTable, deps: &DepTable, index: u32, stamps: []u64): bool {
    _ = cells.ValidateCommittedRealmLeaf(deps, index, 1, stamps) else err {
        return match err {
            OutOfMemory { true }
            _ { false }
        }
    }
    return false
}

test "JR1b a refused map head publishes INVALID without linking a cell" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    d := try DepTable.New(128, 64)
    defer d.Release()
    var cells := try AssumptionTable.New(&a, 512, 256)
    defer cells.Release()
    capped_map := try TrustedMapU32.New(1, 1, hash.Secret.New(1, 2))
    old_map := Replace(mut cells.code_heads, capped_map)
    old_map.Release()
    stamps := [cells.Stamp(ProtectorNoElements)]
    index: u32 = 10
    Assert(DepExpectOutOfMemory(mut cells, &d, index, stamps[..]))
    Assert(DepTestRead(&d, index) == DepInvalid && !cells.code_heads.Has(index))
    Assert(cells.edges_len == 0 && cells.metas.Get(0).head == 0)
}

test "JR1b edge allocation failure rolls back new links and preserves any prior code head" (sys: &System) {
    for keep_head in [false, true] {
        var a := try Arena.New(sys.heap)
        defer a.Free()
        d := try DepTable.New(128, 64)
        defer d.Release()
        var cells := try AssumptionTable.New(&a, 512, 256)
        defer cells.Release()
        capped_edges := try vm.TrustedTable[DepEdge].New(4, 4, EmptyEdge)
        old_edges := Replace(mut cells.edges, capped_edges)
        old_edges.Release()
        index: u32 = 10
        if keep_head {
            Assert(try cells.AddDependent(ProtectorNoElements, index, 1))
        }
        shared := [cells.Stamp(ProtectorArrayIterator)]
        Assert(try cells.ValidateCommittedRealmLeaf(&d, 13, 1, shared[..]))
        // The failed registration starts by reusing free slots and then fills the remaining edge capacity.
        Assert(try cells.AddDependent(ProtectorArraySpecies, 11, 1))
        Assert(try cells.AddDependent(ProtectorTypedArraySpecies, 11, 1))
        try cells.RemoveCodeDependents(11)
        old_head := cells.code_heads.Get(index) else { u32(0) }
        shared_head := cells.metas.Get(1).head
        old_len := cells.edges_len
        old_free := [cells.free_edges.Get(0), cells.free_edges.Get(1)]

        var stamps: [256]u64 = [0; 256]
        stamps[0] = shared[0]
        stamps[1] = cells.Stamp(ProtectorNoElements)
        for i in 2..stamps.Len() {
            stamps[i] = cells.Stamp(Trunc[u32](i))
        }
        Assert(DepExpectOutOfMemory(mut cells, &d, index, stamps[..]))
        Assert(DepTestRead(&d, index) == DepInvalid && cells.code_heads.Has(index) == keep_head)
        Assert(cells.edges_len == old_len && cells.free_edges_len == 2)
        Assert(cells.free_edges.Get(0) == old_free[0] && cells.free_edges.Get(1) == old_free[1])
        Assert(cells.metas.Get(0).head == old_head && cells.metas.Get(1).head == shared_head)
        Assert(cells.edges.Get(shared_head -% 1).prev_in_cell == 0)
        for i in 2..Cast[int](DynamicCellBase) {
            Assert(cells.metas.Get(Trunc[u32](i)).head == 0)
        }
        if head := cells.code_heads.Get(index) {
            Assert(head == old_head)
        }
        // The restored free slots can be reused by another code object.
        reuse := [cells.Stamp(ProtectorArraySpecies), cells.Stamp(ProtectorTypedArraySpecies)]
        Assert(try cells.ValidateCommittedRealmLeaf(&d, 12, 1, reuse[..]))
        Assert(cells.BreakCommittedRealmCell(&d, 1, reuse[0], 1))
        Assert(DepTestRead(&d, 12) == DepInvalid && DepTestRead(&d, 13) == DepValid)
        Assert(cells.BreakCommittedRealmCell(&d, 1, shared[0], 2))
        Assert(DepTestRead(&d, 13) == DepInvalid)
    }
}

DepObservePublished(d_io: Io, deps: &DepTable, phase: &atomic.Atomic[u32], observed: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go DepReadPublished(deps, phase, observed)
    }
}

DepReadPublished(deps: &DepTable, phase: &atomic.Atomic[u32], observed: &atomic.Atomic[u32]) {
    var spins: u64 = 0
    for spins < 100_000_000 {
        if DepTestRead(deps, 7) == DepValid {
            // Relaxed: the dependency-byte load, not this witness, orders the observation.
            observed.Store(phase.Load(atomic.Relaxed), atomic.Relaxed)
            return
        }
        atomic.Pause()
        spins = spins +% 1
    }
}

test "JR1b J38 acquire dependency read sees writes before VALID publication" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    d := try DepTable.New(128, 64)
    defer d.Release()
    var cells := try AssumptionTable.New(&a, 512, 256)
    defer cells.Release()
    stamps := [cells.Stamp(ProtectorNoElements)]
    phase := atomic.Atomic[u32].New(0)
    observed := atomic.Atomic[u32].New(0)
    var valid := false
    scope s := sys.io.Scope() {
        s.go DepObservePublished(runtime.Dedicated(sys.io), &d, &phase, &observed)
        // Relaxed: only the dependency byte publishes the preceding write to the observer.
        phase.Store(1, atomic.Relaxed)
        valid = cells.ValidateCommittedRealmLeaf(&d, 7, 1, stamps[..]) else { false }
    }
    // Relaxed: the observer has joined.
    Assert(valid && observed.Load(atomic.Relaxed) == 1)
}

test "J32 pending NoDebug leaf leaves the byte and lists untouched on failure" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    deps := try DepTable.New(128, 64)
    defer deps.Release()
    var cells := try AssumptionTable.New(&a, 512, 256)
    defer cells.Release()
    id := try cells.AllocCell()
    stale := cells.Stamp(id)
    Assert(cells.BreakCommittedRealmCell(&deps, 7, stale, 1))
    Assert((try cells.ReclaimRetired(2)) == 1)
    Assert((try cells.AllocCell()) == id)
    stamp := cells.Stamp(id)
    index: u32 = 10
    Assert(stamp != stale && cells.IsValidStamp(stamp))
    Assert(!(try cells.ValidatePendingNoDebugLeaf(&deps, index, 7, stale)))
    Assert(!(try cells.ValidatePendingNoDebugLeaf(&deps, index, 7, cells.Stamp(ProtectorNoElements))))
    Assert(!(try cells.ValidatePendingNoDebugLeaf(&deps, 74, 7, stamp)))
    Assert(DepTestRead(&deps, index) == DepUnvalidated && !cells.code_heads.Has(index))

    capped_edges := try vm.TrustedTable[DepEdge].New(1, 1, EmptyEdge)
    old_edges := Replace(mut cells.edges, capped_edges)
    cells.edges_len = 1
    failed := match cells.ValidatePendingNoDebugLeaf(&deps, index, 7, stamp) {
        err(OutOfMemory) { true }
        _ { false }
    }
    Assert(failed && DepTestRead(&deps, index) == DepUnvalidated && !cells.code_heads.Has(index))
    Assert(cells.edges_len == 1 && cells.metas.Get(id).head == 0)
    prev_capped := Replace(mut cells.edges, old_edges)
    prev_capped.Release()
    cells.edges_len = 0
    Assert(try cells.ValidatePendingNoDebugLeaf(&deps, index, 7, stamp))
    Assert(DepTestRead(&deps, index) == DepValid)
    Assert(cells.BreakCommittedRealmCell(&deps, 7, stamp, 3))
    Assert(DepTestRead(&deps, index) == DepInvalid)
}
