// Why: staged NoDebug diagnostic registration must check bounds, respect cell generation stamps, and roll back on edge allocation failure.
// What: tests for StagedClusterNoDebug registration, generation reuse rejection, and failure rollback.
// How: drives StagedClusterNoDebug through valid registration, post-retirement stamp checks, and invalidation.

import oct_platform.vm

test "J32 staged cluster cell registers the exact committed byte and realm" (sys: &System) {
    a := sys.arena
    refused := match StagedClusterNoDebug.New(a, 7, 256, 512, 256) {
        ok(owner) { !owner.Release(0) }
        err(e) {
            match e {
                vm.RangeError { true }
                _ { false }
            }
        }
    }
    Assert(refused)
    var cell := try StagedClusterNoDebug.New(a, 7, 19, 512, 256)
    Assert(cell.deps.Set(20, DepValid))
    Assert(cell.Register() else { false })
    edge := cell.assumptions.edges.Get(0)
    Assert(edge.on_cell && edge.cell == Trunc[u32](cell.stamp) && edge.realm == 7 && edge.code == 19)
    Assert((cell.State() else { 0xFF }) == DepValid && cell.Break(1))
    Assert((cell.State() else { 0xFF }) == DepInvalid && cell.deps.Get(20) == DepValid)
    Assert(cell.Release(2))
}

test "J32 staged cluster cell checks its generation after number reuse" (sys: &System) {
    a := sys.arena
    var cell := try StagedClusterNoDebug.New(a, 7, 19, 512, 256)
    defer { _ = cell.Release(6) }
    old := cell.stamp
    id := Trunc[u32](old)
    Assert(id >= DynamicCellBase && cell.assumptions.IsValidStamp(old))
    Assert(cell.Break(1))
    Assert((try cell.assumptions.ReclaimRetired(2)) == 1)
    Assert((try cell.assumptions.AllocCell()) == id)
    fresh := cell.assumptions.Stamp(id)
    Assert(fresh != old && cell.assumptions.IsValidStamp(fresh))
    Assert(!cell.Break(3) && cell.assumptions.IsValidStamp(fresh))
    Assert(!(try cell.Register()))
    Assert((cell.State() else { 0xFF }) == DepInvalid)
    Assert(cell.assumptions.IsValidStamp(fresh))
}

test "J32 staged cluster edge allocation failure invalidates and rolls back" (sys: &System) {
    a := sys.arena
    index: u32 = 19
    var cell := try StagedClusterNoDebug.New(a, 7, index, 512, 256)
    defer { _ = cell.Release(2) }
    capped_edges := try vm.TrustedTable[DepEdge].New(1, 1, EmptyEdge)
    prev_edges := Replace(mut cell.assumptions.edges, capped_edges)
    prev_edges.Release()
    cell.assumptions.edges_len = 1
    oom := match cell.Register() {
        ok(_) { false }
        err(e) {
            match e {
                OutOfMemory { true }
                _ { false }
            }
        }
    }
    Assert(oom && !(try cell.Register()))
    Assert((cell.State() else { 0xFF }) == DepInvalid)
    Assert(!cell.assumptions.code_heads.Has(index) && cell.assumptions.edges_len == 1)
    Assert(cell.assumptions.metas.Get(Trunc[u32](cell.stamp)).head == 0)
}
