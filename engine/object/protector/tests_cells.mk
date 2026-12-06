// Why: realm-scoped and cluster-scoped assumption invalidations must mark exactly the affected realms' dependency tables.
// What: ThreeRealms test router and tests for realm cell isolation, cluster cell multi-realm routing, intrinsic chain cells, and [[IsHTMLDDA]] agent-wide breaks.
// How: simulates three realms with shared and per-realm code objects and verifies exact dependency byte transitions.

import oct_platform.vm

/// Three realms' dependency tables, routed by realm id 1, 2, 3: the cluster's router in small (A-21).
linear view struct ThreeRealms {
    d1: DepTable
    d2: DepTable
    d3: DepTable
}

impl DepRouter for ThreeRealms {
    MarkInvalid(&self, realm_id: u32, code_index: u32) {
        if realm_id == 1 {
            _ = self.d1.Set(code_index, DepInvalid)
        } else if realm_id == 2 {
            _ = self.d2.Set(code_index, DepInvalid)
        } else if realm_id == 3 {
            _ = self.d3.Set(code_index, DepInvalid)
        }
    }
}

NewThreeRealms(): vm.Error!ThreeRealms {
    d1 := try DepTable.New(1024, 64)
    onerr d1.Release()
    d2 := try DepTable.New(1024, 64)
    onerr d2.Release()
    d3 := try DepTable.New(1024, 64)
    return ThreeRealms(d1: d1, d2: d2, d3: d3)
}

ThreeRealms.Release(self) {
    ThreeRealms(d1, d2, d3) := self
    d1.Release()
    d2.Release()
    d3.Release()
}

test "L3-12 CT12.4: breaking a realm cell marks only that realm's dependents" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var rs := try NewThreeRealms()
    defer rs.Release()
    var at1 := try AssumptionTable.New(&a, 1024, 512)
    defer at1.Release()
    var at2 := try AssumptionTable.New(&a, 1024, 512)
    defer at2.Release()

    // One cluster-shared code object (index 10) validated in both realms on the same fixed number, the chain cell of
    // intrinsic 3 (VC2: the same number in every realm); code 11 depends on another cell of realm 1.
    chain := [ChainCellBase +% 3]
    Assert(try at1.ValidateCode(mut rs.d1, 10, 1, chain[0..1]))
    Assert(try at2.ValidateCode(mut rs.d2, 10, 2, chain[0..1]))
    other := [try at1.AllocCell()]
    Assert(try at1.ValidateCode(mut rs.d1, 11, 1, other[0..1]))

    Assert(at1.InvalidateCell(chain[0], &rs.d1, 1))
    Assert(rs.d1.Get(10) == DepInvalid && rs.d1.Get(11) == DepValid)
    Assert(rs.d2.Get(10) == DepValid && at2.IsValid(chain[0]))
}

test "L3-12 CT12.2, A-21: breaking a cluster cell marks its dependents in every realm it lists, and no others" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var rs := try NewThreeRealms()
    defer rs.Release()
    var cluster := try AssumptionTable.New(&a, 1024, 512)
    defer cluster.Release()

    c := [try cluster.AllocCell()]
    c2 := [try cluster.AllocCell()]
    // Code 10 is validated on c by realms 1 and 2, and on c2 only by realm 3; code 20 on c2 by realm 1.
    Assert(try cluster.ValidateCode(mut rs.d1, 10, 1, c[0..1]))
    Assert(try cluster.ValidateCode(mut rs.d2, 10, 2, c[0..1]))
    Assert(try cluster.ValidateCode(mut rs.d3, 10, 3, c2[0..1]))
    Assert(try cluster.ValidateCode(mut rs.d1, 20, 1, c2[0..1]))

    Assert(cluster.InvalidateCell(c[0], &rs, 4))
    Assert(rs.d1.Get(10) == DepInvalid && rs.d2.Get(10) == DepInvalid)
    Assert(rs.d3.Get(10) == DepValid && rs.d1.Get(20) == DepValid)
    Assert(!cluster.InvalidateCell(c[0], &rs, 4))

    // Breaking c2 reaches realm 3's code 10 and realm 1's code 20, and nothing in realm 2.
    Assert(cluster.InvalidateCell(c2[0], &rs, 5))
    Assert(rs.d3.Get(10) == DepInvalid && rs.d1.Get(20) == DepInvalid && rs.d2.Get(20) == DepUnvalidated)
}

test "L3-12 CT12.4: mutating an intrinsic sets only that realm's cells" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var rs := try NewThreeRealms()
    defer rs.Release()
    var at1 := try AssumptionTable.New(&a, 1024, 512)
    defer at1.Release()
    var at2 := try AssumptionTable.New(&a, 1024, 512)
    defer at2.Release()
    var infos1 := ProtoInfoTable.New(&a)
    defer infos1.Release()
    var infos2 := ProtoInfoTable.New(&a)
    defer infos2.Release()

    // Each realm has its own intrinsics 0 (an Object.prototype) and 1 (an Array.prototype below it), with their own
    // unique shapes and the same fixed chain cells (VC2); code 10, cluster-shared, relies on intrinsic 1's chain in both.
    _ = try infos1.RegisterIntrinsic(0, 100, 0)
    _ = try infos1.RegisterIntrinsic(1, 101, 100)
    _ = try infos2.RegisterIntrinsic(0, 200, 0)
    _ = try infos2.RegisterIntrinsic(1, 201, 200)
    chain := [ChainCellBase +% 1]
    Assert(try at1.ValidateCode(mut rs.d1, 10, 1, chain[0..1]))
    Assert(try at2.ValidateCode(mut rs.d2, 10, 2, chain[0..1]))

    // Realm 1's intrinsic 0 gets a property: its chain cell and the one below it break there, and only there.
    Assert(try infos1.OnLayoutChange(100, 110, mut at1, &rs.d1, 1) == 2)
    Assert(!at1.IsValid(ChainCellBase) && !at1.IsValid(ChainCellBase +% 1) && rs.d1.Get(10) == DepInvalid)
    Assert(at2.IsValid(ChainCellBase) && at2.IsValid(ChainCellBase +% 1) && rs.d2.Get(10) == DepValid)
    Assert((infos1.RegisterIntrinsic(DynamicCellBase -% ChainCellBase, 300, 0) else { u32(0xFFFF_FFFF) }) == 0xFFFF_FFFF)
}
/// An agent's realms as an `[[IsHTMLDDA]]` break sees them: `count` of the three tables are live.
linear view struct AgentOfThree {
    count: u32
    at0: AssumptionTable
    at1: AssumptionTable
    at2: AssumptionTable
    deps: ThreeRealms
}

impl AgentRealms for AgentOfThree {
    RealmCount(&self): u32 {
        return self.count
    }
    BreakRealmCell(mut self, i: u32, cell_id: u32, current_epoch: u64): bool {
        if i == 0 {
            return self.at0.InvalidateCell(cell_id, &self.deps.d1, current_epoch)
        }
        if i == 1 {
            return self.at1.InvalidateCell(cell_id, &self.deps.d2, current_epoch)
        }
        return self.at2.InvalidateCell(cell_id, &self.deps.d3, current_epoch)
    }
}

AgentOfThree.Release(self) {
    AgentOfThree(count, at0, at1, at2, deps) := self
    _ = count
    at0.Release()
    at1.Release()
    at2.Release()
    deps.Release()
}

test "L3-12 06 11.5: the agent's first [[IsHTMLDDA]] object breaks the realm cell in each of its realms" (sys: &System) {
    Assert(NoHtmlDdaCell >= ProtectorCount && NoHtmlDdaCell < ChainCellBase)
    var a := try Arena.New(sys.heap)
    defer a.Free()
    at0 := try AssumptionTable.New(&a, 1024, 512)
    onerr at0.Release()
    at1 := try AssumptionTable.New(&a, 1024, 512)
    onerr at1.Release()
    at2 := try AssumptionTable.New(&a, 1024, 512)
    onerr at2.Release()
    deps := try NewThreeRealms()
    var ag := AgentOfThree(count: 2, at0: at0, at1: at1, at2: at2, deps: deps)
    defer ag.Release()
    dda := [NoHtmlDdaCell]
    Assert(try ag.at0.ValidateCode(mut ag.deps.d1, 5, 1, dda[0..1]))
    Assert(try ag.at1.ValidateCode(mut ag.deps.d2, 5, 2, dda[0..1]))

    var watch := NoHtmlDdaYet
    Assert(!watch.Seen())
    Assert(watch.OnHtmlDdaObject(mut ag, 1) == 2)
    Assert(watch.Seen() && !ag.at0.IsValid(NoHtmlDdaCell) && !ag.at1.IsValid(NoHtmlDdaCell))
    Assert(ag.deps.d1.Get(5) == DepInvalid && ag.deps.d2.Get(5) == DepInvalid)
    // Only the first object breaks anything.
    Assert(watch.OnHtmlDdaObject(mut ag, 2) == 0)
    // A realm the agent makes later starts with the cell broken; before the first object, none does.
    ag.count = 3
    Assert(!NoHtmlDdaYet.OnNewRealm(mut ag, 2, 3) && ag.at2.IsValid(NoHtmlDdaCell))
    Assert(watch.OnNewRealm(mut ag, 2, 3) && !ag.at2.IsValid(NoHtmlDdaCell))
}
