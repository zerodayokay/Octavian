// regression: an embedder sizes the Ray Property IC table before its first probe; the
// table then has exactly that many sites, every slot index stays inside it, and the size can no
// longer change (JIT code may hold slot indices).

/// A small table, as each Velox app worker asks for.
const Vx23Sites: int = 512

/// `(fn_index, pc)` pairs swept to check every slot index stays inside the table.
const Vx23SweepSites: u32 = 4096

test "SetPropCapacity sizes the Property IC table once, before its first probe" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ric := RayIcCache.New(&arena)
    Assert(!ric.SetPropCapacity(Vx23Sites + 1))
    Assert(!ric.SetPropCapacity(MinPropIcCap / 2))
    Assert(!ric.SetPropCapacity(PropIcCap * 2))
    Assert(ric.SetPropCapacity(Vx23Sites))
    for k in 0..Vx23SweepSites {
        slot := ric.PropSlot(k, k *% 7)
        Assert(slot >= 0 && slot < Vx23Sites)
    }
    Assert(ric.props.Len() == Vx23Sites)
    Assert(!ric.SetPropCapacity(MinPropIcCap))
    Assert(ric.props.Len() == Vx23Sites)
}
