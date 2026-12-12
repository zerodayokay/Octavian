// Keep collisions independent at the minimum embedder-selected capacity.

test "property IC collisions retain both identities and check dynamic atoms and realms" (sys: &System) {
    var ric := RayIcCache.New(sys.arena)
    Assert(ric.SetPropCapacity(MinPropIcCap))
    fn_a: u32 = 7
    fn_b := fn_a +% Trunc[u32](MinPropIcCap)
    pc: u32 = 42
    atom: u32 = 88
    rid: u32 = 3
    var arm := EmptyPropIcEntry
    arm.kind = PropKindOwnInline
    arm.shape_id = 1
    Assert(LookupPropSlot(ric.props.Items(), fn_a, pc, rid, 0) < 0)
    first := ric.ReservePropSlot(fn_a, pc, rid, 0)
    Assert(LookupPropSlot(ric.props.Items(), 0, 0, 0, 0) < 0)
    ric.AttachPropEntry(first, fn_a, pc, 1, rid, arm)
    // Both function ids map to the same preferred slot at this capacity.
    Assert(ric.PropSlot(fn_b, pc) == first)
    second := ric.ReservePropSlot(fn_b, pc ^ atom, rid, atom)
    Assert(second == (first ^ 1))
    ric.AttachPropEntry(second, fn_b, pc ^ atom, atom, rid, arm)
    Assert(LookupPropSlot(ric.props.Items(), fn_a, pc, rid, 0) == first)
    Assert(LookupPropSlot(ric.props.Items(), fn_b, pc ^ atom, rid, atom) == second)
    Assert(LookupPropSlot(ric.props.Items(), fn_b, pc ^ atom, rid +% 1, atom) < 0)
    Assert(LookupPropSlot(ric.props.Items(), fn_b, pc ^ atom, rid, atom +% 1) < 0)
    Assert(ric.ReservePropSlot(fn_b, pc ^ atom, rid, atom) == second)
    Assert(ric.props.Len() == MinPropIcCap)
}
