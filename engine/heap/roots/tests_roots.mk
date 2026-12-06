// Why: verifies capability minting/pairing checks, handle sizes, copyable `Ref`/`Local` semantics, linear `Global` release, and slice splitting.
// What: tests for `Heap.New`, `Heap.Of`, `NoScript`, `Ref`, `RefValue`, `Local`, `Roots`, `GlobalTable`, `SplitValuesAt`, and `ValueChunksMut`.
// How: tests valid and mismatched `Cx`/`AgentPoke` pairs, reborrows across allocations, and verifies disjoint mutable value-slice splits.

import cx
import trusted
import word

ReadIdx(h: &Heap, r: Ref[StrTag]): u32 {
    _ = h.TouchMarker()
    return r.Index()
}

// Mints a Heap from `c` and `ap` and writes the Cx through it; false when the mint is refused.
MintAndWrite(c: mut cx.Cx, ap: trusted.AgentPoke): bool {
    var h := Heap.New(c, ap) else {
        return false
    }
    h.CxMut().js_depth = 7
    return h.AgentPoke().Pairs(h.Cx())
}

AddTwoRefs(a: Ref[StrTag], b: Ref[StrTag]): u32 {
    return a.Index() +% b.Index()
}

SimulateCollect(h: mut Heap, sc: &Roots, a: Local[StrTag], b: Local[StrTag]): ?Local[StrTag] from sc {
    // Mutate Cx through mut Heap (simulating a safepoint/collection) while Local handles survive.
    h.CxMut().js_depth = h.Cx().js_depth +% 1
    ra := sc.Deref(&*h, a)
    rb := sc.Deref(&*h, b)
    sum := ra.Index() +% rb.Index()
    return sc.RootIndex[StrTag](sum)
}

AllocWithNoScript(ns: mut NoScript, data_view: []u8): u64 {
    _ = ns.TouchMarker()
    ns.CxMut().alloc_top = ns.Cx().alloc_top +% Trunc[uint](data_view.Len())
    var sum: u64 = 0
    for b in data_view {
        sum = sum +% u64(b)
    }
    return sum
}

test "roots L0-07 handle sizes match MKH-14 and 02 section 6" {
    Assert(Layer() >= 6)
    Assert(SizeOf[Ref[CellTag]]() == 4)
    Assert(SizeOf[Ref[StrTag]]() == 4)
    Assert(SizeOf[Local[CellTag]]() == 4)
    Assert(SizeOf[Local[word.Value]]() == 4)
    Assert(SizeOf[Global[CellTag]]() == 4)
    Assert(SizeOf[Global[word.Value]]() == 4)
    Assert(SizeOf[RefValue]() == 8)
}

test "roots two-signature rule, plain view copy, non-carrier Cell Heap, and linear Global" {
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    var h := Heap.Of(mut c)
    sc := Roots.New()

    // Non-carrier Cell[u8] interior mutation works through &Heap without mut view (PR #13).
    r := MakeRef[StrTag](&h, 100)
    // Plain view `Ref[T]` is copyable across multiple calls without moving out.
    Assert(ReadIdx(&h, r) == 100)
    Assert(AddTwoRefs(r, r) == 200)
    Assert(h.Marker() == 1)

    // Root into &Roots, then pass Local handles across a mut Heap safepoint call.
    loc_a := sc.Root(r) else {
        Assert(false)
        return
    }
    loc_b := sc.RootIndex[StrTag](250) else {
        Assert(false)
        return
    }
    loc_sum := SimulateCollect(mut h, &sc, loc_a, loc_b) else {
        Assert(false)
        return
    }
    Assert(h.Cx().js_depth == 1)
    r_sum := sc.Deref(&h, loc_sum)
    Assert(r_sum.Index() == 350)

    // RefValue (8B) and Local[word.Value] (4B) round-trip across mut Heap.
    rv := MakeRefValue(&h, word.Box(42.5))
    Assert(rv.Word() == word.Box(42.5))
    lv := sc.RootValue(rv) else {
        Assert(false)
        return
    }
    h.CxMut().js_depth = 2
    rv2 := sc.DerefValue(&h, lv)
    Assert(rv2.Word() == word.Box(42.5))

    // Root rewrite simulates moving nursery updating a rooted slot.
    Assert(sc.RewriteSlot(loc_a.Slot(), 777))
    Assert(sc.Deref(&h, loc_a).Index() == 777)

    // Linear Global[T] and Global[word.Value] round-trip, slot accounting, reuse, and explicit Release.
    var globals := GlobalTable.New()
    Assert(globals.Len() == 0)
    g := globals.Insert[ObjTag](900) else {
        Assert(false)
        return
    }
    gw := globals.InsertWord(word.Box(-12.5)) else {
        globals.Release(g)
        Assert(false)
        return
    }
    Assert(globals.Len() == 2)
    Assert(globals.Deref(&h, &g).Index() == 900)
    Assert(globals.DerefValue(&h, &gw).Word() == word.Box(-12.5))
    first_slot := g.Slot()
    globals.Release(g)
    Assert(globals.Len() == 1)
    g_reused := globals.Insert[ObjTag](901) else {
        globals.Release(gw)
        Assert(false)
        return
    }
    Assert(g_reused.Slot() == first_slot)
    Assert(globals.Deref(&h, &g_reused).Index() == 901)
    globals.Release(g_reused)
    globals.Release(gw)
    Assert(globals.Len() == 0)
}

test "roots NoScript capability reborrow, Roots unrooting, and data-cage slice survival (L-118, A-39)" {
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    var h := Heap.Of(mut c)
    sc := Roots.New()
    loc_cell := sc.RootIndex[CellTag](123) else {
        Assert(false)
        return
    }
    loc_val := sc.RootWord(word.Box(7.5)) else {
        Assert(false)
        return
    }

    // Data-cage backing-store byte view independent of Heap survives mut NoScript calls (06 B8, C13).
    backing: [4]u8 = [10, 20, 30, 40]
    buf_view := backing[..]

    var ns := h.NoScript()
    total := AllocWithNoScript(mut ns, buf_view)
    Assert(total == 100)
    // Data-cage slice remains readable after mut NoScript allocation/collection.
    Assert(buf_view[0] == 10 && buf_view[3] == 40)
    rn := MakeRefNoScript[CellTag](&ns, 55)
    rvn := MakeRefValueNoScript(&ns, word.True)
    Assert(rn.Index() == 55 && rvn.Word() == word.True)
    // Roots.DerefNoScript / DerefValueNoScript unroot Local handles under &NoScript.
    Assert(sc.DerefNoScript(&ns, loc_cell).Index() == 123)
    Assert(sc.DerefValueNoScript(&ns, loc_val).Word() == word.Box(7.5))
    Assert(h.Cx().alloc_top == 4)
}

test "roots SplitAt and ChunksMut disjoint mutable slice splits" {
    var data: [6]word.Value = [
        word.BoxInt32(1),
        word.BoxInt32(2),
        word.BoxInt32(3),
        word.BoxInt32(4),
        word.BoxInt32(5),
        word.BoxInt32(6),
    ]

    // SplitAt produces two disjoint mutable halves that can be written simultaneously.
    if sp := SplitValuesAt(mut data[..], 2) {
        sp.left[0] = word.BoxInt32(10)
        sp.right[0] = word.BoxInt32(30)
        Assert(sp.left.Len() == 2 && sp.right.Len() == 4)
    } else {
        Assert(false)
    }
    Assert(data[0] == word.BoxInt32(10) && data[2] == word.BoxInt32(30))
    Assert(SplitValuesAt(mut data[..], -1).IsNone())
    Assert(SplitValuesAt(mut data[..], 7).IsNone())

    // ChunksMut yields disjoint mutable chunks of size 2.
    Assert(ValueChunksMut(mut data[..], 0).IsNone())
    var it := ValueChunksMut(mut data[..], 2) else {
        Assert(false)
        return
    }
    var chunks := 0
    for true {
        if ch := it.Next() {
            ch[0] = word.BoxInt32(word.UnboxInt32(ch[0]) + 100)
            chunks += 1
        } else {
            break
        }
    }
    Assert(chunks == 3)
    Assert(data[0] == word.BoxInt32(110))
    Assert(data[2] == word.BoxInt32(130))
    Assert(data[4] == word.BoxInt32(105))
}

test "roots: a Heap is minted only from a Cx and the poke token of one agent block (K1, L-390)" {
    var a := trusted.AgentBlock.NewUnpublished().Must()
    var b := trusted.AgentBlock.NewUnpublished().Must()
    var va := a.Split()
    var vb := b.Split()
    ta := va.AgentPoke()
    Assert(Heap.New(vb.CxMut(), ta).IsNone())
    var zero := cx.NewCx()
    Assert(Heap.New(mut zero, ta).IsNone())
    Assert(MintAndWrite(va.CxMut(), ta))

    Assert(va.Cx().js_depth == 7)
    Assert(a.Free() == 0)
    Assert(b.Free() == 0)
}

// True when a Heap made by `Heap.Of` over `ag` pairs its own Cx and token.
OfPairs(ag: mut trusted.Agent): bool {
    h := Heap.Of(ag)
    return h.AgentPoke().Pairs(h.Cx())
}

// OfPairs over the views lent from `c` and `ap`; false when the pair is refused.
LentOfPairs(c: mut cx.Cx, ap: trusted.AgentPoke): bool {
    var lent := trusted.LendAgent(c, ap) else {
        return false
    }
    return OfPairs(mut lent)
}

test "roots: Heap.Of checks nothing, and its Cx and token are one block's, from split or lent views (review F4)" {
    var a := trusted.AgentBlock.NewUnpublished().Must()
    var va := a.Split()
    Assert(OfPairs(mut va))
    tok := va.AgentPoke()
    Assert(LentOfPairs(va.CxMut(), tok))
    Assert(a.Free() == 0)
}
