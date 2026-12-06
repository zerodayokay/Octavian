// Why: MarkWorklist and PublicWorklist must enforce page-boundary capacity bounds, refuse empty initialization, and behave cleanly on full/empty transitions.
// What: unit tests covering MarkWorklist LIFO push/pop across page boundaries and PublicWorklist power-of-two capacity, batch pop, open toggle, and clear.
// How: fills both worklists to exact capacity, checks overflow return values, and verifies LIFO drain order.

import oct_platform.vm

// Mark worklist tests: capacity bounds across a page boundary.

/// True when a worklist of no entries is refused.
RefusesEmptyWorklist(pool: &TrustedPool): bool {
    w := MarkWorklist.New(pool, 0) else {
        return true
    }
    w.Release()
    return false
}

test "L2-05 MarkWorklist: pushes up to its capacity across a page boundary, refuses the next, pops LIFO, 0 for empty" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var ts := try TrustedSpace.New(&a, mut tbl, 1, 1_048_576)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    Assert(RefusesEmptyWorklist(&pool))

    // 1025 entries take two pages: the last one is the second page's first slot.
    var w := try MarkWorklist.New(&pool, 1025)
    defer w.Release()
    Assert(w.Cap() == 1025 && w.Len() == 0 && w.Pop() == 0 && w.Len() == 0)
    var i: u32 = 0
    for i < 1025 {
        Assert(w.Push(0x1000 +% i))
        i = i +% 1
    }
    Assert(!w.Push(0x9999) && w.Len() == 1025)
    for i > 0 {
        i = i -% 1
        Assert(w.Pop() == 0x1000 +% i)
    }
    Assert(w.Len() == 0 && w.Pop() == 0 && w.Len() == 0)
    // Clear empties it; the next push writes the first slot again.
    Assert(w.Push(7) && w.Push(8))
    w.Clear()
    Assert(w.Len() == 0 && w.Pop() == 0 && w.Push(9) && w.Pop() == 9)
}

RefusesEmptyPublicWorklist(): bool {
    pw := PublicWorklist.New(0) else {
        return true
    }
    pw.Release()
    return false
}

test "L6-01 PublicWorklist: power-of-two capacity, full refusal, batch pop, open toggle, and clear" (sys: &System) {
    _ = sys
    Assert(RefusesEmptyPublicWorklist())

    var pw := try PublicWorklist.New(5)
    defer pw.Release()
    Assert(pw.Cap() == 8 && pw.Len() == 0 && pw.Pop() == 0)
    Assert(!pw.Push(0))

    var i: u32 = 0
    for i < 8 {
        Assert(pw.Push(0x2000 +% i))
        i = i +% 1
    }
    Assert(!pw.Push(0x9999) && pw.Len() == 8 && pw.PushedCount() == 8)

    var batch: [4]u32 = [0; 4]
    got := pw.PopBatch(mut batch[0..4])
    Assert(got == 4 && batch[0] == 0x2007 && batch[3] == 0x2004 && pw.Len() == 4)
    Assert(pw.Pop() == 0x2003 && pw.Pop() == 0x2002)

    pw.SetOpen(false)
    Assert(!pw.Push(0x3000))
    pw.SetOpen(true)
    Assert(pw.Push(0x3001) && pw.Pop() == 0x3001)

    pw.Clear()
    Assert(pw.Len() == 0 && pw.PushedCount() == 0 && pw.Pop() == 0)
}
