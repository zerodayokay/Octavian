// Why: verifies that `TrustedRemSet` tracks stable per-range slot numbers, isolates ranges past 24-bit indices, and falls back cleanly to whole-range scanning on overflow.
// What: tests for `TrustedRemSet` across dynamically growing job ranges, >24-bit indices, and scan-all bit fallback/clearing.
// How: creates a two-range `RootSource` (job queue + globals) and runs nursery collections to verify preservation and scan-all bit lifecycle.

import barrier
import cage
import cx
import halo
import oct_platform.vm
import stack
import trusted
import word

/// A source of two trusted ranges: a job queue that grows and drains (range 0) and four global words (range 1).
view struct GrowSource {
    jobs: mut List[word.Value]
    globals: [4]word.Value
}

impl halo.RootSource for GrowSource {
    RangeCount(&self): u32 {
        return 2
    }

    RangeLen(&self, r: u32): u32 {
        return if r == 0 { Trunc[u32](self.jobs.Len()) } else { 4 }
    }

    RangeKind(&self, r: u32): halo.RootKind {
        _ = r
        return halo.RootKind.Trusted
    }

    LoadRoot(&self, n: u32): word.Value {
        i := Cast[int](halo.RootIndex(n))
        if halo.RootRange(n) == 0 {
            return if i < self.jobs.Len() { self.jobs.Items()[i] } else { word.Undefined }
        }
        return if i < 4 { self.globals[i] } else { word.Undefined }
    }

    StoreRoot(mut self, n: u32, w: word.Value) {
        i := Cast[int](halo.RootIndex(n))
        if halo.RootRange(n) == 0 {
            if i < self.jobs.Len() {
                self.jobs.ItemsMut()[i] = w
            }
        } else if i < 4 {
            self.globals[i] = w
        }
    }

    RewriteIndexes(mut self, fw: &halo.Forwarding) {
        _ = fw
    }
}

test "L-412 (3) RT1: a listed global keeps its number while the job range grows and drains; a drained job is skipped" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 4_194_304)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var agent_cx := cx.NewCx()
    var rem := halo.TrustedRemembered.New(&a)
    defer rem.Close()

    o := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 16, 300, 0, none)
    nblk := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, 1, 0, none)
    young := nblk *% trusted.GranulesPerBlock
    Assert(bt.CellInitWord0(&c, young, 16, 300, 0, 0, 0))
    var jobs := List[word.Value].New(&a)
    defer {
        _ = jobs.Done()
    }
    var src := GrowSource(jobs: mut jobs, globals: [word.Undefined; 4])

    // A young job at queue position 0 and a young global in word 2 of range 1, each listed by its store.
    try src.jobs.Push(Obj(young))
    rem.Add(0, 0)
    src.globals[2] = Obj(young)
    rem.Add(1, 2)
    // Repeating the last store adds nothing (one young value stored into one holder in a loop).
    rem.Add(1, 2)
    Assert(rem.Len() == 2)

    // The queue drains and grows again with old values: under dense numbers the global's number would now name a job.
    src.jobs.Clear()
    for _ in 0..3 {
        try src.jobs.Push(Obj(o))
    }
    src.jobs.Clear()

    // The collection's rewrite (a mover standing in for the copier): the listed global is the word rewritten, the
    // drained job is skipped, and nothing else is visited.
    var mv := Mover(from: young, to: o, seen: 0)
    Assert(rem.Scan(mut src, mut mv) == 1 && mv.seen == 1)
    Assert(src.globals[2] == Obj(o) && src.globals[1] == word.Undefined)
    // NU4: the stale job entry and the now-old global are dropped.
    Assert(rem.Rebuild(&src, &bt) == 0 && rem.Len() == 0)

    // A young global that stays young is kept; one at an index past its range's length is dropped.
    src.globals[3] = Obj(young)
    rem.Add(1, 3)
    rem.Add(1, 9)
    Assert(rem.Rebuild(&src, &bt) == 1 && rem.Len() == 1)
}

test "L-412 (3) RT1: an index past 24 bits sets its own range's scan-all bit and never aliases the next range" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var rem := halo.TrustedRemembered.New(&a)
    defer rem.Close()
    // (2, 2^24) would read as (3, 0) if it were packed unchecked.
    rem.Add(2, halo.RootIndexMask +% 1)
    Assert(rem.Len() == 0 && rem.ScansWhole(2) && !rem.ScansWhole(3))
    // A range number past 8 bits is not packed either (ranges from 63 up share bit 63, which only scans more).
    rem.Add(halo.RootRangeMax +% 1, 0)
    Assert(rem.Len() == 0 && rem.ScansWhole(63) && !rem.ScansWhole(3))
    // Further adds into a range already scanned whole append nothing.
    rem.Add(2, 5)
    Assert(rem.Len() == 0)
    Assert(halo.RootNumber(3, 7) == 0x0300_0007 && halo.RootRange(0x0300_0007) == 3 && halo.RootIndex(0x0300_0007) == 7)
}

test "RT1 prefix registration keeps prior ranges and falls back for an oversized prefix" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var rem := halo.TrustedRemembered.New(&a)
    defer rem.Close()
    rem.AddPrefix(0, 3)
    rem.AddPrefix(1, 2)
    rem.AddPrefix(1, 1)
    Assert(rem.Len() == 5 && !rem.ScansWhole(0) && !rem.ScansWhole(1))
    rem.AddPrefix(1, u32(halo.TrustedRememberedCap) +% 1)
    Assert(rem.Len() == 5 && !rem.ScansWhole(0) && rem.ScansWhole(1))
}

test "L-412 (3) NU2 NU4: a full list sets the range's bit; the next collection scans the range whole and clears it" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    shape := kit.ShapeFor(ObjBytes)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    // The trusted range's words 0 and 1 (words 9 and 10) are listed in turn until the list is full; then the store
    // of a young Z into word 2 (word 11) finds no room and sets the range's bit instead of growing the list.
    var k := 0
    for k < halo.TrustedRememberedCap {
        g.trem.Add(TestTrustedRange, Trunc[u32](k & 1))
        k += 1
    }
    Assert(g.trem.Len() == halo.TrustedRememberedCap && !g.trem.ScansWhole(TestTrustedRange))
    z := g.Obj(shape, 0)
    g.src.words[11] = Obj(z)
    g.trem.Add(TestTrustedRange, 2)
    Assert(g.trem.Len() == halo.TrustedRememberedCap && g.trem.ScansWhole(TestTrustedRange))
    // A young realm word, unlisted: its range has no bit, so the collection does not scan it (the realm's words are
    // old by AL4; this one stands for a word no store registered).
    w := g.Obj(shape, 0)
    g.src.words[7] = Obj(w)

    // The collection scans the trusted range whole: Z's word is rewritten to its survivor. The bit is cleared and the
    // range's still-young word is listed again (Z's survivor stays young until its next collection).
    s1 := g.CollectKept()
    z1 := word.RefIndex(g.src.words[11])
    Assert(!g.failed && s1.copied == 1 && z1 != z && State(&*g.bt, z1) == trusted.BlockStateNursery)
    Assert(!g.trem.ScansWhole(TestTrustedRange) && g.trem.Len() == 1)
    Assert(word.RefIndex(g.src.words[7]) == w)
    g.src.words[7] = word.Undefined

    // The second collection finds Z's survivor through the relisted entry and promotes it.
    s2 := g.CollectKept()
    z2 := word.RefIndex(g.src.words[11])
    Assert(!g.failed && s2.promoted == 1 && z2 != z1 && State(&*g.bt, z2) == trusted.BlockStateOldPrivate)
    Assert(g.trem.Len() == 0 && !g.trem.ScansWhole(TestTrustedRange) && !g.Broken())
    CheckRollingPrefix(mut g, shape)
}

// The same queue positions are repeatedly cleared and reused. Once a
// nursery rebuild has dropped the empty slots, the next prefix must
// register even a slot that was covered before that collection.
CheckRollingPrefix(g: mut Gc, shape: u32) {
    g.src.words[11] = word.Undefined
    first := g.Obj(shape, 0)
    g.src.words[9] = Obj(first)
    for _ in 0..halo.TrustedRememberedCap {
        g.trem.AddPrefix(TestTrustedRange, 2)
        g.trem.AddPrefix(TestTrustedRange, 3)
    }
    Assert(g.trem.Len() == 3 && !g.trem.ScansWhole(TestTrustedRange))
    moved := g.CollectKept()
    Assert(!g.failed && moved.copied == 1 && word.RefIndex(g.src.words[9]) != first)
    Assert(g.trem.Len() == 1)
    second := g.Obj(shape, 0)
    g.src.words[11] = Obj(second)
    g.trem.AddPrefix(TestTrustedRange, 3)
    promoted := g.CollectKept()
    Assert(!g.failed && promoted.promoted == 1 && promoted.copied == 1)
    Assert(g.trem.Len() == 1 && word.RefIndex(g.src.words[11]) != second)
    // The prefix overlaps the survivor already listed by the rebuild.
    // A second rebuild must still retain one nursery position, not two.
    g.trem.AddPrefix(TestTrustedRange, 3)
    Assert(g.trem.Rebuild(&*g.src, &*g.bt) == 1)
    _ = g.CollectKept()
    Assert(g.trem.Len() == 0 && !g.failed)
    a := word.RefIndex(g.src.words[9])
    b := word.RefIndex(g.src.words[11])
    g.trem.AddPrefix(TestTrustedRange, 3)
    g.agent_cx.stress = halo.StressEvacuateAll
    Assert(g.OldCycle())
    Assert(word.RefIndex(g.src.words[9]) != a && word.RefIndex(g.src.words[11]) != b && g.HeapOk())
    g.agent_cx.stress = 0
    third := g.Obj(shape, 0)
    g.src.words[10] = Obj(third)
    g.trem.AddPrefix(TestTrustedRange, 3)
    g.cycle.RequestFull()
    Assert(g.SafepointOld() && g.HeapOk() && !g.failed && !g.Broken())
    for i in 9..12 {
        Assert(word.IsObject(g.src.words[i]) && g.bt.HasStartBit(word.RefIndex(g.src.words[i])))
    }
}

test "L-412 (3) NU2: a young word stored at an index past 24 bits is found by its range's whole scan" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    shape := kit.ShapeFor(ObjBytes)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    // The store's holder numbers the word past 24 bits (a holder longer than a range can number): the add sets the
    // bit, and the whole scan finds the word, which here sits at index 0.
    z := g.Obj(shape, 0)
    g.src.words[9] = Obj(z)
    g.trem.Add(TestTrustedRange, halo.RootIndexMask +% 1)
    Assert(g.trem.Len() == 0 && g.trem.ScansWhole(TestTrustedRange))
    s := g.Collect()
    z1 := word.RefIndex(g.src.words[9])
    Assert(!g.failed && s.copied == 1 && z1 != z && State(&*g.bt, z1) == trusted.BlockStateNursery)
    Assert(!g.trem.ScansWhole(TestTrustedRange) && g.trem.Len() == 1)
}
