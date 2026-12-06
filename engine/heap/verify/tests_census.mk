// Why: verifies root census accuracy across VM stack frames, handles, globals, realm slots, trusted ranges, and remembered-set entries.
// What: tests for `TakeCensus`, `SlowSourceCensus`, dangling-root reporting, and in-place root rewriting.
// How: builds synthetic VM frames (including args-only native frames) and a `TestSource`, comparing `TakeCensus` against expected counts and checksums.

import cage
import cx
import halo
import oct_platform.vm
import stack
import trusted
import word

/// A test holder of root words: four handles, two `Global`s, three realm words and three trusted words, in that order
/// in `words`, as four ranges: range 0 handles (words 0..3), 1 `Global`s (4..5), 2 realm (6..8), 3 trusted
/// (9..11).
struct TestSource {
    words: [12]word.Value
    rewrites: u32
}

/// The trusted range of a `TestSource`, words 9..11.
const TestTrustedRange: u32 = 3

/// The first word of each range in `words`, and the end.
const TestRangeStart: [5]u32 = [0, 4, 6, 9, 12]

/// The index in `words` of root number `n`; 12 (no word) past its range.
TestWordOf(n: u32): int {
    r := halo.RootRange(n)
    if r > 3 {
        return 12
    }
    at := TestRangeStart[Cast[int](r)] +% halo.RootIndex(n)
    return if at < TestRangeStart[Cast[int](r) + 1] { Cast[int](at) } else { 12 }
}

impl halo.RootSource for TestSource {
    RangeCount(&self): u32 {
        return 4
    }

    RangeLen(&self, r: u32): u32 {
        return if r > 3 { 0 } else { TestRangeStart[Cast[int](r) + 1] -% TestRangeStart[Cast[int](r)] }
    }

    RangeKind(&self, r: u32): halo.RootKind {
        return match r {
            0 { halo.RootKind.Handles }
            1 { halo.RootKind.Globals }
            2 { halo.RootKind.Realm }
            _ { halo.RootKind.Trusted }
        }
    }

    LoadRoot(&self, n: u32): word.Value {
        at := TestWordOf(n)
        return if at < 12 { self.words[at] } else { word.Undefined }
    }

    StoreRoot(mut self, n: u32, w: word.Value) {
        at := TestWordOf(n)
        if at < 12 {
            self.words[at] = w
        }
    }

    RewriteIndexes(mut self, fw: &halo.Forwarding) {
        _ = fw
        self.rewrites = self.rewrites +% 1
    }
}

/// A visitor that moves every reference to `from` onto `to` (a moving collector's rewrite, CT3.5), counting the words.
struct Mover {
    from: u32
    to: u32
    seen: u64
}

impl halo.RootWords for Mover {
    Word(mut self, kind: halo.RootKind, w: word.Value): word.Value {
        _ = kind
        self.seen = self.seen +% 1
        if word.IsReference(w) && word.RefIndex(w) == self.from {
            return halo.WithIndex(w, self.to)
        }
        return w
    }
}

/// Pushes a frame as PushFrame does, its cells 5.. written from `cells` (argc of them after 5 to 7) and the args-only
/// bit as given; returns its base.
PushFrame(st: mut stack.VmStack, c: mut cx.Cx, fn_idx: u32, argc: u64, args_only: bool, cells: []word.Value): u64 {
    fp := c.vm_sp
    bytes := stack.LumenFrameBytes(0, 0, argc)
    st.WriteFrameHeader(fp, stack.LumenFrameHeader(caller_vm_sp: c.lumen_fp, code_cell: stack.EncodeLumenCodeCell(fn_idx, true), return_state: 0, argc: argc, caller_realm: 0))
    for k in 0..cells.Len() {
        st.WriteFrameCell(fp, stack.CellCallee +% Cast[u64](k), cells[k])
    }
    if !args_only {
        st.ClearFrameArgsOnly(fp)
    }
    c.vm_sp = fp + bytes
    c.lumen_fp = fp
    return fp
}

/// One census over the parts.
Count(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    agent_cx: mut cx.Cx,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    src: mut TestSource,
    rem: &halo.TrustedRemembered,
    which: halo.ScanScope,
): stack.WalkError!Census {
    var ci := CensusInput[TestSource](c: c, bt: bt, agent_cx: agent_cx, vs: vs, code_table: ct, source: src, trusted_rem: rem, remembered: 0)
    return try TakeCensus(mut ci, which)
}

/// The census's expectation for `ws` of kind `k`, as the test built them.
Expect(k: halo.RootKind, ws: []word.Value): Census {
    var e := EmptyCensus()
    for w in ws {
        CountWord(mut e, k, w)
    }
    return e
}

test "L2-02 RT1: the VM stack census, native temporaries included (CT1.1, L-367), and a dangling root reported" (sys: &System) {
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
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var rem := halo.TrustedRemembered.New(&a)
    defer rem.Close()
    ray := try ct.AllocRayFunction(0, 0)
    native := try ct.AllocNativeFunction()

    // Two old cells the roots name.
    x := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 16, 300, 0, none)
    y := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 16, 300, 0, none)
    rx := word.EncodeObjectUnchecked(x)
    ry := word.EncodeStringUnchecked(y)

    // A Ray frame (callee, new.target, this, two arguments), then a native-kind frame whose cell 3 counts its one
    // argument and its three reserved temporaries: args-only for life.
    ray_cells: [5]word.Value = [rx, word.Undefined, word.Undefined, word.BoxInt32(4), ry]
    _ = PushFrame(mut vs, mut agent_cx, ray, 2, false, ray_cells[..])
    native_cells: [7]word.Value = [word.Undefined, word.Undefined, word.Undefined, word.BoxInt32(1), ry, rx, word.Null]
    nfp := PushFrame(mut vs, mut agent_cx, native, 4, true, native_cells[..])
    agent_cx.pending = rx

    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    got := try Count(&c, &bt, mut agent_cx, mut vs, &ct, mut src, &rem, halo.ScanScope.Nursery)
    var want := Expect(halo.RootKind.VmStack, native_cells[..])
    for w in ray_cells {
        CountWord(mut want, halo.RootKind.VmStack, w)
    }
    CountWord(mut want, halo.RootKind.Pending, rx)
    Assert(got.SameKind(&want, halo.RootKind.VmStack) && got.SameKind(&want, halo.RootKind.Pending))
    Assert(got.words[0] == 12 && got.refs[0] == 4 && got.dangling == 0)

    // The census sees a temporary: with cell 3 back at the argument count, the census loses the three temporaries.
    vs.WriteFrameCell(nfp, stack.CellArgc, 1)
    fewer := try Count(&c, &bt, mut agent_cx, mut vs, &ct, mut src, &rem, halo.ScanScope.Nursery)
    Assert(fewer.words[0] == 9 && fewer.refs[0] == 2)
    vs.WriteFrameCell(nfp, stack.CellArgc, 4)

    // HV1's verifier side: a temporary naming no cell start (a cell's interior) is a dangling root of the VM stack.
    vs.WriteFrameCell(nfp, stack.CellArgsBase +% 2, word.EncodeObjectUnchecked(x +% 1))
    bad := try Count(&c, &bt, mut agent_cx, mut vs, &ct, mut src, &rem, halo.ScanScope.Nursery)
    Assert(bad.dangling == 1 && bad.first_bad_kind == halo.RootKind.VmStack.Index() && bad.first_bad == word.EncodeObjectUnchecked(x +% 1))
    vs.WriteFrameCell(nfp, stack.CellArgsBase +% 2, rx)
    // And a dangling `cx.pending` is the pending scanner's.
    agent_cx.pending = word.EncodeObjectUnchecked(y +% 1)
    bad_p := try Count(&c, &bt, mut agent_cx, mut vs, &ct, mut src, &rem, halo.ScanScope.Nursery)
    Assert(bad_p.dangling == 1 && bad_p.first_bad_kind == halo.RootKind.Pending.Index())
    agent_cx.pending = rx

    // The scanners rewrite in place (CT3.5): a mover from x to y rewrites every stack cell and `cx.pending` naming x,
    // keeping each word's tag, and nothing else.
    var mv := Mover(from: x, to: y, seen: 0)
    _ = try halo.ScanVmStack(&agent_cx, mut vs, &ct, mut mv)
    _ = halo.ScanPending(mut agent_cx, mut mv)
    Assert(mv.seen == 13 && agent_cx.pending == word.EncodeObjectUnchecked(y))
    Assert(vs.ReadFrameCell(0, stack.CellCallee) == word.EncodeObjectUnchecked(y) && vs.ReadFrameCell(nfp, stack.CellArgsBase +% 2) == word.EncodeObjectUnchecked(y))
    Assert(vs.ReadFrameCell(0, stack.CellArgsBase +% 1) == ry && vs.ReadFrameCell(nfp, stack.CellArgsBase +% 3) == word.Null)
}

test "L2-02 RT1: handles, Globals, realm and trusted words against the slow walk; the trusted remembered list" (sys: &System) {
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
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var rem := halo.TrustedRemembered.New(&a)
    defer rem.Close()

    o := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 16, 300, 0, none)
    nblk := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, 1, 0, none)
    n := nblk *% trusted.GranulesPerBlock
    Assert(bt.CellInitWord0(&c, n, 16, 300, 0, 0, 0))
    ro := word.EncodeObjectUnchecked(o)
    rn := word.EncodeObjectUnchecked(n)
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    // Handles 0..3, Globals 4..5, realm 6..8, trusted 9..11.
    src.words[0] = ro
    src.words[2] = rn
    src.words[5] = ro
    src.words[7] = ro
    src.words[10] = rn
    src.words[11] = word.BoxInt32(9)

    // A full census counts every word; a nursery census leaves the realm and trusted words to the list, which is
    // empty here; each agrees with the slow walk kind by kind.
    full := try Count(&c, &bt, mut agent_cx, mut vs, &ct, mut src, &rem, halo.ScanScope.Full)
    slow_full := SlowSourceCensus(&src, halo.ScanScope.Full)
    for k in [halo.RootKind.Handles, halo.RootKind.Globals, halo.RootKind.Realm, halo.RootKind.Trusted] {
        Assert(full.SameKind(&slow_full, k))
    }
    Assert(full.words[1] == 4 && full.refs[1] == 2 && full.words[2] == 2 && full.words[4] == 3 && full.refs[5] == 1 && full.dangling == 0)
    nur := try Count(&c, &bt, mut agent_cx, mut vs, &ct, mut src, &rem, halo.ScanScope.Nursery)
    slow_nur := SlowSourceCensus(&src, halo.ScanScope.Nursery)
    Assert(nur.SameKind(&slow_nur, halo.RootKind.Handles) && nur.words[4] == 0 && nur.words[5] == 0 && slow_nur.words[5] == 0)

    // The trusted remembered list (RT1): the trusted word 10 that names a nursery cell is listed, so a nursery census
    // sees it under its kind; NU4's rebuild keeps it while it names the nursery and drops it after.
    rem.Add(TestTrustedRange, 1)
    rem.Add(TestTrustedRange, 2)
    rem.Add(TestTrustedRange, 31)
    listed := try Count(&c, &bt, mut agent_cx, mut vs, &ct, mut src, &rem, halo.ScanScope.Nursery)
    Assert(listed.words[5] == 2 && listed.refs[5] == 1)
    Assert(rem.Rebuild(&src, &bt) == 1 && rem.Len() == 1)
    src.words[10] = ro
    Assert(rem.Rebuild(&src, &bt) == 0 && rem.Len() == 0)

    // The source scanner rewrites in place, and a dangling handle is reported under its kind.
    var mv := Mover(from: o, to: n, seen: 0)
    _ = halo.ScanSource(mut src, halo.ScanScope.Full, mut mv)
    Assert(mv.seen == 12 && src.words[0] == rn && src.words[7] == rn && src.words[2] == rn)
    src.words[1] = word.EncodeObjectUnchecked(o +% 1)
    dang := try Count(&c, &bt, mut agent_cx, mut vs, &ct, mut src, &rem, halo.ScanScope.Nursery)
    Assert(dang.dangling == 1 && dang.first_bad_kind == halo.RootKind.Handles.Index())

    // The rewrite hook's view (O6): a forwarded nursery cell resolves to its new index, a live old cell to itself,
    // an unforwarded nursery cell (dead) to 0.
    fw := halo.Forwarding.Of(&c, &bt)
    Assert(fw.Resolve(o) == o && fw.Resolve(n) == 0)
    Assert(bt.CellStoreShapeId(&c, n, 16, o) && bt.CellFetchOrGc(&c, n, 16, cage.GcForwarded) == 0)
    Assert(fw.Resolve(n) == o)
    src.RewriteIndexes(&fw)
    Assert(src.rewrites == 1)
}
