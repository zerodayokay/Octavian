// Why: CodeInstaller needs tests for rel32 reach enforcement, Imm32CodeObject bit preservation, multi-cluster concurrency, and rollback.
// What: Tests covering reach refusals in normal and far-chunks modes, concurrent cluster installations, full CodeTable rollback, and function-entry updates.
// How: Installs callers with far and near CodeRel32 targets, spawns concurrent cluster worker tasks, and verifies CodeMap preservation on rejected commits.

import layout
import oct_heap.trusted
import oct_platform.vm
import masm_x64
import std.atomic

// Appends a synthetic object of `n` bytes (at least 16) whose `call rel32` at 11 is a `CodeRel32` site to entry `aux`
// of code object `callee`, after InstTestAppendObject's two sites.
InstTestAppendCaller(bytes: mut List[u8], relocs: mut List[masm_x64.Reloc], n: int, callee: u32, aux: u32): bool {
    base := bytes.Len()
    if !InstTestAppendObject(bytes, relocs, n, 1) {
        return false
    }
    bytes[base + 11] = 0xE8
    for k in 12..16 {
        bytes[base + k] = 0
    }
    relocs.Push(masm_x64.Reloc(kind: masm_x64.RelocKind.CodeRel32, at: 12, arg: callee, aux: aux)) else {
        return false
    }
    return true
}

// Installs one batch of at most four objects whose bytes and sites lie at `bytes[offs[i]..]` and
// `relocs[r[i]..r[i + 1]]`.
InstTestBatch(cc: mut ClusterCode, inst: &CodeInstaller, ct: mut trusted.CodeTable, bytes: []u8, offs: []int, rs: []masm_x64.Reloc, r: []int): layout.CompileError!void {
    no_tables: [1]u64 = [0]
    n := offs.Len() - 1
    first := InstTestObject(bytes, offs[0], offs[1] - offs[0], rs, r[0], r[1], no_tables[0..0])
    var objs: [4]InstallObject = [first, first, first, first]
    for i in 1..n {
        objs[i] = InstTestObject(bytes, offs[i], offs[i + 1] - offs[i], rs, r[i], r[i + 1], no_tables[0..0])
    }
    try cc.Install(inst, ct, objs[0..n])
}
test "install: J7 refuses an out-of-reach CodeRel32 with CompileError.Reach in both reach modes, and the refused object takes no space" (sys: &System) {
    var arena := Arena.New(sys.heap).Must()
    defer arena.Free()
    a := sys.heap.Alloc()
    var inst := CodeInstaller.New(a, vm.MaxCodeRegions).Must()
    Assert(InstTestShims(mut inst))
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    Assert(InstTestSetStubs(mut cc))
    var ct := trusted.CodeTable.New(4096, 1024).Must()
    // The callee A, installed alone.
    var b0 := List[u8].New(&arena)
    var r0 := List[masm_x64.Reloc].New(&arena)
    Assert(InstTestAppendObject(mut b0, mut r0, 200, 5))
    bs0 := b0.Done()
    rs0 := r0.Done()
    offs0 := [0, 200]
    rr0 := [0, 2]
    InstTestBatch(mut cc, &inst, mut ct, bs0[..], &offs0, rs0[..], &rr0).Must()
    pa := cc.Placed()[0]
    Assert(pa.failed.IsNone())
    chunk := InstTestChunkOf(&cc, pa.code_index)
    // A synthetic address 16 GiB away is out of rel32 reach. A separately installed callee in the same region
    // fits rel32 in normal mode and lies outside A's chunk for far-chunks mode.
    far := ct.AllocCodeObject(trusted.CodeKindGlintFn, pa.start +% (u64(1) << 34)).Must()
    var near_bytes := List[u8].New(&arena)
    var near_relocs := List[masm_x64.Reloc].New(&arena)
    near_len := cc.MaxObjectBytes()
    Assert(InstTestAppendObject(mut near_bytes, mut near_relocs, near_len, 8))
    near_offs := [0, near_len]
    InstTestBatch(mut cc, &inst, mut ct, near_bytes.Items(), &near_offs, near_relocs.Items(), &rr0).Must()
    near := cc.Placed()[0]
    Assert(near.failed.IsNone() && InstTestChunkOf(&cc, near.code_index) != chunk)
    // Batch 1, normal mode: B calls far, C plain, D calls near, E calls A's entry 16.
    var b1 := List[u8].New(&arena)
    var r1 := List[masm_x64.Reloc].New(&arena)
    Assert(InstTestAppendCaller(mut b1, mut r1, 100, far, 0))
    Assert(InstTestAppendObject(mut b1, mut r1, 100, 6))
    Assert(InstTestAppendCaller(mut b1, mut r1, 100, near.code_index, 0))
    Assert(InstTestAppendCaller(mut b1, mut r1, 100, pa.code_index, 16))
    bs1 := b1.Done()
    rs1 := r1.Done()
    offs1 := [0, 100, 200, 300, 400]
    rr1 := [0, 3, 5, 8, 11]
    InstTestBatch(mut cc, &inst, mut ct, bs1[..], &offs1, rs1[..], &rr1).Must()
    p1 := cc.Placed()
    hole := InstTestAlign(pa.start + u64(pa.length))
    Assert(p1[0].failed.Must() == layout.CompileErrorKind.Reach && p1[0].start == 0)
    Assert(p1[1].failed.IsNone() && p1[2].failed.IsNone() && p1[3].failed.IsNone())
    Assert(InstTestRel32Target(p1[2].start + 12) == near.start)
    Assert(InstTestRel32Target(p1[3].start + 12) == pa.start + 16)
    // The refused object left no range in the code map, and its granules were given back: the next object takes them.
    Assert(vm.CodeMapLookup(hole).IsNone())
    var b2 := List[u8].New(&arena)
    var r2 := List[masm_x64.Reloc].New(&arena)
    Assert(InstTestAppendObject(mut b2, mut r2, 64, 7))
    bs2 := b2.Done()
    rs2 := r2.Done()
    offs2 := [0, 64]
    rr2 := [0, 2]
    InstTestBatch(mut cc, &inst, mut ct, bs2[..], &offs2, rs2[..], &rr2).Must()
    Assert(cc.Placed()[0].start == hole)
    // Batch 3, far-chunks mode: far and near are both refused; A's own chunk stays in reach.
    cc.SetFarChunks(true)
    offs3 := [0, 100, 200, 300]
    rr3 := [0, 3, 6, 9]
    var b3 := List[u8].New(&arena)
    var r3 := List[masm_x64.Reloc].New(&arena)
    Assert(InstTestAppendCaller(mut b3, mut r3, 100, far, 0))
    Assert(InstTestAppendCaller(mut b3, mut r3, 100, near.code_index, 0))
    Assert(InstTestAppendCaller(mut b3, mut r3, 100, pa.code_index, 16))
    bs3 := b3.Done()
    rs3 := r3.Done()
    InstTestBatch(mut cc, &inst, mut ct, bs3[..], &offs3, rs3[..], &rr3).Must()
    p3 := cc.Placed()
    Assert(p3[0].failed.Must() == layout.CompileErrorKind.Reach)
    Assert(p3[1].failed.Must() == layout.CompileErrorKind.Reach)
    Assert(p3[2].failed.IsNone() && InstTestChunkOf(&cc, p3[2].code_index) == chunk)
    Assert(InstTestRel32Target(p3[2].start + 12) == pa.start + 16)
    if vm.QuerySupported() {
        r := InstTestRecord(&cc, p3[2].code_index).Must()
        var g := inst.Space().Lock()
        Assert(g.CodeViewsSealed(r.chunk, Cast[int](r.offset), Cast[int](r.length)) else { false })
        g.Unlock()
    }
    // A byte offset one past the callee's range still fits rel32 but names no entry in that object.
    var b4 := List[u8].New(&arena)
    var r4 := List[masm_x64.Reloc].New(&arena)
    Assert(InstTestAppendCaller(mut b4, mut r4, 100, pa.code_index, pa.length))
    offs4 := [0, 100]
    rr4 := [0, 3]
    InstTestBatch(mut cc, &inst, mut ct, b4.Items(), &offs4, r4.Items(), &rr4).Must()
    Assert(cc.Placed()[0].failed.Must() == layout.CompileErrorKind.Internal)
    ct.Release()
    cc.Release()
    inst.Release()
}

test "install: an Imm32CodeObject site keeps its kind bits, Imm32 values stay as compiled, and the SharedStubs copy is a code object" (sys: &System) {
    var arena := Arena.New(sys.heap).Must()
    defer arena.Free()
    a := sys.heap.Alloc()
    var inst := CodeInstaller.New(a, vm.MaxCodeRegions).Must()
    Assert(InstTestShims(mut inst))
    {
        var cc := ClusterCode.New(a, InstTestCluster).Must()
        defer cc.Release()
        Assert(InstTestSetStubs(mut cc))
        var ct := trusted.CodeTable.New(4096, 1024).Must()
        // push imm32 (a Glint descriptor: kind 1, index 5); cmp eax, imm32 (a shape id); padding.
        desc: u32 = (layout.FrameKindGlint << layout.DescriptorKindShift) | 5
        var b := List[u8].New(&arena)
        b.Push(0x68).Must()
        for k in 0..4 {
            b.Push(Trunc[u8](desc >> Cast[u32](8 * k))).Must()
        }
        b.Push(0x3D).Must()
        for k in 0..4 {
            b.Push(Trunc[u8](u32(0x1234_5678) >> Cast[u32](8 * k))).Must()
        }
        for _ in 10..32 {
            b.Push(0x90).Must()
        }
        var r := List[masm_x64.Reloc].New(&arena)
        r.Push(masm_x64.Reloc(kind: masm_x64.RelocKind.Imm32CodeObject, at: 1, arg: desc & layout.DescriptorIndexMask, aux: 0)).Must()
        r.Push(masm_x64.Reloc(kind: masm_x64.RelocKind.Imm32Shape, at: 6, arg: 0x1234_5678, aux: 0)).Must()
        r.Push(masm_x64.Reloc(kind: masm_x64.RelocKind.Abs64Record, at: 16, arg: 0, aux: 0)).Must()
        r.Push(masm_x64.Reloc(kind: masm_x64.RelocKind.Abs64Cluster, at: 24, arg: 0, aux: 0)).Must()
        bs := b.Done()
        rs := r.Done()
        record_tables: [1]u64 = [0x1234_5678_9ABC_DEF0]
        cluster_tables: [1]u64 = [0xFEDC_BA98_7654_3210]
        cc.SetClusterTables(&cluster_tables).Must()
        objs := [InstTestObject(bs[..], 0, 32, rs[..], 0, 4, &record_tables)]
        cc.Install(&inst, mut ct, &objs).Must()
        p := cc.Placed()[0]
        Assert(p.failed.IsNone())
        Assert(Trunc[u32](InstTestLeAt(p.start + 1, 4)) == desc && Trunc[u32](InstTestLeAt(p.start + 6, 4)) == 0x1234_5678)
        Assert(InstTestLeAt(p.start + 16, 8) == record_tables[0] && InstTestLeAt(p.start + 24, 8) == cluster_tables[0])
        // The copy: its own code-object entry of kind SharedStubs at its start, its own range in the code map.
        var copies := 0
        for rec in cc.Records() {
            if rec.kind == trusted.CodeKindSharedStubs {
                copies += 1
                e := ct.GetCodeObject(rec.code_index).Must()
                Assert(e.Kind() == trusted.CodeKindSharedStubs && e.EntryAddr() == rec.Start())
                m := vm.CodeMapLookup(rec.Start()).Must()
                Assert(m.code_index == rec.code_index && m.end == rec.End() && m.cluster_id == InstTestCluster)
                Assert(Trunc[u32](InstTestLeAt(rec.Start() + 100, 4)) == InstTestStubDesc)
            }
        }
        Assert(copies == 1)
        e := ct.GetCodeObject(p.code_index).Must()
        Assert(e.Kind() == trusted.CodeKindGlintFn && e.EntryAddr() == p.start)
        ct.Release()
    }
    inst.Release()
}

test "install: refused forms and batch misuse fail without panic, two clusters share one code map, and the function entry is written (8.4 step 7)" (sys: &System) {
    var arena := Arena.New(sys.heap).Must()
    defer arena.Free()
    a := sys.heap.Alloc()
    var inst := CodeInstaller.New(a, vm.MaxCodeRegions).Must()
    Assert(InstTestShims(mut inst))
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    Assert(InstTestSetStubs(mut cc))
    var ct := trusted.CodeTable.New(4096, 1024).Must()
    max := cc.MaxObjectBytes()
    var b := List[u8].New(&arena)
    var r := List[masm_x64.Reloc].New(&arena)
    Assert(InstTestAppendObject(mut b, mut r, max + 1, 9))
    bs := b.Done()
    rs := r.Done()
    no_tables: [1]u64 = [0]
    var objs := List[InstallObject].New(&arena)
    // Empty, too large, four lead granules, SharedStubs kind, unsupported reserved index, then a good object.
    objs.Push(InstTestObject(bs[..], 0, 0, rs[..], 0, 0, no_tables[0..0])).Must()
    objs.Push(InstTestObject(bs[..], 0, max + 1, rs[..], 0, 2, no_tables[0..0])).Must()
    var lead4 := InstTestObject(bs[..], 0, 100, rs[..], 0, 2, no_tables[0..0])
    lead4.lead_granules = 4
    objs.Push(lead4).Must()
    var stubs_kind := InstTestObject(bs[..], 0, 100, rs[..], 0, 2, no_tables[0..0])
    stubs_kind.kind = trusted.CodeKindSharedStubs
    objs.Push(stubs_kind).Must()
    var reserved := InstTestObject(bs[..], 0, 100, rs[..], 0, 2, no_tables[0..0])
    reserved.code_index = 1
    objs.Push(reserved).Must()
    var lead2 := InstTestObject(bs[..], 0, 100, rs[..], 0, 2, no_tables[0..0])
    lead2.lead_granules = 2
    objs.Push(lead2).Must()
    // Commit before Place, and a second Place before Commit, are refused.
    Assert(InstTestKind(cc.Commit(&inst, mut ct)) == layout.CompileErrorKind.Internal)
    cc.Place(&inst, &ct, objs.Items()).Must()
    Assert(InstTestKind(cc.Place(&inst, &ct, objs.Items())) == layout.CompileErrorKind.Internal)
    cc.Commit(&inst, mut ct).Must()
    p := cc.Placed()
    for i in 0..5 {
        Assert(p[i].failed.Must() == layout.CompileErrorKind.Internal && p[i].start == 0)
    }
    x := p[5]
    Assert(x.failed.IsNone() && x.start % 64 == 0)
    // The lead granules are int3 placement-jitter padding before the object in the same write range.
    for k in 1..129 {
        Assert(InstTestByteAt(x.start - Trunc[u64](k)) == 0xCC)
    }
    Assert(InstTestSitesFilled(&cc, InstTestInstalled(start: x.start, length: 100, code_index: x.code_index, cluster: InstTestCluster)))
    // A second cluster on the same installer: its objects join the one code map, and the first cluster's stay.
    {
        var cc2 := ClusterCode.New(a, InstTestCluster + 1).Must()
        defer cc2.Release()
        Assert(InstTestSetStubs(mut cc2))
        var ct2 := trusted.CodeTable.New(4096, 1024).Must()
        var ys := List[InstallObject].New(&arena)
        ys.Push(InstTestObject(bs[..], 0, 300, rs[..], 0, 2, no_tables[0..0])).Must()
        cc2.Install(&inst, mut ct2, ys.Items()).Must()
        y := cc2.Placed()[0]
        Assert(y.failed.IsNone() && InstTestChunkOf(&cc2, y.code_index) != InstTestChunkOf(&cc, x.code_index))
        Assert(InstTestMapsWhole(InstTestInstalled(start: x.start, length: 100, code_index: x.code_index, cluster: InstTestCluster)))
        Assert(InstTestMapsWhole(InstTestInstalled(start: y.start, length: 300, code_index: y.code_index, cluster: InstTestCluster + 1)))
        Assert(InstTestSitesFilled(&cc2, InstTestInstalled(start: y.start, length: 300, code_index: y.code_index, cluster: InstTestCluster + 1)))
        // Function-entry binding: the entry names the installed code; an index naming no code object is refused.
        f := ct.AllocRayFunction(2, 3).Must()
        InstallFunctionEntry(mut ct, f, trusted.CodeKindFnGlint, x.code_index).Must()
        fe := ct.GetFunction(f).Must()
        Assert(fe.Kind() == trusted.CodeKindFnGlint && fe.EntryAddr() == x.start && fe.CodeIndex() == x.code_index)
        Assert(fe.Arity() == 2 && fe.Regs() == 3)
        Assert(InstTestKind(InstallFunctionEntry(mut ct, f, trusted.CodeKindFnHeliosO1, x.code_index)) == layout.CompileErrorKind.Internal)
        Assert(ct.GetFunction(f).Must().Kind() == trusted.CodeKindFnGlint)
        Assert(InstTestKind(InstallFunctionEntry(mut ct, f, trusted.CodeKindFnGlint, f)) == layout.CompileErrorKind.Internal)
        unpublished := ct.AllocCodeObject(trusted.CodeKindGlintFn, x.start).Must()
        Assert(InstTestKind(InstallFunctionEntry(mut ct, f, trusted.CodeKindFnGlint, unpublished)) == layout.CompileErrorKind.Internal)
        ct2.Release()
    }
    ct.Release()
    cc.Release()
    inst.Release()
}

// The kind of a refusal, or `Verify` for a success, which no call here returns.
InstTestKind(r: layout.CompileError!void): layout.CompileErrorKind {
    r else err {
        return err.kind
    }
    return layout.CompileErrorKind.Verify
}

// One cluster's work on its own task: makes its context and code table, installs 30 batches of 4 objects through the
// shared installer, and checks every object is still in the code map at the end, whatever the other task published.
InstTestClusterRun(inst: &CodeInstaller, heap: &Heap, cluster: u32, ok: &atomic.Atomic[u32]) {
    a := heap.Alloc()
    var cc := ClusterCode.New(a, cluster) else {
        return
    }
    var ct := trusted.CodeTable.New(4096, 1024) else {
        cc.Release()
        return
    }
    var bytes: [400]u8 = [0x90; 400]
    bytes[0] = 0xC3
    no_relocs: [1]masm_x64.Reloc = [masm_x64.Reloc(kind: masm_x64.RelocKind.Imm32Shape, at: 0, arg: 0, aux: 0)]
    no_tables: [1]u64 = [0]
    one := InstallObject(kind: trusted.CodeKindGlintFn, code: bytes[0..100], relocs: no_relocs[0..0], record_tables: no_tables[0..0], code_index: InstallNoIndex, lead_granules: 0)
    objs: [4]InstallObject = [one, one, one, one]
    var starts: [120]u64 = [0; 120]
    var good := true
    for b in 0..30 {
        cc.Install(inst, mut ct, &objs) else {
            good = false
            break
        }
        for i in 0..4 {
            p := cc.Placed()[i]
            good = good && p.failed.IsNone()
            starts[b * 4 + i] = p.start
        }
    }
    for s in starts {
        r := vm.CodeMapLookup(s) else {
            good = false
            continue
        }
        good = good && r.cluster_id == cluster && r.start == s && vm.CodeMapLookup(s + 99).IsSome()
    }
    if good {
        // relaxed; the scope's join orders it before the test's load
        _ = ok.FetchAdd(1, atomic.Relaxed)
    }
    ct.Release()
    cc.Release()
}

test "install: two clusters install at once through one shared installer, and the code map keeps both (CT8.7)" (sys: &System) {
    a := sys.heap.Alloc()
    var inst := CodeInstaller.New(a, vm.MaxCodeRegions).Must()
    Assert(InstTestShims(mut inst))
    ok := atomic.Atomic[u32].New(0)
    scope s := sys.io.Scope() {
        s.go InstTestClusterRun(&inst, sys.heap, 21, &ok)
        s.go InstTestClusterRun(&inst, sys.heap, 22, &ok)
    }
    // relaxed; after the join
    Assert(ok.Load(atomic.Relaxed) == 2)
    inst.Release()
}

InstTestRefuseRegion(ctx: uint, base: u64): bool {
    _ = ctx
    _ = base
    return false
}

test "install: a refused region is held for release and never used for another batch" (sys: &System) {
    a := sys.heap.Alloc()
    {
        var inst := CodeInstaller.New(a, vm.MaxCodeRegions).Must()
        defer inst.Release()
        inst.SetRegionHook(some(InstTestRefuseRegion), 0)
        var cc := ClusterCode.New(a, InstTestCluster).Must()
        var ct := trusted.CodeTable.New(2, 2).Must()
        code: [1]u8 = [0xC3]
        relocs: [0]masm_x64.Reloc = []
        tables: [0]u64 = []
        objs := [InstTestObject(&code, 0, 1, &relocs, 0, 0, &tables)]
        Assert(InstTestKind(cc.Place(&inst, &ct, &objs)) == layout.CompileErrorKind.Internal)
        Assert(vm.CodeRegionCount() == 1 && cc.Placed()[0].start == 0 && cc.Records().Len() == 0)
        Assert(InstTestKind(cc.Install(&inst, mut ct, &objs)) == layout.CompileErrorKind.Internal)
        Assert(vm.CodeRegionCount() == 1)
        ct.Release()
        cc.Release()
    }
    Assert(vm.CodeRegionCount() == 0)
}

test "install: a full code table rolls back the new entries, placements and records" (sys: &System) {
    a := sys.heap.Alloc()
    var inst := CodeInstaller.New(a, vm.MaxCodeRegions).Must()
    {
        var cc := ClusterCode.New(a, InstTestCluster).Must()
        defer cc.Release()
        var ct := trusted.CodeTable.New(2, 2).Must()
        code: [1]u8 = [0xC3]
        relocs: [0]masm_x64.Reloc = []
        tables: [0]u64 = []
        obj := InstTestObject(&code, 0, 1, &relocs, 0, 0, &tables)
        first := [obj]
        cc.Install(&inst, mut ct, &first).Must()
        older := cc.Placed()[0]
        objs := [obj, obj]
        cc.Place(&inst, &ct, &objs).Must()
        start := cc.Placed()[0].start
        Assert(start != 0)
        Assert(InstTestKind(cc.Commit(&inst, mut ct)) == layout.CompileErrorKind.Internal)
        Assert(cc.Records().Len() == 1 && ct.GetCodeObject(older.code_index).IsSome())
        Assert(ct.GetCodeObject(1 - older.code_index).IsNone())
        Assert(vm.CodeMapLookup(older.start).IsSome() && vm.CodeMapLookup(start).IsNone())
        for p in cc.Placed() {
            Assert(p.failed.Must() == layout.CompileErrorKind.Internal && p.start == 0 && p.code_index == InstallNoIndex)
        }
        ct.Release()
    }
    inst.Release()
}

test "install: a rejected range update preserves the old map and permits the next publication" (sys: &System) {
    inst := CodeInstaller.New(sys.heap.Alloc(), vm.MaxCodeRegions).Must()
    old := vm.CodeRange(start: 64, end: 128, code_index: 1, cluster_id: InstTestCluster)
    initial := [old]
    snap := vm.CodeMapSnapshot.Of(&initial).Must()
    Assert(snap.Lookup(64).Must().code_index == 1 && snap.Lookup(128).IsNone())
    inst.PublishRanges(&initial).Must()
    rejected := [vm.CodeRange(start: 64, end: 96, code_index: 2, cluster_id: InstTestCluster)]
    Assert(InstTestKind(inst.PublishRanges(&rejected)) == layout.CompileErrorKind.Internal)
    Assert(vm.CodeMapLookup(64).Must().code_index == 1)
    next := [vm.CodeRange(start: 128, end: 192, code_index: 3, cluster_id: InstTestCluster)]
    inst.PublishRanges(&next).Must()
    Assert(vm.CodeMapLookup(64).Must().code_index == 1 && vm.CodeMapLookup(128).Must().code_index == 3)
    inst.Release()
}
