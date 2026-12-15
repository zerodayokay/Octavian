// Why: CodeInstaller and ClusterCode need integration tests for multi-chunk/multi-region placement, fresh-page sealing, and CodeMap lookup.
// What: Tests covering chunk crossing, SharedStubs per-region copies, fresh-page packing, map-refusal rollbacks, and region-hook holds.
// How: Installs synthetic code objects across multiple chunks and regions, inspects memory protections before commit, and verifies exact PC-to-record mappings.

import layout
import oct_heap.trusted
import oct_platform.vm
import masm_x64
import std.raw

// The synthetic `SharedStubs` image: stub 0 at 0 (`ret`), stub 1 at 64 (`call [rip + shim 1]`, a `ShimSlot` site at
// 66), and a frame descriptor `push imm32` at 99 whose `Imm32CodeObject` site at 100 holds kind Stub and index 9.
const InstTestStubsLen: int = 128
const InstTestStubDesc: u32 = (4 << 28) | 9

// The shim addresses the test installer's regions get.
const InstTestShim0: u64 = 0x1111_2222_3333_4444
const InstTestShim1: u64 = 0x5555_6666_7777_8888
const InstTestShim2: u64 = 0x9999_AAAA_BBBB_CCCC

// The cluster id of the tests' first cluster.
const InstTestCluster: u32 = 7

// One installed object as a test keeps it.
struct InstTestInstalled {
    start: u64
    length: int
    code_index: u32
    cluster: u32
}

// A byte of executable memory: an address an installed object or a region's chunk 0 covers.
InstTestByteAt(addr: u64): u8 {
    unsafe "invariant: addr lies in a committed chunk of a live code region (an installed object or its region's own chunk), whose executable view is readable; established by: the test's install before the read" {
        return raw.Read[u8](raw.FromAddr[u8](Trunc[uint](addr)))
    }
}

// The little-endian value of the `n` bytes at `addr`.
InstTestLeAt(addr: u64, n: int): u64 {
    var v: u64 = 0
    for k in 0..n {
        v |= u64(InstTestByteAt(addr +% Trunc[u64](k))) << Cast[u64](8 * k)
    }
    return v
}

// The address a rel32 field at `field` reaches (measured from the field's end).
InstTestRel32Target(field: u64): u64 {
    d := Trunc[i32](Trunc[u32](InstTestLeAt(field, 4)))
    return field +% 4 +% Trunc[u64](i64(d))
}

// After Place's checked close, verify the staged ranges are unpublished and both views are sealed.
InstTestBatchSealedBeforeCommit(inst: &CodeInstaller, cc: &ClusterCode): bool {
    if !cc.st.batch.open {
        return false
    }
    var g := inst.Space().Lock()
    defer g.Unlock()
    for it in cc.st.batch.items.Items() {
        if !it.failed.IsNone() {
            continue
        }
        if it.code_index != InstallNoIndex || !vm.CodeMapLookup(it.start).IsNone() {
            return false
        }
        if !vm.QuerySupported() {
            continue
        }
        chunk := cc.st.chunks.slots[it.slot].chunk else {
            return false
        }
        if !(g.CodeViewsSealed(chunk, it.g0 * InstGranuleBytes, it.gn * InstGranuleBytes) else { false }) {
            return false
        }
    }
    return true
}

// Sets shims 0 to 2 of a test's installer.
InstTestShims(inst: mut CodeInstaller): bool {
    shims := [InstTestShim0, InstTestShim1, InstTestShim2]
    inst.SetShims(&shims) else {
        return false
    }
    return true
}

// Gives `cc` the synthetic `SharedStubs` image.
InstTestSetStubs(cc: mut ClusterCode): bool {
    var code: [128]u8 = [0xCC; 128]
    code[0] = 0xC3
    code[64] = 0xFF
    code[65] = 0x15
    code[99] = 0x68
    for k in 0..4 {
        code[100 + k] = Trunc[u8](InstTestStubDesc >> Cast[u32](8 * k))
    }
    relocs := [
        masm_x64.Reloc(kind: masm_x64.RelocKind.ShimSlot, at: 66, arg: 1, aux: 0),
        masm_x64.Reloc(kind: masm_x64.RelocKind.Imm32CodeObject, at: 100, arg: InstTestStubDesc & layout.DescriptorIndexMask, aux: 0),
    ]
    stubs: [2]u32 = [0, 64]
    cc.SetSharedStubs(SharedStubsImage(code: &code, relocs: &relocs, stubs: &stubs)) else {
        return false
    }
    return true
}

// Appends a synthetic object of `n` bytes (at least 11) to `bytes` and its two sites to `relocs`: `jmp rel32` to
// shared stub 1 at 0 (a `SharedStub` site at 1) and `call [rip + shim 2]` at 5 (a `ShimSlot` site at 7), then a
// pattern from `seed`. False when a list cannot grow.
InstTestAppendObject(bytes: mut List[u8], relocs: mut List[masm_x64.Reloc], n: int, seed: int): bool {
    base := bytes.Len()
    bytes.Resize(base + n, 0) else {
        return false
    }
    bytes[base] = 0xE9
    bytes[base + 5] = 0xFF
    bytes[base + 6] = 0x15
    for i in 11..n {
        bytes[base + i] = Trunc[u8](i * 7 + seed)
    }
    relocs.Push(masm_x64.Reloc(kind: masm_x64.RelocKind.SharedStub, at: 1, arg: 1, aux: 0)) else {
        return false
    }
    relocs.Push(masm_x64.Reloc(kind: masm_x64.RelocKind.ShimSlot, at: 7, arg: 2, aux: 0)) else {
        return false
    }
    return true
}
// The object of `n` bytes at `bytes[off..]` with sites `relocs[r0..r1]` and record tables `tables`.
InstTestObject(bytes: []u8, off: int, n: int, relocs: []masm_x64.Reloc, r0: int, r1: int, tables: []u64): InstallObject from bytes, relocs, tables {
    return InstallObject(
        kind: trusted.CodeKindGlintFn,
        code: bytes[off..off + n],
        relocs: relocs[r0..r1],
        record_tables: tables,
        code_index: InstallNoIndex,
        lead_granules: 0,
    )
}

// `x` rounded up to a granule.
InstTestAlign(x: u64): u64 {
    return (x + 63) & ~u64(63)
}

// The record of code object `idx` in `cc`; a test asserts it exists.
InstTestRecord(cc: &ClusterCode, idx: u32): ?CodeObjectRecord {
    for r in cc.Records() {
        if r.code_index == idx {
            return some(r)
        }
    }
    return none
}

// The region base of installed object `idx`.
InstTestRegionOf(cc: &ClusterCode, idx: u32): u64 {
    r := InstTestRecord(cc, idx) else {
        return 0
    }
    return r.chunk.RegionChunk().Base()
}

// The chunk base of installed object `idx` (independent of OS reservation granularity).
InstTestChunkOf(cc: &ClusterCode, idx: u32): u64 {
    r := InstTestRecord(cc, idx) else {
        return 0
    }
    return r.chunk.Base()
}

// CodeMap check for one installed object: every pc maps to it, and one past its end maps to no object or to one
// starting there.
InstTestMapsWhole(s: InstTestInstalled): bool {
    end := s.start +% Trunc[u64](s.length)
    var pc := s.start
    for pc < end {
        r := vm.CodeMapLookup(pc) else {
            return false
        }
        if r.start != s.start || r.end != end || r.code_index != s.code_index || r.cluster_id != s.cluster {
            return false
        }
        pc += 1
    }
    return InstTestMapsNothingAt(end)
}

// One past an object's end: no object, or the next one starting exactly there.
InstTestMapsNothingAt(end: u64): bool {
    if r := vm.CodeMapLookup(end) {
        return r.start == end
    }
    return true
}

// The sites of synthetic object `s` (InstTestAppendObject) point to their relocated targets: its `jmp` at the cluster's copy of
// stub 1 in its region, its `call [rip + disp32]` at slot 2 of the region's shim table, which holds InstTestShim2.
InstTestSitesFilled(cc: &ClusterCode, s: InstTestInstalled): bool {
    region := InstTestRegionOf(cc, s.code_index)
    stub := cc.SharedStubAddr(region, 1) else {
        return false
    }
    slot := region + Trunc[u64](InstallShimTableOffset + 16)
    return region != 0 && InstTestByteAt(s.start) == 0xE9 && InstTestRel32Target(s.start + 1) == stub && InstTestRel32Target(s.start + 7) == slot && InstTestLeAt(slot, 8) == InstTestShim2
}
test "install: batches cross chunks, both views are sealed before commit and every pc is mapped (CT8.3, CT8.7)" (sys: &System) {
    var arena := Arena.New(sys.heap).Must()
    defer arena.Free()
    a := sys.heap.Alloc()
    var inst := CodeInstaller.New(a, vm.MaxCodeRegions).Must()
    Assert(InstTestShims(mut inst))
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    Assert(InstTestSetStubs(mut cc))
    var ct := trusted.CodeTable.New(4096, 1024).Must()
    var seen := List[InstTestInstalled].New(&arena)
    var seeds := List[int].New(&arena)
    no_tables: [1]u64 = [0]
    var seed := 12345
    for _ in 0..40 {
        var bytes := List[u8].New(&arena)
        var relocs := List[masm_x64.Reloc].New(&arena)
        var sizes: [8]int = [0; 8]
        for i in 0..8 {
            seed = (seed * 1103515245 + 12345) & 0x7FFF_FFFF
            sizes[i] = 11 + seed % 6000
            Assert(InstTestAppendObject(mut bytes, mut relocs, sizes[i], seed))
            seeds.Push(seed).Must()
        }
        bs := bytes.Done()
        rs := relocs.Done()
        var objs := List[InstallObject].New(&arena)
        var off := 0
        for i in 0..8 {
            objs.Push(InstTestObject(bs[..], off, sizes[i], rs[..], 2 * i, 2 * i + 2, no_tables[0..0])).Must()
            off += sizes[i]
        }
        cc.Place(&inst, &ct, objs.Items()).Must()
        Assert(InstTestBatchSealedBeforeCommit(&inst, &cc))
        cc.Commit(&inst, mut ct).Must()
        placed := cc.Placed()
        Assert(placed.Len() == 8)
        for i in 0..8 {
            p := placed[i]
            Assert(p.failed.IsNone() && p.start % 64 == 0 && Cast[int](p.length) == sizes[i])
            if i > 0 {
                q := placed[i - 1]
                // A batch's objects in one chunk are placed contiguously (one Write per range).
                if InstTestChunkOf(&cc, p.code_index) == InstTestChunkOf(&cc, q.code_index) {
                    Assert(p.start == InstTestAlign(q.start + u64(q.length)))
                }
            }
            seen.Push(InstTestInstalled(start: p.start, length: sizes[i], code_index: p.code_index, cluster: InstTestCluster)).Must()
        }
    }
    var chunks := 0
    var last_chunk: u64 = 0
    for i in 0..seen.Len() {
        s := seen[i]
        Assert(InstTestSitesFilled(&cc, s))
        for k in 11..s.length {
            Assert(InstTestByteAt(s.start + Trunc[u64](k)) == Trunc[u8](k * 7 + seeds[i]))
        }
        // An object never spans chunks.
        cb := InstTestChunkOf(&cc, s.code_index)
        Assert(cb != 0 && s.start >= cb && s.start + Trunc[u64](s.length) <= cb + Trunc[u64](vm.CodeChunkBytes))
        if cb != last_chunk {
            chunks += 1
            last_chunk = cb
        }
        Assert(InstTestMapsWhole(s))
    }
    Assert(chunks > 4)
    // Decode the relocated prefix read from the executable view, then check its targets above.
    var prefix: [11]u8 = [0; 11]
    for i in 0..prefix.Len() {
        prefix[i] = InstTestByteAt(seen[0].start + Trunc[u64](i))
    }
    decoded := masm_x64.Disassemble(sys, &prefix, false).Must()
    if decoded.found {
        ops := masm_x64.Instructions(&arena, decoded.text).Must()
        Assert(ops.Len() == 2 && ops[0].StartsWith("jmp") && ops[1].StartsWith("call"))
    } else {
        Assert(!masm_x64.ObjdumpRequired(sys))
    }
    // The cluster's first chunk of the region holds its SharedStubs copy, relocated there: its shim site reaches slot
    // 1, and its descriptor keeps kind Stub.
    region := InstTestRegionOf(&cc, seen[0].code_index)
    copy := cc.SharedStubAddr(region, 0).Must()
    Assert(copy == region + 0x1_0000 && InstTestByteAt(copy) == 0xC3)
    Assert(InstTestRel32Target(copy + 66) == region + Trunc[u64](InstallShimTableOffset + 8))
    Assert(Trunc[u32](InstTestLeAt(copy + 100, 4)) == InstTestStubDesc)
    Assert(InstTestLeAt(region + Trunc[u64](InstallShimTableOffset), 8) == InstTestShim0)
    ct.Release()
    cc.Release()
    inst.Release()
}

test "install: whole-chunk objects fill two regions, each with its own SharedStubs copy, then CodeSpace (L-198)" (sys: &System) {
    var arena := Arena.New(sys.heap).Must()
    defer arena.Free()
    a := sys.heap.Alloc()
    var inst := CodeInstaller.New(a, 2).Must()
    Assert(InstTestShims(mut inst))
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    Assert(InstTestSetStubs(mut cc))
    var ct := trusted.CodeTable.New(4096, 1024).Must()
    n := cc.MaxObjectBytes()
    Assert(n == vm.CodeChunkBytes - InstTestStubsLen)
    var bytes := List[u8].New(&arena)
    var relocs := List[masm_x64.Reloc].New(&arena)
    Assert(InstTestAppendObject(mut bytes, mut relocs, n, 3))
    no_tables: [1]u64 = [0]
    bs := bytes.Done()
    rs := relocs.Done()
    var objs := List[InstallObject].New(&arena)
    for _ in 0..16 {
        objs.Push(InstTestObject(bs[..], 0, n, rs[..], 0, 2, no_tables[0..0])).Must()
    }
    var installed := 0
    var full := false
    var regions: [2]u64 = [0, 0]
    for _ in 0..200 {
        cc.Place(&inst, &ct, objs.Items()).Must()
        Assert(InstTestBatchSealedBeforeCommit(&inst, &cc))
        cc.Commit(&inst, mut ct).Must()
        for p in cc.Placed() {
            if why := p.failed {
                Assert(why == layout.CompileErrorKind.CodeSpace && p.start == 0)
                full = true
                continue
            }
            // After a CodeSpace refusal no later object of the batch finds room.
            Assert(!full)
            installed += 1
            s := InstTestInstalled(start: p.start, length: n, code_index: p.code_index, cluster: InstTestCluster)
            Assert(vm.CodeMapLookup(p.start).Must().code_index == p.code_index)
            Assert(vm.CodeMapLookup(p.start + Trunc[u64](n - 1)).Must().code_index == p.code_index)
            Assert(InstTestMapsNothingAt(p.start + Trunc[u64](n)))
            r := InstTestRegionOf(&cc, p.code_index)
            if regions[0] == 0 || regions[0] == r {
                regions[0] = r
            } else {
                Assert(regions[1] == 0 || regions[1] == r)
                regions[1] = r
            }
            if installed % 97 == 0 {
                Assert(InstTestSitesFilled(&cc, s))
            }
        }
        if full {
            break
        }
    }
    // Every chunk of both regions but each region's own chunk 0 took one object; then the space was full.
    Assert(full && installed == 2 * 1023 && vm.CodeRegionCount() == 2)
    Assert(regions[0] != 0 && regions[1] != 0 && regions[0] != regions[1])
    for r in regions {
        Assert(cc.SharedStubAddr(r, 0).Must() == r + 0x1_0000)
        Assert(InstTestLeAt(r + Trunc[u64](InstallShimTableOffset + 16), 8) == InstTestShim2)
    }
    ct.Release()
    cc.Release()
    inst.Release()
}

test "install: a batch writes adjacent granules together after first fit revisits their chunk" (sys: &System) {
    a := sys.heap.Alloc()
    inst := CodeInstaller.New(a, 1).Must()
    {
        var cc := ClusterCode.New(a, InstTestCluster).Must()
        defer cc.Release()
        var ct := trusted.CodeTable.New(8, 8).Must()
        code: [65536]u8 = [0x90; 65536]
        relocs: [0]masm_x64.Reloc = []
        tables: [0]u64 = []
        short := InstTestObject(&code, 0, 64, &relocs, 0, 0, &tables)
        long := InstTestObject(&code, 0, vm.CodeChunkBytes, &relocs, 0, 0, &tables)
        objs := [short, long, short]
        cc.Place(&inst, &ct, &objs).Must()
        p := cc.Placed()
        Assert(p[0].failed.IsNone() && p[1].failed.IsNone() && p[2].failed.IsNone())
        Assert(p[0].start + u64(p[0].length) == p[2].start && cc.st.batch.items[1].slot != cc.st.batch.items[0].slot)
        order := cc.st.batch.order.Items()
        Assert(order[0].item == 0 && order[1].item == 2 && order[2].item == 1)
        cc.Commit(&inst, mut ct).Must()
        for i in 0..objs.Len() {
            Assert(cc.Records()[i].Start() == cc.Placed()[i].start)
            Assert(vm.CodeMapLookup(cc.Placed()[i].start).Must().code_index == cc.Placed()[i].code_index)
        }
        ct.Release()
    }
    inst.Release()
}

test "install: a refused SharedStubs copy can be retried in its original chunk" (sys: &System) {
    a := sys.heap.Alloc()
    inst := CodeInstaller.New(a, 1).Must()
    {
        var cc := ClusterCode.New(a, InstTestCluster).Must()
        defer cc.Release()
        var ct := trusted.CodeTable.New(8, 8).Must()
        code: [16]u8 = [0x90; 16]
        stub_relocs := [masm_x64.Reloc(kind: masm_x64.RelocKind.Abs64Cluster, at: 8, arg: 0, aux: 0)]
        stubs: [1]u32 = [0]
        cc.SetSharedStubs(SharedStubsImage(code: &code, relocs: &stub_relocs, stubs: &stubs)).Must()
        relocs: [0]masm_x64.Reloc = []
        tables: [1]u64 = [63]
        objs := [InstTestObject(&code, 0, code.Len(), &relocs, 0, 0, tables[0..0])]
        cc.Install(&inst, mut ct, &objs).Must()
        Assert(cc.Placed()[0].failed.Must() == layout.CompileErrorKind.Internal && cc.Records().Len() == 0)
        chunk := cc.st.chunks.slots[0].chunk.Must()
        Assert(cc.SharedStubAddr(chunk.RegionChunk().Base(), 0).IsNone())
        cc.SetClusterTables(&tables).Must()
        cc.Install(&inst, mut ct, &objs).Must()
        Assert(cc.st.chunks.n == 1 && cc.Records().Len() == 2)
        placed := cc.Placed()[0]
        Assert(placed.failed.IsNone() && placed.start == chunk.Base() + 64)
        Assert(cc.SharedStubAddr(chunk.RegionChunk().Base(), 0).Must() == chunk.Base())
        Assert(InstTestLeAt(chunk.Base() + 8, 8) == tables[0])
        Assert(vm.CodeMapLookup(placed.start).Must().code_index == placed.code_index)
        ct.Release()
    }
    inst.Release()
}

test "install: fresh pages pack a batch, including gaps, and leave old protections and ranges intact" (sys: &System) {
    a := sys.heap.Alloc()
    inst := CodeInstaller.NewFresh(a, 1).Must()
    defer inst.Release()
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    defer cc.Release()
    var ct := trusted.CodeTable.New(8, 8).Must()
    defer ct.Release()
    code: [1]u8 = [0x90]
    relocs: [0]masm_x64.Reloc = []
    too_wide := [masm_x64.Reloc(kind: masm_x64.RelocKind.Imm32CodeObject, at: 0, arg: 0x1000_0000, aux: 0)]
    bad_code: [8]u8 = [0x91; 8]
    tables: [0]u64 = []
    obj := InstTestObject(&code, 0, code.Len(), &relocs, 0, 0, &tables)
    bad := InstTestObject(&bad_code, 0, bad_code.Len(), &too_wide, 0, 1, &tables)
    batch := [obj, bad, obj]
    cc.Place(&inst, &ct, &batch).Must()
    Assert(InstTestBatchSealedBeforeCommit(&inst, &cc))
    first := cc.Placed()[0].start
    last := cc.Placed()[2].start
    Assert(first != 0 && last == first + 128 && cc.Placed()[1].failed.IsSome())
    Assert(InstTestByteAt(first + 64) == InstPad)
    cc.Commit(&inst, mut ct).Must()
    first_idx := cc.Placed()[0].code_index
    last_idx := cc.Placed()[2].code_index
    Assert(cc.Records().Len() == 2)

    // This pending object covers two pages. A raw sibling write into the previous batch's page must refuse.
    page := vm.CodePageBytes()
    page_u64 := Trunc[u64](page)
    var large := List[u8].New(sys.arena)
    large.Resize(page + 1, 0x91).Must()
    next := [InstTestObject(large.Items(), 0, large.Len(), &relocs, 0, 0, &tables)]
    cc.Place(&inst, &ct, &next).Must()
    Assert(InstTestBatchSealedBeforeCommit(&inst, &cc))
    Assert(cc.Placed()[0].start == first + page_u64)
    chunk := cc.Records()[0].chunk
    var refused: bool
    {
        var g := inst.Space().Lock()
        defer g.Unlock()
        refused = false
        g.Write(chunk, 32, &code) else err {
            refused = match err {
                vm.RangeError { true }
                _ { false }
            }
        }
    }
    Assert(refused)
    cc.Commit(&inst, mut ct).Must()
    cross := cc.Placed()[0]
    Assert(InstTestMapsWhole(InstTestInstalled(start: cross.start, length: large.Len(), code_index: cross.code_index, cluster: InstTestCluster)))
    again := [obj]
    cc.Install(&inst, mut ct, &again).Must()
    Assert(cc.Placed()[0].start == first + 3 * page_u64)
    Assert(vm.CodeMapLookup(first).Must().code_index == first_idx && vm.CodeMapLookup(last).Must().code_index == last_idx)
    Assert(vm.CodeMapLookup(first + 64).IsNone() && InstTestByteAt(first) == code[0] && InstTestByteAt(last) == code[0])
    if vm.QuerySupported() {
        var check := inst.Space().Lock()
        Assert(check.CodeViewsSealed(chunk, 0, 4 * page).Must())
        check.Unlock()
    }
}

test "install: fresh pages stay retired when a map refusal rolls back a pending stub copy" (sys: &System) {
    a := sys.heap.Alloc()
    var inst := CodeInstaller.NewFresh(a, 1).Must()
    defer inst.Release()
    Assert(InstTestShims(mut inst))
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    defer cc.Release()
    Assert(InstTestSetStubs(mut cc))
    var ct := trusted.CodeTable.New(8, 8).Must()
    defer ct.Release()
    code: [1]u8 = [0x90]
    relocs: [0]masm_x64.Reloc = []
    tables: [0]u64 = []
    objs := [InstTestObject(&code, 0, code.Len(), &relocs, 0, 0, &tables)]
    cc.Place(&inst, &ct, &objs).Must()
    old := cc.Placed()[0].start
    chunk := cc.st.chunks.slots[0].chunk.Must()
    base := chunk.Base()
    Assert(old == base + Trunc[u64](InstTestStubsLen) && InstTestBatchSealedBeforeCommit(&inst, &cc))
    conflicting := [vm.CodeRange(start: old, end: old + 1, code_index: 7, cluster_id: InstTestCluster)]
    inst.PublishRanges(&conflicting).Must()
    Assert(InstTestKind(cc.Commit(&inst, mut ct)) == layout.CompileErrorKind.Internal)
    Assert(cc.Records().Len() == 0 && cc.st.chunks.slots[0].free == InstGranules)
    Assert(cc.SharedStubAddr(chunk.RegionChunk().Base(), 0).IsNone() && vm.CodeMapLookup(base).IsNone())

    page_u64 := Trunc[u64](vm.CodePageBytes())
    cc.Place(&inst, &ct, &objs).Must()
    Assert(cc.Placed()[0].start == old + page_u64 && InstTestBatchSealedBeforeCommit(&inst, &cc))
    cc.Commit(&inst, mut ct).Must()
    Assert(cc.Records().Len() == 2 && cc.st.chunks.n == 1)
    Assert(cc.SharedStubAddr(chunk.RegionChunk().Base(), 0).Must() == base + page_u64)
    Assert(vm.CodeMapLookup(old).Must().code_index == 7 && InstTestByteAt(old) == code[0])
}

test "install: fresh pages order a retried stub copy before dependents in earlier chunks" (sys: &System) {
    var arena := Arena.New(sys.heap).Must()
    defer arena.Free()
    a := sys.heap.Alloc()
    for stub_index in [u32(9), u32(0x1000_0000)] {
        inst := CodeInstaller.NewFresh(a, 1).Must()
        defer inst.Release()
        var cc := ClusterCode.New(a, InstTestCluster).Must()
        defer cc.Release()
        var ct := trusted.CodeTable.New(8, 8).Must()
        defer ct.Release()
        stub_bytes: [4]u8 = [0; 4]
        stub_relocs := [masm_x64.Reloc(kind: masm_x64.RelocKind.Imm32CodeObject, at: 0, arg: stub_index, aux: 0)]
        stubs: [1]u32 = [0]
        cc.SetSharedStubs(SharedStubsImage(code: &stub_bytes, relocs: &stub_relocs, stubs: &stubs)).Must()
        code: [4]u8 = [0; 4]

        // Recreate the free granules and retired page left by a rolled-back first install.
        cc.st.chunks.Reserve(a, 1).Must()
        var g := inst.Space().Lock()
        _ = cc.TakeChunk(&inst, mut g).Must()
        early := cc.st.chunks.slots[0].chunk.Must()
        g.Write(early, 0, &code).Must()
        g.Unlock()

        var large := List[u8].New(&arena)
        large.Resize(cc.MaxObjectBytes(), InstPad).Must()
        relocs := [masm_x64.Reloc(kind: masm_x64.RelocKind.SharedStub, at: 0, arg: 0, aux: 0)]
        tables: [0]u64 = []
        objs := [
            InstTestObject(large.Items(), 0, large.Len(), &relocs, 0, 1, &tables),
            InstTestObject(&code, 0, code.Len(), &relocs, 0, 1, &tables),
        ]
        cc.Place(&inst, &ct, &objs).Must()
        Assert(InstTestBatchSealedBeforeCommit(&inst, &cc))
        Assert(cc.st.chunks.n == 2)
        late := cc.st.chunks.slots[1].chunk.Must()
        cc.Commit(&inst, mut ct).Must()
        check := inst.Space().Lock()
        early_floor := check.FreshFloor(early)
        late_floor := check.FreshFloor(late)
        check.Unlock()
        page := vm.CodePageBytes()
        page_u64 := Trunc[u64](page)
        if stub_index == 9 {
            big := cc.Placed()[0]
            small := cc.Placed()[1]
            Assert(cc.Records().Len() == 3 && ct.AllocatedCount() == 3)
            Assert(big.start == late.Base() + 64 && small.start == early.Base() + page_u64)
            Assert(InstTestRel32Target(big.start) == late.Base() && InstTestRel32Target(small.start) == late.Base())
            Assert(late_floor == vm.CodeChunkBytes && vm.CodeMapLookup(late.Base()).IsSome())
            Assert(vm.CodeMapLookup(late.Base() + Trunc[u64](vm.CodeChunkBytes - 1)).Must().code_index == big.code_index)
            Assert(vm.CodeMapLookup(late.Base() + Trunc[u64](vm.CodeChunkBytes)).IsNone())
        } else {
            Assert(cc.Records().Len() == 0 && ct.AllocatedCount() == 0)
            Assert(cc.Placed()[0].failed.IsSome() && cc.Placed()[1].failed.IsSome())
            Assert(cc.SharedStubAddr(early.RegionChunk().Base(), 0).IsNone() && vm.CodeMapLookup(early.Base() + page_u64).IsNone())
            Assert(early_floor == page && late_floor == 0)
        }
    }
}

test "install: fresh pages roll back a pending commit after an unverified window" (sys: &System) {
    a := sys.heap.Alloc()
    inst := CodeInstaller.NewFresh(a, 1).Must()
    defer inst.Release()
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    defer cc.Release()
    var ct := trusted.CodeTable.New(8, 8).Must()
    defer ct.Release()
    code: [1]u8 = [0x90]
    relocs: [0]masm_x64.Reloc = []
    tables: [0]u64 = []
    objs := [InstTestObject(&code, 0, code.Len(), &relocs, 0, 0, &tables)]
    cc.Install(&inst, mut ct, &objs).Must()
    old := cc.Placed()[0]
    cc.Place(&inst, &ct, &objs).Must()
    next := cc.Placed()[0].start
    Assert(next == old.start + Trunc[u64](vm.CodePageBytes()) && InstTestBatchSealedBeforeCommit(&inst, &cc))

    {
        var g := inst.Space().Lock()
        defer g.Unlock()
        _ = g.TestRefuseWriteOpen(31)
    }
    Assert(InstTestKind(cc.Commit(&inst, mut ct)) == layout.CompileErrorKind.Internal)
    Assert(ct.AllocatedCount() == 1 && cc.Records().Len() == 1 && cc.Placed()[0].failed.IsSome())
    Assert(vm.CodeMapLookup(old.start).Must().code_index == old.code_index && vm.CodeMapLookup(next).IsNone())
    Assert(InstTestKind(cc.Place(&inst, &ct, &objs)) == layout.CompileErrorKind.Internal)
    if vm.QuerySupported() {
        var check := inst.Space().Lock()
        Assert(check.CodeViewsSealed(cc.Records()[0].chunk, 0, code.Len()).Must())
        check.Unlock()
    }
}

InstTestKeepFirstRegion(ctx: uint, base: u64): bool {
    _ = ctx
    _ = base
    return vm.CodeRegionCount() == 1
}

test "install: fresh pages region initialization hold blocks a pending commit and guarded access" (sys: &System) {
    a := sys.heap.Alloc()
    var inst := CodeInstaller.NewFresh(a, 2).Must()
    defer inst.Release()
    inst.SetRegionHook(some(InstTestKeepFirstRegion), 0)
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    defer cc.Release()
    var other := ClusterCode.New(a, InstTestCluster + 1).Must()
    defer other.Release()
    var ct := trusted.CodeTable.New(8, 8).Must()
    defer ct.Release()
    code: [1]u8 = [0x90]
    relocs: [0]masm_x64.Reloc = []
    tables: [0]u64 = []
    objs := [InstTestObject(&code, 0, code.Len(), &relocs, 0, 0, &tables)]
    cc.Install(&inst, mut ct, &objs).Must()
    old := cc.Placed()[0]
    cc.Place(&inst, &ct, &objs).Must()
    next := cc.Placed()[0].start
    Assert(next == old.start + Trunc[u64](vm.CodePageBytes()) && InstTestBatchSealedBeforeCommit(&inst, &cc))
    {
        var g := inst.Space().Lock()
        defer g.Unlock()
        for _ in 0..vm.CodeRegionBytes / vm.CodeChunkBytes - 2 {
            _ = g.NewChunk().Must()
        }
    }
    Assert(InstTestKind(other.Place(&inst, &ct, &objs)) == layout.CompileErrorKind.Internal)
    Assert(vm.CodeRegionCount() == 2)
    Assert(InstTestKind(cc.Commit(&inst, mut ct)) == layout.CompileErrorKind.Internal)
    Assert(ct.AllocatedCount() == 1 && cc.Records().Len() == 1 && cc.Placed()[0].failed.IsSome())

    var refused: int
    {
        var held := inst.Space().Lock()
        defer held.Unlock()
        refused = 0
        _ = held.NewChunk() else { refused += 1 }
        held.Write(cc.Records()[0].chunk, 2 * vm.CodePageBytes(), &code) else { refused += 1 }
        pending := [vm.CodeRange(start: next, end: next + 1, code_index: 9, cluster_id: InstTestCluster)]
        _ = held.Publish(&vm.CodeMapSnapshot.Of(&pending).Must()) else { refused += 1 }
    }
    Assert(refused == 3 && vm.CodeMapLookup(old.start).Must().code_index == old.code_index && vm.CodeMapLookup(next).IsNone())
}
