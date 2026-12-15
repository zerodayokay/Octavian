// Why: Staged first-Glint bundle installation needs tests for page sealing, .pdata row matching, reservation cleanup, and refusal rollback.
// What: Integration test for StageFirstGlintBundle, PlaceFirstGlintBundle, Publish, and Close.
// How: Verifies three-range sealed placement, unwind metadata registration, reborrow prevention, and revoked-adapter rejection.

import glint
import layout
import oct_front.lumen
import oct_heap.stack
import oct_heap.trusted
import oct_platform.cpu
import oct_platform.native
import oct_platform.vm
import masm
import masm_x64
import std.proc

FirstBundleTestRefuses(cc: mut ClusterCode, inst: &CodeInstaller, bundle: FirstGlintBundle): bool {
    bad := cc.PlaceFirstGlintBundle(inst, bundle) else err {
        return bundle.Cancel() && err.kind == layout.CompileErrorKind.Verify
    }
    _ = bad.Cancel()
    return false
}

FirstBundleCheckReborrow(table: mut trusted.CodeTable, installed: &FirstGlintInstalled): bool {
    return installed.MatchesTable(&*table)
}

FirstBundlePublishedMatches(table: &trusted.CodeTable, ranges: &[3]vm.CodeRange, function: u32): bool {
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindGlintFn]
    for i in 0..ranges.Len() {
        r := ranges[i]
        published := table.GetCodeObject(r.code_index) else { return false }
        map := vm.CodeMapLookup(r.start) else { return false }
        if published.Kind() != kinds[i] || published.EntryAddr() != r.start || map.start != r.start ||
            map.end != r.end || map.code_index != r.code_index || map.cluster_id != 41 ||
            vm.CodeMapLookup(r.start - 1).IsSome() || vm.CodeMapLookup(r.end).IsSome() {
            return false
        }
    }
    f := table.GetFunction(function) else { return false }
    return f.Kind() == trusted.CodeKindFnGlint && f.CodeIndex() == ranges[2].code_index && f.EntryAddr() == ranges[2].start
}

FirstBundleOsRows(chunk: vm.Chunk, ranges: &[3]vm.CodeRange, lengths: &[5]int, live: bool): bool {
    ray_split := ranges[0].start + Trunc[u64](lengths[0])
    glint_split := ranges[2].start + Trunc[u64](lengths[3])
    starts := [ranges[0].start, ray_split, ranges[1].start, ranges[2].start, glint_split]
    ends := [ray_split, ranges[0].start + Trunc[u64](lengths[1]), ranges[1].end, glint_split,
        ranges[2].start + Trunc[u64](lengths[4])]
    region := chunk.RegionChunk().Base()
    rows := chunk.Base() + Trunc[u64](vm.CodePageBytes()) - Trunc[u64](FirstUnwindRowsBytes)
    for i in 0..FirstUnwindRowCount {
        row := if live { rows + Trunc[u64](i * UnwRuntimeFunctionBytes) } else { 0 }
        for pc in starts[i]..ends[i] {
            if !native.TestFixedUnwindLookup(pc, region, row) {
                return false
            }
        }
    }
    for pc in [starts[0] - 1, ends[1], starts[2] - 1, ends[2], starts[3] - 1, ends[4], rows] {
        if !native.TestFixedUnwindLookup(pc, region, 0) {
            return false
        }
    }
    return true
}

// Only this isolated child can use the no-entry proof: no executable address leaves it, no code is
// invoked, and its only Windows readers are the completed synchronous lookups above with no history.
FirstBundleRetain(): never {
    proc.Exit(24)
}

FirstBundleExpectedRefusal(): never {
    proc.Exit(25)
}

FirstBundleDeleteWithoutEntry(installed: FirstGlintInstalled, table: &trusted.CodeTable, chunk: vm.Chunk, lengths: &[5]int) {
    ranges := installed.published.ranges
    installed.Close(table, FirstBundleRetain)
    if !FirstBundleOsRows(chunk, &ranges, lengths, false) {
        // Keep every owner live through process exit if deletion or absence cannot be confirmed.
        proc.Exit(24)
    }
}

FirstBundleInstalledSealed(installed: &FirstGlintInstalled, chunk: vm.Chunk): bool {
    var guard := installed.installer.Space().Lock()
    defer guard.Unlock()
    return guard.CodeViewsSealed(chunk, 0, 3 * vm.CodePageBytes()) else { false }
}

test "L-450 first Glint bundle seals exact rows and publishes only the three reachable objects" (sys: &System) {
    mode := "first-glint-publish-no-entry"
    retain_mode := "first-glint-publish-retain-on-refusal"
    if sys.args.Len() != 3 || (sys.args[2] != mode && sys.args[2] != retain_mode) {
        Assert(sys.args.Len() >= 2)
        out := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], mode], b"", 1 << 20)
        if out.code != 0 {
            sys.Print("first Glint publication child exit {code}\n", (code: out.code)) else {}
        }
        Assert(out.code == 0)
        if Target.os == Os.Windows && Target.arch == Arch.X64 {
            retained := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], retain_mode], b"", 1 << 20)
            Assert(retained.code == 25)
        }
        return
    }
    a := sys.arena
    var res := vm.ReservationTable.New(a)
    defer res.Close()
    var space := try trusted.TrustedSpace.New(a, mut res, 41, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut space, &res)
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewPreparedWithVerifyCap(32, 16).Must()
    var ct := table
    rec := glint.DrvVerifiedFunction(a, "function id(x) { return x }").Must()
    index := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
    unverified := match StageFirstGlintBundle(a, &ct, index, cpu.FeatureSet.V2) {
        ok(bad) {
            _ = bad.Cancel()
            false
        }
        err(e) { e.kind == layout.CompileErrorKind.Verify }
    }
    Assert(unverified)
    Assert(FirstGlintTestVerify(a, &ct, &cap, index))
    alloc_heap := sys.heap.Alloc()
    var inst := NewFirstGlintInstaller(alloc_heap).Must()
    var cc := ClusterCode.New(alloc_heap, 41).Must()
    shims := BuildFirstGlintShimTable().Must()
    var wrong_shims := shims
    wrong_shims[0] = 0
    inst.SetShims(&wrong_shims).Must()
    rejected := StageFirstGlintBundle(a, &ct, index, cpu.FeatureSet.V2).Must()
    rejected_slots := [rejected.glint_slot.Index(), rejected.ray_slot.Index(), rejected.entry_slot.Index()]
    Assert(FirstBundleTestRefuses(mut cc, &inst, rejected) && vm.CodeRegionCount() == 0)
    for slot in rejected_slots {
        Assert(ct.GetCodeObject(slot).IsNone())
    }
    inst.SetShims(&shims).Must()
    inst.SetRegionHook(some(InstTestRefuseRegion), 0)
    hooked := StageFirstGlintBundle(a, &ct, index, cpu.FeatureSet.V2).Must()
    Assert(FirstBundleTestRefuses(mut cc, &inst, hooked) && vm.CodeRegionCount() == 0)
    inst.SetRegionHook(none, 0)
    staged := StageFirstGlintBundle(a, &ct, index, cpu.FeatureSet.V2).Must()
    Assert(staged.StillLive() && staged.image.Addr() == ct.States().Verified(index).Must().Ref().Addr())
    slots := [staged.glint_slot.Index(), staged.ray_slot.Index(), staged.entry_slot.Index()]
    Assert(slots[0] != slots[1] && slots[1] != slots[2] && slots[0] != slots[2])
    p := cc.PlaceFirstGlintBundle(&inst, staged).Must()
    bundle := &p.bundle
    (chunk, start: _, end: _) := p.glint.Extent()
    ranges := p.Ranges()
    gr := ranges[2]
    (chunk: ray_chunk, start: ray_start, end: ray_end) := p.ray.Extent()
    (chunk: entry_chunk, start: entry_start, end: entry_end) := p.entry.Extent()
    base := chunk.Base()
    region := chunk.RegionChunk().Base()
    page := vm.CodePageBytes()
    lead := FirstUnwindPrefixBytes
    Assert(ray_chunk.Base() == base && entry_chunk.Base() == base)
    Assert(ray_start - base == Trunc[u64](lead) && ray_end - ray_start == Trunc[u64](bundle.adapters.ray.end))
    Assert(entry_start - base == Trunc[u64](page + lead) && entry_end - entry_start == Trunc[u64](bundle.adapters.entry_end - bundle.adapters.entry_start))
    Assert(gr.start - base == Trunc[u64](2 * page + lead) && gr.end - gr.start == Trunc[u64](bundle.code.bytes.Len()))
    Assert(gr.code_index == slots[0] && gr.cluster_id == 41)
    snap := vm.CodeMapSnapshot.Of(&ranges).Must()
    Assert(snap.Lookup(ray_start).Must().code_index == slots[1] && snap.Lookup(ray_end).IsNone())
    Assert(snap.Lookup(entry_start).Must().code_index == slots[2] && snap.Lookup(entry_end).IsNone())
    Assert(snap.Lookup(gr.start).Must().code_index == slots[0] && snap.Lookup(gr.end).IsNone())
    {
        var window := inst.Space().Lock()
        defer window.Unlock()
        Assert(window.OwnsFreshWrite(&p.ray) && window.OwnsFreshWrite(&p.entry) && window.OwnsFreshWrite(&p.glint))
        Assert(window.FreshFloor(chunk) == 3 * page)
        if vm.QuerySupported() {
            Assert(window.CodeViewsSealed(chunk, 0, 3 * page).Must())
            Assert(window.CodeViewsSealed(chunk.RegionChunk(), InstallShimTableOffset, 8 * inst.ShimCount()).Must())
        }
    }

    staging := p.cluster.st.batch.staging.Items()
    ray_tail := Cast[int](ray_end - base)
    entry_tail := Cast[int](entry_end - base)
    glint_tail := Cast[int](gr.end - base)
    entry := staging[page + lead..entry_tail]
    Assert(UnwTestEqual(entry, bundle.adapters.image.code[bundle.adapters.entry_start..bundle.adapters.entry_end]))
    Assert(staging[ray_tail] == InstPad && staging[entry_tail] == InstPad && staging[glint_tail] == InstPad)
    for i in 0..3 * page {
        Assert(InstTestByteAt(base + Trunc[u64](i)) == staging[i])
    }
    cold := bundle.code.win64_cold.Must()
    native_ends := [ray_start + Trunc[u64](bundle.adapters.ray.cold.limit_start),
        entry_end, gr.start + Trunc[u64](cold.limit_start)]
    for i in 0..ranges.Len() {
        row := ranges[i].start - Trunc[u64](lead)
        Assert(InstTestLeAt(row, 4) == ranges[i].start - region)
        Assert(InstTestLeAt(row + 4, 4) == native_ends[i] - region)
        Assert(InstTestLeAt(row + 8, 4) == row + Trunc[u64](UnwRuntimeFunctionBytes) - region)
    }
    row_base := base + Trunc[u64](page - FirstUnwindRowsBytes)
    unwind_starts := [ray_start, native_ends[0], entry_start, gr.start, native_ends[2]]
    unwind_ends := [native_ends[0], ray_end, entry_end, native_ends[2], gr.start + Trunc[u64](bundle.code.native_end)]
    xdata := [base + 12, base + Trunc[u64](FirstUnwindColdAt),
        base + Trunc[u64](page + 12), base + Trunc[u64](2 * page + 12), base + Trunc[u64](2 * page + FirstUnwindColdAt)]
    for i in 0..FirstUnwindRowCount {
        row := row_base + Trunc[u64](i * UnwRuntimeFunctionBytes)
        Assert(InstTestLeAt(row, 4) == unwind_starts[i] - region)
        Assert(InstTestLeAt(row + 4, 4) == unwind_ends[i] - region)
        Assert(InstTestLeAt(row + 8, 4) == xdata[i] - region)
    }
    for i in [1, 4] {
        Assert(InstTestLeAt(xdata[i], 4) == 0x0500_0021)
        for j in 0..3 {
            field := Trunc[u64](4 * j)
            primary := row_base + Trunc[u64]((i - 1) * UnwRuntimeFunctionBytes)
            Assert(InstTestLeAt(xdata[i] + 4 + field, 4) == InstTestLeAt(primary + field, 4))
        }
    }
    Assert(Trunc[u32](InstTestLeAt(ray_start + 5, 4)) == masm.Descriptor(layout.FrameKindStub, slots[1]).Must())
    Assert(Trunc[u32](InstTestLeAt(gr.start + 5, 4)) == masm.Descriptor(layout.FrameKindGlint, slots[0]).Must())
    Assert(InstTestLeAt(gr.start + u64(bundle.code.relocs[1].at), 4) == u64(index))
    shim_base := region + Trunc[u64](InstallShimTableOffset)
    for i in 0..shims.Len() {
        Assert(InstTestLeAt(shim_base + Trunc[u64](8 * i), 8) == shims[i])
    }
    var counts := [0; 2]
    glint_maps := stack.StackMaps.Of(&bundle.glint_maps)
    ray_maps := stack.StackMaps.Of(&bundle.adapters.ray_maps)
    Assert(glint_maps.Count() == 4 && ray_maps.Count() == 4)
    for r in bundle.code.relocs {
        if r.kind == masm_x64.RelocKind.SharedStub {
            Assert(InstTestRel32Target(gr.start + u64(r.at)) == ray_start)
            counts[0] += 1
        } else if r.kind == masm_x64.RelocKind.ShimSlot {
            Assert(InstTestLeAt(gr.start + u64(r.at) - 2, 2) == 0x15FF)
            Assert(InstTestRel32Target(gr.start + u64(r.at)) == shim_base + 8 * u64(r.arg))
            Assert(glint_maps.Lookup(r.at + 4).Must().Len() == 0)
            counts[1] += 1
        } else if r.kind == masm_x64.RelocKind.Abs64Record {
            Assert(InstTestLeAt(gr.start + u64(r.at), 8) == 0)
        }
    }
    Assert(counts[0] == 1 && counts[1] == 4)
    for r in bundle.adapters.image.relocs[1..5] {
        Assert(InstTestLeAt(ray_start + u64(r.at) - 2, 2) == 0x15FF)
        Assert(InstTestRel32Target(ray_start + u64(r.at)) == shim_base + 8 * u64(r.arg))
        Assert(ray_maps.Lookup(r.at + 4).Must().Len() == 0)
    }
    earlier_entry := p.entry
    for start in [gr.start, ray_start, entry_start] {
        Assert(vm.CodeMapLookup(start).IsNone())
    }
    for slot in slots {
        Assert(ct.GetCodeObject(slot).IsNone())
    }
    Assert(ct.GetFunction(index).Must().Kind() == trusted.CodeKindRay)
    Assert(p.Cancel())
    for slot in slots {
        Assert(ct.GetCodeObject(slot).IsNone())
    }
    for start in [gr.start, ray_start, entry_start] {
        Assert(vm.CodeMapLookup(start).IsNone())
    }
    Assert(ct.GetFunction(index).Must().Kind() == trusted.CodeKindRay)
    {
        var after := inst.Space().Lock()
        defer after.Unlock()
        Assert(after.FreshFloor(chunk) == 3 * page)
        if vm.QuerySupported() {
            Assert(after.CodeViewsSealed(chunk, 0, 3 * page).Must())
        }
    }

    mixed := StageFirstGlintBundle(a, &ct, index, cpu.FeatureSet.V2).Must()
    var misplaced := cc.PlaceFirstGlintBundle(&inst, mixed).Must()
    misplaced.entry = earlier_entry
    mixed_ranges := misplaced.Ranges()
    refused := match misplaced.Publish() {
        ok(live) {
            _ = live.unwind_chunk
            proc.Exit(24)
        }
        err(e) { e.kind == layout.CompileErrorKind.Verify }
    }
    cancelled := misplaced.Cancel()
    Assert(refused && cancelled)
    for r in mixed_ranges {
        Assert(ct.GetCodeObject(r.code_index).IsNone() && vm.CodeMapLookup(r.start).IsNone())
    }

    broken := StageFirstGlintBundle(a, &ct, index, cpu.FeatureSet.V2).Must()
    stale_slots := [broken.ray_slot.Index(), broken.entry_slot.Index(), broken.glint_slot.Index()]
    // A revoked adapter cannot pass the last guarded recheck, even when the other two writes are exact.
    Assert(ct.CancelPreparedCodeObjectReservation(&broken.ray_slot))
    (owner: rejected_owner, refusal: rejected_why) := InstallFirstGlint(mut cc, &inst, broken)
    if bad := rejected_owner {
        _ = &bad
        proc.Exit(24)
    }
    Assert(rejected_why.IsSome())
    Assert(cc.st.records.Len() == 0 && ct.GetFunction(index).Must().Kind() == trusted.CodeKindRay)
    for slot in stale_slots {
        Assert(ct.GetCodeObject(slot).IsNone())
    }
    failed_base := cc.st.chunks.slots[cc.st.chunks.n - 1].chunk.Must().Base()
    for i in 0..3 {
        Assert(vm.CodeMapLookup(failed_base + Trunc[u64](i * page + lead)).IsNone())
    }

    live := StageFirstGlintBundle(a, &ct, index, cpu.FeatureSet.V2).Must()
    live_slots := [live.ray_slot.Index(), live.entry_slot.Index(), live.glint_slot.Index()]
    native_lengths := [live.adapters.ray.cold.limit_start, live.adapters.ray.end,
        live.adapters.entry_end - live.adapters.entry_start, live.code.win64_cold.Must().limit_start, live.code.native_end]
    (owner: live_owner, refusal: live_why) := InstallFirstGlint(mut cc, &inst, live)
    installed := live_owner else {
        Assert((Target.os != Os.Windows || Target.arch != Arch.X64 || !vm.QuerySupported()) && live_why.Must() == layout.CompileErrorKind.Unsupported)
        for slot in live_slots {
            Assert(ct.GetCodeObject(slot).IsNone())
        }
        Assert(cc.st.records.Len() == 0)
        Assert(ct.GetFunction(index).Must().Kind() == trusted.CodeKindRay)
        _ = ct.FreeImages(&alloc)
        ct.ReleaseWithVerifyCap(cap)
        Assert(alloc.Release().leaked_blocks == 0)
        pool.Close()
        Assert(space.Teardown(mut res) == 0)
        cc.Release()
        inst.Release()
        return
    }
    final_ranges := installed.published.ranges
    records := installed.cluster.Records()
    if records.Len() != 3 {
        proc.Exit(24)
    }
    installed_chunk := records[0].chunk
    matches := FirstBundleCheckReborrow(mut ct, &installed)
    other := trusted.CodeTable.NewPrepared(32, 16) else { proc.Exit(24) }
    distinct := !installed.MatchesTable(&other)
    if invalid := installed.published.code.BeginRetirement(&other) {
        _ = &invalid
        FirstBundleRetain()
    }
    published := FirstBundlePublishedMatches(&ct, &final_ranges, index)
    Assert(installed.cluster.RetainedCodeRecord(2, trusted.CodeKindHeliosFn, final_ranges[2].code_index,
        final_ranges[2].start, final_ranges[2].end).IsNone())
    return_pc := installed.published.entry_return
    Assert(installed.cluster.MatchesRetainedEntryRoute(&ct, return_pc, 1))
    Assert(!installed.cluster.MatchesRetainedEntryRoute(&other, return_pc, 1))
    Assert(!installed.cluster.MatchesRetainedEntryRoute(&ct, return_pc, -1))
    Assert(!installed.cluster.MatchesRetainedEntryRoute(&ct, return_pc, 2))
    Assert(!installed.cluster.MatchesRetainedEntryRoute(&ct, return_pc, 3))
    Assert(!installed.cluster.MatchesRetainedEntryRoute(&ct, return_pc - 1, 1))
    Assert(!installed.cluster.MatchesRetainedEntryRoute(&ct, return_pc + 1, 1))
    Assert(!installed.cluster.MatchesRetainedEntryRoute(&ct, final_ranges[2].start, 2))
    helios := ct.ReservePreparedCodeObject(trusted.CodeKindHeliosFn).Must()
    Assert(RefusesInstalledHelios(&ct, &helios, index, ct.States().Verified(index).Must().Ref(), final_ranges[2].start))
    Assert(ct.CancelPreparedCodeObjectReservation(&helios))
    sealed := FirstBundleInstalledSealed(&installed, installed_chunk)
    found := FirstBundleOsRows(installed_chunk, &final_ranges, &native_lengths, true)
    if sys.args[2] == retain_mode {
        if !matches || !distinct || !published || !sealed || !found {
            FirstBundleRetain()
        }
        installed.Close(&other, FirstBundleExpectedRefusal)
        FirstBundleRetain()
    }
    other.Release()
    FirstBundleDeleteWithoutEntry(installed, &ct, installed_chunk, &native_lengths)
    restored := ct.GetFunction(index).Must()
    Assert(restored.Kind() == trusted.CodeKindRay && restored.EntryAddr() == 0 && restored.CodeIndex() == 0)
    for r in final_ranges {
        Assert(ct.GetCodeObject(r.code_index).IsNone())
        Assert(vm.CodeMapLookup(r.start).IsSome())
    }
    _ = ct.FreeImages(&alloc)
    ct.ReleaseWithVerifyCap(cap)
    Assert(alloc.Release().leaked_blocks == 0)
    pool.Close()
    Assert(space.Teardown(mut res) == 0)
    cc.Release()
    inst.Release()
    Assert(vm.QuerySupported() && live_why.IsNone() && matches && distinct && published && sealed && found)
    for r in final_ranges {
        Assert(vm.CodeMapLookup(r.start).IsNone())
    }
}
