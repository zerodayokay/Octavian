// Why: Installing the first Glint function requires atomic placement, Win64 unwind registration, and rollback safety across three executable objects.
// What: FirstGlintBundle, FirstGlintBundlePlacement, FirstGlintInstalled, NewFirstGlintInstaller, StageFirstGlintBundle, and InstallFirstGlint.
// How: Holds pending code-table reservations and fresh-page write receipts together, seals executable pages and registers .pdata rows before publication, and cancels cleanly on any failure.

import glint
import layout
import oct_heap.trusted
import oct_platform.cpu
import oct_platform.vm
import masm
import masm_x64

// Single owner keeping pending reservations and verified identity bound to the same live table.
linear view struct FirstGlintBundle {
    table: &trusted.CodeTable
    function: u32
    image: trusted.ImageRef
    glint_slot: trusted.PreparedCodeObjectReservation
    ray_slot: trusted.PreparedCodeObjectReservation
    entry_slot: trusted.PreparedCodeObjectReservation
    code: glint.GlintCode
    // All four collecting call sites share the zero-slot spill map.
    glint_maps: [10]u32
    adapters: FirstAdapterStubs
}

StageFirstGlintBundle(a: &Arena, table: &trusted.CodeTable, function: u32,
    features: cpu.FeatureSet): layout.CompileError!FirstGlintBundle from a, table {
    (image, record) := try FirstGlintRead(a, table, function)
    glint_slot := try FirstGlintReserve(table, trusted.CodeKindGlintFn)
    onerr { _ = table.CancelPreparedCodeObjectReservation(&glint_slot) }
    if !table.CanPlacePreparedGlint(&glint_slot, function) {
        fail layout.CompileError.Verify()
    }
    (code, shims) := try FirstGlintEmit(a, function, glint_slot.Index(), &record, features)
    adapters := try StageFirstAdapterStubs(a)
    ray_slot := try FirstGlintReserve(table, trusted.CodeKindSharedStubs)
    onerr { _ = table.CancelPreparedCodeObjectReservation(&ray_slot) }
    entry_slot := try FirstGlintReserve(table, trusted.CodeKindEntryStub)
    maps: [10]u32 = [4, shims[0], shims[1], shims[2], shims[3], 9, 9, 9, 9, 0]
    return FirstGlintBundle(table: table, function: function, image: image, glint_slot: glint_slot,
        ray_slot: ray_slot, entry_slot: entry_slot, code: code, glint_maps: maps, adapters: adapters)
}

FirstGlintReserve(table: &trusted.CodeTable, kind: u8): layout.CompileError!trusted.PreparedCodeObjectReservation from table {
    return table.ReservePreparedCodeObject(kind) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
}

FirstGlintBundle.StillLive(&self): bool {
    img := self.table.States().Verified(self.function) else { return false }
    return img.Ref().Addr() == self.image.Addr() && self.table.CanPlacePreparedGlint(&self.glint_slot, self.function)
}

// Abandon the bundle and report whether all three indexes were still pending. No index is reused here.
FirstGlintBundle.Cancel(self): bool {
    FirstGlintBundle(table, function: _, image: _, glint_slot, ray_slot, entry_slot, code: _, glint_maps: _, adapters: _) := self
    entry := table.CancelPreparedCodeObjectReservation(&entry_slot)
    ray := table.CancelPreparedCodeObjectReservation(&ray_slot)
    glint := table.CancelPreparedCodeObjectReservation(&glint_slot)
    return entry && ray && glint
}

// Route 3's one indirect call gets its target from the entry owner. All other external edges are statically bound.
// EnterNative comes from the shared emitter but is outside both copied slices.
FirstGlintBundle.Relocate(&self, region: u64, base: u64, staging: mut []u8): layout.CompileError!void {
    g := &self.code
    adp := &self.adapters
    a := &adp.image
    offsets := a.stubs
    page := Cast[int](vm.PageBytes)
    prefix := FirstUnwindPrefixBytes
    if base < region || base - region < Trunc[u64](vm.CodeChunkBytes) ||
        base - region > Trunc[u64](vm.CodeRegionBytes - vm.CodeChunkBytes) ||
        (base - region) % Trunc[u64](vm.CodeChunkBytes) != 0 || base > 0xFFFF_FFFF_FFFF_FFFF - Trunc[u64](3 * page) ||
        staging.Len() != 3 * page || g.bytes.Len() > page - prefix ||
        adp.ray.end <= 0 || adp.ray.end > page - prefix - FirstUnwindRowsBytes || adp.ray.end > adp.entry_start ||
        adp.entry_start >= adp.entry_end || adp.entry_end != a.code.Len() ||
        adp.entry_end - adp.entry_start > page - prefix || a.relocs.Len() < 5 ||
        offsets.Len() != 3 || offsets[masm.SharedStubId.EnterRay.Id()] != 0 ||
        int(offsets[masm.SharedStubId.EnterNative.Id()]) != adp.ray.end || int(offsets[SharedEntryStubId]) != adp.entry_start {
        fail layout.CompileError.Verify()
    }
    _ = FirstGlintInspect(g, self.function, self.glint_slot.Index()) else { fail layout.CompileError.Verify() }
    if !AdpVerifyRay(a.code, a.relocs, &adp.ray) {
        fail layout.CompileError.Verify()
    }
    for r in a.relocs[5..] {
        at := int(r.at)
        if at < adp.ray.end || at + r.kind.Width() > adp.entry_start {
            fail layout.CompileError.Verify()
        }
    }
    ray_start := base +% Trunc[u64](prefix)
    entry_start := base +% Trunc[u64](page + prefix)
    glint_start := base +% Trunc[u64](2 * page + prefix)
    reach := masm_x64.Reach(chunk: base, chunk_len: Trunc[u64](vm.CodeChunkBytes), far: false)
    stubs := region +% Trunc[u64](InstallShimTableOffset)
    var glint_targets: [8]u64 = [0; 8]
    for i in 0..g.relocs.Len() {
        r := g.relocs[i]
        glint_targets[i] = match r.kind {
            .ShimSlot { stubs +% 8 * u64(r.arg) }
            .SharedStub { ray_start }
            // Staging only: the zero-site body does not read the slot; native-walk acceptance is checked separately.
            .Abs64Record { 0 }
            _ { u64(r.arg) }
        }
    }
    var ray_targets: [5]u64 = [0; 5]
    ray_targets[0] = u64(self.ray_slot.Index())
    for i in 1..ray_targets.Len() {
        ray_targets[i] = stubs +% 8 * u64(a.relocs[i].arg)
    }
    for i in 0..staging.Len() {
        staging[i] = InstPad
    }
    glint_bytes := mut staging[2 * page + prefix..2 * page + prefix + g.bytes.Len()]
    glint_bytes.CopyFrom(g.bytes)
    try masm_x64.Relocate(glint_bytes, glint_start, g.relocs, glint_targets[..], &reach)
    if !InstGlintIndexMatches(glint_bytes[..], g.relocs, self.glint_slot.Index()) ||
        !FirstGlintRelocated(glint_bytes[..], glint_start, g.relocs, glint_targets[..]) {
        fail layout.CompileError.Verify()
    }
    ray_bytes := mut staging[prefix..prefix + adp.ray.end]
    ray_bytes.CopyFrom(a.code[..adp.ray.end])
    try masm_x64.Relocate(ray_bytes, ray_start, a.relocs[..5], ray_targets[..], &reach)
    ray_desc := masm.Descriptor(layout.FrameKindStub, self.ray_slot.Index()) else { fail layout.CompileError.Verify() }
    if InstReadU32(ray_bytes[int(a.relocs[0].at)..]) != ray_desc ||
        !FirstGlintRelocated(ray_bytes[..], ray_start, a.relocs[..5], ray_targets[..]) {
        fail layout.CompileError.Verify()
    }
    (mut staging[page + prefix..page + prefix + adp.entry_end - adp.entry_start]).CopyFrom(a.code[adp.entry_start..adp.entry_end])
    region_len := Trunc[u32](vm.CodeRegionBytes)
    cold := g.win64_cold else { fail layout.CompileError.Verify() }
    (frame: glint_unwind, row: glint_cold) := FirstUnwindChainedFrame(region_len, Trunc[u32](glint_start -% region), g.native_end,
        g.win64_prologue, cold) else { fail layout.CompileError.Verify() }
    (frame: ray_unwind, row: ray_cold) := FirstUnwindChainedFrame(region_len, Trunc[u32](ray_start -% region), adp.ray.end,
        adp.ray.primary, adp.ray.cold) else { fail layout.CompileError.Verify() }
    entry_unwind := FirstUnwindEntry(region_len, Trunc[u32](entry_start -% region), adp.entry_end - adp.entry_start, adp.entry) else { fail layout.CompileError.Verify() }
    (mut staging[..prefix]).CopyFrom(ray_unwind.prefix[..])
    (mut staging[page..page + prefix]).CopyFrom(entry_unwind.prefix[..])
    (mut staging[2 * page..2 * page + prefix]).CopyFrom(glint_unwind.prefix[..])
    rows := mut staging[page - FirstUnwindRowsBytes..page]
    n := UnwRuntimeFunctionBytes
    (mut rows[..n]).CopyFrom(ray_unwind.prefix[..n])
    (mut rows[n..2 * n]).CopyFrom(ray_cold[..])
    (mut rows[2 * n..3 * n]).CopyFrom(entry_unwind.prefix[..n])
    (mut rows[3 * n..4 * n]).CopyFrom(glint_unwind.prefix[..n])
    (mut rows[4 * n..]).CopyFrom(glint_cold[..])
}

FirstGlintRelocated(bytes: []u8, base: u64, relocs: []masm_x64.Reloc, targets: []u64): bool {
    for i in 0..relocs.Len() {
        r := relocs[i]
        at := int(r.at)
        field := InstReadU32(bytes[at..])
        if r.kind.IsRel32() {
            end := base +% u64(r.at) +% 4
            if end +% Trunc[u64](Trunc[i32](field)) != targets[i] {
                return false
            }
        } else if r.kind == masm_x64.RelocKind.Abs64Record {
            if (u64(InstReadU32(bytes[at + 4..])) << 32) | u64(field) != targets[i] {
                return false
            }
        } else if r.kind != masm_x64.RelocKind.Imm32CodeObject && u64(field) != targets[i] {
            return false
        }
    }
    return true
}

// Own the pending reservations, private records and exact write receipts together.
linear view struct FirstGlintBundlePlacement {
    cluster: mut ClusterCode
    installer: &CodeInstaller
    bundle: FirstGlintBundle
    glint: vm.FreshCodeWrite
    ray: vm.FreshCodeWrite
    entry: vm.FreshCodeWrite
}

// Return address-ordered exact object ranges from the receipts and their own indexes.
FirstGlintBundlePlacement.Ranges(&self): [3]vm.CodeRange {
    (chunk: _, start: glint_start, end: glint_end) := self.glint.Extent()
    (chunk: _, start: ray_start, end: ray_end) := self.ray.Extent()
    (chunk: _, start: entry_start, end: entry_end) := self.entry.Extent()
    owner := self.cluster.cluster_id
    ray := vm.CodeRange(start: ray_start, end: ray_end, code_index: self.bundle.ray_slot.Index(), cluster_id: owner)
    entry := vm.CodeRange(start: entry_start, end: entry_end, code_index: self.bundle.entry_slot.Index(), cluster_id: owner)
    glint := vm.CodeRange(start: glint_start, end: glint_end, code_index: self.bundle.glint_slot.Index(), cluster_id: owner)
    return [ray, entry, glint]
}

NewFirstGlintInstaller(a: &Alloc): layout.CompileError!CodeInstaller from a {
    shims := try BuildFirstGlintShimTable()
    var inst := CodeInstaller.NewFresh(a, 1) else err { fail InstSpaceError(err) }
    onerr inst.Release()
    try inst.SetShims(shims[..])
    return inst
}

CodeInstaller.HasFirstGlintShims(&self): bool {
    shims := BuildFirstGlintShimTable() else { return false }
    if self.ShimCount() != shims.Len() {
        return false
    }
    for i in 0..shims.Len() {
        value := shims[i]
        for j in 0..8 {
            if self.shims[8 * i + j] != Trunc[u8](value >> Cast[u64](8 * j)) {
                return false
            }
        }
    }
    return true
}

ClusterCode.PlaceFirstGlintBundle(mut self, inst: &CodeInstaller,
    bundle: FirstGlintBundle): layout.CompileError!FirstGlintBundlePlacement from self, inst, bundle {
    if self.st.batch.open || self.st.stubs.granules != 0 || self.st.records.Len() != 0 || inst.region_hook.IsSome() ||
        !inst.HasFirstGlintShims() || !bundle.StillLive() {
        fail layout.CompileError.Verify()
    }
    self.st.chunks.Reserve(self.a, 1) else { fail layout.CompileError.Internal() }
    writes := try self.WriteFirstGlintBundle(inst, &bundle)
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindGlintFn]
    indexes := [bundle.ray_slot.Index(), bundle.entry_slot.Index(), bundle.glint_slot.Index()]
    onerr self.st.records.Clear()
    for i in 0..3 {
        (chunk, start, end) := writes[i].Extent()
        entry_return := if kinds[i] == trusted.CodeKindEntryStub { Trunc[u32](bundle.adapters.entry.call_return) } else { u32(0) }
        self.st.records.Push(self.a, CodeObjectRecord(kind: kinds[i], code_index: indexes[i], chunk: chunk,
            offset: Trunc[u32](start - chunk.Base()), length: Trunc[u32](end - start), entry_return: entry_return)) else {
            fail layout.CompileError.Internal()
        }
    }
    return FirstGlintBundlePlacement(cluster: mut *self, installer: inst, bundle: bundle,
        ray: writes[0], entry: writes[1], glint: writes[2])
}

ClusterCode.WriteFirstGlintBundle(mut self, inst: &CodeInstaller, bundle: &FirstGlintBundle): layout.CompileError![3]vm.FreshCodeWrite {
    var g := inst.space.Lock()
    defer g.Unlock()
    if !g.FreshPages() || !self.OwnsChunks(&g) {
        fail layout.CompileError.Internal()
    }
    // Each extent has its own receipt. Separate pages keep subsequent writes from reopening earlier bytes.
    // On refusal the caller retains the bundle for cancellation. Written pages remain sealed.
    slot := try self.TakeChunk(inst, mut g)
    chunk := self.st.chunks.slots[slot].chunk else { fail layout.CompileError.Internal() }
    page := Cast[int](vm.PageBytes)
    staging := mut self.st.batch.staging[..3 * page]
    region := chunk.RegionChunk().Base()
    try bundle.Relocate(region, chunk.Base(), staging)
    prefix := FirstUnwindPrefixBytes
    adp := &bundle.adapters
    ray := g.WriteFreshCode(chunk, 0, staging[..page], prefix, adp.ray.end) else err { fail InstSpaceError(err) }
    entry := g.WriteFreshCode(chunk, page, staging[page..2 * page], prefix, adp.entry_end - adp.entry_start) else err { fail InstSpaceError(err) }
    glint := g.WriteFreshCode(chunk, 2 * page, staging[2 * page..],
        prefix, bundle.code.bytes.Len()) else err { fail InstSpaceError(err) }
    return [ray, entry, glint]
}

FirstGlintBundlePlacement.Cancel(self): bool {
    FirstGlintBundlePlacement(cluster, installer: _, bundle, glint: _, ray: _, entry: _) := self
    cluster.st.records.Clear()
    return bundle.Cancel()
}

// Private until entry and reader quiescence are proved; this owner does not invoke code.
linear view struct FirstGlintInstalled {
    cluster: mut ClusterCode
    installer: &CodeInstaller
    published: FirstGlintPublished
    unwind_chunk: vm.Chunk
}

struct FirstGlintPublished {
    code: trusted.FirstGlintCode
    function: u32
    ranges: [3]vm.CodeRange
    entry_return: u64
    glint_maps: [10]u32
    ray_maps: [10]u32
}

// The child keeps its original CodeTable alive and may lend it again through its Env after this returns.
InstallFirstGlint(cluster: mut ClusterCode, installer: &CodeInstaller,
    bundle: FirstGlintBundle): (owner: ?FirstGlintInstalled, refusal: ?layout.CompileErrorKind) from cluster, installer {
    placed := cluster.PlaceFirstGlintBundle(installer, bundle) else err {
        _ = bundle.Cancel()
        return (owner: none, refusal: some(err.kind))
    }
    ranges := placed.Ranges()
    (code, unwind_chunk) := placed.Publish() else err {
        _ = placed.Cancel()
        return (owner: none, refusal: some(err.kind))
    }
    FirstGlintBundlePlacement(cluster: _, installer: _, bundle: done, glint: _, ray: _, entry: _) := placed
    FirstGlintBundle(table: _, function, image: _, glint_slot: _, ray_slot: _, entry_slot: _, code: _, glint_maps, adapters) := done
    published := FirstGlintPublished(code: code, function: function,
        ranges: ranges, entry_return: ranges[1].start + Trunc[u64](adapters.entry.call_return),
        glint_maps: glint_maps, ray_maps: adapters.ray_maps)
    installed := FirstGlintInstalled(cluster: mut *cluster, installer: installer, published: published, unwind_chunk: unwind_chunk)
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindGlintFn]
    for i in 0..3 {
        EtwEmitWithDefaultName(
            installer.etw_sink,
            installer.etw_ctx,
            EtwMethodEventKind.Load,
            ranges[i].start,
            Trunc[u32](ranges[i].end -% ranges[i].start),
            ranges[i].code_index,
            function,
            kinds[i],
            i == 2,
        )
    }
    return (owner: some(installed), refusal: none)
}

FirstGlintBundlePlacement.Publish(&self): layout.CompileError!(code: trusted.FirstGlintCode, unwind_chunk: vm.Chunk) {
    b := &self.bundle
    w := b.table.LockFirstGlint()
    defer w.Unlock()
    var m := self.installer.map.Lock()
    defer m.Unlock()
    t := m.Mut()
    if t.n != 0 || !t.Ensure(3) {
        fail layout.CompileError.CodeSpace()
    }
    var g := self.installer.space.Lock()
    defer g.Unlock()
    (chunk, start: _, end: _) := self.ray.Extent()
    page := Cast[int](vm.PageBytes)
    writes := [self.ray, self.entry, self.glint]
    if !self.cluster.OwnsChunks(&g) || !g.OwnsChunk(chunk) || g.FreshFloor(chunk) < 3 * page {
        fail layout.CompileError.Verify()
    }
    for i in 0..writes.Len() {
        (chunk: object_chunk, start, end) := writes[i].Extent()
        page_start := chunk.Base() + Trunc[u64](i * page)
        page_end := page_start + Trunc[u64](if i == 0 { page - FirstUnwindRowsBytes } else { page })
        if object_chunk.Base() != chunk.Base() || start != page_start + Trunc[u64](FirstUnwindPrefixBytes) || end > page_end {
            fail layout.CompileError.Verify()
        }
    }
    if Target.os != Os.Windows {
        fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
    }
    rows_off := page - FirstUnwindRowsBytes
    reservations := [&b.ray_slot, &b.entry_slot, &b.glint_slot]
    add := self.Ranges()
    t.Merge(add[..])
    onerr t.Unmerge(add[..])
    snap := vm.CodeMapSnapshot.Of(t.All()) else { fail layout.CompileError.Internal() }
    // Register Win64 .pdata rows via std.vm.CodeRegion.RegisterUnwind before publishing.
    g.RegisterUnwind(chunk, rows_off, FirstUnwindRowsBytes) else err {
        fail match err {
            vm.Unsupported { layout.CompileError(kind: layout.CompileErrorKind.Unsupported) }
            vm.RangeError | vm.Misaligned { layout.CompileError.Verify() }
            _ { layout.CompileError.Internal() }
        }
    }
    prepared := w.PrepareFresh(mut g, &snap, &reservations, &writes, b.function, b.image, self.cluster.cluster_id) else err {
        _ = g.UnregisterUnwind(chunk)
        fail InstSpaceError(err)
    }
    return (code: prepared.Finish(), unwind_chunk: chunk)
}

FirstGlintInstalled.MatchesTable(&self, table: &trusted.CodeTable): bool {
    return self.published.code.Matches(table)
}

// The dedicated child has closed its hook and proved its controlled native readers have returned.
FirstGlintInstalled.Close(self, table: &trusted.CodeTable, retain: fn(): never) {
    retirement := self.published.code.BeginRetirement(table) else { retain() }
    FirstGlintInstalled(cluster: _, installer, published, unwind_chunk) := self
    var g := installer.space.Lock()
    unregistered := g.UnregisterUnwind(unwind_chunk)
    g.Unlock()
    if !unregistered {
        retain()
    }
    retirement.Finish()
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindGlintFn]
    for i in 0..3 {
        r := published.ranges[i]
        EtwEmitWithDefaultName(
            installer.etw_sink,
            installer.etw_ctx,
            EtwMethodEventKind.Unload,
            r.start,
            Trunc[u32](r.end -% r.start),
            r.code_index,
            published.function,
            kinds[i],
            i == 2,
        )
    }
}
