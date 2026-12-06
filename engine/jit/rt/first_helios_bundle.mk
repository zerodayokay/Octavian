// Why: Staged first-Helios execution needs sealed constant-blinded pages, Win64 unwind registration, and a live Realm validation link.
// What: FirstHeliosBundle, FirstHeliosBundlePlacement, FirstHeliosValidateLink, FirstHeliosInstalled, and InstallFirstHelios.
// How: Verifies constant-blinded instruction/pool pages, places code into fresh sealed pages with .pdata rows, and pairs the active Realm NoDebug cell with the installed code index.

import helios_x64
import layout
import oct_exec.runtime
import oct_heap.stack
import oct_heap.trusted
import oct_object.protector
import oct_object.realm
import oct_platform.vm
import masm
import masm_x64
import std.raw

// The five shims reachable from the blinded Helios fold and EnterRay.
const FirstHeliosShimIds: [5]masm.ShimId = [masm.ShimId.Interrupt, masm.ShimId.StackRangeError,
    masm.ShimId.DepthRangeError, masm.ShimId.Validate, masm.ShimId.RunRay]
const FirstHeliosMapWords: int = 11

CodeInstaller.HasFirstHeliosShims(&self): bool {
    if self.ShimCount() != masm.ShimCount {
        return false
    }
    var required: [masm.ShimCount]bool = [false; masm.ShimCount]
    for id in FirstHeliosShimIds {
        required[Cast[int](id.Slot())] = true
    }
    for i in 0..masm.ShimCount {
        var addr: u64 = 0
        for j in 0..8 {
            addr |= u64(self.shims[8 * i + j]) << Cast[u64](8 * j)
        }
        if required[i] && addr == 0 {
            return false
        }
        if !required[i] && addr != 0 {
            return false
        }
    }
    return true
}

// Staged bundle keeping the active Env/Realm/CodeTable binding, auxiliary reservations, and adapter stubs.
linear view struct FirstHeliosBundle {
    owner: &ActiveHeliosRealmDep
    function: u32
    image: trusted.ImageRef
    ray_slot: trusted.PreparedCodeObjectReservation
    entry_slot: trusted.PreparedCodeObjectReservation
    adapters: FirstAdapterStubs
}

StageFirstHeliosBundle(a: &Arena, owner: &ActiveHeliosRealmDep): layout.CompileError!FirstHeliosBundle from a, owner {
    if !owner.IsCurrent() || !owner.target.IsUnvalidated() {
        fail layout.CompileError.Verify()
    }
    (function, entry: _, image) := owner.target.Input().ReadInput() else {
        fail layout.CompileError.Verify()
    }
    adapters := try StageFirstAdapterStubs(a)
    ray_slot := owner.target.ReserveAuxSlot(trusted.CodeKindSharedStubs) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    entry_slot := owner.target.ReserveAuxSlot(trusted.CodeKindEntryStub) else {
        _ = owner.target.CancelAuxSlot(&ray_slot)
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    return FirstHeliosBundle(
        owner: owner,
        function: function,
        image: image.Ref(),
        ray_slot: ray_slot,
        entry_slot: entry_slot,
        adapters: adapters,
    )
}

FirstHeliosBundle.StillLive(&self): bool {
    if !self.owner.IsCurrent() || !self.owner.target.IsUnvalidated() {
        return false
    }
    input := self.owner.target.Input().ReadInput() else { return false }
    return input.function == self.function && input.image.Ref().Addr() == self.image.Addr()
}

FirstHeliosBundle.Cancel(self): bool {
    FirstHeliosBundle(owner, function: _, image: _, ray_slot, entry_slot, adapters: _) := self
    entry := owner.target.CancelAuxSlot(&entry_slot)
    ray := owner.target.CancelAuxSlot(&ray_slot)
    return entry && ray
}

FirstHeliosDescriptorMatches(bytes: []u8, descriptor_end: int, index: u32): bool {
    prefix := b"\x55\x48\x89\xE5\x68"
    if descriptor_end != prefix.Len() + 4 || bytes.Len() < descriptor_end {
        return false
    }
    for i in 0..prefix.Len() {
        if bytes[i] != prefix[i] {
            return false
        }
    }
    desc := masm.Descriptor(layout.FrameKindHelios, index) else { return false }
    return InstReadU32(bytes[prefix.Len()..descriptor_end]) == desc
}

FirstHeliosRelocatedMatches(bytes: []u8, native: &masm.HeliosRayDepCode, helios_start: u64,
    stubs: u64, ray_start: u64, index: u32): bool {
    relocs := native.Relocs()
    expected := [
        (kind: masm_x64.RelocKind.Imm32CodeObject, arg: index, end: native.frame.descriptor),
        (kind: masm_x64.RelocKind.Imm32CodeObject, arg: index, end: 0),
        (kind: masm_x64.RelocKind.Imm32CodeObject, arg: index, end: native.slow + 6),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.Validate.Slot(), end: native.validate_return),
        (kind: masm_x64.RelocKind.Imm32CodeObject, arg: index, end: 0),
        (kind: masm_x64.RelocKind.SharedStub, arg: masm.SharedStubId.EnterRay.Id(), end: native.detour_jump + 5),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.Interrupt.Slot(), end: native.cold_returns[0]),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.StackRangeError.Slot(), end: native.cold_returns[1]),
        (kind: masm_x64.RelocKind.SharedStub, arg: masm.SharedStubId.EnterRay.Id(), end: native.cold_unwind.depth_start),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.DepthRangeError.Slot(), end: native.cold_returns[2]),
    ]
    if relocs.Len() != expected.Len() || !FirstHeliosDescriptorMatches(bytes, native.frame.descriptor, index) {
        return false
    }
    var prev_end := 0
    for i, r in relocs {
        site := expected[i]
        at := int(r.at)
        field_end := at + 4
        if r.kind != site.kind || r.arg != site.arg || r.aux != 0 || at < prev_end || field_end > bytes.Len() ||
            (site.end != 0 && field_end != site.end) {
            return false
        }
        prev_end = field_end
        field := InstReadU32(bytes[at..])
        if r.kind == masm_x64.RelocKind.Imm32CodeObject {
            if i != 0 && field != index {
                return false
            }
        } else {
            if !r.kind.IsRel32() {
                return false
            }
            target := if r.kind == masm_x64.RelocKind.ShimSlot { stubs +% u64(r.arg) * 8 } else { ray_start }
            pc := helios_start +% u64(r.at) +% 4
            if pc +% Trunc[u64](Trunc[i32](field)) != target {
                return false
            }
        }
    }
    return true
}

struct FirstHeliosRelocatedInfo {
    bytes_len: int
    storage_len: int
    maps: [FirstHeliosMapWords]u32
    validate_return: u64
    stack_bytes: u64
}

RelocateFirstHeliosBundle(a: &Arena, bundle: &FirstHeliosBundle, artifact: &helios_x64.HeliosBlindedFoldArtifact,
    region: u64, base: u64, staging: mut []u8): layout.CompileError!FirstHeliosRelocatedInfo {
    fold := artifact.Fold()
    native := fold.Native()
    map_words := fold.MapWords()
    if fold.FunctionIndex() != bundle.function || fold.Image().Addr() != bundle.image.Addr() ||
        fold.Reservation().Index() != bundle.owner.target.Input().Reservation().Index() ||
        map_words.Len() != FirstHeliosMapWords ||
        native.cold_unwind.depth_leave + 6 != native.Bytes().Len() {
        fail layout.CompileError.Verify()
    }
    var helios_maps: [FirstHeliosMapWords]u32 = [0; FirstHeliosMapWords]
    (mut helios_maps[..]).CopyFrom(map_words)
    smaps := stack.StackMaps.Of(helios_maps[..])
    if smaps.Count() != 4 {
        fail layout.CompileError.Verify()
    }
    safepoints := [native.validate_return, native.cold_returns[0], native.cold_returns[1], native.cold_returns[2]]
    for sp in safepoints {
        if sp <= 0 || sp >= native.Bytes().Len() {
            fail layout.CompileError.Verify()
        }
        smap := smaps.Lookup(Trunc[u32](sp)) else { fail layout.CompileError.Verify() }
        if smap.Len() != 1 || !smap.Slot(0).tagged || smap.Slot(0).rbp_offset != i64(layout.HeliosClosure) {
            fail layout.CompileError.Verify()
        }
    }

    adp := &bundle.adapters
    a_img := &adp.image
    offsets := a_img.stubs
    page := Cast[int](vm.PageBytes)
    prefix := FirstUnwindPrefixBytes
    if region == 0 || region > 0xFFFF_FFFF_FFFF_FFFF - Trunc[u64](vm.CodeRegionBytes) ||
        base < region || base - region < Trunc[u64](vm.CodeChunkBytes) ||
        base - region > Trunc[u64](vm.CodeRegionBytes - vm.CodeChunkBytes) ||
        (base - region) % Trunc[u64](vm.CodeChunkBytes) != 0 || base > 0xFFFF_FFFF_FFFF_FFFF - Trunc[u64](3 * page) ||
        staging.Len() != 3 * page ||
        adp.ray.end <= 0 || adp.ray.end > page - prefix - FirstUnwindRowsBytes || adp.ray.end > adp.entry_start ||
        adp.entry_start >= adp.entry_end || adp.entry_end != a_img.code.Len() ||
        adp.entry_end - adp.entry_start > page - prefix ||
        adp.entry.call_return <= 0 || adp.entry.call_return >= adp.entry_end - adp.entry_start ||
        a_img.relocs.Len() < 5 ||
        offsets.Len() != 3 || offsets[masm.SharedStubId.EnterRay.Id()] != 0 ||
        int(offsets[masm.SharedStubId.EnterNative.Id()]) != adp.ray.end || int(offsets[SharedEntryStubId]) != adp.entry_start {
        fail layout.CompileError.Verify()
    }
    if !AdpVerifyRay(a_img.code, a_img.relocs, &adp.ray) {
        fail layout.CompileError.Verify()
    }
    for r in a_img.relocs[5..] {
        at := int(r.at)
        if at < adp.ray.end || at + r.kind.Width() > adp.entry_start {
            fail layout.CompileError.Verify()
        }
    }

    ray_start := base +% Trunc[u64](prefix)
    entry_start := base +% Trunc[u64](page + prefix)
    helios_start := base +% Trunc[u64](2 * page + prefix)
    reach := masm_x64.Reach(chunk: base, chunk_len: Trunc[u64](vm.CodeChunkBytes), far: false)
    stubs := region +% Trunc[u64](InstallShimTableOffset)

    // Relocate outside the process code-space lock so MatchesPendingHeliosRay respects lock ordering and arena allocation.
    relocated := try artifact.Relocate(a, helios_start, stubs, ray_start, &reach)
    storage := relocated.Storage()
    bytes := relocated.Bytes()
    bytes_len := bytes.Len()
    storage_len := storage.Len()
    if bytes_len != native.Bytes().Len() || storage_len <= bytes_len || storage_len > page - prefix {
        fail layout.CompileError.Verify()
    }

    var ray_targets: [5]u64 = [0; 5]
    ray_targets[0] = u64(bundle.ray_slot.Index())
    for i in 1..ray_targets.Len() {
        ray_targets[i] = stubs +% 8 * u64(a_img.relocs[i].arg)
    }
    for i in 0..staging.Len() {
        staging[i] = InstPad
    }
    helios_dst := mut staging[2 * page + prefix..2 * page + prefix + storage_len]
    helios_dst.CopyFrom(storage)
    for i in 0..storage_len {
        if helios_dst[i] != storage[i] {
            fail layout.CompileError.Verify()
        }
    }
    helios_index := bundle.owner.target.Input().Reservation().Index()
    if !FirstHeliosRelocatedMatches(helios_dst[..bytes_len], native, helios_start, stubs, ray_start, helios_index) {
        fail layout.CompileError.Verify()
    }

    ray_bytes := mut staging[prefix..prefix + adp.ray.end]
    ray_bytes.CopyFrom(a_img.code[..adp.ray.end])
    try masm_x64.Relocate(ray_bytes, ray_start, a_img.relocs[..5], ray_targets[..], &reach)
    ray_desc := masm.Descriptor(layout.FrameKindStub, bundle.ray_slot.Index()) else { fail layout.CompileError.Verify() }
    if InstReadU32(ray_bytes[int(a_img.relocs[0].at)..]) != ray_desc ||
        !FirstGlintRelocated(ray_bytes[..], ray_start, a_img.relocs[..5], ray_targets[..]) {
        fail layout.CompileError.Verify()
    }
    (mut staging[page + prefix..page + prefix + adp.entry_end - adp.entry_start]).CopyFrom(a_img.code[adp.entry_start..adp.entry_end])

    region_len := Trunc[u32](vm.CodeRegionBytes)
    (frame: helios_unwind, row: helios_cold) := FirstUnwindChainedFrame(region_len, Trunc[u32](helios_start -% region),
        bytes_len, native.frame, native.cold_unwind) else { fail layout.CompileError.Verify() }
    (frame: ray_unwind, row: ray_cold) := FirstUnwindChainedFrame(region_len, Trunc[u32](ray_start -% region),
        adp.ray.end, adp.ray.primary, adp.ray.cold) else { fail layout.CompileError.Verify() }
    entry_unwind := FirstUnwindEntry(region_len, Trunc[u32](entry_start -% region),
        adp.entry_end - adp.entry_start, adp.entry) else { fail layout.CompileError.Verify() }
    (mut staging[..prefix]).CopyFrom(ray_unwind.prefix[..])
    (mut staging[page..page + prefix]).CopyFrom(entry_unwind.prefix[..])
    (mut staging[2 * page..2 * page + prefix]).CopyFrom(helios_unwind.prefix[..])
    // Scan the entire sealed Helios page (unwind prefix, instructions, alignment pad, and blinded pool) for cleartext leaks.
    if artifact.HasClearConstant(staging[2 * page..3 * page]) {
        fail layout.CompileError.Verify()
    }
    rows := mut staging[page - FirstUnwindRowsBytes..page]
    n := UnwRuntimeFunctionBytes
    (mut rows[..n]).CopyFrom(ray_unwind.prefix[..n])
    (mut rows[n..2 * n]).CopyFrom(ray_cold[..])
    (mut rows[2 * n..3 * n]).CopyFrom(entry_unwind.prefix[..n])
    (mut rows[3 * n..4 * n]).CopyFrom(helios_unwind.prefix[..n])
    (mut rows[4 * n..]).CopyFrom(helios_cold[..])

    return FirstHeliosRelocatedInfo(
        bytes_len: bytes_len,
        storage_len: storage_len,
        maps: helios_maps,
        validate_return: helios_start +% Trunc[u64](native.validate_return),
        stack_bytes: Trunc[u64](native.frame.stack_bytes),
    )
}

linear view struct FirstHeliosBundlePlacement {
    cluster: mut ClusterCode
    installer: &CodeInstaller
    bundle: FirstHeliosBundle
    ray: vm.FreshCodeWrite
    entry: vm.FreshCodeWrite
    helios: vm.FreshCodeWrite
    helios_len: int
    helios_maps: [FirstHeliosMapWords]u32
    validate_return: u64
    stack_bytes: u64
}

FirstHeliosBundlePlacement.Ranges(&self): [3]vm.CodeRange {
    (chunk: _, start: ray_start, end: ray_end) := self.ray.Extent()
    (chunk: _, start: entry_start, end: entry_end) := self.entry.Extent()
    (chunk: _, start: helios_start, end: _) := self.helios.Extent()
    owner := self.cluster.cluster_id
    ray := vm.CodeRange(start: ray_start, end: ray_end, code_index: self.bundle.ray_slot.Index(), cluster_id: owner)
    entry := vm.CodeRange(start: entry_start, end: entry_end, code_index: self.bundle.entry_slot.Index(), cluster_id: owner)
    helios := vm.CodeRange(start: helios_start, end: helios_start +% Trunc[u64](self.helios_len),
        code_index: self.bundle.owner.target.Input().Reservation().Index(), cluster_id: owner)
    return [ray, entry, helios]
}

ClusterCode.PlaceFirstHeliosBundle(mut self, a: &Arena, inst: &CodeInstaller,
    bundle: FirstHeliosBundle): layout.CompileError!FirstHeliosBundlePlacement from self, inst, bundle {
    if self.st.batch.open || self.st.stubs.granules != 0 || self.st.records.Len() != 0 || inst.region_hook.IsSome() ||
        !inst.HasFirstHeliosShims() || !bundle.StillLive() {
        fail layout.CompileError.Verify()
    }
    artifact := try bundle.owner.Compile(a)
    self.st.chunks.Reserve(self.a, 1) else { fail layout.CompileError.Internal() }
    (writes, info) := try self.WriteFirstHeliosBundle(a, inst, &bundle, &artifact)
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindHeliosFn]
    indexes := [bundle.ray_slot.Index(), bundle.entry_slot.Index(), bundle.owner.target.Input().Reservation().Index()]
    lengths := [
        Trunc[u32](bundle.adapters.ray.end),
        Trunc[u32](bundle.adapters.entry_end - bundle.adapters.entry_start),
        Trunc[u32](info.bytes_len),
    ]
    onerr self.st.records.Clear()
    for i in 0..3 {
        (chunk, start, end: _) := writes[i].Extent()
        entry_return := if kinds[i] == trusted.CodeKindEntryStub { Trunc[u32](bundle.adapters.entry.call_return) } else { u32(0) }
        self.st.records.Push(self.a, CodeObjectRecord(kind: kinds[i], code_index: indexes[i], chunk: chunk,
            offset: Trunc[u32](start - chunk.Base()), length: lengths[i], entry_return: entry_return)) else {
            fail layout.CompileError.Internal()
        }
    }
    return FirstHeliosBundlePlacement(
        cluster: mut *self,
        installer: inst,
        bundle: bundle,
        ray: writes[0],
        entry: writes[1],
        helios: writes[2],
        helios_len: info.bytes_len,
        helios_maps: info.maps,
        validate_return: info.validate_return,
        stack_bytes: info.stack_bytes,
    )
}

ClusterCode.TakeFreshBundleChunk(mut self, inst: &CodeInstaller): layout.CompileError!vm.Chunk {
    var g := inst.space.Lock()
    defer g.Unlock()
    if !g.FreshPages() || !self.OwnsChunks(&g) {
        fail layout.CompileError.Internal()
    }
    slot := try self.TakeChunk(inst, mut g)
    return self.st.chunks.slots[slot].chunk else { fail layout.CompileError.Internal() }
}

ClusterCode.WriteFirstHeliosBundle(mut self, a: &Arena, inst: &CodeInstaller, bundle: &FirstHeliosBundle,
    artifact: &helios_x64.HeliosBlindedFoldArtifact): layout.CompileError!(writes: [3]vm.FreshCodeWrite, info: FirstHeliosRelocatedInfo) {
    chunk := try self.TakeFreshBundleChunk(inst)
    page := Cast[int](vm.PageBytes)
    region := chunk.RegionChunk().Base()
    info := try RelocateFirstHeliosBundle(a, bundle, artifact, region, chunk.Base(), mut self.st.batch.staging[..3 * page])

    var g := inst.space.Lock()
    defer g.Unlock()
    if !g.FreshPages() || !self.OwnsChunks(&g) || !g.OwnsChunk(chunk) || g.FreshFloor(chunk) != 0 {
        fail layout.CompileError.Internal()
    }
    staging := self.st.batch.staging[..3 * page]
    prefix := FirstUnwindPrefixBytes
    adp := &bundle.adapters
    ray := g.WriteFreshCode(chunk, 0, staging[..page], prefix, adp.ray.end) else err { fail InstSpaceError(err) }
    entry := g.WriteFreshCode(chunk, page, staging[page..2 * page], prefix, adp.entry_end - adp.entry_start) else err { fail InstSpaceError(err) }
    helios := g.WriteFreshCode(chunk, 2 * page, staging[2 * page..], prefix, info.storage_len) else err { fail InstSpaceError(err) }
    return (writes: [ray, entry, helios], info: info)
}

FirstHeliosBundlePlacement.Cancel(self): bool {
    FirstHeliosBundlePlacement(cluster, installer: _, bundle, ray: _, entry: _, helios: _,
        helios_len: _, helios_maps: _, validate_return: _, stack_bytes: _) := self
    cluster.st.records.Clear()
    return bundle.Cancel()
}

FirstHeliosBundlePlacement.Publish(&self, a: &Arena): layout.CompileError!(code: trusted.FirstHeliosCode, unwind_chunk: vm.Chunk, cell: realm.PreparedNoDebugCell) from a {
    if !self.bundle.StillLive() {
        fail layout.CompileError.Verify()
    }
    ranges := self.Ranges()
    if self.cluster.Records().Len() != 3 {
        fail layout.CompileError.Verify()
    }
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindHeliosFn]
    for i in 0..3 {
        if self.cluster.RetainedCodeRecord(i, kinds[i], ranges[i].code_index, ranges[i].start, ranges[i].end).IsNone() {
            fail layout.CompileError.Verify()
        }
    }
    entry_record := self.cluster.RetainedCodeRecord(1, trusted.CodeKindEntryStub, ranges[1].code_index, ranges[1].start, ranges[1].end) else {
        fail layout.CompileError.Verify()
    }
    b := &self.bundle
    if !entry_record.MatchesEntryReturn(ranges[1].start +% Trunc[u64](b.adapters.entry.call_return)) {
        fail layout.CompileError.Verify()
    }
    var cell := realm.AllocInstalledNoDebugCell(a) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    onerr cell.Release()
    w := b.owner.target.LockFirstHelios()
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
    writes := [self.ray, self.entry, self.helios]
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
        if i == 2 && (self.helios_len <= 0 || Trunc[u64](self.helios_len) >= end - start ||
            self.validate_return <= start || self.validate_return >= start + Trunc[u64](self.helios_len)) {
            fail layout.CompileError.Verify()
        }
    }
    if Target.os != Os.Windows {
        fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
    }
    rows_off := page - FirstUnwindRowsBytes
    reservations := [&b.ray_slot, &b.entry_slot, b.owner.target.Input().Reservation()]
    t.Merge(ranges[..])
    onerr t.Unmerge(ranges[..])
    snap := vm.CodeMapSnapshot.Of(t.All()) else { fail layout.CompileError.Internal() }
    g.RegisterUnwind(chunk, rows_off, FirstUnwindRowsBytes) else err {
        fail match err {
            vm.Unsupported { layout.CompileError(kind: layout.CompileErrorKind.Unsupported) }
            vm.RangeError | vm.Misaligned { layout.CompileError.Verify() }
            _ { layout.CompileError.Internal() }
        }
    }
    prepared := w.PrepareFreshHelios(mut g, &snap, &reservations, &writes, b.function, b.image, self.cluster.cluster_id) else err {
        _ = g.UnregisterUnwind(chunk)
        fail InstSpaceError(err)
    }
    return (code: prepared.Finish(), unwind_chunk: chunk, cell: cell)
}

struct FirstHeliosPublished {
    code: trusted.FirstHeliosCode
    function: u32
    ranges: [3]vm.CodeRange
    entry_return: u64
    helios_maps: [FirstHeliosMapWords]u32
    ray_maps: [10]u32
    validate_return: u64
    stack_bytes: u64
    helios_storage_end: u64
}

// Holds the issuing code lock across one live Validate admission and Realm dependency action.
linear view struct FirstHeliosValidateLink {
    guard: trusted.InstalledHeliosGuard
    realm_record: u64
}

FirstHeliosValidateLink.Unlock(self) {
    FirstHeliosValidateLink(guard, realm_record: _) := self
    guard.Unlock()
}

// Releases all Env, Cx, Realm and CodeTable borrows upon installation while keeping the cluster, installer,
// sealed Helios write receipt, transferred NoDebug custody and OS unwind registration until Close.
linear view struct FirstHeliosInstalled {
    cluster: mut ClusterCode
    installer: &CodeInstaller
    helios_write: vm.FreshCodeWrite
    published: FirstHeliosPublished
    nodebug: realm.InstalledRealmNoDebug
    unwind_chunk: vm.Chunk
}

InstallFirstHelios(a: &Arena, cluster: mut ClusterCode, installer: &CodeInstaller,
    owner: ActiveHeliosRealmDep, epoch: u64): (owner: ?FirstHeliosInstalled, refusal: ?layout.CompileErrorKind) from cluster, installer, a {
    bundle := StageFirstHeliosBundle(a, &owner) else err {
        _ = owner.Close(epoch)
        return (owner: none, refusal: some(err.kind))
    }
    placed := cluster.PlaceFirstHeliosBundle(a, installer, bundle) else err {
        _ = bundle.Cancel()
        _ = owner.Close(epoch)
        return (owner: none, refusal: some(err.kind))
    }
    ranges := placed.Ranges()
    (code, unwind_chunk, cell) := placed.Publish(a) else err {
        _ = placed.Cancel()
        _ = owner.Close(epoch)
        return (owner: none, refusal: some(err.kind))
    }
    FirstHeliosBundlePlacement(cluster: _, installer: _, bundle: done, ray: _, entry: _, helios: helios_write,
        helios_len: _, helios_maps, validate_return, stack_bytes) := placed
    FirstHeliosBundle(owner: _, function, image: _, ray_slot: _, entry_slot: _, adapters) := done
    entry_return_off := Trunc[u64](adapters.entry.call_return)
    ray_maps := adapters.ray_maps
    (chunk: _, start: _, end: helios_storage_end) := helios_write.Extent()
    nodebug := owner.IntoInstalled(cell)
    published := FirstHeliosPublished(
        code: code,
        function: function,
        ranges: ranges,
        entry_return: ranges[1].start +% entry_return_off,
        helios_maps: helios_maps,
        ray_maps: ray_maps,
        validate_return: validate_return,
        stack_bytes: stack_bytes,
        helios_storage_end: helios_storage_end,
    )
    installed := FirstHeliosInstalled(
        cluster: mut *cluster,
        installer: installer,
        helios_write: helios_write,
        published: published,
        nodebug: nodebug,
        unwind_chunk: unwind_chunk,
    )
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindHeliosFn]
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

FirstHeliosInstalled.MatchesTable(&self, table: &trusted.CodeTable): bool {
    return self.published.code.Matches(table)
}

FirstHeliosInstalled.LockInstalledValidateLink(&self, env: &runtime.Env, cx_addr: uint): ?FirstHeliosValidateLink from env {
    c := &*env.s.agent_cx
    current := &*env.realm
    if self.cluster.cluster_id != env.s.c.ClusterId() || c.agent_id == 0 || !env.pk.Pairs(c) ||
        cx_addr != raw.Addr(raw.Of(c)) || c.agent_id != current.AgentId() || !runtime.RealmMatches(c, current) ||
        c.cage_base != env.s.c.ObjBase() ||
        current.Id() != self.nodebug.RealmId() || current.RecordAddr() != self.nodebug.RealmRecord() {
        return none
    }
    if u64(c.exit_pc) != self.published.validate_return {
        return none
    }
    helios_range := self.published.ranges[2]
    index := helios_range.code_index
    if index != self.nodebug.CodeIndex() {
        return none
    }
    record := self.cluster.RetainedCodeRecord(2, trusted.CodeKindHeliosFn, index, helios_range.start, helios_range.end) else {
        return none
    }
    if !self.helios_write.MatchesExtent(record.chunk, helios_range.start, self.published.helios_storage_end) {
        return none
    }
    var space := self.installer.Space().Lock()
    owns_write := space.OwnsFreshWrite(&self.helios_write)
    space.Unlock()
    if !owns_write {
        return none
    }
    guard := self.published.code.LockInstalled(&*env.code) else { return none }
    if !self.MatchesInstalledValidateFrame(env, record, index) {
        guard.Unlock()
        return none
    }
    return some(FirstHeliosValidateLink(guard: guard, realm_record: self.nodebug.RealmRecord()))
}

FirstHeliosInstalled.MatchesInstalledValidateFrame(&self, env: &runtime.Env, record: &CodeObjectRecord, index: u32): bool {
    c := &*env.s.agent_cx
    range := vm.CodeMapLookup(u64(c.exit_pc)) else { return false }
    if range.cluster_id != self.cluster.cluster_id || range.code_index != index ||
        range.start != record.Start() || range.end != record.End() {
        return false
    }
    entry := env.code.GetFunction(self.published.function) else { return false }
    frame := stack.ReadDirectWin64Exit(c, &*env.vs, u64(raw.Addr(raw.Of(env))), Cast[u64](SizeOf[runtime.Env]()),
        self.published.function, entry.Arity(), entry.Regs(), true) else { return false }
    expected := (u64(layout.FrameKindHelios) << layout.DescriptorKindShift) | u64(index)
    if frame.descriptor != expected || frame.bytes_below_rbp < self.published.stack_bytes + u64(layout.FrameWordBytes) ||
        frame.route_pc != self.published.entry_return ||
        !self.cluster.MatchesRetainedEntryRoute(&*env.code, frame.route_pc, 1) {
        return false
    }
    return (env.realm.ReadCommittedCodeDep(index) else { protector.DepInvalid }) == protector.DepUnvalidated
}

FirstHeliosInstalled.Validate(mut self, r: &realm.Realm, link: &FirstHeliosValidateLink): vm.Error!bool {
    if !self.published.code.AdmitsGuard(&link.guard) || link.realm_record != self.nodebug.RealmRecord() {
        fail vm.RangeError
    }
    return try self.nodebug.Validate(r, &link.guard)
}

FirstHeliosInstalled.Break(mut self, r: &realm.Realm, link: &FirstHeliosValidateLink, epoch: u64): bool {
    if !self.published.code.AdmitsGuard(&link.guard) || link.realm_record != self.nodebug.RealmRecord() {
        return false
    }
    return self.nodebug.Break(r, &link.guard, epoch)
}

FirstHeliosInstalled.Close(self, table: &trusted.CodeTable, r: &realm.Realm, epoch: u64, retain: fn(): never) {
    if self.nodebug.CodeIndex() != self.published.ranges[2].code_index ||
        !self.nodebug.MatchesRealm(r, self.published.ranges[2].code_index) {
        retain()
    }
    retirement := self.published.code.BeginRetirement(table) else { retain() }
    FirstHeliosInstalled(cluster: _, installer, helios_write: _, published, nodebug, unwind_chunk) := self
    if !nodebug.CloseWithRetirement(r, &retirement, epoch) {
        retain()
    }
    var g := installer.space.Lock()
    unregistered := g.UnregisterUnwind(unwind_chunk)
    g.Unlock()
    if !unregistered {
        retain()
    }
    retirement.Finish()
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindHeliosFn]
    for i in 0..3 {
        rg := published.ranges[i]
        EtwEmitWithDefaultName(
            installer.etw_sink,
            installer.etw_ctx,
            EtwMethodEventKind.Unload,
            rg.start,
            Trunc[u32](rg.end -% rg.start),
            rg.code_index,
            published.function,
            kinds[i],
            i == 2,
        )
    }
}
