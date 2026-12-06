// Why: JIT compilation batches need a safe multi-cluster installer managing executable code regions, per-region shim tables, code-map ranges, and function entries.
// What: InstallObject, InstallPlaced, SharedStubsImage, CodeInstaller, ClusterCode, and InstallFunctionEntry.
// How: Splits installation into Place (chunk allocation, reach checks, relocation, sealed CodeSpace writes), Commit (code-object entries and atomic CodeMap range publication), and function-entry binding.

import layout
import oct_heap.trusted
import oct_platform.vm
import masm_x64
import std.atomic

/// Sentinel indicating a synthetic `InstallObject` whose code-object index `Commit` allocates.
export const InstallNoIndex: u32 = 0xFFFF_FFFF

/// The shim table's offset in a region's own chunk.
export const InstallShimTableOffset: int = layout.RegionShimTableOffset

/// One finished code object handed to a placement batch.
export plain view struct InstallObject {
    /// Its code-object kind, one of `oct_heap.trusted`'s `CodeKindGlintFn` ... `CodeKindRegex`.
    export kind: u8
    /// Its finished bytes, its pool included (`Enc.Bytes()` after `Finish`): 1 to `ClusterCode.MaxObjectBytes()`.
    export code: []u8
    /// Its relocation records (`Enc.Relocs()`), each field inside `code`.
    export relocs: []masm_x64.Reloc
    /// The address of each table of its own code record, indexed by an `Abs64Record` site's `arg`.
    export record_tables: []u64
    /// Its code-object index, reserved when the compile was requested, or `InstallNoIndex`.
    /// A reserved index requires the matching token in `PlaceReserved`.
    export code_index: u32
    /// Granules left free before the object as placement jitter (0 to 3); 0 otherwise.
    export lead_granules: u32
}

/// What a batch did with one object, in the batch's order (`ClusterCode.Placed`).
export struct InstallPlaced {
    /// None when the object was placed (and, after `Commit`, installed); else why not: `Reach` (rel32 out of reach), `CodeSpace` (no
    /// chunk left), or `Internal` (a malformed object or a refused write).
    export failed: ?layout.CompileErrorKind
    /// The executable address of its first byte; 0 when it failed.
    export start: u64
    /// Its length in bytes.
    export length: u32
    /// Its code-object index: the reserved one, or after `Commit` the one allocated for it.
    export code_index: u32
}

/// The bytes, relocations and stub offsets of a cluster's `SharedStubs` object, copied into the
/// cluster's first chunk of each region it uses. `stubs[id]` is the offset of shared stub
/// `id`, the target of a `SharedStub(id)` site.
export plain view struct SharedStubsImage {
    /// The finished bytes, pool included.
    export code: []u8
    /// Its relocation records (its `ShimSlot` sites; an `Imm32CodeObject` site names the copy's own index).
    export relocs: []masm_x64.Reloc
    /// The offset of each shared stub in `code`.
    export stubs: []u32
}

/// Called once per new region under the process code-space lock, after its shim table is written and before any
/// object in it is published: `(ctx, region base)`; false fails the batch (e.g. unwind and CFG registration). It
/// must not allocate, take a lock or suspend.
export type InstallRegionHook = fn(uint, u64): bool

/// The process's installer: the single code space, the per-region shim table, and the code map's
/// sorted range table over every cluster's code. The root task holds it; compile workers and agents share it
/// by `&`. Linear: end it with `Release`.
export linear view struct CodeInstaller {
    space: vm.CodeSpace
    // The shim table's bytes, one little-endian address per shim id, written into each new region. Inline, since
    // the installer is shared across tasks and so holds no allocator.
    shims: [4096]u8
    nshims: int
    region_hook: ?InstallRegionHook
    region_ctx: uint
    etw_sink: ?EtwMethodSink
    etw_ctx: uint
    // Taken after the cluster code lock and before the process code-space lock. Placement never takes it.
    // lock code-map range lock
    map: atomic.Spin[InstRanges]
}

/// Maximum number of shim ids a region's shim table holds.
export const InstallMaxShims: int = 512

/// Makes the installer and its code space of at most `max_regions` regions without allocating regions eagerly. `a` is unused:
/// the installer is shared by `&` across tasks, so it keeps no allocator (an `&Alloc` never crosses tasks).
export CodeInstaller.New(a: &Alloc, max_regions: int): vm.CodeSpaceError!CodeInstaller from a {
    _ = a
    return MakeCodeInstaller(try vm.CodeSpace.New(max_regions))
}

/// Makes the staged installer with page-isolated writes. A successful write retires each touched page from
/// placement until teardown, even if the batch is subsequently refused. Objects in the same batch can share pages.
export CodeInstaller.NewFresh(a: &Alloc, max_regions: int): vm.CodeSpaceError!CodeInstaller from a {
    _ = a
    return MakeCodeInstaller(try vm.CodeSpace.NewFresh(max_regions))
}

MakeCodeInstaller(space: vm.CodeSpace): CodeInstaller {
    return CodeInstaller(
        space: space,
        shims: [0; 4096],
        nshims: 0,
        region_hook: none,
        region_ctx: 0,
        etw_sink: none,
        etw_ctx: 0,
        map: atomic.Spin[InstRanges].New(InstRanges.New()),
    )
}

/// Sets the shim table every region gets (one absolute address per shim id), before the first region
/// exists. Fails with `Internal` once a region exists or when it exceeds region chunk capacity.
export CodeInstaller.SetShims(mut self, addrs: []u64): layout.CompileError!void {
    if vm.CodeRegionCount() != 0 || addrs.Len() > InstallMaxShims {
        fail layout.CompileError.Internal()
    }
    for i in 0..addrs.Len() {
        for k in 0..8 {
            self.shims[8 * i + k] = Trunc[u8](addrs[i] >> Cast[u64](8 * k))
        }
    }
    self.nshims = addrs.Len()
}

// The number of shim ids the shim table holds.
CodeInstaller.ShimCount(&self): int {
    return self.nshims
}

// A new region's own work, under the process code-space lock, before any object in it is published: its shim table
// at `InstallShimTableOffset` of its own chunk `rc` (written once through the writable view),
// then runs the region hook. Fails with `Internal` when either refuses.
CodeInstaller.InitRegion(&self, g: mut vm.CodeSpaceGuard, rc: vm.Chunk): layout.CompileError!void {
    if self.nshims > 0 {
        g.Write(rc, InstallShimTableOffset, self.shims[0..8 * self.nshims]) else {
            fail layout.CompileError.Internal()
        }
    }
    if hook := self.region_hook {
        if !hook(self.region_ctx, rc.Base()) {
            fail layout.CompileError.Internal()
        }
    }
}

/// Sets the hook run for each new region, before the first region exists.
export CodeInstaller.SetRegionHook(mut self, hook: ?InstallRegionHook, ctx: uint) {
    self.region_hook = hook
    self.region_ctx = ctx
}

/// Attaches or clears an optional ETW method-event capture sink on this installer.
export CodeInstaller.SetEtwSink(mut self, sink: ?EtwMethodSink, ctx: uint) {
    self.etw_sink = sink
    self.etw_ctx = ctx
}

/// The code space, for the region-level work of other rows (unwind, CFG, code GC).
export CodeInstaller.Space(&self): &vm.CodeSpace from self {
    return &self.space
}

/// Releases the code space and the range table. Precondition: `CodeSpace.Release`'s, and every `ClusterCode` released.
export CodeInstaller.Release(self) {
    CodeInstaller(space, shims, nshims, region_hook, region_ctx, etw_sink, etw_ctx, map) := self
    _ = shims
    _ = nshims
    _ = region_hook
    _ = region_ctx
    _ = etw_sink
    _ = etw_ctx
    space.Release()
    map.Into().Release()
}

/// A cluster's code context: its chunks and their granule maps, its `SharedStubs` copy per region,
/// its code-object records, and the batch in flight. Mutated by `mut` under the holder of the cluster's code lock.
/// Linear: end it with `Release` when no code of the cluster runs.
export linear view struct ClusterCode {
    a: &Alloc
    cluster_id: u32
    far_chunks: bool
    st: InstState
}

/// Makes the cluster `cluster_id`'s code context, holding no chunk; its records, chunk maps and staging buffer come
/// from `a`, the cluster's trusted allocator.
export ClusterCode.New(a: &Alloc, cluster_id: u32): OutOfMemory!ClusterCode from a {
    return ClusterCode(a: a, cluster_id: cluster_id, far_chunks: false, st: try InstState.New(a))
}

// The first chunk binds this context to the same process-space generation for its entire lifetime.
ClusterCode.OwnsChunks(&self, g: &vm.CodeSpaceGuard): bool {
    if self.st.chunks.n == 0 {
        return true
    }
    c := self.st.chunks.slots[0].chunk else {
        return false
    }
    return g.OwnsChunk(c)
}

/// Sets the cluster's `SharedStubs` image before its first `Place`; fails with `Internal` after, or for a malformed image.
export ClusterCode.SetSharedStubs(mut self, img: SharedStubsImage): layout.CompileError!void {
    if self.st.chunks.n != 0 || self.st.batch.open || !InstStubsImageOk(img) {
        fail layout.CompileError.Internal()
    }
    a := self.a
    var image := InstStubs.New(a)
    onerr image.Free(a)
    image.code.Extend(a, img.code) else {
        fail layout.CompileError.Internal()
    }
    image.relocs.Extend(a, img.relocs) else {
        fail layout.CompileError.Internal()
    }
    image.offsets.Extend(a, img.stubs) else {
        fail layout.CompileError.Internal()
    }
    image.granules = InstGranulesOf(img.code.Len())
    Swap(mut self.st.stubs, mut image)
    image.Free(a)
}

// A `SharedStubs` image a cluster takes: 1 byte to half a chunk, every stub offset inside it, and only the sites
// stubs have (shim slots, its own stubs, cluster tables, Imm32 values), each field inside it.
InstStubsImageOk(img: SharedStubsImage): bool {
    n := img.code.Len()
    if n == 0 || n > vm.CodeChunkBytes / 2 {
        return false
    }
    for off in img.stubs {
        if Cast[int](off) >= n {
            return false
        }
    }
    for r in img.relocs {
        if Cast[int](r.at) + r.kind.Width() > n || r.kind == masm_x64.RelocKind.Abs64Record || r.kind == masm_x64.RelocKind.CodeRel32 {
            return false
        }
        if r.kind == masm_x64.RelocKind.SharedStub && Cast[int](r.arg) >= img.stubs.Len() {
            return false
        }
    }
    return true
}

/// Sets the cluster-wide trusted tables named by `Abs64Cluster(id)` relocation sites.
export ClusterCode.SetClusterTables(mut self, tables: []u64): OutOfMemory!void {
    self.st.cluster_tables.Clear()
    try self.st.cluster_tables.Extend(self.a, tables)
}

/// Turns the `far-chunks` stress mode on or off: every `CodeRel32` target outside its
/// object's chunk is then out of reach.
export ClusterCode.SetFarChunks(mut self, far: bool) {
    self.far_chunks = far
}

/// The largest object a batch takes: a chunk less the cluster's `SharedStubs` copy, so an object always fits a fresh
/// chunk.
export ClusterCode.MaxObjectBytes(&self): int {
    return (InstGranules - self.st.stubs.granules) * InstGranuleBytes
}

/// Places a batch: assigns granules, checks rel32 reach, relocates each object in the compile buffer
/// against its chunk's base and writes under the process code-space lock. Fresh mode uses one write per chunk and
/// synthetic mode uses one per contiguous range. An object's refusal is reported in `Placed()` and returns its
/// granules. A held code space, an open batch or a context that cannot grow fails the call with `Internal`.
export ClusterCode.Place(mut self, inst: &CodeInstaller, table: &trusted.CodeTable, objs: []InstallObject): layout.CompileError!void {
    empty: [0]trusted.CodeObjectReservation = []
    try self.PlaceBatch(inst, table, objs, empty[..])
}

/// Stages Glint objects with the reservations used to compile them, in object order. A refused object leaves its
/// reservation pending for retry or cancellation. Commit the staged batch with the same table and installer.
export ClusterCode.PlaceReserved(mut self, inst: &CodeInstaller, table: &trusted.CodeTable, objs: []InstallObject,
    reservations: []trusted.CodeObjectReservation): layout.CompileError!void {
    if reservations.Len() != objs.Len() {
        fail layout.CompileError.Internal()
    }
    try self.PlaceBatch(inst, table, objs, reservations)
}

/// The batch's results, one per object in `Place`'s order.
export ClusterCode.Placed(&self): []InstallPlaced from self {
    return self.st.batch.placed.Items()
}

/// Commits a placed batch: writes each placed object's code-object entry, then publishes the code map with the
/// batch's ranges (one release store). Snapshot reclamation awaits the code-GC epoch.
/// The exclusive table borrow spans entry writes, map publication and any rollback. Pass the same installer and
/// cluster table used for placement. A failed commit discards the indexes it wrote.
/// After it, `Placed()` gives every installed object's index. `CodeSpace` when the map cannot be published.
export ClusterCode.Commit(mut self, inst: &CodeInstaller, table: mut trusted.CodeTable): layout.CompileError!void {
    try self.CommitBatch(inst, table)
}

/// `Place` then `Commit`, for a batch with nothing to do between them (IC stubs, regex code).
export ClusterCode.Install(mut self, inst: &CodeInstaller, table: mut trusted.CodeTable, objs: []InstallObject): layout.CompileError!void {
    try self.Place(inst, &*table, objs)
    try self.Commit(inst, table)
}

/// The executable address of shared stub `id` in the cluster's copy in the region at `region_base`, or none.
export ClusterCode.SharedStubAddr(&self, region_base: u64, id: u32): ?u64 {
    copy := self.st.stubs.CopyIn(region_base)
    if copy == 0 || Cast[int](id) >= self.st.stubs.offsets.Len() {
        return none
    }
    return some(copy +% u64(self.st.stubs.offsets[Cast[int](id)]))
}

/// The records of the cluster's installed code objects, in install order.
export ClusterCode.Records(&self): []CodeObjectRecord from self {
    return self.st.records.Items()
}

/// Releases the context. Its chunks stay with the code space until code GC returns them.
export ClusterCode.Release(self) {
    ClusterCode(a, cluster_id, far_chunks, st) := self
    _ = cluster_id
    _ = far_chunks
    st.Free(a)
}

/// Points function entry `fn_index` at installed code object `code_index`, of
/// function-entry kind `fn_kind` (its tier), at a safepoint of the installing agent. Fails with `Internal` when the index
/// names no published code object of that tier or the function entry refuses.
export InstallFunctionEntry(table: mut trusted.CodeTable, fn_index: u32, fn_kind: u8, code_index: u32): layout.CompileError!void {
    co := table.GetCodeObject(code_index) else {
        fail layout.CompileError.Internal()
    }
    expected := match fn_kind {
        trusted.CodeKindFnGlint { trusted.CodeKindGlintFn }
        trusted.CodeKindFnHeliosO1 { trusted.CodeKindHeliosFn }
        trusted.CodeKindFnHeliosO2 { trusted.CodeKindHeliosFn }
        trusted.CodeKindFnWasm { trusted.CodeKindWasmFn }
        _ { trusted.CodeKindFree }
    }
    if co.Kind() != expected || co.CodeIndex() != code_index {
        fail layout.CompileError.Internal()
    }
    range := vm.CodeMapLookup(co.EntryAddr()) else {
        fail layout.CompileError.Internal()
    }
    if range.start != co.EntryAddr() || range.code_index != code_index {
        fail layout.CompileError.Internal()
    }
    // OCT: plain store under the code lock before the code table's release-store entry write.
    if !table.UpdateFunctionTier(fn_index, fn_kind, co.EntryAddr(), code_index) {
        fail layout.CompileError.Internal()
    }
}
