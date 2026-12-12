// Why: Live JIT installation needs lock-free fresh-page allocation, Win64 unwind registration, secondary-region adapter replication, and Ray/Native entry patching.
// What: LiveTierState methods EnsureReady, WriteChunkLockFree, AllocPages, InstallRegionStubs, and RegionRayStart/RegionNativeStart.
// How: Writes machine code via CodeSpace.SplitChunk -> WriteFreshCode -> Finish before registering Win64 unwind rows, and replicates EnterRay/EnterNative in every region for rel32 reach.

import helios_ir
import layout
import oct_heap.trusted
import oct_platform.vm
import masm_x64
import std.atomic

// The stub pages that carry one Linux `.eh_frame` table each: the four ready pages (Ray adapter, entry route, native
// adapter, GPR entry route) and the two per-region stub pages (Ray and native adapters).
const LiveReadyStubPages: int = 4
const LiveRegionStubPages: int = 2

LiveTierState.EnsureReady(mut self, table: mut trusted.CodeTable): layout.CompileError!void {
    if self.closed {
        fail layout.CompileError.Internal()
    }
    if self.spaces.Len() > 0 {
        return
    }
    try self.InitReady(table)
}

// Writes fresh code into `chunk` at `page_off` through `O10`'s lock-free `CodeSpace.SplitChunk` ->
// `CodeChunkSlice.WriteFreshCode` -> `CodeChunkSlice.Finish()`, then registers the OS unwind data (Win64
// `.pdata` rows or a Linux `.eh_frame` table) ONLY AFTER `Finish()` and BEFORE `CodeMap` publication
// (`O10` [B-1]/[B-2]).
LiveTierState.WriteChunkLockFree(
    &self,
    chunk: vm.Chunk,
    page_off: int,
    staging: []u8,
    lead: int,
    code_len: int,
    unwind_off: int,
    unwind_bytes: int,
): layout.CompileError!void {
    sp := self.Space() else { fail layout.CompileError.Internal() }
    var slice := sp.Inst().space.SplitChunk(chunk) else err {
        fail InstSpaceError(err)
    }
    _ = slice.WriteFreshCode(page_off, staging, lead, code_len) else err {
        slice.Finish()
        fail InstSpaceError(err)
    }
    slice.Finish()
    if unwind_bytes > 0 {
        var g := sp.Inst().space.Lock()
        g.RegisterUnwind(chunk, page_off + unwind_off, unwind_bytes) else err {
            g.Unlock()
            fail UnwRegisterError(err)
        }
        g.Unlock()
    }
}

LiveTierState.RegionRayStart(&self, region_base: u64): u64 {
    for rs in self.region_stubs.Items() {
        if rs.region_base == region_base {
            return rs.ray_range.start
        }
    }
    if region_base == self.ray_region_base {
        return self.ray_range.start
    }
    return 0
}

LiveTierState.RegionNativeStart(&self, region_base: u64): u64 {
    for rs in self.region_stubs.Items() {
        if rs.region_base == region_base {
            return rs.native_range.start
        }
    }
    if region_base == self.ray_region_base {
        return self.native_range.start
    }
    return 0
}

LiveTierState.InitReady(mut self, table: mut trusted.CodeTable): layout.CompileError!void {
    if !IsJsJitSupported() {
        fail helios_ir.UnsupportedError()
    }
    try ReserveOptSpace(mut self.spaces, self.alloc)
    for _ in 0..4 {
        self.owned_codes.Push(0) else {
            fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
        }
    }
    for _ in 0..4 {
        _ = self.owned_codes.Pop()
    }
    self.region_stubs.Push(LiveRegionStubs(
        region_base: 0,
        ray_range: self.ray_range,
        native_range: self.native_range,
    )) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    _ = self.region_stubs.Pop()

    // install through the process's shared installer when the engine named one, else an own installer.
    var hold := try LiveInstHold.Acquire(self.shared_code)
    onerr hold.Release()
    ir := hold.Inst()
    var cc := ClusterCode.New(self.alloc, self.cfg.cluster_id) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    // [B-1]: a setup through the shared installer that fails after `TakeFreshBundleChunk` or `PublishRanges`
    // withdraws its ranges from the shared code map and gives back its chunks holding no unwind rows before the
    // context goes, instead of leaving siblings a published range into a released context.
    onerr {
        if hold.Shared() {
            hold.Inst().WithdrawClusterCode(&cc)
        }
        cc.Release()
    }

    live_adp := try StageLiveAdapterStubs(self.a, HostJsAbi())
    adp := &live_adp.first
    page := Cast[int](vm.PageBytes)
    staging := self.a.Slice[u8](4 * page) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    staging.Fill(InstPad)

    ray_resv := table.ReserveCodeObject(trusted.CodeKindSharedStubs) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = table.CancelCodeObjectReservation(ray_resv) }
    native_resv := table.ReserveCodeObject(trusted.CodeKindSharedStubs) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = table.CancelCodeObjectReservation(native_resv) }
    entry_resv := table.ReserveCodeObject(trusted.CodeKindEntryStub) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = table.CancelCodeObjectReservation(entry_resv) }
    gpr_resv := table.ReserveCodeObject(trusted.CodeKindEntryStub) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = table.CancelCodeObjectReservation(gpr_resv) }

    // Take chunk 1 and install:
    //   page 0: EnterRay + 6 RUNTIME_FUNCTION rows
    //   page 1: EntryRoute (full Win64 XMM, for Helios)
    //   page 2: EnterNative (for Glint CallJs -> builtins)
    //   page 3: EntryRouteGprOnly (lightweight GPR-only, omitting 320B XMM save/restore for Glint & OSR)
    // On Linux each page's prefix holds its own `.eh_frame` table in place of the Win64 template and rows, and
    // pages 1 and 3 hold the one SysV route.
    cc.st.chunks.Reserve(self.alloc, 1) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    chunk := try cc.TakeFreshBundleChunk(ir)
    prefix := FirstUnwindPrefixBytes
    base := chunk.Base()
    region := chunk.RegionChunk().Base()
    region_len := Trunc[u32](vm.CodeRegionBytes)
    stubs := region +% Trunc[u64](InstallShimTableOffset)
    ray_start := base +% Trunc[u64](prefix)
    entry_start := base +% Trunc[u64](page + prefix)
    native_start := base +% Trunc[u64](2 * page + prefix)
    gpr_start := base +% Trunc[u64](3 * page + prefix)

    a_img := &adp.image
    var ray_targets: [5]u64 = [0; 5]
    ray_targets[0] = u64(ray_resv.Index())
    for i in 1..ray_targets.Len() {
        ray_targets[i] = stubs +% 8 * u64(a_img.relocs[i].arg)
    }
    ray_bytes := mut staging[prefix..prefix + adp.ray.end]
    ray_bytes.CopyFrom(a_img.code[..adp.ray.end])
    reach := masm_x64.Reach(chunk: region, chunk_len: Trunc[u64](vm.CodeRegionBytes), far: false)
    try masm_x64.Relocate(ray_bytes, ray_start, a_img.relocs[..5], &ray_targets, &reach)

    var native_targets: [5]u64 = [0; 5]
    native_targets[0] = u64(native_resv.Index())
    for i in 1..native_targets.Len() {
        native_targets[i] = stubs +% 8 * u64(live_adp.native_relocs[i].arg)
    }
    native_len := live_adp.native.end
    native_bytes := mut staging[2 * page + prefix..2 * page + prefix + native_len]
    native_bytes.CopyFrom(live_adp.native_bytes)
    try masm_x64.Relocate(native_bytes, native_start, live_adp.native_relocs[..5], &native_targets, &reach)

    entry_len := adp.entry_end - adp.entry_start
    (mut staging[page + prefix..page + prefix + entry_len]).CopyFrom(a_img.code[adp.entry_start..adp.entry_end])
    gpr_len := live_adp.gpr_entry_bytes.Len()
    (mut staging[3 * page + prefix..3 * page + prefix + gpr_len]).CopyFrom(live_adp.gpr_entry_bytes)

    n := UnwRuntimeFunctionBytes
    rows_at := page - 6 * n
    var eh_lens: [LiveReadyStubPages]int = [0; LiveReadyStubPages]
    if Target.os == Os.Windows {
        try StageReadyWin64Unwind(staging, region_len, region, &live_adp, rows_at, ray_start, entry_start,
            native_start, gpr_start)
    } else {
        eh_lens[0] = EhWriteFrameTable(mut staging[..prefix], ray_start, adp.ray.end, adp.ray.primary) else {
            fail layout.CompileError.Verify()
        }
        eh_lens[1] = EhWriteEntryTable(mut staging[page..page + prefix], entry_start, entry_len, adp.entry) else {
            fail layout.CompileError.Verify()
        }
        eh_lens[2] = EhWriteFrameTable(mut staging[2 * page..2 * page + prefix], native_start, native_len,
            live_adp.native.primary) else {
            fail layout.CompileError.Verify()
        }
        eh_lens[3] = EhWriteEntryTable(mut staging[3 * page..3 * page + prefix], gpr_start, gpr_len,
            live_adp.gpr_entry) else {
            fail layout.CompileError.Verify()
        }
    }

    // O10 [B-1]/[B-2]: emit via lock-free SplitChunk -> WriteFreshCode -> Finish -> RegisterUnwind.
    var slice := ir.space.SplitChunk(chunk) else err {
        fail InstSpaceError(err)
    }
    _ = slice.WriteFreshCode(0, staging[..page], prefix, adp.ray.end) else err {
        slice.Finish()
        fail InstSpaceError(err)
    }
    _ = slice.WriteFreshCode(page, staging[page..2 * page], prefix, entry_len) else err {
        slice.Finish()
        fail InstSpaceError(err)
    }
    _ = slice.WriteFreshCode(2 * page, staging[2 * page..3 * page], prefix, native_len) else err {
        slice.Finish()
        fail InstSpaceError(err)
    }
    _ = slice.WriteFreshCode(3 * page, staging[3 * page..4 * page], prefix, gpr_len) else err {
        slice.Finish()
        fail InstSpaceError(err)
    }
    slice.Finish()

    var g := ir.space.Lock()
    if Target.os == Os.Windows {
        g.RegisterUnwind(chunk, rows_at, 6 * n) else err {
            g.Unlock()
            fail UnwRegisterError(err)
        }
    } else {
        for k in 0..eh_lens.Len() {
            g.RegisterUnwind(chunk, k * page, eh_lens[k]) else err {
                g.Unlock()
                fail UnwRegisterError(err)
            }
        }
    }
    g.Unlock()

    if !table.PublishReservedCodeObject(ray_resv, ray_start) {
        fail layout.CompileError.Internal()
    }
    if !table.PublishReservedCodeObject(native_resv, native_start) {
        _ = table.FreeEntry(ray_resv.Index())
        fail layout.CompileError.Internal()
    }
    if !table.PublishReservedCodeObject(entry_resv, entry_start) {
        _ = table.FreeEntry(ray_resv.Index())
        _ = table.FreeEntry(native_resv.Index())
        fail layout.CompileError.Internal()
    }
    if !table.PublishReservedCodeObject(gpr_resv, gpr_start) {
        _ = table.FreeEntry(ray_resv.Index())
        _ = table.FreeEntry(native_resv.Index())
        _ = table.FreeEntry(entry_resv.Index())
        fail layout.CompileError.Internal()
    }

    self.ray_range = vm.CodeRange(start: ray_start, end: ray_start +% Trunc[u64](adp.ray.end), code_index: ray_resv.Index(), cluster_id: self.cfg.cluster_id)
    self.entry_range = vm.CodeRange(start: entry_start, end: entry_start +% Trunc[u64](entry_len), code_index: entry_resv.Index(), cluster_id: self.cfg.cluster_id)
    self.native_range = vm.CodeRange(start: native_start, end: native_start +% Trunc[u64](native_len), code_index: native_resv.Index(), cluster_id: self.cfg.cluster_id)
    self.entry_gpr_range = vm.CodeRange(start: gpr_start, end: gpr_start +% Trunc[u64](gpr_len), code_index: gpr_resv.Index(), cluster_id: self.cfg.cluster_id)
    ranges := [self.ray_range, self.entry_range, self.native_range, self.entry_gpr_range]
    ir.PublishRanges(&ranges) else err {
        _ = table.FreeEntry(ray_resv.Index())
        _ = table.FreeEntry(native_resv.Index())
        _ = table.FreeEntry(entry_resv.Index())
        _ = table.FreeEntry(gpr_resv.Index())
        fail err
    }

    // Patch all Ray and Native CodeTable function entries so Glint CallJs reaches them natively.
    _ = table.PatchAdapters(ray_start, native_start)

    self.owned_codes.Push(ray_resv.Index()) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    self.owned_codes.Push(native_resv.Index()) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    self.owned_codes.Push(entry_resv.Index()) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    self.owned_codes.Push(gpr_resv.Index()) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    self.region_stubs.Push(LiveRegionStubs(region_base: region, ray_range: self.ray_range, native_range: self.native_range)) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }

    var opt_sp: ?LiveCodeSpace = some(LiveCodeSpace(hold: hold, cc: cc))
    self.spaces.Push(self.alloc, opt_sp) else {
        if s2 := opt_sp {
            s2.Discard()
        }
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    self.cur_chunk = some(chunk)
    self.next_page = 4
    self.ray_region_base = region
    self.ray_maps = adp.ray_maps
    self.native_maps = live_adp.native_maps
    self.entry_start = entry_start
    self.entry_gpr_start = gpr_start
    self.entry_return = entry_start +% Trunc[u64](adp.entry.call_return)
    self.entry_gpr_return = gpr_start +% Trunc[u64](live_adp.gpr_entry.call_return)
    // release; pairs with the acquire in LiveTierEnter
    self.entry_route_full.Store(entry_start, atomic.Release)
    // release; pairs with the acquire in LiveTierEnter and LiveTierRuntime.Hooks
    self.entry_route_gpr.Store(gpr_start, atomic.Release)

    EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Load, self.ray_range.start, Trunc[u32](self.ray_range.end -% self.ray_range.start), self.ray_range.code_index, 0, trusted.CodeKindSharedStubs, "oct:jit:EnterRay")
    EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Load, self.entry_range.start, Trunc[u32](self.entry_range.end -% self.entry_range.start), self.entry_range.code_index, 0, trusted.CodeKindEntryStub, "oct:jit:EntryRoute")
    EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Load, self.entry_gpr_range.start, Trunc[u32](self.entry_gpr_range.end -% self.entry_gpr_range.start), self.entry_gpr_range.code_index, 0, trusted.CodeKindEntryStub, "oct:jit:EntryRouteGprOnly")
}

// Stages the Win64 templates of the four ready pages and their six `.pdata` rows at `rows_at` in page 0.
StageReadyWin64Unwind(
    staging: mut []u8,
    region_len: u32,
    region: u64,
    live_adp: &LiveAdapterStubs,
    rows_at: int,
    ray_start: u64,
    entry_start: u64,
    native_start: u64,
    gpr_start: u64,
): layout.CompileError!void {
    adp := &live_adp.first
    page := Cast[int](vm.PageBytes)
    prefix := FirstUnwindPrefixBytes
    entry_len := adp.entry_end - adp.entry_start
    native_len := live_adp.native.end
    gpr_len := live_adp.gpr_entry_bytes.Len()
    (frame: ray_unwind, row: ray_cold) := FirstUnwindChainedFrame(region_len, Trunc[u32](ray_start -% region),
        adp.ray.end, adp.ray.primary, adp.ray.cold) else {
        fail layout.CompileError.Verify()
    }
    entry_unwind := FirstUnwindEntry(region_len, Trunc[u32](entry_start -% region),
        entry_len, adp.entry) else {
        fail layout.CompileError.Verify()
    }
    (frame: native_unwind, row: native_cold) := FirstUnwindChainedFrame(region_len, Trunc[u32](native_start -% region),
        native_len, live_adp.native.primary, live_adp.native.cold) else {
        fail layout.CompileError.Verify()
    }
    gpr_unwind := FirstUnwindEntryGprOnly(region_len, Trunc[u32](gpr_start -% region),
        gpr_len, live_adp.gpr_entry) else {
        fail layout.CompileError.Verify()
    }

    (mut staging[..prefix]).CopyFrom(&ray_unwind.prefix)
    (mut staging[page..page + prefix]).CopyFrom(&entry_unwind.prefix)
    (mut staging[2 * page..2 * page + prefix]).CopyFrom(&native_unwind.prefix)
    (mut staging[3 * page..3 * page + prefix]).CopyFrom(&gpr_unwind.prefix)

    n := UnwRuntimeFunctionBytes
    (mut staging[rows_at..rows_at + n]).CopyFrom(ray_unwind.prefix[..n])
    (mut staging[rows_at + n..rows_at + 2 * n]).CopyFrom(&ray_cold)
    (mut staging[rows_at + 2 * n..rows_at + 3 * n]).CopyFrom(entry_unwind.prefix[..n])
    (mut staging[rows_at + 3 * n..rows_at + 4 * n]).CopyFrom(native_unwind.prefix[..n])
    (mut staging[rows_at + 4 * n..rows_at + 5 * n]).CopyFrom(&native_cold)
    (mut staging[rows_at + 5 * n..rows_at + 6 * n]).CopyFrom(gpr_unwind.prefix[..n])
}

// Installs local EnterRay + EnterNative copies in a freshly allocated secondary CodeRegion so rel32 SharedStub
// calls stay within ±2 GiB across multi-region code installations.
LiveTierState.InstallRegionStubs(mut self, table: mut trusted.CodeTable, chunk: vm.Chunk): layout.CompileError!int {
    region := chunk.RegionChunk().Base()
    if self.RegionRayStart(region) != 0 {
        return 0
    }
    live_adp := try StageLiveAdapterStubs(self.a, HostJsAbi())
    adp := &live_adp.first
    page := Cast[int](vm.PageBytes)
    staging := self.a.Slice[u8](2 * page) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    staging.Fill(InstPad)
    ray_resv := table.ReserveCodeObject(trusted.CodeKindSharedStubs) else { fail layout.CompileError.Internal() }
    onerr { _ = table.CancelCodeObjectReservation(ray_resv) }
    native_resv := table.ReserveCodeObject(trusted.CodeKindSharedStubs) else { fail layout.CompileError.Internal() }
    onerr { _ = table.CancelCodeObjectReservation(native_resv) }

    prefix := FirstUnwindPrefixBytes
    base := chunk.Base()
    region_len := Trunc[u32](vm.CodeRegionBytes)
    stubs := region +% Trunc[u64](InstallShimTableOffset)
    ray_start := base +% Trunc[u64](prefix)
    native_start := base +% Trunc[u64](page + prefix)

    a_img := &adp.image
    var ray_targets: [5]u64 = [0; 5]
    ray_targets[0] = u64(ray_resv.Index())
    for i in 1..ray_targets.Len() {
        ray_targets[i] = stubs +% 8 * u64(a_img.relocs[i].arg)
    }
    reach := masm_x64.Reach(chunk: region, chunk_len: Trunc[u64](vm.CodeRegionBytes), far: false)
    ray_bytes := mut staging[prefix..prefix + adp.ray.end]
    ray_bytes.CopyFrom(a_img.code[..adp.ray.end])
    try masm_x64.Relocate(ray_bytes, ray_start, a_img.relocs[..5], &ray_targets, &reach)
    var native_targets: [5]u64 = [0; 5]
    native_targets[0] = u64(native_resv.Index())
    for i in 1..native_targets.Len() {
        native_targets[i] = stubs +% 8 * u64(live_adp.native_relocs[i].arg)
    }
    native_len := live_adp.native.end
    native_bytes := mut staging[page + prefix..page + prefix + native_len]
    native_bytes.CopyFrom(live_adp.native_bytes)
    try masm_x64.Relocate(native_bytes, native_start, live_adp.native_relocs[..5], &native_targets, &reach)

    n := UnwRuntimeFunctionBytes
    rows_at := page - 4 * n
    var eh_lens: [LiveRegionStubPages]int = [0; LiveRegionStubPages]
    if Target.os == Os.Windows {
        (frame: ray_uw, row: ray_cold) := FirstUnwindChainedFrame(region_len, Trunc[u32](ray_start -% region), adp.ray.end, adp.ray.primary, adp.ray.cold) else {
            fail layout.CompileError.Verify()
        }
        (frame: nat_uw, row: nat_cold) := FirstUnwindChainedFrame(region_len, Trunc[u32](native_start -% region), native_len, live_adp.native.primary, live_adp.native.cold) else {
            fail layout.CompileError.Verify()
        }
        (mut staging[..prefix]).CopyFrom(&ray_uw.prefix)
        (mut staging[page..page + prefix]).CopyFrom(&nat_uw.prefix)
        (mut staging[rows_at..rows_at + n]).CopyFrom(ray_uw.prefix[..n])
        (mut staging[rows_at + n..rows_at + 2 * n]).CopyFrom(&ray_cold)
        (mut staging[rows_at + 2 * n..rows_at + 3 * n]).CopyFrom(nat_uw.prefix[..n])
        (mut staging[rows_at + 3 * n..rows_at + 4 * n]).CopyFrom(&nat_cold)
    } else {
        eh_lens[0] = EhWriteFrameTable(mut staging[..prefix], ray_start, adp.ray.end, adp.ray.primary) else {
            fail layout.CompileError.Verify()
        }
        eh_lens[1] = EhWriteFrameTable(mut staging[page..page + prefix], native_start, native_len,
            live_adp.native.primary) else {
            fail layout.CompileError.Verify()
        }
    }

    sp := self.Space() else { fail layout.CompileError.Internal() }
    var slice := sp.Inst().space.SplitChunk(chunk) else err { fail InstSpaceError(err) }
    _ = slice.WriteFreshCode(0, staging[..page], prefix, adp.ray.end) else err {
        slice.Finish()
        fail InstSpaceError(err)
    }
    _ = slice.WriteFreshCode(page, staging[page..2 * page], prefix, native_len) else err {
        slice.Finish()
        fail InstSpaceError(err)
    }
    slice.Finish()
    var g := sp.Inst().space.Lock()
    if Target.os == Os.Windows {
        g.RegisterUnwind(chunk, rows_at, 4 * n) else {
            g.Unlock()
            fail layout.CompileError.Internal()
        }
    } else {
        for k in 0..eh_lens.Len() {
            g.RegisterUnwind(chunk, k * page, eh_lens[k]) else {
                g.Unlock()
                fail layout.CompileError.Internal()
            }
        }
    }
    g.Unlock()

    if !table.PublishReservedCodeObject(ray_resv, ray_start) ||
        !table.PublishReservedCodeObject(native_resv, native_start) {
        fail layout.CompileError.Internal()
    }
    ray_range := vm.CodeRange(start: ray_start, end: ray_start +% Trunc[u64](adp.ray.end), code_index: ray_resv.Index(), cluster_id: self.cfg.cluster_id)
    native_range := vm.CodeRange(start: native_start, end: native_start +% Trunc[u64](native_len), code_index: native_resv.Index(), cluster_id: self.cfg.cluster_id)
    ranges := [ray_range, native_range]
    sp2 := self.Space() else { fail layout.CompileError.Internal() }
    try sp2.Inst().PublishRanges(&ranges)
    self.region_stubs.Push(LiveRegionStubs(region_base: region, ray_range: ray_range, native_range: native_range)) else {}
    self.owned_codes.Push(ray_resv.Index()) else {}
    self.owned_codes.Push(native_resv.Index()) else {}
    return 2
}

LiveTierState.AllocPages(mut self, table: mut trusted.CodeTable, pages: int): layout.CompileError!(chunk: vm.Chunk, page_off: int) {
    page := Cast[int](vm.PageBytes)
    per_chunk := vm.CodeChunkBytes / page
    if pages <= 0 || pages > per_chunk || self.ray_region_base == 0 {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    if cur := self.cur_chunk {
        if self.next_page + pages <= per_chunk {
            off := self.next_page * page
            self.next_page += pages
            return (chunk: cur, page_off: off)
        }
    }
    alloc := self.alloc
    sp := self.SpaceMut() else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    sp.cc.st.chunks.Reserve(alloc, 1) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    chunk := try sp.cc.TakeFreshBundleChunk(sp.hold.Inst())
    region := chunk.RegionChunk().Base()
    var used_pages := 0
    if self.RegionRayStart(region) == 0 {
        if pages + 2 <= per_chunk {
            used_pages = try self.InstallRegionStubs(table, chunk)
        } else {
            _ = try self.InstallRegionStubs(table, chunk)
            sp2 := self.SpaceMut() else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
            sp2.cc.st.chunks.Reserve(alloc, 1) else {
                fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
            }
            chunk2 := try sp2.cc.TakeFreshBundleChunk(sp2.hold.Inst())
            self.cur_chunk = some(chunk2)
            self.next_page = pages
            return (chunk: chunk2, page_off: 0)
        }
    }
    self.cur_chunk = some(chunk)
    self.next_page = used_pages + pages
    return (chunk: chunk, page_off: used_pages * page)
}
