// Why: Batch code placement must fit objects into 64-byte granules, verify rel32 reach, relocate against chunk addresses, and seal pages without allocating under locks.
// What: ClusterCode batch placement, preparation, chunk taking, relocation resolution, write ordering, and sealed flushing helpers.
// How: Pre-grows all scratch buffers in Prepare before taking the process code-space lock, places objects first-fit with optional jitter, pads gaps with int3 (0xCC), and stages contiguous runs.

import layout
import oct_heap.trusted
import oct_platform.vm
import masm_x64

// The padding between objects of a range and before a jittered object: int3, so a stray jump into it traps.
const InstPad: u8 = 0xCC

// The batch's passes. Fails only when a batch is open or a list cannot grow.
ClusterCode.PlaceBatch(mut self, inst: &CodeInstaller, table: &trusted.CodeTable, objs: []InstallObject,
    reservations: []trusted.CodeObjectReservation): layout.CompileError!void {
    if self.st.batch.open {
        fail layout.CompileError.Internal()
    }
    self.Prepare(table, objs, reservations, InstallNoIndex) else {
        fail layout.CompileError.Internal()
    }
    var g := inst.space.Lock()
    defer g.Unlock()
    try self.LayoutBatch(inst, mut g, table, objs, reservations)
    writes := self.OrderWrites(g.FreshPages())
    self.WriteAll(mut g, objs, writes)
    self.st.batch.open = true
}

ClusterCode.LayoutBatch(mut self, inst: &CodeInstaller, g: mut vm.CodeSpaceGuard, table: &trusted.CodeTable,
    objs: []InstallObject, reservations: []trusted.CodeObjectReservation): layout.CompileError!void {
    if !self.OwnsChunks(&*g) {
        fail layout.CompileError.Internal()
    }
    g.CheckWritable() else {
        fail layout.CompileError.Internal()
    }
    self.PlaceAll(inst, g, objs, reservations)
    g.CheckWritable() else {
        for k in 0..self.st.batch.items.Len() {
            self.FailItem(k, layout.CompileErrorKind.Internal)
        }
        fail layout.CompileError.Internal()
    }
    self.ResolveAll(inst, table, objs)
}

// The prepared route has exactly one item and no shared-stub copies. Seal its exact extent with its receipt.
ClusterCode.WritePreparedGlint(mut self, g: mut vm.CodeSpaceGuard, objs: []InstallObject,
    r: &trusted.PreparedCodeObjectReservation, function: u32): layout.CompileError!trusted.PreparedGlintPlacement from r {
    if why := self.st.batch.placed[0].failed {
        fail layout.CompileError(kind: why)
    }
    it := self.st.batch.items[0]
    onerr self.FailItem(0, layout.CompileErrorKind.Internal)
    chunk := self.st.chunks.slots[it.slot].chunk else { fail layout.CompileError.Internal() }
    if !self.Stage(0, it.g0, objs, r.Index()) {
        fail layout.CompileError.Internal()
    }
    n := it.gn * InstGranuleBytes
    p := r.SealGlint(g, function, self.cluster_id, chunk, it.g0 * InstGranuleBytes, self.st.batch.staging[0..n],
        it.lead * InstGranuleBytes, it.length) else err { fail InstSpaceError(err) }
    self.st.batch.placed[0].start = it.start
    return p
}

// Grows every list the batch fills under the lock and checks each object's form, recording a refusal in its result.
ClusterCode.Prepare(mut self, table: &trusted.CodeTable, objs: []InstallObject,
    reservations: []trusted.CodeObjectReservation, prepared: u32): OutOfMemory!void {
    a := self.a
    b := mut self.st.batch
    b.items.Clear()
    b.order.Clear()
    b.targets.Clear()
    b.placed.Clear()
    copies := if self.st.stubs.granules == 0 { 0 } else if objs.Len() < vm.MaxCodeRegions { objs.Len() } else { vm.MaxCodeRegions }
    var nt := copies * self.st.stubs.relocs.Len()
    for i in 0..objs.Len() {
        o := objs[i]
        nt += o.relocs.Len()
        var good := InstFits(o, self.st.stubs.granules)
        if prepared != InstallNoIndex {
            good = good && o.kind == trusted.CodeKindGlintFn && o.code_index == prepared && InstGlintIndexMatches(o.code, o.relocs, prepared)
        } else if reservations.Len() == 0 {
            good = good && o.code_index == InstallNoIndex
        } else {
            r := reservations[i]
            good = good && o.kind == trusted.CodeKindGlintFn && o.code_index == r.Index() &&
                table.HasCodeObjectReservation(r, o.kind) && InstGlintIndexMatches(o.code, o.relocs, r.Index())
            if good {
                try b.order.Push(a, InstOrder(item: i, primary: Cast[int](r.Index()), secondary: i))
            }
        }
        try b.placed.Push(a, InstallPlaced(
            failed: if good { none } else { some(layout.CompileErrorKind.Internal) },
            start: 0,
            length: Trunc[u32](o.code.Len()),
            code_index: if good { o.code_index } else { InstallNoIndex },
        ))
    }
    // Keep the first valid request for each index, in input order. Reuse the write-order storage before placement.
    order := b.order.ItemsMut()
    order.Sort(InstOrderBefore)
    for j in 1..order.Len() {
        if order[j - 1].primary == order[j].primary {
            i := order[j].item
            b.placed[i].failed = some(layout.CompileErrorKind.Internal)
            b.placed[i].code_index = InstallNoIndex
        }
    }
    b.order.Clear()
    for b.targets.Len() < nt {
        try b.targets.Push(a, 0)
    }
    for _ in 0..objs.Len() + copies {
        try b.items.Push(a, InstItem.None())
        try b.order.Push(a, InstOrder(item: 0, primary: 0, secondary: 0))
        try b.ranges.Push(a, vm.CodeRange(start: 0, end: 0, code_index: 0, cluster_id: 0))
    }
    b.items.Clear()
    b.ranges.Clear()
    try self.st.chunks.Reserve(a, objs.Len())
}

// Glint starts with push rbp / mov rbp, rsp / push imm32. The descriptor and every self-index
// relocation must agree with the reservation. Check again after relocation so an overlapping site cannot alter it.
InstGlintIndexMatches(code: []u8, relocs: []masm_x64.Reloc, index: u32): bool {
    prefix := b"\x55\x48\x89\xE5\x68"
    descriptor_at := prefix.Len()
    prologue_bytes := descriptor_at + 4
    if code.Len() < prologue_bytes {
        return false
    }
    for i in 0..prefix.Len() {
        if code[i] != prefix[i] {
            return false
        }
    }
    desc := index | (layout.FrameKindGlint << layout.DescriptorKindShift)
    if InstReadU32(code[descriptor_at..prologue_bytes]) != desc {
        return false
    }
    var descriptor := false
    for r in relocs {
        at := Cast[int](r.at)
        if at < prologue_bytes {
            if descriptor || at != descriptor_at || r.kind != masm_x64.RelocKind.Imm32CodeObject {
                return false
            }
            descriptor = true
        }
        if r.kind == masm_x64.RelocKind.Imm32CodeObject &&
            (r.arg != index || r.aux != 0 || at + 4 > code.Len() || (InstReadU32(code[at..at + 4]) & layout.DescriptorIndexMask) != index) {
            return false
        }
    }
    return descriptor
}

InstReadU32(bytes: []u8): u32 {
    return u32(bytes[0]) | (u32(bytes[1]) << 8) | (u32(bytes[2]) << 16) | (u32(bytes[3]) << 24)
}

// Whether object `o` has a form a batch takes: a code-object kind other than `SharedStubs`, 1 or more bytes, at most
// 3 lead granules, and, its lead included, room in a chunk after a `SharedStubs` copy of `stub_granules`.
InstFits(o: InstallObject, stub_granules: int): bool {
    n := o.code.Len()
    if n == 0 || n > vm.CodeChunkBytes || o.lead_granules > 3 || !trusted.IsCodeObjectKind(o.kind) || o.kind == trusted.CodeKindSharedStubs {
        return false
    }
    return InstGranulesOf(n) + Cast[int](o.lead_granules) <= InstGranules - stub_granules
}

// The granules `n` bytes take.
InstGranulesOf(n: int): int {
    return (n + InstGranuleBytes - 1) / InstGranuleBytes
}

// An item slot `Prepare` reserves.
InstItem.None(): InstItem {
    return InstItem(
        obj: -1,
        kind: 0,
        slot: -1,
        g0: 0,
        gn: 0,
        lead: 0,
        start: 0,
        length: 0,
        t0: 0,
        failed: none,
        reservation: none,
        code_index: InstallNoIndex,
    )
}

// Pass 1: places every object that passed `Prepare`'s check, taking a chunk when none of the cluster's has room.
ClusterCode.PlaceAll(mut self, inst: &CodeInstaller, g: mut vm.CodeSpaceGuard, objs: []InstallObject,
    reservations: []trusted.CodeObjectReservation) {
    var t := 0
    for i in 0..objs.Len() {
        o := objs[i]
        if !self.st.batch.placed[i].failed.IsNone() {
            continue
        }
        lead := Cast[int](o.lead_granules)
        gn := lead + InstGranulesOf(o.code.Len())
        var fit := self.st.chunks.FirstFit(gn, &self.st.stubs, &*g)
        if fit.slot < 0 {
            slot := self.TakeChunk(inst, g) else err {
                self.st.batch.placed[i].failed = some(err.kind)
                self.st.batch.placed[i].code_index = InstallNoIndex
                continue
            }
            // A fresh chunk holds at most the cluster's copy, so the object fits (InstFits).
            region := self.st.chunks.slots[slot].region
            g0 := if self.st.stubs.CopyIn(region) == 0 { self.st.stubs.granules } else { 0 }
            fit = (slot: slot, g: g0)
        }
        self.PlaceStubs(fit.slot, fit.g, mut t) else {
            self.st.batch.placed[i].failed = some(layout.CompileErrorKind.Internal)
            self.st.batch.placed[i].code_index = InstallNoIndex
            continue
        }
        self.st.chunks.slots[fit.slot].Mark(fit.g, gn, true)
        start := InstChunkBase(&self.st.chunks.slots[fit.slot]) +% Trunc[u64]((fit.g + lead) * InstGranuleBytes)
        self.st.batch.items.Push(self.a, InstItem(
            obj: i,
            kind: o.kind,
            slot: fit.slot,
            g0: fit.g,
            gn: gn,
            lead: lead,
            start: start,
            length: o.code.Len(),
            t0: t,
            failed: none,
            reservation: if reservations.Len() == 0 { none } else { some(reservations[i]) },
            code_index: InstallNoIndex,
        )) else {
            // Unreachable: `Prepare` reserved a slot per object.
            self.st.batch.placed[i].failed = some(layout.CompileErrorKind.Internal)
            self.st.batch.placed[i].code_index = InstallNoIndex
            self.st.chunks.slots[fit.slot].Mark(fit.g, gn, false)
            continue
        }
        t += o.relocs.Len()
    }
}

// The executable base of a slot's chunk (0 for an empty slot, which no item names).
InstChunkBase(c: &InstChunk): u64 {
    if ch := c.chunk {
        return ch.Base()
    }
    return 0
}

// Takes a chunk from the code space for the cluster. A new region gets its shim table and region hook first.
ClusterCode.TakeChunk(mut self, inst: &CodeInstaller, g: mut vm.CodeSpaceGuard): layout.CompileError!int {
    r := g.NewChunk() else err {
        fail InstSpaceError(err)
    }
    region_chunk := r.chunk.RegionChunk()
    if r.new_region {
        inst.InitRegion(g, region_chunk) else err {
            g.HoldAfterRegionInitFailure()
            fail err
        }
    }
    return self.st.chunks.Add(r.chunk)
}

// Reserves the region's missing SharedStubs copy in its first owned chunk, which may be from a refused batch.
ClusterCode.PlaceStubs(mut self, slot: int, object_granule: int, t: mut int): layout.CompileError!void {
    c := &self.st.chunks.slots[slot]
    region := c.region
    s := mut self.st.stubs
    if s.granules == 0 || s.CopyIn(region) != 0 {
        return
    }
    if s.n >= vm.MaxCodeRegions {
        fail layout.CompileError.Internal()
    }
    g0 := object_granule - s.granules
    start := InstChunkBase(c) +% Trunc[u64](g0 * InstGranuleBytes)
    self.st.batch.items.Push(self.a, InstItem(
        obj: -1,
        kind: trusted.CodeKindSharedStubs,
        slot: slot,
        g0: g0,
        gn: s.granules,
        lead: 0,
        start: start,
        length: s.code.Len(),
        t0: *t,
        failed: none,
        reservation: none,
        code_index: InstallNoIndex,
    )) else {
        fail layout.CompileError.Internal()
    }
    self.st.chunks.slots[slot].Mark(g0, s.granules, true)
    s.region[s.n] = region
    s.start[s.n] = start
    s.n += 1
    *t += s.relocs.Len()
}

// `CodeSpaceFull` maps to `CompileError.CodeSpace` (before code-GC retry); any other refusal of the
// code space is `Internal`.
InstSpaceError(e: vm.CodeSpaceError): layout.CompileError {
    return match e {
        vm.CodeSpaceFull { layout.CompileError.CodeSpace() }
        _ { layout.CompileError.Internal() }
    }
}

// Pass 2: resolves every placed item's relocation targets and checks rel32 reach (CheckReach also checks
// every field lies inside the object). An item that fails gives its granules back.
ClusterCode.ResolveAll(mut self, inst: &CodeInstaller, table: &trusted.CodeTable, objs: []InstallObject) {
    for k in 0..self.st.batch.items.Len() {
        it := self.st.batch.items[k]
        if !self.ResolveItem(inst, table, objs, &it) {
            self.FailItem(k, layout.CompileErrorKind.Internal)
            continue
        }
        reach := masm_x64.Reach(chunk: InstChunkBase(&self.st.chunks.slots[it.slot]), chunk_len: Trunc[u64](vm.CodeChunkBytes), far: self.far_chunks)
        relocs := if it.obj < 0 { self.st.stubs.relocs.Items() } else { objs[it.obj].relocs }
        targets := self.st.batch.targets[it.t0..it.t0 + relocs.Len()]
        code_len := if it.obj < 0 { self.st.stubs.code.Len() } else { objs[it.obj].code.Len() }
        var why: ?layout.CompileErrorKind = none
        masm_x64.CheckReach(code_len, it.start, relocs, targets, &reach) else err {
            why = some(err.kind)
        }
        if w := why {
            self.FailItem(k, w)
        } else if !self.DirectTargetsInstalled(relocs, targets) {
            self.FailItem(k, layout.CompileErrorKind.Internal)
        }
    }
}

// Out-of-reach calls report Reach. For calls in reach, confirm the byte offset names the
// published code object in this cluster; entry-table and code-GC lifetime checks remain separate.
ClusterCode.DirectTargetsInstalled(&self, relocs: []masm_x64.Reloc, targets: []u64): bool {
    for j in 0..relocs.Len() {
        r := relocs[j]
        if r.kind != masm_x64.RelocKind.CodeRel32 {
            continue
        }
        target := targets[j]
        callee := vm.CodeMapLookup(target) else {
            return false
        }
        if callee.cluster_id != self.cluster_id || callee.code_index != r.arg || target - callee.start != u64(r.aux) {
            return false
        }
    }
    return true
}

// Fills item `it`'s targets; false when a site names nothing this batch can reach.
ClusterCode.ResolveItem(mut self, inst: &CodeInstaller, table: &trusted.CodeTable, objs: []InstallObject, it: &InstItem): bool {
    region := self.st.chunks.slots[it.slot].region
    n := if it.obj < 0 { self.st.stubs.relocs.Len() } else { objs[it.obj].relocs.Len() }
    for j in 0..n {
        r := if it.obj < 0 { self.st.stubs.relocs[j] } else { objs[it.obj].relocs[j] }
        v := self.Target(inst, table, region, objs, it.obj, r) else {
            return false
        }
        self.st.batch.targets[it.t0 + j] = v
    }
    return true
}
// The target of site `r` of object `obj` (-1 for a `SharedStubs` copy) in the region at `region`: a
// shim's slot in the region's shim table, the cluster's copy of a shared stub there, a table address, a published
// callee's entry, or, for an Imm32 site, its value as compiled (a fresh install keeps it). None when the site names
// nothing known.
ClusterCode.Target(&self, inst: &CodeInstaller, table: &trusted.CodeTable, region: u64, objs: []InstallObject, obj: int, r: masm_x64.Reloc): ?u64 {
    a := Cast[int](r.arg)
    k := r.kind
    if k == masm_x64.RelocKind.ShimSlot {
        return if a < inst.ShimCount() { some(region +% Trunc[u64](InstallShimTableOffset + 8 * a)) } else { none }
    }
    if k == masm_x64.RelocKind.SharedStub {
        return self.SharedStubAddr(region, r.arg)
    }
    if k == masm_x64.RelocKind.Abs64Record {
        return if obj >= 0 && a < objs[obj].record_tables.Len() { some(objs[obj].record_tables[a]) } else { none }
    }
    if k == masm_x64.RelocKind.Abs64Cluster {
        return if a < self.st.cluster_tables.Len() { some(self.st.cluster_tables[a]) } else { none }
    }
    if k == masm_x64.RelocKind.CodeRel32 {
        return InstCalleeEntry(table, r)
    }
    return some(u64(r.arg))
}
// A `CodeRel32` site's target: entry `aux`, a byte offset, of the published code object `arg`. Same-batch
// targets need a dependency check that also discards callers of a refused item; those targets are refused here.
InstCalleeEntry(table: &trusted.CodeTable, r: masm_x64.Reloc): ?u64 {
    co := table.GetCodeObject(r.arg) else {
        return none
    }
    if co.CodeIndex() != r.arg {
        return none
    }
    return some(co.EntryAddr() +% u64(r.aux))
}

// Marks item `k` failed with `why`, gives its granules back, and records it in its object's result; a failed
// `SharedStubs` copy leaves its region, so no object targets it.
ClusterCode.FailItem(mut self, k: int, why: layout.CompileErrorKind) {
    it := self.st.batch.items[k]
    if !it.failed.IsNone() {
        return
    }
    self.st.batch.items[k].failed = some(why)
    self.st.chunks.slots[it.slot].Mark(it.g0, it.gn, false)
    if it.obj >= 0 {
        self.st.batch.placed[it.obj].failed = some(why)
        self.st.batch.placed[it.obj].start = 0
        self.st.batch.placed[it.obj].code_index = InstallNoIndex
        return
    }
    s := mut self.st.stubs
    for c in 0..s.n {
        if s.start[c] == it.start {
            s.n -= 1
            s.region[c] = s.region[s.n]
            s.start[c] = s.start[s.n]
            return
        }
    }
}

// Scratch order: by reserved index and input position in Prepare, then by chunk slot and granule in OrderWrites.
struct InstOrder {
    item: int
    primary: int
    secondary: int
}

InstOrderBefore(a: &InstOrder, b: &InstOrder): bool {
    return a.primary < b.primary || (a.primary == b.primary && a.secondary < b.secondary)
}

// Keep the placement order for records and table allocation. Write chunks with pending SharedStubs first, so a
// refused copy also refuses dependents in earlier chunks revisited by first fit after a fresh-page retry.
ClusterCode.OrderWrites(mut self, fresh: bool): int {
    b := mut self.st.batch
    var stub_slots: [16]int = [0; 16]
    var copies := 0
    if fresh && self.st.stubs.granules != 0 {
        for it in b.items.Items() {
            if it.obj < 0 && it.failed.IsNone() {
                stub_slots[copies] = it.slot
                copies += 1
            }
        }
    }
    var n := 0
    for k in 0..b.items.Len() {
        it := b.items[k]
        if !it.failed.IsNone() {
            continue
        }
        var key := it.slot
        for s in stub_slots[0..copies] {
            if s == it.slot {
                key -= self.st.chunks.n
                break
            }
        }
        b.order[n] = InstOrder(item: k, primary: key, secondary: it.g0)
        n += 1
    }
    (mut b.order.ItemsMut()[0..n]).Sort(InstOrderBefore)
    return n
}

// Pass 3: stages and relocates one run per chunk in fresh mode, or one per contiguous range in synthetic mode.
ClusterCode.WriteAll(mut self, g: mut vm.CodeSpaceGuard, objs: []InstallObject, writes: int) {
    fresh := g.FreshPages()
    var run := InstRun(slot: -1, g0: 0, g_end: 0, first: 0)
    for pos in 0..writes {
        k := self.st.batch.order[pos].item
        it := self.st.batch.items[k]
        if run.slot >= 0 && (it.slot != run.slot || (!fresh && it.g0 != run.g_end)) {
            self.Flush(g, &run, pos)
            run.slot = -1
        }
        if it.obj >= 0 && self.st.stubs.granules > 0 && self.st.stubs.CopyIn(self.st.chunks.slots[it.slot].region) == 0 {
            self.FailItem(k, layout.CompileErrorKind.Internal)
            continue
        }
        if run.slot < 0 {
            run = InstRun(slot: it.slot, g0: it.g0, g_end: it.g0, first: pos)
        }
        // A fresh batch uses one window per chunk. Fill holes left by refused items in that window.
        if run.g_end < it.g0 {
            gap := (run.g_end - run.g0) * InstGranuleBytes
            next := (it.g0 - run.g0) * InstGranuleBytes
            (mut self.st.batch.staging[gap..next]).Fill(InstPad)
        }
        if self.Stage(k, run.g0, objs, InstallNoIndex) {
            run.g_end = it.g0 + it.gn
        } else {
            self.FailItem(k, layout.CompileErrorKind.Internal)
            if run.g_end == run.g0 {
                run.slot = -1
            }
        }
    }
    if run.slot >= 0 {
        self.Flush(g, &run, writes)
    }
}

// A range being built: its chunk slot, its granules [g0, g_end), and its first item.
struct InstRun {
    slot: int
    g0: int
    g_end: int
    first: int
}

// Copies item `k` into the staging buffer at its place in the range starting at granule `g0`, padding its lead and
// tail granules with int3, and relocates it there against its own address (one pass over its sites). False when the
// relocation refuses (an Imm32 value too wide).
ClusterCode.Stage(mut self, k: int, g0: int, objs: []InstallObject, prepared: u32): bool {
    it := self.st.batch.items[k]
    lo := (it.g0 - g0) * InstGranuleBytes
    at := lo + it.lead * InstGranuleBytes
    end := lo + it.gn * InstGranuleBytes
    code := if it.obj < 0 { self.st.stubs.code.Items() } else { objs[it.obj].code }
    relocs := if it.obj < 0 { self.st.stubs.relocs.Items() } else { objs[it.obj].relocs }
    reach := masm_x64.Reach(chunk: InstChunkBase(&self.st.chunks.slots[it.slot]), chunk_len: Trunc[u64](vm.CodeChunkBytes), far: self.far_chunks)
    st := mut self.st.batch
    (mut st.staging[lo..at]).Fill(InstPad)
    (mut st.staging[at..at + code.Len()]).CopyFrom(code)
    (mut st.staging[at + code.Len()..end]).Fill(InstPad)
    masm_x64.Relocate(mut st.staging[at..at + code.Len()], it.start, relocs, st.targets[it.t0..it.t0 + relocs.Len()], &reach) else {
        return false
    }
    if r := it.reservation {
        return InstGlintIndexMatches(st.staging[at..at + code.Len()], relocs, r.Index())
    }
    return prepared == InstallNoIndex || InstGlintIndexMatches(st.staging[at..at + code.Len()], relocs, prepared)
}

// Writes one run. Its positions index the write order, and a refusal fails every item in the run.
ClusterCode.Flush(mut self, g: mut vm.CodeSpaceGuard, run: &InstRun, stop: int) {
    if run.g_end == run.g0 {
        return
    }
    if c := self.st.chunks.slots[run.slot].chunk {
        n := (run.g_end - run.g0) * InstGranuleBytes
        g.Write(c, run.g0 * InstGranuleBytes, self.st.batch.staging[0..n]) else {
            for pos in run.first..stop {
                k := self.st.batch.order[pos].item
                self.FailItem(k, layout.CompileErrorKind.Internal)
            }
            return
        }
        for pos in run.first..stop {
            it := self.st.batch.items[self.st.batch.order[pos].item]
            if it.failed.IsNone() && it.obj >= 0 {
                self.st.batch.placed[it.obj].start = it.start
            }
        }
    }
}
