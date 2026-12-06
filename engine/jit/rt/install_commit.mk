// Why: Installing code batches and prepared Glint objects requires atomic entry-table writes, sorted CodeMap publication, and full rollback on failure.
// What: PreparedGlintInstall, PlacePreparedGlint, and ClusterCode batch commit, publish, and rollback helpers.
// How: Writes code-object entries under the code table borrow without holding the code-space lock, publishes sorted CodeMap snapshots under lock order, and unmerges entries on failure.

import layout
import oct_heap.trusted
import oct_platform.vm

/// A staged single-object Glint install. The cluster batch, process installer, and issuing table's reservation
/// stay borrowed until commit or cancellation. This does not confer native entry authority.
export linear view struct PreparedGlintInstall {
    cluster: mut ClusterCode
    installer: &CodeInstaller
    placement: trusted.PreparedGlintPlacement
    fn_index: u32
}

/// Writes one reserved Glint object into fresh pages. New SharedStubs copies are not part of this staged
/// transaction. The caller supplies the table belonging to this cluster id. If placement refuses, the
/// reservation stays pending with the caller. Other loans may cancel it before commit, which then refuses.
export ClusterCode.PlacePreparedGlint(mut self, inst: &CodeInstaller, table: &trusted.CodeTable,
    r: &trusted.PreparedCodeObjectReservation, function: u32, obj: InstallObject): layout.CompileError!PreparedGlintInstall from self, inst, r {
    if self.st.batch.open || self.st.stubs.granules != 0 || !table.CanPlacePreparedGlint(r, function) {
        fail layout.CompileError.Internal()
    }
    objs := [obj]
    empty: [0]trusted.CodeObjectReservation = []
    self.Prepare(table, objs[..], empty[..], r.Index()) else { fail layout.CompileError.Internal() }
    var g := inst.space.Lock()
    defer g.Unlock()
    if !g.FreshPages() {
        fail layout.CompileError.Internal()
    }
    try self.LayoutBatch(inst, mut g, table, objs[..], empty[..])
    p := try self.WritePreparedGlint(mut g, objs[..], r, function)
    self.st.batch.open = true
    return PreparedGlintInstall(cluster: mut *self, installer: inst, placement: p, fn_index: function)
}

/// Discards the placement and cancels its pending index. Fresh pages stay sealed and are not reused.
export PreparedGlintInstall.Cancel(self) {
    PreparedGlintInstall(cluster: cc, installer: _, placement, fn_index: _) := self
    cc.DiscardPreparedGlint(layout.CompileErrorKind.Internal)
    placement.Cancel()
}

/// The sealed placement, not yet visible in the table or map.
export PreparedGlintInstall.Placed(&self): InstallPlaced {
    return self.cluster.st.batch.placed[0]
}

/// Publishes one exact placed object, the map, and then the function's new selector. On refusal the prior map and
/// function stay readable and the pending index and placement are discarded, without reopening any page.
/// Returns the reason for refusal or none on success. Either outcome consumes the placement.
export PreparedGlintInstall.Commit(self): ?layout.CompileErrorKind {
    PreparedGlintInstall(cluster: cc, installer, placement, fn_index) := self
    records := cc.st.records.Len()
    cc.CommitPreparedGlint(installer, &placement) else err {
        if cc.st.records.Len() > records {
            _ = cc.st.records.Pop()
        }
        cc.DiscardPreparedGlint(err.kind)
        placement.Cancel()
        return some(err.kind)
    }
    placement.Done()
    cc.st.batch.open = false
    if cc.st.records.Len() > records {
        rec := cc.st.records[cc.st.records.Len() - 1]
        EtwEmitWithDefaultName(
            installer.etw_sink,
            installer.etw_ctx,
            EtwMethodEventKind.Load,
            rec.Start(),
            rec.length,
            rec.code_index,
            fn_index,
            rec.kind,
            true,
        )
    }
    return none
}

ClusterCode.DiscardPreparedGlint(mut self, why: layout.CompileErrorKind) {
    self.st.batch.open = false
    for i in 0..self.st.batch.items.Len() {
        self.FailItem(i, why)
    }
}

ClusterCode.CommitPreparedGlint(mut self, inst: &CodeInstaller, p: &trusted.PreparedGlintPlacement): layout.CompileError!void {
    (chunk, range: item) := p.Location()
    rec := CodeObjectRecord(kind: trusted.CodeKindGlintFn, code_index: item.code_index, chunk: chunk,
        offset: Trunc[u32](item.start - chunk.Base()), length: Trunc[u32](item.end - item.start), entry_return: 0)
    self.st.records.Push(self.a, rec) else { fail layout.CompileError.Internal() }

    w := p.Lock() else { fail layout.CompileError.Internal() }
    defer w.Unlock()
    var map := inst.map.Lock()
    defer map.Unlock()
    t := map.Mut()
    if !t.Ensure(1) {
        fail layout.CompileError.CodeSpace()
    }
    add := [item]
    t.Merge(add[..])
    onerr t.Unmerge(add[..])
    snap := vm.CodeMapSnapshot.Of(t.All()) else { fail layout.CompileError.Internal() }
    var g := inst.space.Lock()
    defer g.Unlock()
    w.CommitFresh(mut g, &snap) else err { fail InstSpaceError(err) }
}

// Commits the batch written by `Place`: each placed object's
// code-object entry and record, then the code map's publication with the batch's ranges. Every byte was written and
// resealed by `Place`, so no code byte is written after an entry is published.

// The commit's two steps. The entries are written with no code-space lock held, since the cluster's code lock (rank 1,
// the code table's) is never taken under it.
ClusterCode.CommitBatch(mut self, inst: &CodeInstaller, table: mut trusted.CodeTable): layout.CompileError!void {
    if !self.st.batch.open {
        fail layout.CompileError.Internal()
    }
    g := inst.space.Lock()
    owns := self.OwnsChunks(&g)
    var held := false
    g.CheckWritable() else { held = true }
    g.Unlock()
    if !owns {
        fail layout.CompileError.Internal()
    }
    self.st.batch.open = false
    first_record := self.st.records.Len()
    if held {
        self.RollbackBatch(table, first_record, layout.CompileErrorKind.Internal)
        self.st.batch.fn_index = none
        fail layout.CompileError.Internal()
    }
    self.PublishBatch(inst, table) else err {
        self.RollbackBatch(table, first_record, err.kind)
        self.st.batch.fn_index = none
        fail err
    }
    has_fn := self.st.batch.fn_index.IsSome()
    fn_idx := self.st.batch.fn_index else { u32(0) }
    self.st.batch.fn_index = none
    for it in self.st.batch.items.Items() {
        if !it.failed.IsNone() {
            continue
        }
        use_fn := has_fn && (it.kind == trusted.CodeKindGlintFn || it.kind == trusted.CodeKindHeliosFn || it.kind == trusted.CodeKindHeliosOsr)
        EtwEmitWithDefaultName(
            inst.etw_sink,
            inst.etw_ctx,
            EtwMethodEventKind.Load,
            it.start,
            Trunc[u32](it.length),
            it.code_index,
            fn_idx,
            it.kind,
            use_fn,
        )
    }
}

ClusterCode.PublishBatch(mut self, inst: &CodeInstaller, table: mut trusted.CodeTable): layout.CompileError!void {
    try self.WriteEntries(table)
    try self.BatchRanges()
    try inst.PublishRanges(self.st.batch.ranges.Items())
}

// The map is unchanged on publication failure. Remove the unpublished entries and records before returning their
// granules. The table's allocator does not reuse indexes before the code-GC epoch.
ClusterCode.RollbackBatch(mut self, table: mut trusted.CodeTable, first_record: int, why: layout.CompileErrorKind) {
    for k in 0..self.st.batch.items.Len() {
        it := self.st.batch.items[k]
        if it.code_index != InstallNoIndex {
            _ = table.FreeEntry(it.code_index)
        }
        self.FailItem(k, why)
    }
    for self.st.records.Len() > first_record {
        _ = self.st.records.Pop()
    }
}

// Writes each placed item's code-object entry and keeps its record. Synthetic objects allocate an index here.
ClusterCode.WriteEntries(mut self, table: mut trusted.CodeTable): layout.CompileError!void {
    for it in self.st.batch.items.Items() {
        if r := it.reservation {
            if it.failed.IsNone() && !table.HasCodeObjectReservation(r, it.kind) {
                fail layout.CompileError.Internal()
            }
        }
    }
    for k in 0..self.st.batch.items.Len() {
        it := self.st.batch.items[k]
        if !it.failed.IsNone() {
            continue
        }
        idx := if r := it.reservation {
            if !table.PublishReservedCodeObject(r, it.start) {
                fail layout.CompileError.Internal()
            }
            r.Index()
        } else {
            table.AllocCodeObject(it.kind, it.start) else {
                fail layout.CompileError.Internal()
            }
        }
        self.st.batch.items[k].code_index = idx
        if it.obj >= 0 {
            self.st.batch.placed[it.obj].code_index = idx
        }
        if c := self.st.chunks.slots[it.slot].chunk {
            rec := CodeObjectRecord(
                kind: it.kind,
                code_index: idx,
                chunk: c,
                offset: Trunc[u32](it.start -% c.Base()),
                length: Trunc[u32](it.length),
                entry_return: 0,
            )
            self.st.records.Push(self.a, rec) else {
                fail layout.CompileError.Internal()
            }
        }
    }
}

// The committed items' ranges, sorted by address, which can differ from the chunk handout order.
ClusterCode.BatchRanges(mut self): layout.CompileError!void {
    b := mut self.st.batch
    b.ranges.Clear()
    for it in b.items.Items() {
        if !it.failed.IsNone() {
            continue
        }
        r := vm.CodeRange(start: it.start, end: it.start +% Trunc[u64](it.length), code_index: it.code_index, cluster_id: self.cluster_id)
        // Unreachable failure: `Prepare` reserved a range per item.
        b.ranges.Push(self.a, r) else {
            fail layout.CompileError.Internal()
        }
    }
    b.ranges.ItemsMut().Sort(InstRangeBefore)
}

InstRangeBefore(a: &vm.CodeRange, b: &vm.CodeRange): bool {
    return a.start < b.start
}

// Merges a batch's ranges, sorted by start, into the code map's range table and publishes the table: under
// the code map's range lock, then the process code-space lock for `Publish`. A batch that adds nothing publishes
// nothing. Snapshot reclamation waits for code GC; the bounded snapshot ring refuses a publication it cannot hold.
CodeInstaller.PublishRanges(&self, add: []vm.CodeRange): layout.CompileError!void {
    if add.Len() == 0 {
        return
    }
    var m := self.map.Lock()
    defer m.Unlock()
    t := m.Mut()
    if !t.Ensure(add.Len()) {
        fail layout.CompileError.CodeSpace()
    }
    t.Merge(add)
    self.PublishSnapshot(t.All()) else err {
        t.Unmerge(add)
        fail err
    }
}

CodeInstaller.PublishSnapshot(&self, ranges: []vm.CodeRange): layout.CompileError!void {
    snap := vm.CodeMapSnapshot.Of(ranges) else {
        fail layout.CompileError.Internal()
    }
    var g := self.space.Lock()
    defer g.Unlock()
    _ = g.Publish(&snap) else err {
        fail InstSpaceError(err)
    }
}
