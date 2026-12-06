// Why: Live Helios Validate shims need to resolve and lock the active native activation's code record and sealed artifact without scanning all installed code.
// What: HeliosSealedFold, HeliosValidateLink, SealHeliosValidateFold, and ClusterCode.LockHeliosValidateLink.
// How: Walks the exit record in Env to verify the native marker, code index, and entry-route PC against retained write receipts under the cluster code lock.

import helios_x64
import layout
import oct_exec.runtime
import oct_heap.stack
import oct_heap.trusted
import oct_object.protector
import oct_platform.vm
import std.raw

// The receipt covers the artifact's instruction bytes, padding and blinded pool.
view struct HeliosSealedFold {
    artifact: &helios_x64.HeliosRelocatedFold
    space: &vm.CodeSpace
    write: vm.FreshCodeWrite
}

// Seal the exact relocated storage, optionally with unwind data in the same write window.
// This creates no installed selector, PC range or OS registration.
SealHeliosValidateFold(artifact: &helios_x64.HeliosRelocatedFold, space: &vm.CodeSpace, chunk: vm.Chunk,
    offset: int, staging: []u8, lead: int): vm.CodeSpaceError!HeliosSealedFold from artifact, space {
    storage := artifact.Storage()
    if offset < 0 || offset > vm.CodeChunkBytes - staging.Len() || lead < 0 || lead > staging.Len() - storage.Len() ||
        chunk.Base() +% Trunc[u64](offset + lead) != artifact.Base() {
        fail vm.RangeError
    }
    fold := artifact.Artifact().Fold()
    pc := fold.Native().validate_return
    if pc <= 0 || pc >= artifact.Bytes().Len() {
        fail vm.RangeError
    }
    maps := stack.StackMaps.Of(fold.MapWords())
    map := maps.Lookup(Trunc[u32](pc)) else { fail vm.RangeError }
    if map.Len() != 1 {
        fail vm.RangeError
    }
    slot := map.Slot(0)
    if !slot.tagged || slot.rbp_offset != i64(layout.HeliosClosure) {
        fail vm.RangeError
    }
    for i in 0..storage.Len() {
        if staging[lead + i] != storage[i] {
            fail vm.RangeError
        }
    }
    var g := space.Lock()
    defer g.Unlock()
    write := try g.WriteFreshCode(chunk, offset, staging, lead, storage.Len())
    return HeliosSealedFold(artifact: artifact, space: space, write: write)
}

// The live owner must retain the exact relocated artifact associated with its protected publication.
// This lookup only lends the issuing code lock. The owner still supplies its dependency and NoDebug state.
linear view struct HeliosValidateLink {
    owner: &ClusterCode
    sealed: &HeliosSealedFold
    code: trusted.InstalledHeliosGuard
}

HeliosValidateLink.Unlock(self) {
    HeliosValidateLink(owner: _, sealed: _, code) := self
    code.Unlock()
}

// Resolve the current direct Win64 activation from the live Env's exit record.
// The protected publication owner supplies the sealed artifact retained through publication.
ClusterCode.LockHeliosValidateLink(&self, sealed: &HeliosSealedFold, env: &runtime.Env, cx_addr: uint,
    object_pos: int, route_pos: int):
    ?HeliosValidateLink from self, sealed, env {
    c := &*env.s.agent_cx
    current := &*env.realm
    if self.cluster_id != env.s.c.ClusterId() || c.agent_id == 0 || !env.pk.Pairs(c) ||
        cx_addr != raw.Addr(raw.Of(c)) || c.agent_id != current.AgentId() || !runtime.RealmMatches(c, current) {
        return none
    }
    artifact := sealed.artifact
    fold := artifact.Artifact().Fold()
    base := artifact.Base()
    instruction_end := base +% Trunc[u64](artifact.Bytes().Len())
    storage_end := base +% Trunc[u64](artifact.Storage().Len())
    index := fold.Reservation().Index()
    native := fold.Native()
    if u64(c.exit_pc) != base +% Trunc[u64](native.validate_return) {
        return none
    }
    record := self.RetainedCodeRecord(object_pos, trusted.CodeKindHeliosFn, index, base, instruction_end) else { return none }
    if !sealed.write.MatchesExtent(record.chunk, base, storage_end) {
        return none
    }
    table := &*env.code
    guard := table.LockInstalledHelios(fold.Reservation(), fold.FunctionIndex(), fold.Image(), record.Start()) else { return none }
    if !self.MatchesHeliosValidateFrame(env, record, fold.FunctionIndex(), Trunc[u64](native.frame.stack_bytes), route_pos) {
        guard.Unlock()
        return none
    }
    return some(HeliosValidateLink(owner: self, sealed: sealed, code: guard))
}

// The publication owner supplies the retained positions. Validate never scans a cluster's installed objects.
ClusterCode.RetainedCodeRecord(&self, pos: int, kind: u8, index: u32, start: u64, end: u64): ?&CodeObjectRecord from self {
    records := self.Records()
    if pos < 0 || pos >= records.Len() {
        return none
    }
    record := &records[pos]
    if record.code_index != index || record.kind != kind || record.Start() != start || record.End() != end {
        return none
    }
    return some(record)
}

ClusterCode.MatchesHeliosValidateFrame(&self, env: &runtime.Env, record: &CodeObjectRecord,
    function: u32, stack_bytes: u64, route_pos: int): bool {
    c := &*env.s.agent_cx
    index := record.code_index
    range := vm.CodeMapLookup(u64(c.exit_pc)) else { return false }
    if range.cluster_id != self.cluster_id || range.code_index != index ||
        range.start != record.Start() || range.end != record.End() {
        return false
    }
    // LockInstalledHelios proved this function index exact and its selector stable until unlock.
    entry := env.code.GetFunction(function) else { return false }
    frame := stack.ReadDirectWin64Exit(c, &*env.vs, u64(raw.Addr(raw.Of(env))), Cast[u64](SizeOf[runtime.Env]()),
        function, entry.Arity(), entry.Regs(), true) else { return false }
    expected := (u64(layout.FrameKindHelios) << layout.DescriptorKindShift) | u64(index)
    if frame.descriptor != expected || frame.bytes_below_rbp < stack_bytes + u64(layout.FrameWordBytes) ||
        !self.MatchesRetainedEntryRoute(&*env.code, frame.route_pc, route_pos) {
        return false
    }
    return (env.realm.ReadCommittedCodeDep(index) else { protector.DepInvalid }) == protector.DepUnvalidated
}

ClusterCode.MatchesRetainedEntryRoute(&self, table: &trusted.CodeTable, pc: u64, pos: int): bool {
    route := vm.CodeMapLookup(pc) else { return false }
    if route.cluster_id != self.cluster_id || route.code_index >= table.CommittedLen() {
        return false
    }
    retained := self.RetainedCodeRecord(pos, trusted.CodeKindEntryStub, route.code_index, route.start, route.end) else { return false }
    if !retained.MatchesEntryReturn(pc) {
        return false
    }
    entry := table.GetCodeObject(route.code_index) else { return false }
    return entry.Kind() == trusted.CodeKindEntryStub && entry.CodeIndex() == route.code_index && entry.EntryAddr() == route.start
}
