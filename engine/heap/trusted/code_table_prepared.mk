// Why: lock-free JIT dispatch and staged tier installation require atomic 16-byte prepared code slots, dependency guards, and first-install retirement protocols.
// What: PreparedCodeObjectReservation, PreparedHeliosDepSlot, PreparedHeliosDepGuard, InstalledHeliosGuard, PreparedGlintPlacement, PreparedGlintInstallGuard, PreparedFirstGlintWriter/Release, FirstGlintCode/Retirement, PreparedFirstHeliosWriter/Release, FirstHeliosCode/Retirement, and slot offset constants.
// How: packs selector kind, 28-bit index, and adapter-ready flag into an atomic u32 alongside immutable arity/regs and an atomic u64 payload, coordinating Glint and Helios publication and old-adapter retirement.

import oct_platform.vm
import std.atomic
import std.mem

// Prepared code-table backing. A and R are immutable after function creation. Payload becomes immutable
// when the selector publishes its adapter or code object. Those addresses survive until quiescence.
struct PreparedCodeSlot {
    selector: atomic.Atomic[u32]
    arity: atomic.Atomic[u16]
    regs: atomic.Atomic[u16]
    payload: atomic.Atomic[u64]
}

/// Byte offset of the aligned acquire/release selector in prepared tables.
export const OffCodeSelector: int = mem.OffsetOf[PreparedCodeSlot]("selector")

/// Byte offset of the immutable arity A.
export const OffCodeArity: int = mem.OffsetOf[PreparedCodeSlot]("arity")

/// Byte offset of the immutable register count R.
export const OffCodeRegs: int = mem.OffsetOf[PreparedCodeSlot]("regs")

/// Byte offset of the immutable address in published code objects and ready adapters.
export const OffCodePayload: int = mem.OffsetOf[PreparedCodeSlot]("payload")

/// In a Ray or native selector only, the payload holds an address when this bit is set.
/// In a compiled selector the same bit belongs to the 28-bit code-object index.
export const CodeAdapterReady: u32 = 0x8000_0000

/// A pending prepared code object. The table loan prevents an old reservation from matching a later table
/// that reuses its virtual address. The slot index is never handed out again before CT8.5.
export view struct PreparedCodeObjectReservation {
    issuer: &CodeTable
    index: u32
    kind: u8
}

/// The code-object index for a descriptor and its relocation records.
export PreparedCodeObjectReservation.Index(&self): u32 {
    return self.index
}

/// The code-object kind reserved by this token.
export PreparedCodeObjectReservation.Kind(&self): u8 {
    return self.kind
}

/// Reserves a private prepared slot without making a code object visible to readers.
export CodeTable.ReservePreparedCodeObject(&self, kind: u8): vm.Error!PreparedCodeObjectReservation from self {
    if !self.prepared || !IsCodeObjectKind(kind) {
        fail vm.RangeError
    }
    var w := self.LockPreparedWriter()
    defer w.Unlock()
    index := try w.ReserveSlot(kind)
    return PreparedCodeObjectReservation(issuer: self, index: index, kind: kind)
}

/// A pending Helios slot bound to one verified Ray function and image, with no code-table writer access.
export view struct PreparedHeliosDepSlot {
    reservation: PreparedCodeObjectReservation
    function: u32
    image: ImageRef
}

/// Reserves a pending Helios slot for the exact verified function under its issuing code lock.
export CodeTable.ReservePreparedHeliosDep(&self, function: u32, image: ImageRef): vm.Error!PreparedHeliosDepSlot from self {
    if !self.prepared {
        fail vm.RangeError
    }
    var w := self.LockPreparedWriter()
    defer w.Unlock()
    if !w.MatchesVerifiedRay(function, image) {
        fail vm.RangeError
    }
    index := try w.ReserveSlot(CodeKindHeliosFn)
    return PreparedHeliosDepSlot(
        reservation: PreparedCodeObjectReservation(issuer: self, index: index, kind: CodeKindHeliosFn),
        function: function,
        image: image,
    )
}

/// The narrow pending slot loan carried by the compiler artifact.
export PreparedHeliosDepSlot.Reservation(&self): &PreparedCodeObjectReservation from self {
    return &self.reservation
}

/// Rechecks a compiler artifact against the reservation's original issuer, without lending table access.
export PreparedCodeObjectReservation.MatchesPendingHeliosRay(&self, function: u32, image: ImageRef): bool {
    lock := self.issuer.LockPreparedHeliosDep(self, function, image) else { return false }
    lock.Unlock()
    return true
}

/// Lends the bound input from the original issuer only while the same reservation and verified image are current.
export PreparedHeliosDepSlot.ReadInput(&self): ?(function: u32, entry: CodeTableEntry, image: TrustedImage) from self {
    (entry, image) := self.reservation.issuer.PreparedHeliosRayInput(&self.reservation, self.function) else { return none }
    if image.Ref().Addr() != self.image.Addr() {
        return none
    }
    return some((function: self.function, entry: entry, image: image))
}

/// Snapshots the exact verified Ray input and pending Helios slot under their issuing table's lock.
/// The image bytes stay borrowed from this table after unlock. This gives no publication authority.
export CodeTable.PreparedHeliosRayInput(&self, r: &PreparedCodeObjectReservation, function: u32): ?(entry: CodeTableEntry, image: TrustedImage) from self {
    w := self.LockPreparedWriter()
    defer w.Unlock()
    if r.kind != CodeKindHeliosFn || w.PendingSlot(r).IsNone() || w.RaySlot(function).IsNone() {
        return none
    }
    entry := self.GetFunction(function) else { return none }
    image := self.fn_states.Verified(function) else { return none }
    return some((entry: entry, image: image))
}

/// The issuing code lock for an exact pending Helios function and its original verified Ray image.
/// This guard carries only dependency-write authority. It cannot publish or cancel code.
export linear view struct PreparedHeliosDepGuard {
    writer: PreparedCodeWriter
    index: u32
}

/// Acquires the issuer's code lock and returns it only if the Helios reservation, Ray function and verified
/// image all match under that lock. Callers must unlock before entering another code-table writer operation.
export CodeTable.LockPreparedHeliosDep(&self, r: &PreparedCodeObjectReservation, function: u32,
    image: ImageRef): ?PreparedHeliosDepGuard from self {
    w := self.LockPreparedWriter()
    if r.kind != CodeKindHeliosFn || w.PendingSlot(r).IsNone() || !w.MatchesVerifiedRay(function, image) {
        w.Unlock()
        return none
    }
    return some(PreparedHeliosDepGuard(writer: w, index: r.index))
}

/// Acquires the original issuing lock, rechecking the bound function, image and pending slot.
export PreparedHeliosDepSlot.Lock(mut self): ?PreparedHeliosDepGuard from self {
    return self.reservation.issuer.LockPreparedHeliosDep(&self.reservation, self.function, self.image)
}

/// The exact dependency index admitted by the owning code lock.
export PreparedHeliosDepGuard.Index(&self): u32 {
    return self.index
}

/// Releases the owning code lock without changing the pending slot.
export PreparedHeliosDepGuard.Unlock(self) {
    PreparedHeliosDepGuard(writer, index: _) := self
    writer.Unlock()
}

/// Holds the issuing code lock across a current installed Helios link check and its caller's dependency action.
export linear view struct InstalledHeliosGuard {
    writer: PreparedCodeWriter
    index: u32
}

/// Checks the original issuer, exact verified image, current O1 selector and prepared object under one code lock.
/// `start` must come from the retained installer's record, checked against the CT1.4 exit and process code map.
export CodeTable.LockInstalledHelios(&self, r: &PreparedCodeObjectReservation, function: u32,
    image: ImageRef, start: u64): ?InstalledHeliosGuard from self {
    if !self.prepared || r.kind != CodeKindHeliosFn || start == 0 || r.issuer.table.EntryAddr(0) != self.table.EntryAddr(0) {
        return none
    }
    w := self.LockPreparedWriter()
    if !w.MatchesInstalledHelios(r.index, function, image, start) {
        w.Unlock()
        return none
    }
    return some(InstalledHeliosGuard(writer: w, index: r.index))
}

PreparedCodeWriter.MatchesInstalledHelios(&self, index: u32, function: u32, image: ImageRef, start: u64): bool {
    if index >= self.guard.Ref().next_index || function >= self.guard.Ref().next_index {
        return false
    }
    fn_slot := self.code.ExactPreparedSlot(function) else { return false }
    if fn_slot.LoadSelectorLocked() != CodeSelector(CodeKindFnHeliosO1, index) {
        return false
    }
    slot := self.code.ExactPreparedSlot(index) else { return false }
    object := slot.ObjectEntry(slot.LoadSelectorLocked(), index) else { return false }
    state := self.code.fn_states.Get(function) else { return false }
    return object.Kind() == CodeKindHeliosFn && object.EntryAddr() == start && state.IsVerified() && state.Image().Addr() == image.Addr()
}

/// The dependency index of the exact current installed object.
export InstalledHeliosGuard.Index(&self): u32 {
    return self.index
}

/// Releases the table's code lock once the dependency action is complete.
export InstalledHeliosGuard.Unlock(self) {
    InstalledHeliosGuard(writer, index: _) := self
    writer.Unlock()
}

/// Cancels a still-pending prepared reservation from this table.
export CodeTable.CancelPreparedCodeObjectReservation(&self, r: &PreparedCodeObjectReservation): bool {
    var w := self.LockPreparedWriter()
    defer w.Unlock()
    slot := w.PendingSlot(r) else {
        return false
    }
    slot.StoreSelector(0)
    return true
}

PreparedSlot(table: &vm.TrustedTable[CodeTableEntry], addr: u64): &PreparedCodeSlot from table {
    return RawRef[vm.TrustedTable[CodeTableEntry], PreparedCodeSlot](table, addr)
}

CodeTable.PreparedSlot(&self, index: u32): &PreparedCodeSlot from self {
    return PreparedSlot(&self.table, self.table.EntryAddr(index))
}

CodeTable.ExactPreparedSlot(&self, index: u32): ?&PreparedCodeSlot from self {
    addr := self.table.ExactEntryAddr(index) else {
        return none
    }
    return some(PreparedSlot(&self.table, addr))
}

PreparedCodeSlot.LoadSelector(&self): u32 {
    // acquire; pairs with the release in StoreSelector, which publishes the immutable fields.
    return self.selector.Load(atomic.Acquire)
}

PreparedCodeSlot.LoadSelectorLocked(&self): u32 {
    // relaxed; the code guard orders all writer decisions.
    return self.selector.Load(atomic.Relaxed)
}

PreparedCodeSlot.StoreSelector(&self, selector: u32) {
    // release; pairs with the acquire in LoadSelector, so the reader sees the published fields.
    self.selector.Store(selector, atomic.Release)
}

SelectorKind(selector: u32): u8 {
    return Trunc[u8](selector & Trunc[u32](CodeKindMask))
}

CodeSelector(kind: u8, index: u32): u32 {
    return u32(kind) | (index << 4)
}

IsAdapterKind(kind: u8): bool {
    return kind == CodeKindRay || kind == CodeKindNative
}

PreparedTierObjectKind(kind: u8): u8 {
    return match kind {
        CodeKindFnGlint { CodeKindGlintFn }
        CodeKindFnHeliosO1 { CodeKindHeliosFn }
        CodeKindFnHeliosO2 { CodeKindHeliosFn }
        CodeKindFnWasm { CodeKindWasmFn }
        _ { CodeKindFree }
    }
}

PreparedCodeSlot.InitFunction(&self, kind: u8, addr: u64, arity: u16, regs: u16) {
    // relaxed; StoreSelector publishes the immutable arity.
    self.arity.Store(arity, atomic.Relaxed)
    // relaxed; StoreSelector publishes the immutable register count.
    self.regs.Store(regs, atomic.Relaxed)
    if addr == 0 {
        self.StoreSelector(u32(kind))
    } else {
        self.PublishPayload(u32(kind) | CodeAdapterReady, addr)
    }
}

PreparedCodeSlot.PublishPayload(&self, selector: u32, addr: u64) {
    // relaxed; readers access the immutable payload only after acquiring the ready selector.
    self.payload.Store(addr, atomic.Relaxed)
    self.StoreSelector(selector)
}

PreparedCodeSlot.ObjectEntry(&self, selector: u32, index: u32): ?CodeTableEntry {
    kind := SelectorKind(selector)
    if !IsCodeObjectKind(kind) || selector >> 4 != index {
        return none
    }
    // relaxed; the caller acquired the selector before reading this immutable payload.
    addr := self.payload.Load(atomic.Relaxed)
    return some(MakeCodeObjectEntry(kind, index, addr))
}

CodeTable.ReadPreparedCodeObject(&self, index: u32): ?CodeTableEntry {
    slot := self.ExactPreparedSlot(index) else {
        return none
    }
    return slot.ObjectEntry(slot.LoadSelector(), index)
}

CodeTable.ReadPreparedEntry(&self, index: u32): CodeTableEntry {
    slot := self.PreparedSlot(index)
    // Keep this selector for the whole lookup. A later retier cannot affect this call's target.
    selector := slot.LoadSelector()
    kind := SelectorKind(selector)
    if IsCodeObjectKind(kind) {
        return slot.ObjectEntry(selector, index) else { return FreeCodeEntry }
    }
    if !IsFunctionCodeKind(kind) {
        return FreeCodeEntry
    }
    // relaxed; the selector publishes the function's immutable arity.
    arity := slot.arity.Load(atomic.Relaxed)
    // relaxed; the selector publishes the function's immutable register count.
    regs := slot.regs.Load(atomic.Relaxed)
    if IsAdapterKind(kind) {
        // relaxed; the readiness acquired from the selector publishes the immutable adapter address.
        addr := if (selector & CodeAdapterReady) != 0 { slot.payload.Load(atomic.Relaxed) } else { 0 }
        return MakeFunctionEntry(kind, addr, 0, arity, regs)
    }
    code_index := selector >> 4
    object := self.ReadPreparedCodeObject(code_index) else {
        return FreeCodeEntry
    }
    if object.Kind() != PreparedTierObjectKind(kind) {
        return FreeCodeEntry
    }
    return MakeFunctionEntry(kind, object.EntryAddr(), code_index, arity, regs)
}

PreparedAdapterAddr(st: &CodeLockState, kind: u8): u64 {
    if !st.adapters_patched {
        return 0
    }
    return if kind == CodeKindRay { st.enter_ray_addr } else { st.enter_native_addr }
}

// Keep the table and its own guard together, including during future map/native composition.
linear view struct PreparedCodeWriter {
    code: &CodeTable
    // lock cluster's code lock
    guard: atomic.SpinGuard[CodeLockState]
}

CodeTable.LockPreparedWriter(&self): PreparedCodeWriter from self {
    return PreparedCodeWriter(code: self, guard: self.code_lock.Lock())
}

PreparedCodeWriter.Unlock(self) {
    PreparedCodeWriter(code: _, guard: g) := self
    g.Unlock()
}

PreparedCodeWriter.ReserveSlot(mut self, kind: u8): vm.Error!u32 {
    index := try AllocCodeSlotLocked(&self.code.table, self.guard.Mut(), none, 0)
    self.code.PreparedSlot(index).StoreSelector(CodeSelector(CodeKindFree, u32(kind)))
    return index
}

PreparedCodeWriter.MatchesVerifiedRay(&self, function: u32, image: ImageRef): bool {
    if self.RaySlot(function).IsNone() {
        return false
    }
    state := self.code.fn_states.Get(function) else { return false }
    return state.IsVerified() && state.Image().Addr() == image.Addr()
}

PreparedCodeWriter.PendingSlot(&self, r: &PreparedCodeObjectReservation): ?&PreparedCodeSlot from self {
    if !self.code.prepared || r.issuer.table.EntryAddr(0) != self.code.table.EntryAddr(0) ||
        r.index >= self.guard.Ref().next_index || !IsCodeObjectKind(r.kind) {
        return none
    }
    slot := self.code.ExactPreparedSlot(r.index) else {
        return none
    }
    if slot.LoadSelectorLocked() != CodeSelector(CodeKindFree, u32(r.kind)) {
        return none
    }
    return some(slot)
}

/// One exact fresh code extent, bound to its issuing table, reservation, function and cluster.
export linear view struct PreparedGlintPlacement {
    reservation: &PreparedCodeObjectReservation
    function: u32
    cluster_id: u32
    write: vm.FreshCodeWrite
}

/// Checks the exact reservation and Ray function under their own table's lock before placement. Commit rechecks.
export CodeTable.CanPlacePreparedGlint(&self, r: &PreparedCodeObjectReservation, function: u32): bool {
    w := self.LockPreparedWriter()
    defer w.Unlock()
    return r.kind == CodeKindGlintFn && w.PendingSlot(r).IsSome() && w.RaySlot(function).IsSome()
}

/// Seals the installer's final relocated bytes and binds their exact object extent to the publication operands.
/// The installer must already have checked the artifact and reservation. This takes only the supplied space lock.
export PreparedCodeObjectReservation.SealGlint(&self, g: mut vm.CodeSpaceGuard, function: u32, cluster_id: u32,
    chunk: vm.Chunk, offset: int, code: []u8, lead: int, len: int): vm.CodeSpaceError!PreparedGlintPlacement from self {
    if self.kind != CodeKindGlintFn {
        fail vm.RangeError
    }
    write := try g.WriteFreshCode(chunk, offset, code, lead, len)
    return PreparedGlintPlacement(reservation: self, function: function, cluster_id: cluster_id, write: write)
}

/// The exact chunk and range for the installer's record and canonical map.
export PreparedGlintPlacement.Location(&self): (chunk: vm.Chunk, range: vm.CodeRange) {
    (chunk, start, end) := self.write.Extent()
    return (chunk: chunk, range: vm.CodeRange(start: start, end: end, code_index: self.reservation.Index(), cluster_id: self.cluster_id))
}

/// Cancels this placement's index if still pending. Its successfully written pages remain sealed.
export PreparedGlintPlacement.Cancel(self) {
    PreparedGlintPlacement(reservation, function: _, cluster_id: _, write: _) := self
    _ = reservation.issuer.CancelPreparedCodeObjectReservation(reservation)
}

/// Ends the placement after successful publication.
export PreparedGlintPlacement.Done(self) {
    PreparedGlintPlacement(reservation: _, function: _, cluster_id: _, write: _) := self
}

/// The owning table's code lock for one sealed placement. Take it before the range and process guards.
export linear view struct PreparedGlintInstallGuard {
    writer: PreparedCodeWriter
    placement: &PreparedGlintPlacement
}

/// Locks and revalidates the placement's own reservation and function, with no change to either.
export PreparedGlintPlacement.Lock(&self): ?PreparedGlintInstallGuard from self {
    w := self.reservation.issuer.LockPreparedWriter()
    if w.PendingSlot(self.reservation).IsNone() || w.RaySlot(self.function).IsNone() {
        w.Unlock()
        return none
    }
    return some(PreparedGlintInstallGuard(writer: w, placement: self))
}

PreparedCodeWriter.RaySlot(&self, function: u32): ?&PreparedCodeSlot from self {
    if function >= self.guard.Ref().next_index {
        return none
    }
    slot := self.code.ExactPreparedSlot(function) else { return none }
    return if SelectorKind(slot.LoadSelectorLocked()) == CodeKindRay { some(slot) } else { none }
}

/// Releases the owning code lock after inner guards are gone. Does not cancel the pending reservation.
export PreparedGlintInstallGuard.Unlock(self) {
    PreparedGlintInstallGuard(writer, placement: _) := self
    writer.Unlock()
}

/// Publishes the sealed Glint object, copied map, then function selector. The supplied guard must own
/// the fresh write and the map must name its exact range and owner. All refusals precede every release store.
/// The JIT installer owns the range lock and supplies the canonical snapshot with only this range added.
/// This does not authorize native entry.
export PreparedGlintInstallGuard.CommitFresh(&self, g: mut vm.CodeSpaceGuard, snap: &vm.CodeMapSnapshot): vm.CodeSpaceError!void {
    p := self.placement
    if !g.OwnsFreshWrite(&p.write) {
        fail vm.RangeError
    }
    (chunk: _, range: item) := p.Location()
    index := item.code_index
    mapped := snap.Lookup(item.start) else { fail vm.RangeError }
    if mapped.start != item.start || mapped.end != item.end || mapped.code_index != index || mapped.cluster_id != item.cluster_id {
        fail vm.RangeError
    }
    object := self.writer.PendingSlot(p.reservation) else { fail vm.RangeError }
    function := self.writer.RaySlot(p.function) else { fail vm.RangeError }
    map := try g.PrepareMap(snap)
    object.PublishPayload(CodeSelector(CodeKindGlintFn, index), item.start)
    _ = map.Finish()
    function.StoreSelector(CodeSelector(CodeKindFnGlint, index))
}

/// Owning table and its writer guard precede the JIT's range and process guards.
export linear view struct PreparedFirstGlintWriter {
    writer: PreparedCodeWriter
}

/// Locks the issuing table for the private three-object release.
export CodeTable.LockFirstGlint(&self): PreparedFirstGlintWriter from self {
    return PreparedFirstGlintWriter(writer: self.LockPreparedWriter())
}

/// Ends the code lock after the snapshot, process, and range locks are no longer held.
export PreparedFirstGlintWriter.Unlock(self) {
    PreparedFirstGlintWriter(writer) := self
    writer.Unlock()
}

/// Exact checked slots and an unpublished canonical snapshot. Neither is visible until Finish.
export linear view struct PreparedFirstGlintRelease {
    function: &PreparedCodeSlot
    ray: &PreparedCodeSlot
    entry: &PreparedCodeSlot
    glint: &PreparedCodeSlot
    published: FirstGlintCode
    map: vm.PreparedCodeMap
}

/// Sealed first-Glint publication. The child keeps the original table live through retirement.
export struct FirstGlintCode {
    table_base: u64
    function: u32
    ray_selector: u32
    image: ImageRef
    ranges: [3]vm.CodeRange
}

/// Prepare the exact ordered EnterRay, route-3 and identity release. The JIT owns the canonical range input
/// and must complete its fixed native registration before using Finish. This does not authorize native entry.
export PreparedFirstGlintWriter.PrepareFresh(&self, g: mut vm.CodeSpaceGuard, snap: &vm.CodeMapSnapshot,
    reservations: &[3]&PreparedCodeObjectReservation, writes: &[3]vm.FreshCodeWrite, function: u32,
    image: ImageRef, cluster_id: u32): vm.CodeSpaceError!PreparedFirstGlintRelease from self, g {
    w := &self.writer
    if !w.code.prepared || snap.Len() != 3 ||
        reservations[0].kind != CodeKindSharedStubs || reservations[1].kind != CodeKindEntryStub ||
        reservations[2].kind != CodeKindGlintFn {
        fail vm.RangeError
    }
    verified := w.code.States().Verified(function) else { fail vm.RangeError }
    if verified.Ref().Addr() != image.Addr() {
        fail vm.RangeError
    }
    target := w.RaySlot(function) else { fail vm.RangeError }
    ray := w.PendingSlot(reservations[0]) else { fail vm.RangeError }
    entry := w.PendingSlot(reservations[1]) else { fail vm.RangeError }
    glint := w.PendingSlot(reservations[2]) else { fail vm.RangeError }
    var ranges: [3]vm.CodeRange = [vm.CodeRange(start: 0, end: 0, code_index: 0, cluster_id: 0); 3]
    for i in 0..3 {
        if !g.OwnsFreshWrite(&writes[i]) {
            fail vm.RangeError
        }
        (chunk: _, start, end) := writes[i].Extent()
        index := reservations[i].Index()
        mapped := snap.Lookup(start) else { fail vm.RangeError }
        if mapped.start != start || mapped.end != end || mapped.code_index != index || mapped.cluster_id != cluster_id {
            fail vm.RangeError
        }
        ranges[i] = mapped
    }
    map := try g.PrepareMap(snap)
    published := FirstGlintCode(table_base: w.code.table.EntryAddr(0), function: function,
        ray_selector: target.LoadSelectorLocked(), image: image, ranges: ranges)
    return PreparedFirstGlintRelease(function: target, ray: ray, entry: entry, glint: glint, published: published, map: map)
}

/// Releases the unpublished snapshot without changing any selector or visible map.
export PreparedFirstGlintRelease.Cancel(self) {
    PreparedFirstGlintRelease(function: _, ray: _, entry: _, glint: _, published: _, map) := self
    map.Cancel()
}

/// Releases the three objects, canonical map and final selector in order, after native registration.
export PreparedFirstGlintRelease.Finish(self): FirstGlintCode {
    PreparedFirstGlintRelease(function, ray, entry, glint, published, map) := self
    ranges := published.ranges
    ray.PublishPayload(CodeSelector(CodeKindSharedStubs, ranges[0].code_index), ranges[0].start)
    entry.PublishPayload(CodeSelector(CodeKindEntryStub, ranges[1].code_index), ranges[1].start)
    glint.PublishPayload(CodeSelector(CodeKindGlintFn, ranges[2].code_index), ranges[2].start)
    _ = map.Finish()
    function.StoreSelector(CodeSelector(CodeKindFnGlint, ranges[2].code_index))
    return published
}

/// Confirms the same live table, verified image, and exact indexed function target.
export FirstGlintCode.Matches(&self, table: &CodeTable): bool {
    if !table.prepared || self.table_base != table.table.EntryAddr(0) {
        return false
    }
    verified := table.States().Verified(self.function) else { return false }
    entry := table.GetFunction(self.function) else { return false }
    target := self.ranges[2]
    return verified.Ref().Addr() == self.image.Addr() && entry.Kind() == CodeKindFnGlint &&
        entry.CodeIndex() == target.code_index && entry.EntryAddr() == target.start
}

/// Holds the code lock across dedicated native deregistration. Only the closed, quiescent child may start it.
export linear view struct FirstGlintRetirement {
    writer: PreparedCodeWriter
    indices: [3]u32
}

/// Checks all three object rows before restoring the original Ray selector. Refusal leaves the table intact.
export FirstGlintCode.BeginRetirement(&self, table: &CodeTable): ?FirstGlintRetirement from table {
    w := table.LockPreparedWriter()
    if !self.Matches(table) {
        w.Unlock()
        return none
    }
    function := table.ExactPreparedSlot(self.function) else {
        w.Unlock()
        return none
    }
    kinds := [CodeKindSharedStubs, CodeKindEntryStub, CodeKindGlintFn]
    var indices: [3]u32 = [0; 3]
    for i in 0..indices.Len() {
        r := self.ranges[i]
        entry := table.ReadPreparedCodeObject(r.code_index) else {
            w.Unlock()
            return none
        }
        if entry.Kind() != kinds[i] || entry.EntryAddr() != r.start {
            w.Unlock()
            return none
        }
        indices[i] = r.code_index
    }
    function.StoreSelector(self.ray_selector)
    return some(FirstGlintRetirement(writer: w, indices: indices))
}

/// After confirmed native deregistration, withdraw all three rows without reusing their indices.
export FirstGlintRetirement.Finish(self) {
    FirstGlintRetirement(writer, indices) := self
    for index in indices {
        writer.code.PreparedSlot(index).StoreSelector(0)
    }
    writer.Unlock()
}

/// Owning table and its writer guard precede the JIT's range and process guards.
export linear view struct PreparedFirstHeliosWriter {
    writer: PreparedCodeWriter
}

/// Locks the issuing table for the private three-object Helios release.
export CodeTable.LockFirstHelios(&self): PreparedFirstHeliosWriter from self {
    return PreparedFirstHeliosWriter(writer: self.LockPreparedWriter())
}

/// Ends the code lock after the snapshot, process, and range locks are no longer held.
export PreparedFirstHeliosWriter.Unlock(self) {
    PreparedFirstHeliosWriter(writer) := self
    writer.Unlock()
}

/// Exact checked slots and an unpublished canonical snapshot. Neither is visible until Finish.
export linear view struct PreparedFirstHeliosRelease {
    function: &PreparedCodeSlot
    ray: &PreparedCodeSlot
    entry: &PreparedCodeSlot
    helios: &PreparedCodeSlot
    published: FirstHeliosCode
    map: vm.PreparedCodeMap
}

/// Sealed first-Helios publication. The child keeps the original table live through retirement.
export struct FirstHeliosCode {
    table_base: u64
    function: u32
    ray_selector: u32
    image: ImageRef
    ranges: [3]vm.CodeRange
}

/// Prepare the exact ordered EnterRay, route-3 and blinded Helios fold release. The Helios code-map extent
/// must be a strict prefix of its sealed FreshCodeWrite, which also covers alignment padding and the blinded pool.
/// The JIT must complete its fixed native registration before using Finish. This does not authorize native entry.
export PreparedFirstHeliosWriter.PrepareFreshHelios(&self, g: mut vm.CodeSpaceGuard, snap: &vm.CodeMapSnapshot,
    reservations: &[3]&PreparedCodeObjectReservation, writes: &[3]vm.FreshCodeWrite, function: u32,
    image: ImageRef, cluster_id: u32): vm.CodeSpaceError!PreparedFirstHeliosRelease from self, g {
    w := &self.writer
    if !w.code.prepared || snap.Len() != 3 ||
        reservations[0].kind != CodeKindSharedStubs || reservations[1].kind != CodeKindEntryStub ||
        reservations[2].kind != CodeKindHeliosFn {
        fail vm.RangeError
    }
    verified := w.code.States().Verified(function) else { fail vm.RangeError }
    if verified.Ref().Addr() != image.Addr() {
        fail vm.RangeError
    }
    target := w.RaySlot(function) else { fail vm.RangeError }
    ray := w.PendingSlot(reservations[0]) else { fail vm.RangeError }
    entry := w.PendingSlot(reservations[1]) else { fail vm.RangeError }
    helios := w.PendingSlot(reservations[2]) else { fail vm.RangeError }
    var ranges: [3]vm.CodeRange = [vm.CodeRange(start: 0, end: 0, code_index: 0, cluster_id: 0); 3]
    for i in 0..3 {
        if !g.OwnsFreshWrite(&writes[i]) {
            fail vm.RangeError
        }
        (chunk: _, start, end) := writes[i].Extent()
        index := reservations[i].Index()
        mapped := snap.Lookup(start) else { fail vm.RangeError }
        extent_ok := if i == 2 {
            mapped.start == start && mapped.end > start && mapped.end < end &&
                snap.Lookup(mapped.end).IsNone() && snap.Lookup(end - 1).IsNone()
        } else {
            mapped.start == start && mapped.end == end
        }
        if !extent_ok || mapped.code_index != index || mapped.cluster_id != cluster_id {
            fail vm.RangeError
        }
        if i == 2 {
            for prior in ranges[..2] {
                if end > prior.start && start < prior.end {
                    fail vm.RangeError
                }
            }
        }
        ranges[i] = mapped
    }
    map := try g.PrepareMap(snap)
    published := FirstHeliosCode(table_base: w.code.table.EntryAddr(0), function: function,
        ray_selector: target.LoadSelectorLocked(), image: image, ranges: ranges)
    return PreparedFirstHeliosRelease(function: target, ray: ray, entry: entry, helios: helios, published: published, map: map)
}

/// Releases the unpublished snapshot without changing any selector or visible map.
export PreparedFirstHeliosRelease.Cancel(self) {
    PreparedFirstHeliosRelease(function: _, ray: _, entry: _, helios: _, published: _, map) := self
    map.Cancel()
}

/// Releases the three objects, canonical map and final O1 selector in order, after native registration.
export PreparedFirstHeliosRelease.Finish(self): FirstHeliosCode {
    PreparedFirstHeliosRelease(function, ray, entry, helios, published, map) := self
    ranges := published.ranges
    ray.PublishPayload(CodeSelector(CodeKindSharedStubs, ranges[0].code_index), ranges[0].start)
    entry.PublishPayload(CodeSelector(CodeKindEntryStub, ranges[1].code_index), ranges[1].start)
    helios.PublishPayload(CodeSelector(CodeKindHeliosFn, ranges[2].code_index), ranges[2].start)
    _ = map.Finish()
    function.StoreSelector(CodeSelector(CodeKindFnHeliosO1, ranges[2].code_index))
    return published
}

/// Confirms the same live table, verified image, and exact indexed Helios O1 function target.
export FirstHeliosCode.Matches(&self, table: &CodeTable): bool {
    if !table.prepared || self.table_base != table.table.EntryAddr(0) {
        return false
    }
    verified := table.States().Verified(self.function) else { return false }
    entry := table.GetFunction(self.function) else { return false }
    target := self.ranges[2]
    return verified.Ref().Addr() == self.image.Addr() && entry.Kind() == CodeKindFnHeliosO1 &&
        entry.CodeIndex() == target.code_index && entry.EntryAddr() == target.start
}

/// Checks the original table, verified image, current O1 selector and Helios code object under one code lock.
export FirstHeliosCode.LockInstalled(&self, table: &CodeTable): ?InstalledHeliosGuard from table {
    if !table.prepared || self.ranges[2].start == 0 || self.table_base != table.table.EntryAddr(0) {
        return none
    }
    w := table.LockPreparedWriter()
    if !w.MatchesInstalledHelios(self.ranges[2].code_index, self.function, self.image, self.ranges[2].start) {
        w.Unlock()
        return none
    }
    return some(InstalledHeliosGuard(writer: w, index: self.ranges[2].code_index))
}

/// Confirms that `guard` holds the issuing code lock for this exact installed Helios code object.
export FirstHeliosCode.AdmitsGuard(&self, guard: &InstalledHeliosGuard): bool {
    return guard.index == self.ranges[2].code_index && guard.writer.code.table.EntryAddr(0) == self.table_base
}

/// Holds the code lock across dedicated native deregistration. Only the closed, quiescent child may start it.
export linear view struct FirstHeliosRetirement {
    writer: PreparedCodeWriter
    indices: [3]u32
}

/// The retired Helios code-object index checked by BeginRetirement.
export FirstHeliosRetirement.HeliosIndex(&self): u32 {
    return self.indices[2]
}

/// Checks all three object rows before restoring the original Ray selector. Refusal leaves the table intact.
export FirstHeliosCode.BeginRetirement(&self, table: &CodeTable): ?FirstHeliosRetirement from table {
    w := table.LockPreparedWriter()
    if self.ranges[2].start == 0 || self.function >= w.guard.Ref().next_index || !self.Matches(table) {
        w.Unlock()
        return none
    }
    function := table.ExactPreparedSlot(self.function) else {
        w.Unlock()
        return none
    }
    kinds := [CodeKindSharedStubs, CodeKindEntryStub, CodeKindHeliosFn]
    var indices: [3]u32 = [0; 3]
    for i in 0..indices.Len() {
        r := self.ranges[i]
        entry := table.ReadPreparedCodeObject(r.code_index) else {
            w.Unlock()
            return none
        }
        if entry.Kind() != kinds[i] || entry.EntryAddr() != r.start {
            w.Unlock()
            return none
        }
        indices[i] = r.code_index
    }
    function.StoreSelector(self.ray_selector)
    return some(FirstHeliosRetirement(writer: w, indices: indices))
}

/// After confirmed native deregistration, withdraw all three rows without reusing their indices.
export FirstHeliosRetirement.Finish(self) {
    FirstHeliosRetirement(writer, indices) := self
    for index in indices {
        writer.code.PreparedSlot(index).StoreSelector(0)
    }
    writer.Unlock()
}

// Must run under the same code guard as function creation. Real adapter publication waits for
// the checked map transaction and the platform's native registration.
PreparedCodeWriter.PatchAdapters(mut self, enter_ray: u64, enter_native: u64): u32 {
    st := self.guard.Mut()
    if !self.code.prepared || st.adapters_patched || enter_ray == 0 || enter_native == 0 {
        return 0
    }
    var patched: u32 = 0
    var i: u32 = 0
    for i < st.next_index {
        slot := self.code.PreparedSlot(i)
        kind := SelectorKind(slot.LoadSelectorLocked())
        if IsAdapterKind(kind) {
            addr := if kind == CodeKindRay { enter_ray } else { enter_native }
            slot.PublishPayload(u32(kind) | CodeAdapterReady, addr)
            patched = patched +% 1
        }
        i = i +% 1
    }
    st.adapters_patched = true
    st.enter_ray_addr = enter_ray
    st.enter_native_addr = enter_native
    return patched
}

// These private primitives only establish table state in the isolated selector fixtures.
PreparedCodeWriter.PublishCodeObject(mut self, r: &PreparedCodeObjectReservation, addr: u64): bool {
    if addr == 0 {
        return false
    }
    slot := self.PendingSlot(r) else {
        return false
    }
    slot.PublishPayload(CodeSelector(r.kind, r.index), addr)
    return true
}

PreparedCodeWriter.SelectTier(mut self, fn_index: u32, kind: u8, code_index: u32): bool {
    want := PreparedTierObjectKind(kind)
    if !self.code.prepared || fn_index >= self.guard.Ref().next_index || want == CodeKindFree {
        return false
    }
    object := self.code.ReadPreparedCodeObject(code_index) else {
        return false
    }
    if object.Kind() != want {
        return false
    }
    slot := self.code.ExactPreparedSlot(fn_index) else {
        return false
    }
    cur := SelectorKind(slot.LoadSelectorLocked())
    if cur != CodeKindRay && PreparedTierObjectKind(cur) == CodeKindFree {
        return false
    }
    slot.StoreSelector(CodeSelector(kind, code_index))
    return true
}
