// Why: installing compiled Helios code requires binding a pending dependency reservation to the active realm and validating its dependency bytes atomically.
// What: Realm.ReadCommittedCodeDep, PendingRealmNoDebug, PreparedNoDebugCell, AllocInstalledNoDebugCell, and InstalledRealmNoDebug.
// How: uses linear custody types to carry a reserved CodeTable slot from Ray preparation through dependency registration and final Helios installation without aliasing borrows.

import oct_heap.trusted
import oct_platform.vm
import protector

/// Reads the exact committed byte of this RealmRecord's own dependency table. The caller owns the
/// issuing code lock and verifies this is the active Realm before using the byte for validation.
export Realm.ReadCommittedCodeDep(&self, index: u32): ?u8 {
    c := self.Active()
    if c.rec.Get(WordDepsBase) != c.deps.BaseAddr() || c.rec.Get(WordIndex) != u64(self.Id()) {
        return none
    }
    return c.deps.ReadCommittedDep(index)
}

/// Owns the pending slot and its staged cluster NoDebug cell. The original Realm and code table are lent
/// exclusively until Close, so the slot cannot be canceled through a second table loan.
export linear view struct PendingRealmNoDebug {
    realm: &Realm
    code: &trusted.CodeTable
    slot: trusted.PreparedHeliosDepSlot
    cells: protector.AssumptionTable
    stamp: u64
}

/// Reserves a pending slot for the verified Ray image and binds it to the exact committed UNVALIDATED Realm byte.
export Realm.BindPendingNoDebug(mut self, a: &Arena, code: mut trusted.CodeTable,
    function: u32, image: trusted.ImageRef): vm.Error!PendingRealmNoDebug from self, a, code {
    if self.Active().rec.Get(WordDepsBase) != self.Active().deps.BaseAddr() || self.Active().rec.Get(WordIndex) != u64(self.Id()) {
        fail vm.RangeError
    }
    var slot := try code.ReservePreparedHeliosDep(function, image)
    onerr {
        _ = code.CancelPreparedCodeObjectReservation(slot.Reservation())
    }
    lock := slot.Lock() else { fail vm.RangeError }
    state := self.ReadCommittedCodeDep(lock.Index())
    lock.Unlock()
    if (state else { protector.DepInvalid }) != protector.DepUnvalidated {
        fail vm.RangeError
    }
    var cells := try protector.AssumptionTable.New(a, 2 * protector.DynamicCellBase, 2 * protector.DynamicCellBase)
    onerr cells.Release()
    cell := try cells.AllocCell()
    stamp := cells.Stamp(cell)
    return PendingRealmNoDebug(realm: &*self, code: &*code, slot: slot, cells: cells, stamp: stamp)
}

/// Lends the pending slot and its bound compiler input.
export PendingRealmNoDebug.Input(&self): &trusted.PreparedHeliosDepSlot from self {
    return &self.slot
}

/// The owned RealmRecord and the corresponding dependency-byte base read by the J44 prologue.
export PendingRealmNoDebug.Location(&self): (record: u64, deps: u64) {
    return (record: self.realm.RecordAddr(), deps: self.realm.Active().rec.Get(WordDepsBase))
}

/// Reads the exact byte in the borrowed Realm's dependency table.
export PendingRealmNoDebug.State(&self): ?u8 {
    return self.realm.Active().deps.ReadCommittedDep(self.slot.Reservation().Index())
}

/// Registers the current cluster cell before publishing VALID to this exact Realm byte.
export PendingRealmNoDebug.Register(mut self): vm.Error!bool {
    lock := self.slot.Lock() else { return false }
    defer lock.Unlock()
    return try self.cells.ValidatePendingNoDebugLeaf(&self.realm.Active().deps, lock.Index(), self.realm.Id(), self.stamp)
}

/// Breaks the current cluster cell and routes INVALID only to the Realm byte it registered.
export PendingRealmNoDebug.Break(mut self, epoch: u64): bool {
    lock := self.slot.Lock() else { return false }
    defer lock.Unlock()
    return self.cells.BreakCommittedRealmCell(&self.realm.Active().deps, self.realm.Id(), self.stamp, epoch)
}

PendingRealmNoDebug.InvalidateForClose(mut self, epoch: u64): bool {
    lock := self.slot.Lock() else { return false }
    defer lock.Unlock()
    _ = self.cells.BreakCommittedRealmCell(&self.realm.Active().deps, self.realm.Id(), self.stamp, epoch)
    state := self.realm.Active().deps.ReadCommittedDep(lock.Index()) else { return false }
    return state == protector.DepUnvalidated || state == protector.DepInvalid
}

/// Invalidates the registered byte before dropping the cell's storage and canceling the slot.
/// An unused byte stays UNVALIDATED. An unconfirmed pending slot stays reserved.
export PendingRealmNoDebug.Close(self, epoch: u64): bool {
    var owner := self
    closed := owner.InvalidateForClose(epoch)
    PendingRealmNoDebug(realm: _, code, slot, cells, stamp: _) := owner
    cells.Release()
    // The exclusive table loan spans both lock acquisitions.
    return closed && code.CancelPreparedCodeObjectReservation(slot.Reservation())
}

/// Reserves an auxiliary prepared slot (SharedStubs or EntryStub) on the bound issuing table.
export PendingRealmNoDebug.ReserveAuxSlot(&self, kind: u8): vm.Error!trusted.PreparedCodeObjectReservation from self {
    if kind != trusted.CodeKindSharedStubs && kind != trusted.CodeKindEntryStub {
        fail vm.RangeError
    }
    return try self.code.ReservePreparedCodeObject(kind)
}

/// Cancels an auxiliary prepared slot (SharedStubs or EntryStub) on the bound issuing table.
export PendingRealmNoDebug.CancelAuxSlot(&self, r: &trusted.PreparedCodeObjectReservation): bool {
    if r.Kind() != trusted.CodeKindSharedStubs && r.Kind() != trusted.CodeKindEntryStub {
        return false
    }
    return self.code.CancelPreparedCodeObjectReservation(r)
}

/// Locks the bound issuing table for the private three-object Helios release.
export PendingRealmNoDebug.LockFirstHelios(&self): trusted.PreparedFirstHeliosWriter from self {
    return self.code.LockFirstHelios()
}

/// A preallocated cluster NoDebug cell backed only by `a`, independent of any Realm or CodeTable loan.
export linear view struct PreparedNoDebugCell {
    cells: protector.AssumptionTable
    stamp: u64
}

/// Allocates an unbroken single-cell AssumptionTable for transfer into InstalledRealmNoDebug.
export AllocInstalledNoDebugCell(a: &Arena): vm.Error!PreparedNoDebugCell {
    var cells := try protector.AssumptionTable.New(a, 2 * protector.DynamicCellBase, 2 * protector.DynamicCellBase)
    onerr cells.Release()
    cell := try cells.AllocCell()
    stamp := cells.Stamp(cell)
    return PreparedNoDebugCell(cells: cells, stamp: stamp)
}

/// Releases an unused PreparedNoDebugCell if publication fails before TakeInstalled.
export PreparedNoDebugCell.Release(self) {
    PreparedNoDebugCell(cells, stamp: _) := self
    cells.Release()
}

/// True while the pending slot's cell is unbroken and its committed Realm dependency byte is still UNVALIDATED.
export PendingRealmNoDebug.IsUnvalidated(&self): bool {
    if !self.cells.IsValidStamp(self.stamp) {
        return false
    }
    state := self.realm.Active().deps.ReadCommittedDep(self.slot.Reservation().Index()) else { return false }
    return state == protector.DepUnvalidated
}

/// Holds the installed Helios NoDebug cell and target identity without retaining Realm or CodeTable borrows.
export linear struct InstalledRealmNoDebug {
    realm_id: u32
    realm_record: u64
    code_index: u32
    cells: protector.AssumptionTable
    stamp: u64
}

/// Transfers custody of the installed Helios NoDebug cell after publication succeeds, releasing Realm and table loans.
export PendingRealmNoDebug.TakeInstalled(self, cell: PreparedNoDebugCell): InstalledRealmNoDebug {
    var owner := self
    var transfer := cell
    if !owner.IsUnvalidated() {
        if !owner.InvalidateForClose(0) {
            _ = owner.cells.BreakCommittedRealmCell(&owner.realm.Active().deps, owner.realm.Id(), owner.stamp, 0)
        }
        _ = transfer.cells.BreakCommittedRealmCell(&owner.realm.Active().deps, owner.realm.Id(), transfer.stamp, 0)
    }
    PendingRealmNoDebug(realm, code: _, slot, cells: pending_cells, stamp: _) := owner
    pending_cells.Release()
    PreparedNoDebugCell(cells, stamp) := transfer
    return InstalledRealmNoDebug(
        realm_id: realm.Id(),
        realm_record: realm.RecordAddr(),
        code_index: slot.Reservation().Index(),
        cells: cells,
        stamp: stamp,
    )
}

/// The bound Realm identifier for this installed NoDebug dependency.
export InstalledRealmNoDebug.RealmId(&self): u32 {
    return self.realm_id
}

/// The bound RealmRecord address for this installed NoDebug dependency.
export InstalledRealmNoDebug.RealmRecord(&self): u64 {
    return self.realm_record
}

/// The bound Helios code-object index for this installed NoDebug dependency.
export InstalledRealmNoDebug.CodeIndex(&self): u32 {
    return self.code_index
}

/// Confirms that `r` and `code_index` match this installed dependency owner without modifying state.
export InstalledRealmNoDebug.MatchesRealm(&self, r: &Realm, code_index: u32): bool {
    return self.Matches(r, code_index)
}

InstalledRealmNoDebug.Matches(&self, r: &Realm, code_index: u32): bool {
    c := r.Active()
    return r.Id() == self.realm_id && r.RecordAddr() == self.realm_record &&
        c.rec.Get(WordDepsBase) == c.deps.BaseAddr() && c.rec.Get(WordIndex) == u64(self.realm_id) &&
        code_index == self.code_index
}

/// Validates the exact installed Realm dependency byte under the issuing InstalledHeliosGuard.
export InstalledRealmNoDebug.Validate(mut self, r: &Realm, guard: &trusted.InstalledHeliosGuard): vm.Error!bool {
    if !self.Matches(r, guard.Index()) {
        fail vm.RangeError
    }
    return try self.cells.ValidatePendingNoDebugLeaf(&r.Active().deps, guard.Index(), self.realm_id, self.stamp)
}

/// Breaks the installed cluster NoDebug cell under the issuing InstalledHeliosGuard, invalidating only this Realm byte.
export InstalledRealmNoDebug.Break(mut self, r: &Realm, guard: &trusted.InstalledHeliosGuard, epoch: u64): bool {
    if !self.Matches(r, guard.Index()) {
        return false
    }
    return self.cells.BreakCommittedRealmCell(&r.Active().deps, self.realm_id, self.stamp, epoch)
}

/// Invalidates the registered byte under the active FirstHeliosRetirement code lock and releases cell storage.
/// Returns true only if the Realm and retired Helios index matched and the committed byte is UNVALIDATED or INVALID.
export InstalledRealmNoDebug.CloseWithRetirement(self, r: &Realm, retirement: &trusted.FirstHeliosRetirement, epoch: u64): bool {
    var owner := self
    var closed := false
    if owner.Matches(r, retirement.HeliosIndex()) {
        _ = owner.cells.BreakCommittedRealmCell(&r.Active().deps, owner.realm_id, owner.stamp, epoch)
        if state := r.Active().deps.ReadCommittedDep(owner.code_index) {
            closed = state == protector.DepUnvalidated || state == protector.DepInvalid
        }
    }
    InstalledRealmNoDebug(realm_id: _, realm_record: _, code_index: _, cells, stamp: _) := owner
    cells.Release()
    return closed
}
