// Why: Testing NoDebug dependency invalidation on an isolated Ray function needs a private staging owner with an unpublished Helios slot.
// What: StagedNoDebug and StageNoDebug.
// How: Holds an exclusive CodeTable loan and private dependency table across compile, register, break, and close without exposing native entry or debug-copy publication.

import helios_x64
import layout
import oct_base.hash
import oct_heap.trusted
import oct_object.protector
import oct_platform.vm

/// A private NoDebug dependency stage for the original Ray function, its unpublished Helios slot, and its sole dependency byte.
/// The exclusive table loan keeps the original function and pending slot private until Close. The caller must
/// supply an isolated table with no debug-copy publisher. This stage is not live validation or native entry authority.
export linear view struct StagedNoDebug {
    table: &trusted.CodeTable
    reservation: trusted.PreparedCodeObjectReservation
    fn_index: u32
    image: trusted.ImageRef
    cell: protector.StagedClusterNoDebug
}

NoDebugMatches(table: &trusted.CodeTable, fn_index: u32, image: trusted.ImageRef): bool {
    if fn_index >= table.CommittedLen() {
        return false
    }
    entry := table.GetFunction(fn_index) else { return false }
    if entry.Kind() != trusted.CodeKindRay {
        return false
    }
    verified := table.States().Verified(fn_index) else { return false }
    return verified.Ref().Addr() == image.Addr()
}

/// Stages the single NoDebug dependency of an exact verified Ray function for a private child.
/// Uses a new private dependency table, not the dependency bytes of any live realm.
export StageNoDebug(a: &Arena, table: mut trusted.CodeTable, fn_index: u32, image: trusted.ImageRef,
    realm_id: u32): vm.Error!StagedNoDebug from a, table {
    if realm_id == 0xFFFF_FFFF || !NoDebugMatches(&*table, fn_index, image) {
        fail vm.RangeError
    }
    reservation := try table.ReservePreparedCodeObject(trusted.CodeKindHeliosFn)
    onerr {
        _ = table.CancelPreparedCodeObjectReservation(&reservation)
    }
    cell := try protector.StagedClusterNoDebug.New(a, realm_id, reservation.Index(), table.MaxLen(), table.CommittedLen())
    return StagedNoDebug(table: &*table, reservation: reservation, fn_index: fn_index, image: image, cell: cell)
}

/// Reads only the owned, unpublished slot's byte in the stage's private dependency table.
export StagedNoDebug.DepState(&self): ?u8 {
    return self.cell.State()
}

/// The exact unpublished code slot for the staged NoDebug dependency byte.
export StagedNoDebug.Index(&self): u32 {
    return self.reservation.Index()
}

/// Stages the body that names this stage's exact original image and unpublished slot.
export StagedNoDebug.CompileFold(&self, a: &Arena): layout.CompileError!helios_x64.HeliosFoldArtifact from a, self {
    if !NoDebugMatches(self.table, self.fn_index, self.image) {
        fail layout.CompileError.Verify()
    }
    return try helios_x64.CompileHeliosFold(a, self.table, self.fn_index, &self.reservation)
}

/// Stages the blinded body using the same private NoDebug reservation and an explicit cluster seed.
export StagedNoDebug.CompileBlindedFold(&self, a: &Arena, seed: hash.Secret): layout.CompileError!helios_x64.HeliosBlindedFoldArtifact from a, self {
    if !NoDebugMatches(self.table, self.fn_index, self.image) {
        fail layout.CompileError.Verify()
    }
    return try helios_x64.CompileBlindedHeliosFold(a, self.table, self.fn_index, &self.reservation, seed)
}

/// Registers the actual cluster cell for this exact function and realm byte under exclusive staging.
export StagedNoDebug.Register(mut self): vm.Error!bool {
    if !NoDebugMatches(self.table, self.fn_index, self.image) {
        return false
    }
    return try self.cell.Register()
}

/// Breaks the cluster cell and invalidates its registered byte without publishing a debug copy.
export StagedNoDebug.Break(mut self, current_epoch: u64): bool {
    return self.cell.Break(current_epoch)
}

/// Invalidates the owned byte and ends its backings before cancelling the unpublished code slot.
/// False if invalidation or cancellation could not be confirmed. No reuse is authorized.
export StagedNoDebug.Close(self, current_epoch: u64): bool {
    StagedNoDebug(table, reservation, fn_index: _, image: _, cell) := self
    return cell.Release(current_epoch) && table.CancelPreparedCodeObjectReservation(&reservation)
}
