// Why: speculative assumptions across builtins, prototype chains, and compiled code share fixed dependency-byte values, cell ID ranges, and DepTable storage.
// What: DepUnvalidated, DepValid, DepInvalid, CellValid, InvalidCellId, built-in protector IDs (ProtectorNoElements..ProtectorCount), ChainCellBase, DynamicCellBase, RealmSelector, CellRef, DepTable, and Layer.
// How: partitions assumption indices into protectors (0..15), intrinsic chain cells (16..255), and dynamic cells (256+), backed by an in-place growable byte DepTable.

import oct_platform.vm
import shape

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + shape.Layer()
}

/// Dependency-table byte value: code object has not yet been validated in this realm (CT12.2).
export const DepUnvalidated: u8 = 0

/// Dependency-table byte value: all recorded assumptions hold in this realm (CT12.2).
export const DepValid: u8 = 1

/// Dependency-table byte value: at least one assumption was invalidated in this realm (CT12.2).
export const DepInvalid: u8 = 2

/// Validity-cell state word value meaning the guarded assumption still holds (VC1).
export const CellValid: u32 = 0

/// Sentinel invalid cell index indicating no active validity cell is attached (e.g. Mutable global cell).
export const InvalidCellId: u32 = 0xFFFF_FFFF

/// Fixed realm validity-cell id for VC6 `no-elements` (`Array.prototype` / `Object.prototype` have no indexed props).
export const ProtectorNoElements: u32 = 0

/// Fixed realm validity-cell id for VC6 `array-iterator`.
export const ProtectorArrayIterator: u32 = 1

/// Fixed realm validity-cell id for VC6 `array-species`.
export const ProtectorArraySpecies: u32 = 2

/// Fixed realm validity-cell id for VC6 `typed-array-species`.
export const ProtectorTypedArraySpecies: u32 = 3

/// Fixed realm validity-cell id for VC6 `promise-then`.
export const ProtectorPromiseThen: u32 = 4

/// Fixed realm validity-cell id for VC6 `string-iterator`.
export const ProtectorStringIterator: u32 = 5

/// Fixed realm validity-cell id for VC6 `map-iterator`.
export const ProtectorMapIterator: u32 = 6

/// Fixed realm validity-cell id for VC6 `set-iterator`.
export const ProtectorSetIterator: u32 = 7

/// Fixed realm validity-cell id for VC6 `regexp-exec`.
export const ProtectorRegExpExec: u32 = 8

/// Fixed realm validity-cell id for VC6 `string-to-primitive`.
export const ProtectorStringToPrimitive: u32 = 9

/// Fixed realm validity-cell id for VC6 `concat-spreadable`.
export const ProtectorConcatSpreadable: u32 = 10

/// Total count of fixed VC6 protector cell slots (`0..ProtectorCount`).
export const ProtectorCount: u32 = 11

/// Base realm validity-cell id for prototype chain cells of built-in intrinsics (`CHAIN_BASE + p`).
export const ChainCellBase: u32 = 16

/// First dynamic validity-cell id allocated for prototype infos and global property cells (VC1, VC3, VC7).
export const DynamicCellBase: u32 = 256

/// VC2 selector determining which realm a validity-cell number resolves against.
export enum RealmSelector {
    /// Resolve against the currently running realm (`cx.realm`).
    CurrentRealm
    /// Resolve against the receiver shape's realm subspace (`cx.realm->subspace_realms[s]`, S3/S4/VC2).
    ShapeRealm
}

/// Realm-relative validity-cell reference embedded in compiled stubs/code instead of raw pointers (VC1, VC2).
export struct CellRef {
    /// Selector naming either the current realm or the shape's subspace realm.
    export realm_sel: RealmSelector
    /// Cell index within that realm's assumption table (masked at lookup via CT7.4).
    export cell_id: u32
}

/// Per-realm code-object dependency byte table indexed by `code_index` (CT12.2).
/// Backed by a `vm.TrustedTable[u8]` so committed pages read `DepUnvalidated` (0) and reads mask out-of-bounds indices.
export linear struct DepTable {
    tbl: vm.TrustedTable[u8]
}

/// Creates a per-realm dependency table reserving `max_entries` (power of two) and committing `init_entries`.
/// All newly committed entries read `DepUnvalidated` (0), never `DepValid` (CT12.2, J38).
export DepTable.New(max_entries: u32, init_entries: u32): vm.Error!DepTable {
    tbl := try vm.TrustedTable[u8].New(max_entries, init_entries, DepUnvalidated)
    return DepTable(tbl: tbl)
}

/// Returns the committed entry count (a power of two).
export DepTable.CommittedLen(&self): u32 {
    return self.tbl.CommittedLen()
}

/// Returns the address of code object 0's byte, the base generated code adds a code-object index to;
/// the realm record's `deps_base`). Fixed for the table's life: it is reserved at its maximum and commits in place.
export DepTable.BaseAddr(&self): u64 {
    return self.tbl.EntryAddr(0)
}

/// Returns the maximum reserved entry capacity.
export DepTable.MaxLen(&self): u32 {
    return self.tbl.MaxLen()
}

/// Explicitly commits dependency bytes covering `code_index` before any index in that block is published (CT12.2, Ruling 6).
export DepTable.EnsureCommitted(mut self, code_index: u32): vm.Error!void {
    if code_index >= self.tbl.MaxLen() {
        fail vm.RangeError
    }
    for code_index >= self.tbl.CommittedLen() {
        _ = try self.tbl.Grow(DepUnvalidated)
    }
}

/// Reads the dependency byte for `code_index`, masking out-of-bounds indices safely within committed size (CT7.4, CT12.2).
export DepTable.Get(&self, code_index: u32): u8 {
    return self.tbl.Get(code_index)
}

/// Sets the dependency byte for `code_index` if it lies within the committed range.
export DepTable.Set(&self, code_index: u32, state: u8): bool {
    if code_index >= self.tbl.CommittedLen() {
        return false
    }
    return self.tbl.Set(code_index, state)
}

/// Releases the dependency table's underlying virtual memory reservation.
export DepTable.Release(self) {
    DepTable(tbl) := self
    tbl.Release()
}
