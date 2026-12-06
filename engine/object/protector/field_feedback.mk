// Why: inline caches and optimizing compilers track observed value representations per shape field and invalidate dependents when a field generalizes.
// What: FeedbackInt32, FeedbackDouble, FeedbackObject, FeedbackOther, FeedbackMutated, and FieldFeedbackCells (New, CellFor, Generalize, Release).
// How: maps feedback table indices lazily to cluster validity cells and invalidates the cell across all dependent realms before publishing new bits monotonically.

import oct_platform.vm
import shape

/// S17 entry bit: the field has held an int32.
export const FeedbackInt32: u8 = 1 << 0

/// S17 entry bit: the field has held a double that is not an int32.
export const FeedbackDouble: u8 = 1 << 1

/// S17 entry bit: the field has held an object.
export const FeedbackObject: u8 = 1 << 2

/// S17 entry bit: the field has held anything else (a string, a symbol, a BigInt, a boolean, undefined, null).
export const FeedbackOther: u8 = 1 << 3

/// S17 entry bit: the field was written after its initializing store, so it is not "const".
export const FeedbackMutated: u8 = 1 << 4

/// Cells the table commits when made.
const InitFeedbackCells: u32 = 4096

/// The cluster cells of the field-feedback entries: for each entry of
/// `shape.FeedbackBytes`, the cluster cell that code relying on the entry's present value registers on, 0 for none
/// (no cluster cell is below `DynamicCellBase`). A trusted-space table reserved as large as the bytes, committed as
/// entries gain cells. Read and written under the cluster's code lock, which the `mut` cluster table stands for.
export linear view struct FieldFeedbackCells {
    cells: vm.TrustedTable[u32]
}

/// Creates a table with no cells.
export FieldFeedbackCells.New(): vm.Error!FieldFeedbackCells {
    return FieldFeedbackCells(cells: try vm.TrustedTable[u32].New(shape.MaxFeedbackEntries, InitFeedbackCells, 0))
}

/// Returns the valid cluster cell guarding entry `index`'s present value, for code that relies on it to register on
/// (S17, VC1), allocating one from `cluster` if the entry has none or its cell broke. RangeError for an entry of no run
/// `bytes` has given out.
export FieldFeedbackCells.CellFor(&self, bytes: &shape.FeedbackBytes, index: u32, cluster: mut AssumptionTable): vm.Error!u32 {
    if index >= bytes.CommittedLen() {
        fail vm.RangeError
    }
    for index >= self.cells.CommittedLen() {
        _ = try self.cells.GrowZeroed()
    }
    cur := self.cells.Get(index)
    if cur != 0 && cluster.IsValid(cur) {
        return cur
    }
    fresh := try cluster.AllocCell()
    _ = self.cells.Set(index, fresh)
    return fresh
}

/// The generalizing store of S17, a runtime call (CT12.6) under the code lock, in S17's order: (1) break the entry's
/// cluster cell, which sets the dependency byte of every dependent code object in every realm that validated it,
/// through `router` (A-21); (2) publish the generalized entry with a release store (`FeedbackBytes.Publish`). So a
/// store path that reads the entry with acquire order (`FeedbackBytes.Read`) and finds `bits` already there also sees
/// those bytes set, and code that assumed the old entry exits before it reads the field. This is the one owner of that
/// order. Returns true iff the entry changed; RangeError for an entry past the committed bytes.
export FieldFeedbackCells.Generalize[R: DepRouter](
    &self,
    bytes: &shape.FeedbackBytes,
    index: u32,
    bits: u8,
    cluster: mut AssumptionTable,
    router: &R,
    current_epoch: u64,
): vm.Error!bool {
    if index >= bytes.CommittedLen() {
        fail vm.RangeError
    }
    cur := bytes.ReadForWriter(index)
    next := cur | bits
    if next == cur {
        return false
    }
    // (1) the dependency bytes. An entry past the cells' committed length has no cell yet.
    if index < self.cells.CommittedLen() {
        cell := self.cells.Get(index)
        if cell != 0 {
            _ = cluster.InvalidateCell(cell, router, current_epoch)
            _ = self.cells.Set(index, 0)
        }
    }
    // (2) the release store.
    _ = bytes.Publish(index, next)
    return true
}

/// Releases the reservation.
export FieldFeedbackCells.Release(self) {
    FieldFeedbackCells(cells) := self
    cells.Release()
}
