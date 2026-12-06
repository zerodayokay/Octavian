// Why: old-space marking and heap snapshot walks must traverse the exact same strong fields and weak-collection edges for every cell layout.
// What: CellTracer interface and TraceCellWith function.
// How: inspects CellPlan sections and routes WeakRef, WeakMap, WeakSet, FinalizationRegistry, and LayoutAnyStore weak tables to dedicated CellTracer callbacks while passing remaining byte ranges to StrongRange.

import cage
import trusted

// Shared strong/weak cell-tracing dispatch: used by both Halo's `Marker.Trace` and `oct_heap.walk.HeapWalk`
// `Marker.Trace` and `oct_heap.walk.HeapWalk` so heap walks traverse the exact same cell edges the collector keeps.

/// Visitor receiving a cell's strong field ranges and weak-structure special cases from `TraceCellWith`.
export interface CellTracer {
    /// Traces strong fields of `plan` in byte range `[from, to)`.
    StrongRange(mut self, plan: &CellPlan, from: u64, to: u64)
    /// Handles a `WeakRef` cell (whose `[[WeakRefTarget]]` at `OffWeakRefTarget` is weak).
    WeakRefCell(mut self, idx: u32)
    /// Handles a `WeakMap`, `WeakSet`, or `FinalizationRegistry` cell and its backing table `tbl`.
    WeakCollectionCell(mut self, inst: u16, idx: u32, tbl: u32, is_fr: bool)
    /// Handles a `LayoutAnyStore` backing table cell with weak tag `kind` (`WeakTableKind*`).
    WeakTableCell(mut self, idx: u32, kind: u8)
}

/// Dispatches tracing for cell `idx` according to its `CellPlan`, separating strong field ranges from
/// `WeakRef`, `WeakMap`, `WeakSet`, `FinalizationRegistry`, and weak backing tables (`OS2`, `WK1`, `WK6`, `HW1`).
export TraceCellWith[T: CellTracer](plan: &CellPlan, hdr: &trusted.CellReader, cell: &trusted.CellReader, idx: u32, t: mut T) {
    if plan.instance_type == WeakRefType {
        t.WeakRefCell(idx)
        t.StrongRange(plan, 0, OffWeakRefTarget)
        t.StrongRange(plan, OffWeakRefTarget +% 8, 0xFFFF_FFFF_FFFF_FFFF)
        return
    }
    if plan.instance_type == WeakMapType || plan.instance_type == WeakSetType {
        tbl := cell.U32(cage.OffElements)
        t.WeakCollectionCell(plan.instance_type, idx, tbl, false)
        t.StrongRange(plan, cage.OffOverflow, 0xFFFF_FFFF_FFFF_FFFF)
        return
    }
    if plan.instance_type == FinalizationRegistryType {
        tbl := cell.U32(cage.OffElements)
        t.WeakCollectionCell(FinalizationRegistryType, idx, tbl, true)
        t.StrongRange(plan, cage.OffOverflow, 0xFFFF_FFFF_FFFF_FFFF)
        return
    }
    if u32(plan.instance_type) == AnyStoreLayout && hdr.U8(cage.OffAux8) != WeakTableKindNone {
        t.WeakTableCell(idx, hdr.U8(cage.OffAux8))
        return
    }
    t.StrongRange(plan, 0, 0xFFFF_FFFF_FFFF_FFFF)
}
