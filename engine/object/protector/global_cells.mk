// Why: global variables and top-level lexical bindings optimize best when their state (Uninitialized, Constant, Kind, Megamorphic) lives in stable trusted slots.
// What: GlobalCellState, GlobalValueKind, ClassifyValueKind, GlobalPropertyCell, GlobalCellLookup, and GlobalCellTable (New, BaseAddr, FastReadSlot, FastWriteSlot, Lookup, Define, Redefine, Write, WriteSlot, Delete, Release).
// How: allocates 24-byte cells in a grow-in-place TrustedTable indexed by a side hash table so slot addresses remain fixed for ICs and validity cells break monotonically on state transitions.

import oct_base.hash
import oct_heap.word
import oct_platform.vm
import shape

/// Specialization state of a global property cell, generalized monotonically.
export enum GlobalCellState: u8 {
    /// Declared and not yet written: a top-level lexical binding in its TDZ.
    Uninitialized
    /// Written once; code may fold the value while the validity cell holds.
    Constant
    /// Rewritten, always with one value kind (and, for objects, one shape); code may assume the kind.
    ConstantType
    /// Anything goes; no validity cell.
    Mutable
}

/// Value kinds a ConstantType cell distinguishes (VC7).
export enum GlobalValueKind: u8 {
    /// No value yet.
    None
    /// `undefined`.
    Undefined
    /// `null`.
    Null
    /// A boolean.
    Boolean
    /// An int32 number.
    Int32
    /// A double number.
    Double
    /// A string.
    String
    /// A symbol.
    Symbol
    /// A BigInt.
    BigInt
    /// An object, specialized further by its shape.
    Object
}

/// Returns `w`'s VC7 value kind.
export ClassifyValueKind(w: word.Value): GlobalValueKind {
    if word.IsUndefined(w) {
        return GlobalValueKind.Undefined
    }
    if word.IsNull(w) {
        return GlobalValueKind.Null
    }
    if word.IsBoolean(w) {
        return GlobalValueKind.Boolean
    }
    if word.IsInt32(w) {
        return GlobalValueKind.Int32
    }
    if word.IsDouble(w) {
        return GlobalValueKind.Double
    }
    if word.IsString(w) {
        return GlobalValueKind.String
    }
    if word.IsSymbol(w) {
        return GlobalValueKind.Symbol
    }
    if word.IsBigInt(w) {
        return GlobalValueKind.BigInt
    }
    if word.IsObject(w) {
        return GlobalValueKind.Object
    }
    return GlobalValueKind.None
}

/// A VC7 global property cell, a 24-byte trusted-space record: the value, attributes and state of one global binding,
/// and the validity cell that guards its state while not Mutable. The value word leads, so a compiled global load
/// reads it at offset 0 of the record its slot names.
export struct GlobalPropertyCell {
    /// The value; `word.Uninitialized` while in the TDZ.
    export val: word.Value
    /// The key's cage index (an atom or a symbol).
    export key: u32
    /// The shape of an object value, else 0.
    export shape_id: u32
    /// The validity cell guarding the state; `InvalidCellId` once Mutable.
    export validity_cell: u32
    /// Attributes (shape.Attr*).
    export attrs: u8
    /// Specialization state.
    export state: GlobalCellState
    /// The value kind of a Constant or ConstantType cell.
    export value_kind: GlobalValueKind
    /// True once deleted.
    export deleted: bool
}

/// The record a slot holds before its cell is defined: never read, since a table reads only slots below its length.
const FreeCell: GlobalPropertyCell = GlobalPropertyCell(
    val: word.Undefined,
    key: 0,
    shape_id: 0,
    validity_cell: InvalidCellId,
    attrs: 0,
    state: GlobalCellState.Uninitialized,
    value_kind: GlobalValueKind.None,
    deleted: true,
)

/// Most cells one table holds (a target): 2^18 records of 24 bytes reserve 6 MiB of address space, committed a page at
/// a time as the table grows; a define past it is an error, never a panic (G1).
const MaxGlobalCells: u32 = 1 << 18

/// Cells a table commits when made (a power of two, as the trusted table needs).
const InitGlobalCells: u32 = 128

/// A cell and its slot in its table.
export struct GlobalCellLookup {
    /// The slot, stable for the cell's life: compiled code names a cell by it (VC7).
    export slot: u32
    /// A copy of the cell.
    export cell: GlobalPropertyCell
}

/// A table of VC7 property cells (the global object's dictionary, or the script scope; EX8). The cells are records of a
/// trusted-space table (`vm.TrustedTable`, 07 SX8), so compiled code reaches a cell from its slot with one masked index
/// directly; the runtime finds a key's slot with one lookup per operation through an index keyed by the
/// cluster secret (HS2), in the arena. A deleted cell's slot is not reused, since compiled code names cells by slot
/// and a broken validity cell only tells such code to deoptimize.
export linear struct GlobalCellTable {
    cells: vm.TrustedTable[GlobalPropertyCell]
    len: u32
    index: TrustedMapU32
    live: u32
}

/// Creates an empty table: its cells and keyed index in trusted-space tables (`_ = a`; zero arena borrow).
export GlobalCellTable.New(a: &Arena, secret: hash.Secret): vm.Error!GlobalCellTable {
    _ = a
    cells := try vm.TrustedTable[GlobalPropertyCell].New(MaxGlobalCells, InitGlobalCells, FreeCell)
    onerr cells.Release()
    index := try TrustedMapU32.New(MaxGlobalCells << 1, InitGlobalCells << 1, secret)
    return GlobalCellTable(cells: cells, len: 0, index: index, live: 0)
}

/// Returns the trusted-space base virtual address of cell slot 0 (`RealmRecord.{dict_base, scope_base}`).
export GlobalCellTable.BaseAddr(&self): u64 {
    return self.cells.EntryAddr(0)
}

/// Fast-path direct slot read for monomorphic `GlobalCell` ICs: verifies `slot < self.len`,
/// `!deleted`, `key == expected_key`, and `state != Uninitialized` without hash lookup.
export GlobalCellTable.FastReadSlot(&self, slot: u32, expected_key: u32): ?word.Value {
    if slot >= self.len {
        return none
    }
    c := self.cells.Get(slot)
    if c.deleted || c.key != expected_key || c.state == GlobalCellState.Uninitialized {
        return none
    }
    return some(c.val)
}

/// Fast-path direct slot write for monomorphic `GlobalCell` ICs: verifies `slot < self.len`,
/// `!deleted`, `key == expected_key`, initialized, and writable. When already `Mutable`, updates `val` in-place
/// with zero `AssumptionTable` traffic; otherwise generalizes via VC7 `Generalize`.
export GlobalCellTable.FastWriteSlot(
    mut self,
    slot: u32,
    expected_key: u32,
    new_val: word.Value,
    obj_shape: u32,
    assumptions: mut AssumptionTable,
    deps: &DepTable,
    current_epoch: u64,
): ?GlobalCellLookup {
    if slot >= self.len {
        return none
    }
    var cur := self.cells.Get(slot)
    if cur.deleted || cur.key != expected_key || cur.state == GlobalCellState.Uninitialized || (cur.attrs & shape.AttrWritable) == 0 {
        return none
    }
    if cur.state == GlobalCellState.Mutable {
        cur.val = new_val
        if !self.cells.Set(slot, cur) {
            return none
        }
        return some(GlobalCellLookup(slot: slot, cell: cur))
    }
    cell := Generalize(cur, new_val, obj_shape, assumptions, deps, current_epoch) else {
        return none
    }
    if !self.cells.Set(slot, cell) {
        return none
    }
    return some(GlobalCellLookup(slot: slot, cell: cell))
}

/// Returns the number of live cells.
export GlobalCellTable.LiveCount(&self): u32 {
    return self.live
}

/// Returns `key`'s live cell and its slot, or none.
export GlobalCellTable.Lookup(&self, key: u32): ?GlobalCellLookup {
    slot := self.index.Get(key) else {
        return none
    }
    return some(GlobalCellLookup(slot: slot, cell: self.cells.Get(slot)))
}

/// Returns the slot count, including deleted cells whose slots are never reused.
export GlobalCellTable.Len(&self): u32 {
    return self.len
}

/// Returns the trusted-space base address of cell `slot`, or 0 when `slot >= self.len`.
export GlobalCellTable.CellAddr(&self, slot: u32): u64 {
    if slot >= self.len {
        return 0
    }
    return self.cells.EntryAddr(slot)
}

/// Returns a root slot's value, including the Uninitialized word for a TDZ cell.
export GlobalCellTable.ValueAt(&self, slot: u32): word.Value {
    c := self.ReadAt(slot) else { return word.Undefined }
    return c.val
}

/// Collector only: rewrites the value word without generalizing the cell or invalidating its dependents.
/// The caller must supply a word naming the same cell after relocation. False for a missing or deleted slot.
export GlobalCellTable.RewriteValue(mut self, slot: u32, w: word.Value): bool {
    var c := self.ReadAt(slot) else { return false }
    c.val = w
    return self.cells.Set(slot, c)
}

/// Returns the live cell at `slot`, or none (compiled global loads, VC7).
export GlobalCellTable.ReadAt(&self, slot: u32): ?GlobalPropertyCell {
    if slot >= self.len {
        return none
    }
    c := self.cells.Get(slot)
    if c.deleted {
        return none
    }
    return some(c)
}

/// Returns the fresh state of a cell first holding `val`: Uninitialized for `word.Uninitialized`, else Constant.
FreshCell(key: u32, val: word.Value, attrs: u8, obj_shape: u32, vc: u32): GlobalPropertyCell {
    uninit := val == word.Uninitialized
    vk := if uninit { GlobalValueKind.None } else { ClassifyValueKind(val) }
    return GlobalPropertyCell(
        val: val,
        key: key,
        shape_id: if vk == GlobalValueKind.Object { obj_shape } else { u32(0) },
        validity_cell: vc,
        attrs: attrs,
        state: if uninit { GlobalCellState.Uninitialized } else { GlobalCellState.Constant },
        value_kind: vk,
        deleted: false,
    )
}

/// Defines a cell for absent `key`, its state guarded by a fresh validity cell; returns the live cell if `key` has one.
export GlobalCellTable.Define(
    mut self,
    key: u32,
    val: word.Value,
    attrs: u8,
    obj_shape: u32,
    assumptions: mut AssumptionTable,
): vm.Error!GlobalCellLookup {
    if found := self.Lookup(key) {
        return found
    }
    slot := self.len
    if slot >= self.cells.CommittedLen() {
        _ = try self.cells.Grow(FreeCell)
    }
    cell := FreshCell(key, val, attrs, obj_shape, try assumptions.AllocCell())
    try self.index.Set(key, slot)
    if !self.cells.Set(slot, cell) {
        fail vm.RangeError
    }
    self.len = slot +% 1
    self.live = self.live +% 1
    return GlobalCellLookup(slot: slot, cell: cell)
}

/// Redefines `key`'s live cell in place with new attributes and value (a `[[DefineOwnProperty]]` that PR3's runtime
/// has validated): its validity cell is broken and replaced, and its state starts over.
export GlobalCellTable.Redefine(
    mut self,
    key: u32,
    val: word.Value,
    attrs: u8,
    obj_shape: u32,
    assumptions: mut AssumptionTable,
    deps: &DepTable,
    current_epoch: u64,
): vm.Error!GlobalCellLookup {
    s := self.index.Get(key) else {
        fail vm.RangeError
    }
    old := self.cells.Get(s)
    vc := if old.validity_cell != InvalidCellId {
        try assumptions.ReplaceCell(old.validity_cell, deps, current_epoch)
    } else {
        try assumptions.AllocCell()
    }
    cell := FreshCell(key, val, attrs, obj_shape, vc)
    if !self.cells.Set(s, cell) {
        fail vm.RangeError
    }
    return GlobalCellLookup(slot: s, cell: cell)
}

/// Returns `cur` written with `new_val` (VC7): Uninitialized becomes Constant; a hoisted `Constant(Undefined)`
/// receiving its first non-Undefined value transitions to `Constant(new_val)`, and `Constant(Null)` receiving its
/// first Object transitions to `Constant(Object)` (monotone ranks, each replacing its validity cell); Constant stays
/// for the same value, else becomes ConstantType when kind and shape stay, else Mutable; ConstantType becomes Mutable
/// when they change. Leaving Uninitialized or Constant breaks the validity cell and takes a fresh one; becoming
/// Mutable breaks it for good.
Generalize(
    cur: GlobalPropertyCell,
    new_val: word.Value,
    obj_shape: u32,
    assumptions: mut AssumptionTable,
    deps: &DepTable,
    current_epoch: u64,
): vm.Error!GlobalPropertyCell {
    vk := ClassifyValueKind(new_val)
    sh := if vk == GlobalValueKind.Object { obj_shape } else { u32(0) }
    same_type := cur.value_kind == vk && cur.shape_id == sh
    var c := cur
    c.val = new_val
    c.value_kind = vk
    c.shape_id = sh
    if cur.state == GlobalCellState.Mutable || (cur.state == GlobalCellState.ConstantType && same_type) {
        return c
    }
    if cur.state == GlobalCellState.Constant && same_type && cur.val == new_val {
        return c
    }
    is_deferred_init := cur.state == GlobalCellState.Constant && (
        (cur.value_kind == GlobalValueKind.Undefined && vk != GlobalValueKind.Undefined) ||
        (cur.value_kind == GlobalValueKind.Null && vk == GlobalValueKind.Object)
    )
    if cur.state == GlobalCellState.Uninitialized || is_deferred_init || (cur.state == GlobalCellState.Constant && same_type) {
        c.state = if cur.state == GlobalCellState.Uninitialized || is_deferred_init { GlobalCellState.Constant } else { GlobalCellState.ConstantType }
        c.validity_cell = try assumptions.ReplaceCell(cur.validity_cell, deps, current_epoch)
        return c
    }
    _ = assumptions.InvalidateCell(cur.validity_cell, deps, current_epoch)
    c.state = GlobalCellState.Mutable
    c.validity_cell = InvalidCellId
    return c
}

/// Writes `new_val` into `key`'s live cell, generalizing its state (VC7). RangeError if absent; Unsupported if the cell
/// is initialized and not writable.
export GlobalCellTable.Write(
    mut self,
    key: u32,
    new_val: word.Value,
    obj_shape: u32,
    assumptions: mut AssumptionTable,
    deps: &DepTable,
    current_epoch: u64,
): vm.Error!GlobalCellLookup {
    slot := self.index.Get(key) else {
        fail vm.RangeError
    }
    return try self.WriteSlot(slot, new_val, obj_shape, assumptions, deps, current_epoch)
}

/// Writes `new_val` into the live cell at `slot`, which a Lookup just returned, as Write does without a second lookup.
export GlobalCellTable.WriteSlot(
    mut self,
    slot: u32,
    new_val: word.Value,
    obj_shape: u32,
    assumptions: mut AssumptionTable,
    deps: &DepTable,
    current_epoch: u64,
): vm.Error!GlobalCellLookup {
    cur := self.ReadAt(slot) else {
        fail vm.RangeError
    }
    if cur.state != GlobalCellState.Uninitialized && (cur.attrs & shape.AttrWritable) == 0 {
        fail vm.Unsupported
    }
    cell := try Generalize(cur, new_val, obj_shape, assumptions, deps, current_epoch)
    if !self.cells.Set(slot, cell) {
        fail vm.RangeError
    }
    return GlobalCellLookup(slot: slot, cell: cell)
}

/// Deletes `key`'s configurable live cell, breaking its validity cell (VC7). False if absent or not configurable.
export GlobalCellTable.Delete(
    mut self,
    key: u32,
    assumptions: mut AssumptionTable,
    deps: &DepTable,
    current_epoch: u64,
): bool {
    s := self.index.Get(key) else {
        return false
    }
    var cur := self.cells.Get(s)
    if (cur.attrs & shape.AttrConfigurable) == 0 {
        return false
    }
    _ = self.index.Remove(key)
    if cur.validity_cell != InvalidCellId {
        _ = assumptions.InvalidateCell(cur.validity_cell, deps, current_epoch)
    }
    cur.deleted = true
    cur.validity_cell = InvalidCellId
    cur.val = word.Undefined
    _ = self.cells.Set(s, cur)
    self.live = self.live -% 1
    return true
}

/// Consumes the table: both trusted-space tables go back to the OS.
export GlobalCellTable.Release(self) {
    GlobalCellTable(cells, len: _, index, live: _) := self
    index.Release()
    cells.Release()
}
