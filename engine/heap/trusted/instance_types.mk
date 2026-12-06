// Why: every internal and JS object layout needs a compact trusted-space descriptor telling Halo and heap walks its fixed fields and variable sizing rule.
// What: InstanceTypeDesc, InvalidInstanceTypeDesc, InstanceTypeTable, FieldKind* constants, InstFlag* constants, and Var* constants.
// How: stores up to 8 fixed word kinds plus a variable count offset, unit size, and kind in a growable TrustedTable indexed by 16-bit instance type id.

import oct_base.bits
import oct_platform.vm

/// Maximum number of fixed 8-byte internal words described directly in an InstanceTypeDesc.
export const MaxFixedInternalWords: int = 8

/// Default reserved capacity of the cluster instance-type table (power of two).
export const DefaultInstanceTypeTableMax: u32 = 256

/// Default initial committed capacity of the instance-type table (power of two).
export const DefaultInstanceTypeTableInit: u32 = 128

/// Field kind: untraced 8-byte raw word (table index, count, byte offset, data-cage offset).
export const FieldKindRaw: u8 = 0

/// Field kind: traced 8-byte tagged Value word.
export const FieldKindValue: u8 = 1

/// Field kind: 8-byte word whose low 32 bits hold a traced ref32 and high 32 bits are raw.
export const FieldKindRef32Lo: u8 = 2

/// Field kind: 8-byte word whose high 32 bits hold a traced ref32 and low 32 bits are raw.
export const FieldKindRef32Hi: u8 = 3

/// Field kind: 8-byte word holding two traced 32-bit ref32 halves (e.g. object word 1).
export const FieldKindRef32Pair: u8 = 4

/// Instance-type flag bit 1: exotic-get semantics (PR4, EX1..EX10).
export const InstFlagExoticGet: u8 = 1 << 1

/// Instance-type flag bit 2: engine-internal layout (ids 1..255).
export const InstFlagInternalLayout: u8 = 1 << 2

/// Instance-type flag bit 3: 8-byte cell header only (no object word 1; e.g. Cell CL3 or Filler8).
export const InstFlagNoWord1: u8 = 1 << 3

/// Instance-type flag bit 4: the variable part takes at least one word, so the cell is at least `CellSize(0) + 8`
/// bytes: a flat inline string's minimum of 32, whose 0 to 8 bytes fill one word.
export const InstFlagVarMinWord: u8 = 1 << 4

/// Instance-type flag bit 5: a presence bitmap of one bit per unit, in 32-bit words, follows the units (for
/// holey Int32 element stores).
export const InstFlagVarPresence: u8 = 1 << 5

/// Variable part kind: none, the layout is fixed-size (O1).
export const VarNone: u8 = 0

/// Variable part kind: `value` words in capture positions, a function's k captures (CL1, O9), where V7 allows an
/// Object-tagged word naming a closure cell.
export const VarCaptures: u8 = 1

/// Variable part kind: `value` words that are property slots, an overflow store's (O7), JavaScript-visible (V7).
export const VarSlots: u8 = 2

/// Variable part kind: `value` elements of an `Any` store (E3, E4), JavaScript-visible except the hole (V7, E8).
export const VarElements: u8 = 3

/// Variable part kind: `ref32` fields (a `Ref32` elements store's slots).
export const VarRef32: u8 = 4

/// Variable part kind: raw units the tracer never reads (string bytes, Int32 or Double elements, BigInt digits).
export const VarRaw: u8 = 5

/// Variable part kind: the count is the whole cell's size in bytes, a multiple of 8 and at least the fixed size, and
/// the bytes past the fixed part are raw: a thin string keeps the size of the cell it replaced.
/// Its unit is 1.
export const VarSizeBytes: u8 = 6

/// Per-instance-type internal-field descriptor stored in trusted space. A
/// variable layout's sizing rule is (count offset, unit size, kind): a raw 32-bit count of `var_unit`-byte units at
/// `var_count_offset` inside the fixed part, the units following the fixed internal words padded to 8 bytes, so each
/// owning module registers its layout without changing the heap walk. Two flags and one kind cover the layouts
/// the triple cannot: a minimum of one variable word, a presence bitmap after the units, and a count that is the
/// cell's size in bytes.
export struct InstanceTypeDesc {
    /// Registered instance type id (0 for empty/invalid entry).
    export instance_type: u16
    /// Number of fixed 8-byte internal words following object word 1 (or word 0 when InstFlagNoWord1 is set).
    export fixed_internal_words: u8
    /// Instance-type behavior flags (InstFlagExoticGet, InstFlagInternalLayout, InstFlagNoWord1).
    export flags: u8
    /// Byte offset of the raw 32-bit count of variable units when `var_kind != VarNone`, else 0.
    export var_count_offset: u8
    /// Non-zero when this type carries object word 1 (`elements (ref32) | overflow (ref32)`).
    export has_word1_refs: u8
    /// Bytes per variable unit (1, 2, 4 or 8; 8 for the `value` kinds, 4 for `VarRef32`), else 0.
    export var_unit: u8
    /// What the variable units are (`VarNone` .. `VarSizeBytes`).
    export var_kind: u8
    /// Field-kind map for each fixed 8-byte internal word `0..fixed_internal_words-1`.
    export field_kinds: [8]u8
}

/// Sentinel empty/invalid InstanceTypeDesc stored at slot 0 and every unpopulated entry (SX8).
export const InvalidInstanceTypeDesc: InstanceTypeDesc = InstanceTypeDesc(
    instance_type: 0,
    fixed_internal_words: 0,
    flags: 0,
    var_count_offset: 0,
    has_word1_refs: 0,
    var_unit: 0,
    var_kind: 0,
    field_kinds: [0, 0, 0, 0, 0, 0, 0, 0],
)

/// Returns true iff this descriptor represents a registered instance type.
export InstanceTypeDesc.IsValid(&self): bool {
    return self.instance_type != 0
}

/// Returns the field kind of internal word `word_idx`, or FieldKindRaw if out of bounds.
export InstanceTypeDesc.FieldKindAt(&self, word_idx: int): u8 {
    if word_idx < 0 || word_idx >= Cast[int](self.fixed_internal_words) || word_idx >= MaxFixedInternalWords {
        return FieldKindRaw
    }
    return self.field_kinds[word_idx]
}

/// Returns true when the variable part's rule is well formed: a known kind with its unit size, and a 4-aligned count
/// inside the fixed part (O1); true for a fixed-size layout.
export InstanceTypeDesc.VarRuleValid(&self): bool {
    k := self.var_kind
    if k == VarNone {
        return self.var_unit == 0 && self.var_count_offset == 0 && (self.flags & (InstFlagVarMinWord | InstFlagVarPresence)) == 0
    }
    unit_ok := if k == VarRaw {
        self.var_unit == 1 || self.var_unit == 2 || self.var_unit == 4 || self.var_unit == 8
    } else if k == VarSizeBytes {
        // The size word fixes the whole cell, so neither the minimum word nor a presence bitmap applies.
        self.var_unit == 1 && (self.flags & (InstFlagVarMinWord | InstFlagVarPresence)) == 0
    } else if k == VarRef32 {
        self.var_unit == 4
    } else {
        k <= VarElements && self.var_unit == 8
    }
    off := u64(self.var_count_offset)
    return unit_ok && off >= 8 && (off & 3) == 0 && off +% 4 <= self.CellSize(0)
}

/// Returns true when the variable part's count lies in untraced bytes: word 1 of a layout whose word 1 holds
/// no `ref32`s, or a fixed word, or the raw half of one, that the tracer never reads. Checked at registration only;
/// a well-formed rule is enough for the walk to read the count safely.
InstanceTypeDesc.CountUntraced(&self): bool {
    off := u64(self.var_count_offset)
    hdr: u64 = if (self.flags & InstFlagNoWord1) != 0 { 8 } else { 16 }
    if off < hdr {
        return self.has_word1_refs == 0
    }
    rel := off -% hdr
    kind := self.FieldKindAt(Cast[int](rel >> 3))
    high := (rel & 4) != 0
    return kind == FieldKindRaw || (kind == FieldKindRef32Lo && high) || (kind == FieldKindRef32Hi && !high)
}

/// Bytes of a variable part whose count field reads `count`, padded to whole 8-byte words (O1): the units, then the
/// presence bitmap's 32-bit words when the type has one, at least one word when the type asks for it; for
/// `VarSizeBytes`, the cell's size past its fixed part. None when a size word is not a whole cell of at least the
/// fixed size, which a heap walk reports. u64 arithmetic on a u32 count, so no count overflows it (CS20).
export InstanceTypeDesc.VarBytes(&self, count: u32): ?u64 {
    if self.var_kind == VarSizeBytes {
        fixed := self.CellSize(0)
        if (count & 7) != 0 || u64(count) < fixed {
            return none
        }
        return some(u64(count) -% fixed)
    }
    var n := u64(count) *% u64(self.var_unit)
    if (self.flags & InstFlagVarPresence) != 0 {
        n = n +% (((u64(count) +% 31) >> 5) << 2)
    }
    n = (n +% 7) & ~u64(7)
    if n == 0 && (self.flags & InstFlagVarMinWord) != 0 {
        return some(8)
    }
    return some(n)
}

/// Computes the base cell byte size (word 0 + optional word 1 + fixed internal words + `extra_words` 8-byte words) (O1, O9, CS20).
export InstanceTypeDesc.CellSize(&self, extra_words: u32): u64 {
    if !self.IsValid() {
        return 0
    }
    hdr_bytes: u64 = if (self.flags & InstFlagNoWord1) != 0 { 8 } else { 16 }
    internal_bytes := u64(self.fixed_internal_words) << 3
    extra_bytes := u64(extra_words) << 3
    return hdr_bytes +% internal_bytes +% extra_bytes
}

/// Trusted-space instance-type table backed by vm.TrustedTable[InstanceTypeDesc].
/// Stored in oct_heap.trusted and populated by oct_object.cell at cluster initialization.
export linear struct InstanceTypeTable {
    table: vm.TrustedTable[InstanceTypeDesc]
}

/// Creates a new InstanceTypeTable with power-of-two `max_types` and `init_types`.
export InstanceTypeTable.New(max_types: u32, init_types: u32): vm.Error!InstanceTypeTable {
    if max_types < 2 || !bits.IsPowerOfTwo(u64(max_types)) {
        fail vm.Misaligned
    }
    if init_types < 2 || init_types > max_types || !bits.IsPowerOfTwo(u64(init_types)) {
        fail vm.Misaligned
    }
    tbl := try vm.TrustedTable[InstanceTypeDesc].New(max_types, init_types, InvalidInstanceTypeDesc)
    return InstanceTypeTable(table: tbl)
}

/// Creates an InstanceTypeTable with default capacities (256 max, 128 initial).
export InstanceTypeTable.NewDefault(): vm.Error!InstanceTypeTable {
    return try InstanceTypeTable.New(DefaultInstanceTypeTableMax, DefaultInstanceTypeTableInit)
}

/// Registers `desc` at `desc.instance_type`, growing the underlying TrustedTable if needed. A variable layout's
/// rule must be well formed and count in untraced bytes (O1, QR6).
export InstanceTypeTable.Register(mut self, desc: InstanceTypeDesc): vm.Error!void {
    if !desc.IsValid() || Cast[int](desc.fixed_internal_words) > MaxFixedInternalWords || !desc.VarRuleValid() {
        fail vm.RangeError
    }
    if desc.var_kind != VarNone && !desc.CountUntraced() {
        fail vm.RangeError
    }
    idx := u32(desc.instance_type)
    if idx >= self.table.MaxLen() {
        fail vm.RangeError
    }
    for idx >= self.table.CommittedLen() {
        _ = try self.table.Grow(InvalidInstanceTypeDesc)
    }
    if !self.table.Set(idx, desc) {
        fail vm.RangeError
    }
}

/// Looks up the InstanceTypeDesc for `instance_type` through TrustedTable.Get masking (SX8, O9).
export InstanceTypeTable.Get(&self, instance_type: u16): InstanceTypeDesc {
    return self.table.Get(u32(instance_type))
}

/// Returns the committed entry count of this InstanceTypeTable.
export InstanceTypeTable.CommittedLen(&self): u32 {
    return self.table.CommittedLen()
}

/// Releases the underlying TrustedTable reservation.
export InstanceTypeTable.Release(self) {
    InstanceTypeTable(table) := self
    table.Release()
}
