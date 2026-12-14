// Why: the marker, copier, sweeper, and evacuator need fast, fault-free cell sizing and traced-field iteration below oct_object.
// What: Layouts, CellPlan, FieldVisitor, FieldSecWord1, FieldSecFixed, FieldSecVar, FieldSecInlineSlot, Layouts.Plan, CellPlan.Fields, and CellPlan.FieldSection.
// How: reads internal layouts and dynamic ShapeTable/InstanceTypeTable metadata through a bounded CellReader, clamping within the containing block or large run and returning none if a corrupted cell cannot be sized safely.

import cage
import trusted

// The collector's view of a cell's layout: its size from word 0 and the layout's length field, and where its
// traced fields are. `oct_heap.walk` sizes cells the same way with fault reporting; it sits above halo,
// so the collector uses this lean form, leaving any cell it cannot size safely in place.
// it cannot size is the caller's to keep in place.
// OCT: duplicates walk's typed sizing layout walk until walk shares `CellPlan`.

/// The tables that give every cell's layout: the shape table and the instance-type table.
export plain view struct Layouts {
    export shapes: &trusted.ShapeTable
    export types: &trusted.InstanceTypeTable
}

/// A sized cell and its traced fields: its size; word 1's two `ref32` halves when it has them; the fixed
/// internal words' kinds; the variable part (kind, units, padded bytes); the inline property slots.
export struct CellPlan {
    /// The cell's size in bytes.
    export bytes: u64
    /// True for a filler (AL2), which holds no field.
    export filler: bool
    /// Instance type id (0 for a filler, 1..255 for internal layouts, dynamic shape's instance_type otherwise).
    export instance_type: u16
    header: u64
    word1_refs: bool
    fixed: u32
    kinds: [8]u8
    var_kind: u8
    var_count: u32
    var_bytes: u64
    slots: u32
}

/// What `CellPlan.Fields` hands its visitor: the byte offset of each traced field, in address order.
export interface FieldVisitor {
    /// A value word at byte `off`.
    ValueField(mut self, off: u64)
    /// A `ref32` field at byte `off`.
    Ref32Field(mut self, off: u64)
}

const NoKinds: [8]u8 = [0, 0, 0, 0, 0, 0, 0, 0]

/// A filler's plan (AL2): `bytes` with no field.
FillerPlan(bytes: u64): CellPlan {
    return CellPlan(bytes: bytes, filler: true, instance_type: 0, header: 8, word1_refs: false, fixed: 0, kinds: NoKinds, var_kind: trusted.VarNone, var_count: 0, var_bytes: 0, slots: 0)
}

/// The plan of the cell whose header `r` read (HV4's one check made, `r` sized to the header): a filler by its tag,
/// an internal layout by its id (ids 1 to 255), else a live shape's instance type and inline slots. None when
/// the cell cannot be sized (a corrupt header, or a cell that would end past `limit`), which no input reaches in a sound
/// heap. `limit` is the exclusive end (cage index, distance taken wrapping) of what holds the cell: its block's end, or
/// its large run's (`OldLimit`); it bounds the fixed part before the length field is read and the whole cell after.
export Layouts.Plan(&self, r: &trusted.CellReader, idx: u32, limit: u32): ?CellPlan {
    sid := r.U32(cage.OffShapeId)
    if sid == trusted.InvalidShapeId {
        return FillerPlanOf(r, idx, limit)
    }
    if sid < trusted.FirstDynamicShapeId {
        t := self.types.Get(Trunc[u16](sid))
        if u32(t.instance_type) != sid || (t.flags & trusted.InstFlagInternalLayout) == 0 {
            return none
        }
        return TypedPlan(r, idx, limit, &t, 0)
    }
    shape := self.shapes.RefExact(sid) else {
        return none
    }
    rec := shape.Record()
    t := self.types.Get(rec.instance_type)
    if !t.IsValid() || t.instance_type != rec.instance_type || (t.flags & trusted.InstFlagInternalLayout) != 0 {
        return none
    }
    return TypedPlan(r, idx, limit, &t, u32(rec.inline_cap))
}

/// A filler's size: 8 bytes for the 8-byte tag, else the granule count in word 1 (AL2).
FillerPlanOf(r: &trusted.CellReader, idx: u32, limit: u32): ?CellPlan {
    tag := r.U8(cage.OffAux8)
    if tag == InternalLayoutFiller8 {
        return some(FillerPlan(8))
    }
    if tag != InternalLayoutFillerVar || limit -% idx < 2 {
        return none
    }
    w1 := r.Resize(cage.ObjectHeaderBytes) else {
        return none
    }
    g := w1.U32(cage.OffElements)
    if g < 2 || g > limit -% idx {
        return none
    }
    return some(FillerPlan(u64(g) << 3))
}

/// The plan of a cell of instance type `t` with `slots` inline slots: its fixed size, plus a variable part its count
/// field gives (O1, `InstanceTypeDesc.VarBytes`); none when it would end past `limit`.
TypedPlan(r: &trusted.CellReader, idx: u32, limit: u32, t: &trusted.InstanceTypeDesc, slots: u32): ?CellPlan {
    fixed := u32(t.fixed_internal_words)
    if Cast[int](fixed) > trusted.MaxFixedInternalWords {
        return none
    }
    min_bytes := t.CellSize(0)
    var count: u32 = 0
    var var_bytes: u64 = 0
    if t.var_kind != trusted.VarNone {
        if !t.VarRuleValid() || u64(limit -% idx) < (min_bytes >> 3) {
            return none
        }
        part := r.Resize(min_bytes) else {
            return none
        }
        count = part.U32(u64(t.var_count_offset))
        var_bytes = t.VarBytes(count) else {
            return none
        }
    }
    bytes := min_bytes +% var_bytes +% (u64(slots) << 3)
    // HV4: the whole cell ends by `limit`, so every reader and writer of a plan stays inside the cell's block or large
    // run whatever its count field or shape id claims. One compare: `bytes -% 1` also refuses 0. No term wraps (a
    // count is 32 bits, a unit at most 8 and a presence bitmap at most 2^29 bytes, so `var_bytes` < 2^36), and the
    // room is below 2^35 = `cage.UsableCageSize`, so this bound is tighter than the cage's.
    if bytes -% 1 >= (u64(limit -% idx) << 3) {
        return none
    }
    no_word1 := (t.flags & trusted.InstFlagNoWord1) != 0
    return some(CellPlan(
        bytes: bytes,
        filler: false,
        instance_type: t.instance_type,
        header: if no_word1 { cage.CellHeaderBytes } else { cage.ObjectHeaderBytes },
        word1_refs: !no_word1 && t.has_word1_refs != 0,
        fixed: fixed,
        kinds: t.field_kinds,
        var_kind: t.var_kind,
        var_count: count,
        var_bytes: var_bytes,
        slots: slots,
    ))
}

/// True when this cell has zero strong reference fields and is not a weak reference/collection/table cell,
/// allowing `Marker.Trace` to skip full-cell `Resize` and `TraceCellWith` dispatch (e.g., `LayoutInt32Store`, flat strings).
export CellPlan.IsPointerFree(&self): bool {
    if self.filler || self.word1_refs || self.slots != 0 {
        return false
    }
    if self.instance_type == WeakRefType || self.instance_type == WeakMapType ||
        self.instance_type == WeakSetType || self.instance_type == FinalizationRegistryType ||
        u32(self.instance_type) == AnyStoreLayout {
        return false
    }
    k := self.var_kind
    if k == trusted.VarRef32 || k == trusted.VarCaptures || k == trusted.VarSlots || k == trusted.VarElements {
        return false
    }
    for i in 0..Cast[int](self.fixed) {
        if self.kinds[i] != trusted.FieldKindRaw {
            return false
        }
    }
    return true
}

/// Hands `v` the offset of every traced field of the cell in bytes `[from, to)`, in address order: word 1's `ref32`
/// halves, the fixed words by kind, the variable part by kind, and the inline slots. A carded store's dirty
/// lines (BR6) pass their range; a whole cell passes `[0, bytes)`.
export CellPlan.Fields[V: FieldVisitor](&self, from: u64, to: u64, v: mut V) {
    if self.filler {
        return
    }
    if self.word1_refs {
        Ref32In(cage.OffElements, from, to, mut *v)
        Ref32In(cage.OffOverflow, from, to, mut *v)
    }
    var off := self.header
    for i in 0..Cast[int](self.fixed) {
        k := self.kinds[i]
        if k == trusted.FieldKindValue {
            ValueIn(off, from, to, mut *v)
        } else if k == trusted.FieldKindRef32Lo || k == trusted.FieldKindRef32Pair {
            Ref32In(off, from, to, mut *v)
        }
        if k == trusted.FieldKindRef32Hi || k == trusted.FieldKindRef32Pair {
            Ref32In(off +% 4, from, to, mut *v)
        }
        off = off +% 8
    }
    self.VarFields(off, from, to, mut *v)
    off = off +% self.var_bytes
    var s: u32 = 0
    for s < self.slots {
        ValueIn(off, from, to, mut *v)
        off = off +% 8
        s = s +% 1
    }
}

/// The variable part's traced units from byte `start`: value words for captures, slots and elements, `ref32`s for
/// `VarRef32`, none for raw kinds. Only the units inside `[from, to)` are visited, found by arithmetic.
CellPlan.VarFields[V: FieldVisitor](&self, start: u64, from: u64, to: u64, v: mut V) {
    k := self.var_kind
    unit: u64 = if k == trusted.VarRef32 { 4 } else { 8 }
    if k != trusted.VarRef32 && k != trusted.VarCaptures && k != trusted.VarSlots && k != trusted.VarElements {
        return
    }
    end := start +% (u64(self.var_count) *% unit)
    var off := start
    if from > start {
        off = start +% (((from -% start) +% unit -% 1) / unit) *% unit
    }
    for off < end && off < to {
        if k == trusted.VarRef32 {
            v.Ref32Field(off)
        } else {
            v.ValueField(off)
        }
        off = off +% unit
    }
}

/// Traced field section kinds returned by `CellPlan.FieldSection` for heap-walk edge classification (HW1).
export const FieldSecWord1: u8 = 0
/// Traced field in the fixed internal words section.
export const FieldSecFixed: u8 = 1
/// Traced field in the variable part (`var_kind` gives `VarCaptures`, `VarSlots`, `VarElements`, or `VarRef32`).
export const FieldSecVar: u8 = 2
/// Traced field in the inline property slots section.
export const FieldSecInlineSlot: u8 = 3

/// Classifies byte offset `off` within this cell plan into `(section, index, var_kind)` (HW1).
export CellPlan.FieldSection(&self, off: u64): (section: u8, index: u32, var_kind: u8) {
    if self.word1_refs && (off == cage.OffElements || off == cage.OffOverflow) {
        idx: u32 = if off == cage.OffElements { 0 } else { 1 }
        return (section: FieldSecWord1, index: idx, var_kind: trusted.VarNone)
    }
    fixed_end := self.header +% (u64(self.fixed) << 3)
    if off >= self.header && off < fixed_end {
        idx := Trunc[u32]((off -% self.header) >> 3)
        return (section: FieldSecFixed, index: idx, var_kind: trusted.VarNone)
    }
    var_end := fixed_end +% self.var_bytes
    if off >= fixed_end && off < var_end {
        unit: u64 = if self.var_kind == trusted.VarRef32 { 4 } else { 8 }
        idx := Trunc[u32]((off -% fixed_end) / unit)
        return (section: FieldSecVar, index: idx, var_kind: self.var_kind)
    }
    idx := Trunc[u32]((off -% var_end) >> 3)
    return (section: FieldSecInlineSlot, index: idx, var_kind: trusted.VarNone)
}

ValueIn[V: FieldVisitor](off: u64, from: u64, to: u64, v: mut V) {
    if off >= from && off < to {
        v.ValueField(off)
    }
}

Ref32In[V: FieldVisitor](off: u64, from: u64, to: u64, v: mut V) {
    if off >= from && off < to {
        v.Ref32Field(off)
    }
}
