// Why: Partial escape analysis needs shape capacities, field offsets, alias classes, and shape transitions without coupling directly to object-system internals.
// What: PeaMaxFields, PeaMaxShapes, PeaLayout, and PeaShape / PeaShapes helpers.
// How: Queries PeaLayout once at pass start for shapes referenced by the graph and caches up to PeaMaxShapes descriptors in a compact array for fast lookup during analysis.

import helios_ir
import layout

/// The most fields a virtual object has (a target): a shape with more is not scalar-replaced.
export const PeaMaxFields: int = 16

/// The most distinct shapes one compile's escape analysis models (a target).
export const PeaMaxShapes: int = 64

/// Object layouts as escape analysis sees them (01 S1, S13).
export interface PeaLayout {
    /// The number of in-object fields of shape `s`, or none when the analysis cannot model it (an unknown or
    /// dictionary shape).
    FieldCount(&self, s: u64): ?int
    /// The byte offset of field `i` of shape `s`, `i < FieldCount(s)`.
    FieldOffset(&self, s: u64, i: int): u64
    /// The location set a store to field `i` of shape `s` writes.
    FieldLocs(&self, s: u64, i: int): helios_ir.LocSet
    /// True when the immutable transition table takes shape `from` to shape `to` by adding properties (S1).
    Transition(&self, from: u64, to: u64): bool
    /// The byte offset of an object's 32-bit shape id: lowering's `SetShape` stores a `ConstInt32` here.
    ShapeOffset(&self): u64
    /// The byte offset of an array's length field.
    LengthOffset(&self): u64
    /// The byte offset of an array's elements-store field.
    ElementsOffset(&self): u64
    /// The location set a load of an array's elements-store field reads.
    ElementsLocs(&self): helios_ir.LocSet
}

// One modelled shape: its id and its run of fields in the table's pools.
struct PeaShape {
    id: u64
    at: u32
    n: u32
}

/// The shapes one compile names, with the layout's answers.
export view struct PeaShapes {
    shapes: List[PeaShape]
    offsets: List[u64]
    locs: List[helios_ir.LocSet]
    // trans[i * n + j], n shapes: shape i transitions to shape j (and j's fields extend i's); made by
    // `PeaShapesLink` once every shape is in.
    trans: mut []bool
    shape_off: u64
    length_off: u64
    elements_off: u64
    elements_locs: helios_ir.LocSet
}

// A table with no shapes yet, with the layout's fixed offsets.
PeaShapesNew[L: PeaLayout](a: &Arena, lay: &L): layout.CompileError!PeaShapes from a {
    return PeaShapes(
        shapes: List[PeaShape].New(a),
        offsets: List[u64].New(a),
        locs: List[helios_ir.LocSet].New(a),
        trans: try PeaFlags(a, 0),
        shape_off: lay.ShapeOffset(),
        length_off: lay.LengthOffset(),
        elements_off: lay.ElementsOffset(),
        elements_locs: lay.ElementsLocs(),
    )
}

// The index of shape `id`, or -1.
PeaShapes.Find(&self, id: u64): int {
    for i, s in &self.shapes {
        if s.id == id {
            return i
        }
    }
    return -1
}

// Adds shape `id` (once) and returns its index, or -1 when the layout does not model it or the table is full.
PeaShapesAdd[L: PeaLayout](t: mut PeaShapes, lay: &L, id: u64): layout.CompileError!int {
    found := t.Find(id)
    if found >= 0 {
        return found
    }
    if t.shapes.Len() >= PeaMaxShapes {
        return -1
    }
    n := lay.FieldCount(id) else { return -1 }
    if n < 0 || n > PeaMaxFields {
        return -1
    }
    at := Trunc[u32](t.offsets.Len())
    for i in 0..n {
        t.offsets.Push(lay.FieldOffset(id, i)) else { fail helios_ir.LimitError() }
        t.locs.Push(lay.FieldLocs(id, i)) else { fail helios_ir.LimitError() }
    }
    t.shapes.Push(PeaShape(id: id, at: at, n: Trunc[u32](n))) else { fail helios_ir.LimitError() }
    return t.shapes.Len() - 1
}

// Records every transition the layout allows among the table's shapes whose fields extend the source's (S13: a
// child shape appends to its parent's descriptors), so a virtual object keeps its slots across a transition.
PeaShapesLink[L: PeaLayout](t: mut PeaShapes, a: &Arena into t, lay: &L): layout.CompileError!void {
    n := t.shapes.Len()
    t.trans = try PeaFlags(a, n * n)
    for i in 0..n {
        for j in 0..n {
            from := t.shapes[i]
            to := t.shapes[j]
            if i != j && lay.Transition(from.id, to.id) && t.Extends(from, to) {
                t.trans[i * n + j] = true
            }
        }
    }
}

// The most slots an object born with shape index `s` can need: the largest shape that extends it.
PeaShapes.Capacity(&self, s: u32): int {
    from := self.shapes[int(s)]
    var best := int(from.n)
    for to in &self.shapes {
        if int(to.n) > best && self.Extends(from, *to) {
            best = int(to.n)
        }
    }
    return best
}

// True when `to`'s fields begin with `from`'s, offset for offset.
PeaShapes.Extends(&self, from: PeaShape, to: PeaShape): bool {
    if to.n < from.n {
        return false
    }
    for k in 0..int(from.n) {
        if self.offsets[int(from.at) + k] != self.offsets[int(to.at) + k] {
            return false
        }
    }
    return true
}

// The field count of shape index `s`.
PeaShapes.Count(&self, s: u32): int {
    return int(self.shapes[int(s)].n)
}

// The slot of the field at byte offset `off` of shape index `s`, or -1.
PeaShapes.Slot(&self, s: u32, off: u64): int {
    sh := self.shapes[int(s)]
    for k in 0..int(sh.n) {
        if self.offsets[int(sh.at) + k] == off {
            return k
        }
    }
    return -1
}

// The byte offset and location set of slot `k` of shape index `s`.
PeaShapes.Offset(&self, s: u32, k: int): u64 {
    return self.offsets[int(self.shapes[int(s)].at) + k]
}

PeaShapes.Locs(&self, s: u32, k: int): helios_ir.LocSet {
    return self.locs[int(self.shapes[int(s)].at) + k]
}

// The shape id of shape index `s`.
PeaShapes.Id(&self, s: u32): u64 {
    return self.shapes[int(s)].id
}

// True when shape index `from` transitions to shape index `to`.
PeaShapes.Moves(&self, from: u32, to: u32): bool {
    return self.trans[int(from) * self.shapes.Len() + int(to)]
}

// LowEmitStore's SetShape writes the 32-bit id, not the rest of header word 0.
PeaShapeStore(g: &helios_ir.Graph, n: helios_ir.NodeId, off: u64): ?u64 {
    if g.Op(n) != helios_ir.Op.StoreField || g.NodeAt(n).imm != off || g.InputCount(n) != 2 {
        return none
    }
    id := PeaConstOf(g, g.Input(n, 1), helios_ir.Op.ConstInt32) else { return none }
    return some(id & 0xFFFF_FFFF)
}
