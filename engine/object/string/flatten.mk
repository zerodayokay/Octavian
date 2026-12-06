// Why: indexing or viewing a rope string requires flattening its leaves iteratively into one contiguous flat string and forwarding the rope cell.
// What: Leaves, NewLeaves, Leaves.Next, StrHeap.Flattened, and StrHeap.Flatten.
// How: walks rope leaves with an explicit depth-bounded stack (no recursion), copies bytes in order into a flat cell, and converts the rope cell into FormThin with a release store.

/// Entries of the explicit stack: a rope of depth d leaves at most d right children pending, plus the node in hand;
/// `tuning.MaxRopeDepth + 1`, which a test checks (an array length takes no conversion of the u16 target, E0705).
const StackCap: int = 65

/// A walk over a string's leaves, left to right, with an explicit stack: a rope pushes its right child under its left.
/// A rope deeper than T11 allows ends the walk early instead of overflowing the stack (no input reaches a panic);
/// T12's check reports such a rope.
export struct Leaves {
    stack: [StackCap]u32
    top: int
}

/// A walk over the leaves of string `src`.
export NewLeaves(src: u32): Leaves {
    var w := Leaves(stack: [0; StackCap], top: 1)
    w.stack[0] = src
    return w
}

/// The next leaf's span, or none at the end.
export Leaves.Next(mut self, cl: Cells): ?Span {
    for self.top > 0 {
        self.top -= 1
        cur := cl.Resolve(self.stack[self.top])
        if cur.form != FormRope {
            return cl.SpanIn(cur)
        }
        if self.top + 2 > StackCap {
            return none
        }
        self.stack[self.top] = cl.Word3(cur.idx)
        self.stack[self.top + 1] = cl.Ref(cur.idx)
        self.top += 2
    }
    return none
}

/// Copies the bytes of string `src` (any form) into cell `dst` (of `dst_size` bytes) at `dst_off`, and returns the
/// bytes written.
Cells.CopyInto(&self, src: u32, dst: u32, dst_size: u64, dst_off: u64): u64 {
    var leaves := NewLeaves(src)
    var at := dst_off
    for {
        span := leaves.Next(*self) else {
            break
        }
        self.CopyBytes(span.idx, span.size, span.off, dst, dst_size, at, span.len)
        at = at +% span.len
    }
    return at -% dst_off
}

/// T12: the flat or slice cell holding `idx`'s bytes, with its form. A rope is flattened once, in place (T6): later
/// reads go through its thin form to the flat result.
export StrHeap.Flattened(mut self, idx: u32): OutOfMemory!Resolved {
    cl := self.Cells()
    s := cl.Resolve(idx)
    if s.form != FormRope {
        return s
    }
    bytes := u64(cl.ByteLen(s.idx))
    units := u64(cl.Units(s.idx))
    flags := cl.Flags(s.idx) & (FlagAscii | FlagUtf8)
    flat := try self.AllocFlat(bytes, units, flags)
    out := self.Cells()
    _ = out.CopyInto(s.idx, flat, FlatCellSize(bytes), OffData)
    out.CheckCreated(flat)
    self.MakeThin(s, flat, FixedCellBytes)
    return Resolved(idx: flat, form: FormFlat)
}

/// T12: the cell `Flattened` gives.
export StrHeap.Flatten(mut self, idx: u32): OutOfMemory!u32 {
    s := try self.Flattened(idx)
    return s.idx
}

/// T6 and T14: turns private string `s` (a rope, or a flat or slice string being interned) of `size` bytes into a
/// thin string forwarding to flat `target`. Its `ref32` fields change through BR1's `ref32` barrier, so
/// snapshot-at-the-beginning logs both deleted edges; then word 3 records the size the cell keeps (OS6), a rope's
/// depth is cleared, and last the shape id is stored with release order (O2), so a reader that sees the thin form
/// sees its fields.
StrHeap.MakeThin(mut self, s: Resolved, target: u32, size: u64) {
    rope := s.form == FormRope
    _ = self.StoreRef(s.idx, OffRef, target)
    if rope {
        // A rope's right child is its second deleted edge.
        _ = self.StoreRef(s.idx, OffWord3, 0)
    }
    cl := self.Cells()
    _ = cl.bt.CellStoreRef32(cl.c, s.idx, FixedCellBytes, OffWord3, Trunc[u32](size))
    _ = cl.bt.CellStoreRef32(cl.c, s.idx, FixedCellBytes, OffWord3Hi, 0)
    if rope {
        _ = cl.bt.CellCasAux16(cl.c, s.idx, FixedCellBytes, cl.Depth(s.idx), 0)
    }
    _ = cl.bt.CellStoreShapeId(cl.c, s.idx, FixedCellBytes, FormThin)
}
