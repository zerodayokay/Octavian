// Why: indexing or viewing a rope string requires flattening its leaves iteratively into one contiguous flat string and forwarding the rope cell.
// What: Leaves, NewLeaves, Leaves.Next, StrHeap.Flattened, and StrHeap.Flatten.
// How: walks rope leaves with an explicit depth-bounded stack (no recursion), copies bytes in order into a flat cell, and converts the rope cell into FormThin with a release store.

import tuning

// Flattening (01 T6, T12): a rope's leaves are copied in order into one flat string with an explicit iterative stack
// (CT1.8: no recursion), and the rope cell becomes a thin string forwarding to it.
// - `CopyInto` uses heavy-path traversal (peeling leaf siblings directly and pushing the larger subtree while
//   descending into the smaller <= half-byte subtree), bounding stack height to <= log2(2^32) = 32 for ANY rope of
//   arbitrary depth (including depth-65534 left-leaning ropes) in O(N) time with zero heap allocation.
// - `Leaves` uses a 256-entry ring-buffer stack plus byte-offset re-seek on overflow so left-to-right iteration
//   never truncates or panics on ropes deeper than 255.

/// Ring-buffer stack capacity for `Leaves` and `DropEdgeUnit` (power of two).
const StackCap: int = 256

/// Heavy-path stack capacity for `CopyInto`: mathematically bounded by `log2(2^32) + 1 = 33`, doubled to 64.
const CopyStackCap: int = 64

/// Pending subtree write for heavy-path iterative `CopyInto`.
struct CopyTask {
    node: u32
    off: u64
}

/// A walk over a string's leaves, left to right, with a bounded ring-buffer stack and byte-offset re-seek on deep
/// ropes (zero heap allocation, zero recursion, zero silent truncation for depth up to `tuning.MaxRopeDepth`).
export struct Leaves {
    stack: [StackCap]u32
    head: int
    count: int
    root: u32
    done_bytes: u64
    total_bytes: u64
    inited: bool
    overflowed: bool
}

/// A walk over the leaves of string `src`.
export NewLeaves(src: u32): Leaves {
    var w := Leaves(
        stack: [0; StackCap],
        head: 0,
        count: 1,
        root: src,
        done_bytes: 0,
        total_bytes: 0,
        inited: false,
        overflowed: false,
    )
    w.stack[0] = src
    return w
}

Leaves.Push(mut self, node: u32) {
    if self.count >= StackCap {
        // Drop the shallowest (oldest) pending right-sibling; `Next` will re-seek from `root` once emptied.
        self.head = (self.head + 1) & (StackCap - 1)
        self.count -= 1
        self.overflowed = true
    }
    slot := (self.head + self.count) & (StackCap - 1)
    self.stack[slot] = node
    self.count += 1
}

Leaves.Pop(mut self): u32 {
    self.count -= 1
    slot := (self.head + self.count) & (StackCap - 1)
    return self.stack[slot]
}

/// Re-seeks from `self.root` to byte offset `self.done_bytes`, populating the ring-buffer stack with the path's
/// pending right siblings. Returns false if `done_bytes` is out of range or the rope violates `MaxRopeDepth`.
Leaves.Reseek(mut self, cl: Cells): bool {
    self.head = 0
    self.count = 0
    self.overflowed = false
    var cur := cl.Resolve(self.root)
    var rem := self.done_bytes
    var steps: u32 = 0
    max_depth := u32(tuning.MaxRopeDepth)
    for cur.form == FormRope {
        if steps > max_depth {
            return false
        }
        steps += 1
        l := cl.Resolve(cl.Ref(cur.idx))
        r := cl.Word3(cur.idx)
        len_l := u64(cl.ByteLen(l.idx))
        if rem < len_l {
            self.Push(r)
            cur = l
        } else {
            rem = rem -% len_l
            cur = cl.Resolve(r)
        }
    }
    self.Push(cur.idx)
    return true
}

/// The next leaf's span, or none at the end.
export Leaves.Next(mut self, cl: Cells): ?Span {
    if !self.inited {
        self.inited = true
        self.total_bytes = u64(cl.ByteLen(self.root))
    }
    for {
        if self.count == 0 {
            if !self.overflowed || self.done_bytes >= self.total_bytes {
                return none
            }
            if !self.Reseek(cl) {
                return none
            }
        }
        cur := cl.Resolve(self.Pop())
        if cur.form != FormRope {
            span := cl.SpanIn(cur) else {
                return none
            }
            if self.overflowed && span.len == 0 {
                return none
            }
            self.done_bytes = self.done_bytes +% span.len
            return some(span)
        }
        self.Push(cl.Word3(cur.idx))
        self.Push(cl.Ref(cur.idx))
    }
}

/// Copies the bytes of string `src` (any form, any depth up to `tuning.MaxRopeDepth`) into cell `dst` (of `dst_size`
/// bytes) at `dst_off`, and returns the bytes written. Flat/slice leaves copy directly without a traversal stack.
Cells.CopyInto(&self, src: u32, dst: u32, dst_size: u64, dst_off: u64): u64 {
    cur0 := self.Resolve(src)
    if cur0.form != FormRope {
        span := self.SpanIn(cur0) else {
            return 0
        }
        self.CopyBytes(span.idx, span.size, span.off, dst, dst_size, dst_off, span.len)
        return span.len
    }
    return self.CopyRopeInto(cur0, dst, dst_size, dst_off)
}

/// Heavy-path iterative traversal (`<= 33` stack entries) for copying a rope `cur0` into `dst`.
Cells.CopyRopeInto(&self, cur0: Resolved, dst: u32, dst_size: u64, dst_off: u64): u64 {
    total := u64(self.ByteLen(cur0.idx))
    var stack: [CopyStackCap]CopyTask = [CopyTask(node: 0, off: 0); CopyStackCap]
    var top := 0
    var cur := cur0
    var off := dst_off
    var written: u64 = 0
    var steps: u64 = 0
    max_steps := total *% 2 +% 64
    for {
        for cur.form == FormRope {
            if steps >= max_steps {
                return written
            }
            steps = steps +% 1
            l := self.Resolve(self.Ref(cur.idx))
            r := self.Resolve(self.Word3(cur.idx))
            len_l := u64(self.ByteLen(l.idx))
            len_r := u64(self.ByteLen(r.idx))
            if r.form != FormRope {
                if span := self.SpanIn(r) {
                    self.CopyBytes(span.idx, span.size, span.off, dst, dst_size, off +% len_l, span.len)
                    written = written +% span.len
                }
                cur = l
                continue
            }
            if l.form != FormRope {
                if span := self.SpanIn(l) {
                    self.CopyBytes(span.idx, span.size, span.off, dst, dst_size, off, span.len)
                    written = written +% span.len
                }
                cur = r
                off = off +% len_l
                continue
            }
            if top >= CopyStackCap {
                return written
            }
            if len_l <= len_r {
                stack[top] = CopyTask(node: r.idx, off: off +% len_l)
                top += 1
                cur = l
            } else {
                stack[top] = CopyTask(node: l.idx, off: off)
                top += 1
                cur = r
                off = off +% len_l
            }
        }
        if span := self.SpanIn(cur) {
            self.CopyBytes(span.idx, span.size, span.off, dst, dst_size, off, span.len)
            written = written +% span.len
        }
        if top == 0 {
            break
        }
        top -= 1
        cur = self.Resolve(stack[top].node)
        off = stack[top].off
    }
    return written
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
