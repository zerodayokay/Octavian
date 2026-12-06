// Why: JavaScript string concatenation must be O(1) via ropes for large strings, copy short results, and rejoin split UTF-16 surrogate pairs.
// What: StrHeap.Concat.
// How: checks length limits before allocating, rejoins a trailing high surrogate and leading low surrogate into one 4-byte UTF-8 sequence across the seam, and balances or flattens ropes past MaxRopeDepth.

import oct_heap.cage
import tuning

// Concatenation (ECMA-262 6.1.4): an O(1) rope, a copy when the result is short, and rejoining
// of a pair whose halves meet at the seam, which shares both sides' bytes instead of copying them.

/// Unthinned string metadata loaded in one HV4 `CellReader` check.
struct StrMeta {
    idx: u32
    form: u32
    flags: u8
    depth: u16
    units: u32
    bytes: u32
}

/// Resolves `idx0` through thin forwardings (slow path for `FormThin`).
Cells.ReadMetaThin(&self, first_target: u32): StrMeta {
    var cur := first_target
    for _ in 0..2 {
        r := self.bt.ReadCell(self.c, cur, FixedCellBytes) else {
            break
        }
        form := r.U32(cage.OffShapeId)
        if form == FormThin {
            cur = r.U32(OffRef)
            continue
        }
        w0hi := r.U32(cage.OffAux8)
        return StrMeta(
            idx: cur,
            form: form,
            flags: Trunc[u8](w0hi),
            depth: Trunc[u16](w0hi >> 16),
            units: r.U32(OffUnits),
            bytes: r.U32(OffByteLen),
        )
    }
    return StrMeta(idx: cur, form: 0, flags: 0, depth: 0, units: 0, bytes: 0)
}

/// Resolves `idx0` (unthinning if needed) and reads its header/lengths in one `CellReader` check on the hot path.
Cells.ReadMeta(&self, idx0: u32): StrMeta {
    r := self.bt.ReadCell(self.c, idx0, FixedCellBytes) else {
        return StrMeta(idx: idx0, form: 0, flags: 0, depth: 0, units: 0, bytes: 0)
    }
    form := r.U32(cage.OffShapeId)
    if form == FormThin {
        return self.ReadMetaThin(r.U32(OffRef))
    }
    w0hi := r.U32(cage.OffAux8)
    return StrMeta(
        idx: idx0,
        form: form,
        flags: Trunc[u8](w0hi),
        depth: Trunc[u16](w0hi >> 16),
        units: r.U32(OffUnits),
        bytes: r.U32(OffByteLen),
    )
}

/// The string-concatenation of two Strings (ECMA-262 6.1.4, esid sec-ecmascript-language-types-string-type: the
/// code units of `a0` followed by those of `b0`): O(1) through a rope unless the result is short.
export StrHeap.Concat(mut self, a0: u32, b0: u32): StrError!u32 {
    cl := self.Cells()
    ma := cl.ReadMeta(a0)
    mb := cl.ReadMeta(b0)
    if ma.units == 0 {
        return mb.idx
    }
    if mb.units == 0 {
        return ma.idx
    }
    // T10: the limit is checked before anything is allocated.
    units := u64(ma.units) +% u64(mb.units)
    if units > tuning.StringMaxUnits {
        fail StringTooLong
    }
    bytes := u64(ma.bytes) +% u64(mb.bytes)
    // Fast path: when either side is valid UTF-8 (no lone surrogates), no seam surrogate pair can form (T5).
    if ((ma.flags | mb.flags) & FlagUtf8) != 0 {
        if bytes >= tuning.RopeMinBytes {
            return try self.ConcatRopeMeta(ma, mb, units, bytes)
        }
        return try self.ConcatFlatMeta(ma, mb, units, bytes)
    }
    var four: [4]u8 = [0; 4]
    if !cl.SeamPair(ma.idx, mb.idx, mut four[0..4]) {
        if bytes >= tuning.RopeMinBytes {
            return try self.ConcatRopeMeta(ma, mb, units, bytes)
        }
        return try self.ConcatFlatMeta(ma, mb, units, bytes)
    }
    // T5: the rejoined pair takes four bytes where its halves took six.
    if bytes -% 2 < tuning.RopeMinBytes {
        return try self.ConcatFlatJoin(ma.idx, mb.idx, units, bytes -% 2, four[0..4])
    }
    return try self.ConcatSplit(ma.idx, mb.idx, four[0..4])
}

/// Fast-path O(1) rope allocation using already-loaded `StrMeta` and a single nursery `CellWriteBytes` (4 HV4 checks total).
StrHeap.ConcatRopeMeta(mut self, ma: StrMeta, mb: StrMeta, units: u64, bytes: u64): OutOfMemory!u32 {
    if ma.depth >= tuning.MaxRopeDepth || mb.depth >= tuning.MaxRopeDepth {
        return try self.ConcatRope(ma.idx, mb.idx, units, bytes)
    }
    deeper: u16 = if ma.depth > mb.depth { ma.depth } else { mb.depth }
    depth := deeper +% 1
    flags := ma.flags & mb.flags & (FlagAscii | FlagUtf8)
    placed := try self.AllocPrivate(FixedCellBytes, FormRope, flags, depth)
    if !placed.old {
        var pack: [24]u8 = [0; 24]
        WriteLeU32(mut pack[..], 0, Trunc[u32](units))
        WriteLeU32(mut pack[..], 8, Trunc[u32](bytes))
        WriteLeU32(mut pack[..], 12, ma.idx)
        WriteLeU32(mut pack[..], 16, mb.idx)
        _ = self.bt.CellWriteBytes(self.c, placed.idx, FixedCellBytes, OffUnits, pack[0..24])
        return placed.idx
    }
    out := self.Cells()
    out.InitHeader(placed.idx, Trunc[u32](units), 0, Trunc[u32](bytes))
    _ = out.bt.CellStoreRef32(out.c, placed.idx, FixedCellBytes, OffWord3Hi, 0)
    self.InitRef(placed, OffRef, ma.idx)
    self.InitRef(placed, OffWord3, mb.idx)
    return placed.idx
}

/// Fast-path short flat concat (`bytes < RopeMinBytes <= 40`) packing header + both byte spans + zero tail into one `CellWriteBytes`.
StrHeap.ConcatFlatMeta(mut self, ma: StrMeta, mb: StrMeta, units: u64, bytes: u64): OutOfMemory!u32 {
    if ma.form != FormRope && mb.form != FormRope && bytes <= 40 {
        cl := self.Cells()
        sa := if ma.form == FormFlat {
            some(Span(idx: ma.idx, size: FlatCellSize(u64(ma.bytes)), off: OffData, len: u64(ma.bytes)))
        } else {
            cl.SpanIn(Resolved(idx: ma.idx, form: ma.form))
        }
        sb := if mb.form == FormFlat {
            some(Span(idx: mb.idx, size: FlatCellSize(u64(mb.bytes)), off: OffData, len: u64(mb.bytes)))
        } else {
            cl.SpanIn(Resolved(idx: mb.idx, form: mb.form))
        }
        if spa := sa {
            if spb := sb {
                if ba := cl.SpanBytes(spa) {
                    if bb := cl.SpanBytes(spb) {
                        flags := ma.flags & mb.flags & (FlagAscii | FlagUtf8)
                        size := FlatCellSize(bytes)
                        body_len := Cast[int](size -% 8)
                        var pack: [56]u8 = [0; 56]
                        WriteLeU32(mut pack[..], 0, Trunc[u32](units))
                        WriteLeU32(mut pack[..], 8, Trunc[u32](bytes))
                        na := ba.Len()
                        nb := bb.Len()
                        (mut pack[16..16 + na]).CopyFrom(ba)
                        (mut pack[16 + na..16 + na + nb]).CopyFrom(bb)
                        placed := try self.AllocPrivate(size, FormFlat, flags, 0)
                        idx := placed.idx
                        _ = self.bt.CellWriteBytes(self.c, idx, size, OffUnits, pack[0..body_len])
                        self.Cells().CheckCreated(idx)
                        return idx
                    }
                }
            }
        }
    }
    return try self.ConcatFlat(ma.idx, mb.idx, units, bytes)
}

/// The first three bytes of string `idx` when `first`, else its last three, read from the leaf at that end (a rope's
/// leftmost or rightmost leaf, at most `tuning.MaxRopeDepth` steps down). The string holds at least three bytes.
Cells.EdgeBytes(&self, idx: u32, first: bool, out: mut []u8) {
    var cur := self.Resolve(idx)
    var steps: u16 = 0
    for cur.form == FormRope && steps <= tuning.MaxRopeDepth {
        cur = self.Resolve(if first { self.Ref(cur.idx) } else { self.Word3(cur.idx) })
        steps = steps +% 1
    }
    span := self.SpanIn(cur) else {
        return
    }
    if span.len < 3 {
        return
    }
    at: u64 = if first { span.off } else { span.off +% span.len -% 3 }
    self.ReadBytes(span.idx, span.size, at, out)
}

/// T5: when `a` ends with a lone high surrogate and `b` starts with a lone low one, writes the pair they make into
/// `four` and returns true. Only strings that hold a lone surrogate (no valid-UTF-8 flag) can, so the common case
/// reads no bytes.
Cells.SeamPair(&self, a: u32, b: u32, four: mut []u8): bool {
    if (self.Flags(a) & FlagUtf8) != 0 || (self.Flags(b) & FlagUtf8) != 0 {
        return false
    }
    var hi: [3]u8 = [0; 3]
    var lo: [3]u8 = [0; 3]
    self.EdgeBytes(a, false, mut hi[0..3])
    self.EdgeBytes(b, true, mut lo[0..3])
    if !EndsWithHigh(hi[0..3]) || !StartsWithLow(lo[0..3]) {
        return false
    }
    JoinPair(hi[0..3], lo[0..3], four)
    return true
}

/// T11 for a seam that rejoins no pair: a result shorter than `tuning.RopeMinBytes` is copied into a flat string, a
/// longer one is an O(1) rope.
StrHeap.Append(mut self, a: u32, b: u32, units: u64, bytes: u64): OutOfMemory!u32 {
    if bytes < tuning.RopeMinBytes {
        return try self.ConcatFlat(a, b, units, bytes)
    }
    return try self.ConcatRope(a, b, units, bytes)
}

/// `Append` for two non-empty pieces of a string within T10's limit, their lengths read from their cells.
StrHeap.AppendPieces(mut self, a0: u32, b0: u32): OutOfMemory!u32 {
    cl := self.Cells()
    a := cl.Unthin(a0)
    b := cl.Unthin(b0)
    units := u64(cl.Units(a)) +% u64(cl.Units(b))
    bytes := u64(cl.ByteLen(a)) +% u64(cl.ByteLen(b))
    return try self.Append(a, b, units, bytes)
}

/// T11: a short result is copied into a flat string; with no pair rejoined, its flags are both sides'.
StrHeap.ConcatFlat(mut self, a: u32, b: u32, units: u64, bytes: u64): OutOfMemory!u32 {
    cl := self.Cells()
    flags := cl.Flags(a) & cl.Flags(b) & (FlagAscii | FlagUtf8)
    r := try self.AllocFlat(bytes, units, flags)
    size := FlatCellSize(bytes)
    out := self.Cells()
    at := out.CopyInto(a, r, size, OffData)
    _ = out.CopyInto(b, r, size, OffData +% at)
    out.CheckCreated(r)
    return r
}

/// T5 and T11: a short result that rejoins the pair `four` at the seam is copied, the pair's four bytes over its
/// halves' six.
StrHeap.ConcatFlatJoin(mut self, a: u32, b: u32, units: u64, bytes: u64, four: []u8): OutOfMemory!u32 {
    r := try self.AllocFlat(bytes, units, 0)
    size := FlatCellSize(bytes)
    out := self.Cells()
    ba := out.CopyInto(a, r, size, OffData)
    // b's lone low surrogate lands over a's last two bytes and one of its own, and the pair's four bytes over both.
    _ = out.CopyInto(b, r, size, OffData +% ba -% 2)
    out.WriteBytes(r, size, OffData +% ba -% 3, four)
    // Other lone surrogates may remain on either side, so the flags come from the bytes, under `tuning.RopeMinBytes`.
    out.SetExactFlags(r)
    out.CheckCreated(r)
    return r
}

/// T11: a rope of `a` and `b`, after flattening the deeper side when the result would pass `tuning.MaxRopeDepth`.
StrHeap.ConcatRope(mut self, a0: u32, b0: u32, units: u64, bytes: u64): OutOfMemory!u32 {
    var a := a0
    var b := b0
    var da := self.Cells().Depth(a)
    var db := self.Cells().Depth(b)
    // T11: at most both sides flatten, deeper first.
    for da >= tuning.MaxRopeDepth || db >= tuning.MaxRopeDepth {
        if da >= db {
            a = try self.Flatten(a)
            da = 0
        } else {
            b = try self.Flatten(b)
            db = 0
        }
    }
    deeper: u16 = if da > db { da } else { db }
    depth := deeper +% 1
    cl := self.Cells()
    flags := cl.Flags(a) & cl.Flags(b) & (FlagAscii | FlagUtf8)
    placed := try self.AllocPrivate(FixedCellBytes, FormRope, flags, depth)
    out := self.Cells()
    out.InitHeader(placed.idx, Trunc[u32](units), 0, Trunc[u32](bytes))
    _ = out.bt.CellStoreRef32(out.c, placed.idx, FixedCellBytes, OffWord3Hi, 0)
    self.InitRef(placed, OffRef, a)
    self.InitRef(placed, OffWord3, b)
    return placed.idx
}

/// T5 for a long result: the pair `four`, which `a`'s last unit and `b`'s first make, goes in a four-byte flat string
/// between `a` less that unit and `b` less its own (`DropEdgeUnit`), which share their strings' bytes. Neither side
/// is copied, so appending a pair's halves one at a time, as a UTF-16 decoder does, stays linear (T11's O(1) rope).
StrHeap.ConcatSplit(mut self, a: u32, b: u32, four: []u8): OutOfMemory!u32 {
    var acc := try self.AllocFlat(4, 2, FlagUtf8)
    out := self.Cells()
    out.WriteBytes(acc, FixedCellBytes, OffData, four)
    out.CheckCreated(acc)
    head := try self.DropEdgeUnit(a, false)
    if h := head {
        acc = try self.AppendPieces(h, acc)
    }
    tail := try self.DropEdgeUnit(b, true)
    if t := tail {
        acc = try self.AppendPieces(acc, t)
    }
    return acc
}

/// String `s` less its first unit (`first`) or its last, a lone surrogate's three bytes there (T5), or none when
/// nothing is left. Only the ropes on the path to that end are rebuilt, at most `StackCap` of them; every other
/// subtree is shared, and the leaf at the end gives a slice of its bytes or a short copy (`DropLeafUnit`).
StrHeap.DropEdgeUnit(mut self, s: u32, first: bool): OutOfMemory!?u32 {
    var path: [StackCap]u32 = [0; StackCap]
    var n := 0
    cl := self.Cells()
    var cur := cl.Resolve(s)
    for cur.form == FormRope && n < StackCap {
        path[n] = cur.idx
        n += 1
        cur = cl.Resolve(if first { cl.Ref(cur.idx) } else { cl.Word3(cur.idx) })
    }
    var acc := try self.DropLeafUnit(cur.idx, first)
    for n > 0 {
        n -= 1
        node := self.Cells()
        sibling: u32 = if first { node.Word3(path[n]) } else { node.Ref(path[n]) }
        var next := sibling
        if rest := acc {
            if first {
                next = try self.AppendPieces(rest, sibling)
            } else {
                next = try self.AppendPieces(sibling, rest)
            }
        }
        acc = some(next)
    }
    return acc
}

/// The leaf at a string's end less its first unit (`first`) or its last, a lone surrogate's three bytes: a slice of
/// its flat cell when at least `tuning.SliceMinBytes` remain (T11), else a copy; none when nothing remains.
StrHeap.DropLeafUnit(mut self, leaf: u32, first: bool): OutOfMemory!?u32 {
    s := try self.Flattened(leaf)
    cl := self.Cells()
    units := u64(cl.Units(s.idx))
    if units <= 1 {
        return none
    }
    // INVARIANT T11: a flattened string is flat or a slice, and both have a span.
    span := cl.SpanIn(s).Must()
    flags := cl.Flags(s.idx) & (FlagAscii | FlagUtf8)
    var boff := span.off -% OffData
    var uoff: u64 = 0
    if s.form == FormSlice {
        uoff = u64(cl.Word3Hi(s.idx))
    }
    if first {
        boff = boff +% 3
        uoff = uoff +% 1
    }
    bytes := span.len -% 3
    if bytes >= tuning.SliceMinBytes {
        r := try self.NewSlice(span.idx, boff, uoff, bytes, units -% 1, flags)
        return some(r)
    }
    r := try self.CopyRange(span.idx, Pos(byte: boff, odd: false), Pos(byte: boff +% bytes, odd: false), units -% 1)
    return some(r)
}
