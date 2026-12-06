// Why: Computes flat/slice byte `Span`s, validates WTF-8 strings on construction, and allocates private flat string cells.
// What: `Span`, `Cells.FlatSpan`, `Cells.SpanIn`, `Cells.SpanOf`, `Cells.ValidSpan`, and `StrHeap.NewFlat`.
// How: Validates host bytes as canonical WTF-8 and checks `tuning.StringMaxUnits` before allocating flat cells, zeroing tail padding and setting ASCII/UTF-8 summary flags.

import std.build
import tuning

/// Where a string's bytes lie once it is flat: a flat cell (a slice's parent for a slice), the cell's size, the
/// offset of the first byte and the byte length.
export struct Span {
    export idx: u32
    export size: u64
    export off: u64
    export len: u64
}

/// The bytes of flat cell `flat` from its first byte.
export Cells.FlatSpan(&self, flat: u32): Span {
    n := u64(self.ByteLen(flat))
    return Span(idx: flat, size: FlatCellSize(n), off: OffData, len: n)
}

/// The span of a resolved flat or slice string; none for a rope, whose bytes are not in one place until it flattens.
export Cells.SpanIn(&self, s: Resolved): ?Span {
    if s.form == FormFlat {
        return some(self.FlatSpan(s.idx))
    }
    if s.form == FormSlice {
        // The parent may have been interned since: its atom holds the same bytes at the same offsets.
        parent := self.FlatSpan(self.Unthin(self.Ref(s.idx)))
        return some(Span(idx: parent.idx, size: parent.size, off: OffData +% u64(self.Word3(s.idx)), len: u64(self.ByteLen(s.idx))))
    }
    return none
}

/// The span of a flat, slice or thin string; none for a rope.
export Cells.SpanOf(&self, idx: u32): ?Span {
    return self.SpanIn(self.Resolve(idx))
}

/// T9's validator over a span, in place; false when cell verification rejects its cell.
export Cells.ValidSpan(&self, s: Span): bool {
    b := self.SpanBytes(s) else {
        return false
    }
    return Valid(b)
}

/// T9's checked-build validator, run on every string a constructor makes.
Cells.CheckCreated(&self, idx: u32) {
    if build.Profile != build.ProfileKind.Release {
        if span := self.SpanOf(idx) {
            // INVARIANT T9: every constructor writes canonical WTF-8 (host bytes are validated, joins rejoin pairs).
            Assert(self.ValidSpan(span))
        }
    }
}

/// Allocates a private flat cell for `byte_len` bytes and `units` units and writes its header, with a zeroed final
/// word so its padding is zero (`bytes.mk`).
StrHeap.AllocFlat(mut self, byte_len: u64, units: u64, flags: u8): OutOfMemory!u32 {
    size := FlatCellSize(byte_len)
    placed := try self.AllocPrivate(size, FormFlat, flags, 0)
    idx := placed.idx
    cl := self.Cells()
    cl.InitHeader(idx, Trunc[u32](units), 0, Trunc[u32](byte_len))
    _ = cl.bt.CellStoreRef32(cl.c, idx, FixedCellBytes, OffRef, 0)
    cl.ZeroTail(idx, size)
    return idx
}

/// The flags a summary gives.
SummaryFlags(s: Summary): u8 {
    var f: u8 = 0
    if s.ascii {
        f = f | FlagAscii
    }
    if s.utf8 {
        f = f | FlagUtf8
    }
    return f
}

/// Makes a private flat string of host bytes `b` (host input is validated and refused past the length limit before
/// anything is allocated).
export StrHeap.NewFlat(mut self, b: []u8): StrError!u32 {
    if !Valid(b) {
        fail InvalidWtf8
    }
    sum := Summarize(b)
    if sum.units > tuning.StringMaxUnits {
        fail StringTooLong
    }
    idx := try self.AllocFlat(Cast[u64](b.Len()), sum.units, SummaryFlags(sum))
    cl := self.Cells()
    cl.WriteBytes(idx, FlatCellSize(Cast[u64](b.Len())), OffData, b)
    cl.CheckCreated(idx)
    return idx
}

/// `Summarize` over a span, in place; an empty summary when cell verification rejects its cell.
Cells.SummarizeSpan(&self, s: Span): Summary {
    b := self.SpanBytes(s) else {
        return Summary(units: 0, ascii: true, utf8: true)
    }
    return Summarize(b)
}

/// Sets the all-ASCII and valid-UTF-8 flags a fresh flat string's bytes earn, from one pass over them (`SummarizeSpan`);
/// for constructors that copied the bytes and so already paid O(n).
Cells.SetExactFlags(&self, flat: u32) {
    self.SetFlags(flat, SummaryFlags(self.SummarizeSpan(self.FlatSpan(flat))))
}
