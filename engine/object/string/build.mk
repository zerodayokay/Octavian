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
        // The parent may have been interned since (T14): its atom holds the same bytes at the same offsets.
        parent := self.FlatSpan(self.Unthin(self.Ref(s.idx)))
        return some(Span(idx: parent.idx, size: parent.size, off: OffData +% u64(self.Word3(s.idx)), len: u64(self.ByteLen(s.idx))))
    }
    return none
}

/// The span of a flat, slice or thin string; none for a rope.
export Cells.SpanOf(&self, idx: u32): ?Span {
    return self.SpanIn(self.Resolve(idx))
}

/// T9's validator over a span, in place; false when HV4 refuses its cell.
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

/// The flags a summary gives (01 6.1).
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

/// Makes a private flat string of host bytes `b` (T9: host input is validated; T10: refused past the limit before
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

/// Writes little-endian `v` into `dst[off..off+4]`.
WriteLeU32(dst: mut []u8, off: int, v: u32) {
    dst[off] = Trunc[u8](v)
    dst[off + 1] = Trunc[u8](v >> 8)
    dst[off + 2] = Trunc[u8](v >> 16)
    dst[off + 3] = Trunc[u8](v >> 24)
}

/// Makes a private flat string of pure ASCII bytes `b` (all bytes < 0x80), skipping redundant `Valid` and `Summarize`
/// passes while enforcing T10's length limit and asserting T9 in non-Release builds.
export StrHeap.NewFlatTrustedAscii(mut self, b: []u8): StrError!u32 {
    n := Cast[u64](b.Len())
    if n > tuning.StringMaxUnits {
        fail StringTooLong
    }
    if build.Profile != build.ProfileKind.Release {
        // INVARIANT T9: caller guarantees all bytes are pure ASCII (< 0x80), so units == byte_len and valid UTF-8.
        Assert(Summarize(b).ascii)
    }
    size := FlatCellSize(n)
    placed := try self.AllocPrivate(size, FormFlat, FlagAscii | FlagUtf8, 0)
    idx := placed.idx
    cl := self.Cells()
    n32 := Trunc[u32](n)
    // Tiny flat strings (<= 8 bytes, fixed 32-byte cell): 24-byte stack pack, 1 HV4 check.
    if b.Len() <= 8 {
        var pack: [24]u8 = [0; 24]
        WriteLeU32(mut pack[..], 0, n32)
        WriteLeU32(mut pack[..], 8, n32)
        for i in 0..b.Len() {
            pack[16 + i] = b[i]
        }
        _ = cl.bt.CellWriteBytes(cl.c, idx, FixedCellBytes, 8, pack[0..24])
        cl.CheckCreated(idx)
        return idx
    }
    // Short flat strings (9..40 bytes, cell <= 64 bytes): write header words 1-2, data bytes, and zero tail in ONE
    // checked `CellWriteBytes` call (1 HV4 check instead of 6).
    if b.Len() <= 40 {
        var pack: [56]u8 = [0; 56]
        WriteLeU32(mut pack[..], 0, n32)
        WriteLeU32(mut pack[..], 8, n32)
        if b.Len() > 0 {
            (mut pack[16..16 + b.Len()]).CopyFrom(b)
        }
        body_len := Cast[int](size -% 8)
        _ = cl.bt.CellWriteBytes(cl.c, idx, size, 8, pack[0..body_len])
        cl.CheckCreated(idx)
        return idx
    }
    var hdr: [16]u8 = [0; 16]
    WriteLeU32(mut hdr[..], 0, n32)
    WriteLeU32(mut hdr[..], 8, n32)
    _ = cl.bt.CellWriteBytes(cl.c, idx, size, 8, hdr[0..16])
    if (n & 7) != 0 {
        cl.ZeroTail(idx, size)
    }
    cl.WriteBytes(idx, size, OffData, b)
    cl.CheckCreated(idx)
    return idx
}

/// Makes a private flat string of already-canonical WTF-8 bytes `b` (T5, T9), skipping redundant `Valid` while still
/// computing exact UTF-16 units and flags via `Summarize` and checking T9 in non-Release builds.
export StrHeap.NewFlatTrustedWtf8(mut self, b: []u8): StrError!u32 {
    sum := Summarize(b)
    if sum.units > tuning.StringMaxUnits {
        fail StringTooLong
    }
    n := Cast[u64](b.Len())
    idx := try self.AllocFlat(n, sum.units, SummaryFlags(sum))
    cl := self.Cells()
    cl.WriteBytes(idx, FlatCellSize(n), OffData, b)
    cl.CheckCreated(idx)
    return idx
}

/// `Summarize` over a span, in place; an empty summary when HV4 refuses its cell.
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
