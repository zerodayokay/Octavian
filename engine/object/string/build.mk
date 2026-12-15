import std.build
import tuning
import std.simd
import oct_heap.trusted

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
        r := self.bt.ReadCell(self.c, s.idx, FixedCellBytes) else {
            return none
        }
        // The parent may have been interned since (T14): its atom holds the same bytes at the same offsets.
        parent := self.FlatSpan(self.Unthin(r.U32(OffRef)))
        return some(Span(idx: parent.idx, size: parent.size, off: OffData +% u64(r.U32(OffWord3)), len: u64(r.U32(OffByteLen))))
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

/// T9's checked-build validator, run on every string a constructor makes .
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

/// Makes a pretenured private flat string of host bytes `b` directly in old/large space (T9/T10 validated).
export StrHeap.NewFlatPretenured(mut self, b: []u8): StrError!u32 {
    if !Valid(b) {
        fail InvalidWtf8
    }
    sum := Summarize(b)
    if sum.units > tuning.StringMaxUnits {
        fail StringTooLong
    }
    byte_len := Cast[u64](b.Len())
    size := FlatCellSize(byte_len)
    idx := try self.AllocPretenured(size, FormFlat, SummaryFlags(sum))
    cl := self.Cells()
    cl.InitHeader(idx, Trunc[u32](sum.units), 0, Trunc[u32](byte_len))
    _ = cl.bt.CellStoreRef32(cl.c, idx, FixedCellBytes, OffRef, 0)
    cl.ZeroTail(idx, size)
    cl.WriteBytes(idx, size, OffData, b)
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

/// Packs 8 contiguous bytes `b[from..from+8]` little-endian into a single `u64` (LLVM folds to 1 load on x86-64).
PackLeU64Full(b: []u8, from: int): u64 {
    return u64(b[from]) |
        (u64(b[from + 1]) << 8) |
        (u64(b[from + 2]) << 16) |
        (u64(b[from + 3]) << 24) |
        (u64(b[from + 4]) << 32) |
        (u64(b[from + 5]) << 40) |
        (u64(b[from + 6]) << 48) |
        (u64(b[from + 7]) << 56)
}

/// Packs `b[from..from+len]` (`0 <= len <= 8`) little-endian into a `u64` with zero upper padding bytes.
PackLeU64Tail(b: []u8, from: int, len: int): u64 {
    if len == 8 {
        return PackLeU64Full(b, from)
    }
    var w: u64 = 0
    var i := len - 1
    for i >= 0 {
        w = (w << 8) | u64(b[from + i])
        i -= 1
    }
    return w
}

/// Makes a private flat string of host bytes `b` that must be valid UTF-8: an all-ASCII run takes one
/// SIMD test and the trusted ASCII store; otherwise one strict UTF-8 validation (surrogate forms refused) and one
/// UTF-16 length count replace `NewFlat`'s WTF-8 validation plus summary. `InvalidWtf8` when `b` is not valid UTF-8
/// (T9), `StringTooLong` past the limit before anything is allocated (T10).
export StrHeap.NewFlatUtf8(mut self, b: []u8): StrError!u32 {
    if simd.IsAscii(b) {
        return try self.NewFlatTrustedAscii(b)
    }
    if !simd.ValidUtf8(b) {
        fail InvalidWtf8
    }
    units := Cast[u64](simd.Utf16LenBytes(b))
    if units > tuning.StringMaxUnits {
        fail StringTooLong
    }
    n := Cast[u64](b.Len())
    idx := try self.AllocFlat(n, units, FlagUtf8)
    cl := self.Cells()
    cl.WriteBytes(idx, FlatCellSize(n), OffData, b)
    cl.CheckCreated(idx)
    return idx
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
    n32 := Trunc[u32](n)
    blen := b.Len()
    // Direct open-nursery-block fast path for short ASCII strings (<= 40 bytes): zero stack pack zeroing,
    // zero byte-by-byte WriteLeU32, zero double copy, and zero BlockTable.GetDesc lookups.
    open := self.nursery.OpenBlock()
    if !placed.old && open != 0 && (idx >> 12) == open && blen <= 40 {
        bounds := self.nursery.OpenBounds(&*self.agent_cx)
        c := self.c
        if blen <= 8 {
            w := PackLeU64Tail(b, 0, blen)
            if c.InitWord1(bounds, idx, FixedCellBytes, n32, 0) &&
                c.InitValueSlot(bounds, idx, FixedCellBytes, OffByteLen, u64(n32)) &&
                c.InitValueSlot(bounds, idx, FixedCellBytes, OffData, w) {
                self.Cells().CheckCreated(idx)
                return idx
            }
        } else if c.InitWord1(bounds, idx, size, n32, 0) &&
            c.InitValueSlot(bounds, idx, size, OffByteLen, u64(n32)) {
            var ok := true
            var pos := 0
            var off := OffData
            for pos + 8 <= blen {
                if !c.InitValueSlot(bounds, idx, size, off, PackLeU64Full(b, pos)) {
                    ok = false
                    break
                }
                pos += 8
                off = off +% 8
            }
            if ok && pos < blen {
                ok = c.InitValueSlot(bounds, idx, size, off, PackLeU64Tail(b, pos, blen - pos))
            }
            if ok {
                self.Cells().CheckCreated(idx)
                return idx
            }
        }
    }
    cl := self.Cells()
    // Fallback for non-open-nursery / spilled cells (<= 8 bytes, fixed 32-byte cell): 24-byte stack pack, 1 HV4 check.
    if blen <= 8 {
        var pack: [24]u8 = [0; 24]
        WriteLeU32(mut pack, 0, n32)
        WriteLeU32(mut pack, 8, n32)
        for i in 0..blen {
            pack[16 + i] = b[i]
        }
        _ = cl.bt.CellWriteBytes(cl.c, idx, FixedCellBytes, 8, pack[0..24])
        cl.CheckCreated(idx)
        return idx
    }
    // Fallback for short flat strings (9..40 bytes, cell <= 64 bytes): write header words 1-2, data bytes, and zero tail in ONE
    // checked `CellWriteBytes` call (1 HV4 check instead of 6).
    if blen <= 40 {
        var pack: [56]u8 = [0; 56]
        WriteLeU32(mut pack, 0, n32)
        WriteLeU32(mut pack, 8, n32)
        if blen > 0 {
            (mut pack[16..16 + blen]).CopyFrom(b)
        }
        body_len := Cast[int](size -% 8)
        _ = cl.bt.CellWriteBytes(cl.c, idx, size, 8, pack[0..body_len])
        cl.CheckCreated(idx)
        return idx
    }
    var hdr: [16]u8 = [0; 16]
    WriteLeU32(mut hdr, 0, n32)
    WriteLeU32(mut hdr, 8, n32)
    _ = cl.bt.CellWriteBytes(cl.c, idx, size, 8, hdr[0..16])
    if (n & 7) != 0 {
        cl.ZeroTail(idx, size)
    }
    cl.WriteBytes(idx, size, OffData, b)
    cl.CheckCreated(idx)
    return idx
}

/// The most bytes `NewFlatAsciiWords` takes: two packed words.
export const AsciiWordsMaxBytes: int = 16
const AsciiWordBytes: int = 8
/// The high bit of every byte of a word: set in some byte when the word holds a non-ASCII byte.
const AsciiHighBits: u64 = 0x8080_8080_8080_8080
/// The flat cell of more than 8 bytes and at most `AsciiWordsMaxBytes`: two data words.
const AsciiWordsTwoCellBytes: u64 = 40
const BitsPerByte: u64 = 8
/// The first byte the spill path's one checked write covers: word 1, after word 0 (`OffUnits`).
const PackFrom: u64 = OffUnits
/// The spill path's buffer: words 1 to 4 of the larger cell.
const PackBytes: int = 32

// True when `w` holds no byte past its first `n` (0 <= n <= 8).
ZeroPast(w: u64, n: int): bool {
    if n >= AsciiWordBytes {
        return true
    }
    return (w >> (Cast[u64](n) * BitsPerByte)) == 0
}

/// Makes a private flat string of the `n` ASCII bytes packed little-endian in `lo` (bytes 0..8) and `hi` (bytes 8..16),
/// `1 <= n <= AsciiWordsMaxBytes`, every byte past `n` zero (a formatted integer's digits,
/// `oct_base.num.DecimalWords`, stored as words with no byte buffer). T9 and the zero padding are the caller's
/// guarantee, asserted in non-Release builds; T10 cannot fail at 16 bytes. `StringTooLong` when `n` is out of range.
export StrHeap.NewFlatAsciiWords(mut self, lo: u64, hi: u64, n: int): StrError!u32 {
    if n < 1 || n > AsciiWordsMaxBytes {
        fail StringTooLong
    }
    two := n > AsciiWordBytes
    if build.Profile != build.ProfileKind.Release {
        // INVARIANT T9: the caller passes ASCII bytes with zero padding past `n`.
        Assert(((lo | hi) & AsciiHighBits) == 0 && ZeroPast(lo, n) && (if two { ZeroPast(hi, n - AsciiWordBytes) } else { hi == 0 }))
    }
    n32 := Trunc[u32](n)
    size := if two { AsciiWordsTwoCellBytes } else { FixedCellBytes }
    placed := try self.AllocPrivate(size, FormFlat, FlagAscii | FlagUtf8, 0)
    idx := placed.idx
    open := self.nursery.OpenBlock()
    if !placed.old && open != 0 && idx / trusted.GranulesPerBlock == open {
        bounds := self.nursery.OpenBounds(&*self.agent_cx)
        c := self.c
        if c.InitWord1(bounds, idx, size, n32, 0) &&
            c.InitValueSlot(bounds, idx, size, OffByteLen, u64(n32)) &&
            c.InitValueSlot(bounds, idx, size, OffData, lo) &&
            (!two || c.InitValueSlot(bounds, idx, size, OffData +% u64(AsciiWordBytes), hi)) {
            self.Cells().CheckCreated(idx)
            return idx
        }
    }
    // A spilled or old cell: words 1 to the last in one checked write (one HV4 check).
    var pack: [PackBytes]u8 = [0; PackBytes]
    WriteLeU32(mut pack, Cast[int](OffUnits - PackFrom), n32)
    WriteLeU32(mut pack, Cast[int](OffByteLen - PackFrom), n32)
    data := Cast[int](OffData - PackFrom)
    for i in 0..AsciiWordBytes {
        pack[data + i] = Trunc[u8](lo >> (Cast[u64](i) * BitsPerByte))
        pack[data + AsciiWordBytes + i] = Trunc[u8](hi >> (Cast[u64](i) * BitsPerByte))
    }
    cl := self.Cells()
    _ = cl.bt.CellWriteBytes(cl.c, idx, size, PackFrom, pack[0..Cast[int](size -% PackFrom)])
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
