// Why: string algorithms need bounds-checked, block-safe byte reads, writes, copies, and substring searches that never read past a block boundary.
// What: ChunkBytes, Cells.Bytes, Cells.SpanBytes, Cells.ReadBytes, Cells.WriteBytes, Cells.CopyBytes, FindBytes, and Cells.BytesEqual.
// How: validates spans against BlockTable.CellBytes and delegates chunked byte scanning to std.simd without raw pointer arithmetic.

import oct_heap.cage
import std.simd

// Byte transport between string cells and slices, through the block table's checked spans: HV4's one check, then the
// cell's own size bounds the span, so a string ending at the last byte of a block never touches its neighbour (T9).
// Reads take the bytes in place (`trusted.BlockTable.CellBytes`); writes into a fresh cell are one copy
// (`CellWriteBytes`, AL1).

/// Bytes moved per chunk by the loops that walk a string a window at a time (the breadcrumb scan, `index.mk`).
export const ChunkBytes: int = 512

/// The bytes the next chunk takes when `left` remain.
ChunkLen(left: u64): int {
    if left < u64(ChunkBytes) {
        return Cast[int](left)
    }
    return ChunkBytes
}

/// The `len` bytes of cell `idx` (of `size` bytes) from byte `off` (>= 8), in place (T4); none when HV4 refuses the
/// cell or the range leaves it.
export Cells.Bytes(self, idx: u32, size: u64, off: u64, len: u64): ?[]u8 from self {
    return self.bt.CellBytes(self.c, idx, size, off, len)
}

const MaxThinHops: int = 3

/// The bytes of flat string `idx` when it carries `flag` (T4), following up to two `FormThin` links, in place,
/// through HV4 checks; none for any other form or a string without the flag.
Cells.FlatFlaggedBytes(self, idx: u32, flag: u8): ?[]u8 from self {
    var next := idx
    for _ in 0..MaxThinHops {
        r := self.bt.ReadCell(self.c, next, FixedCellBytes) else { return none }
        form := r.U32(cage.OffShapeId)
        if form == FormThin {
            next = r.U32(OffRef)
            continue
        }
        if form != FormFlat || (r.U8(cage.OffAux8) & flag) == 0 { return none }
        n := u64(r.U32(OffByteLen))
        full := r.Resize(FlatCellSize(n)) else { return none }
        return self.bt.ReaderBytes(&full, OffData, n)
    }
    return none
}

/// The bytes of flat string `idx` when it carries the exact valid-UTF-8 flag (T4), possibly reached through two thin
/// links, in place, through HV4 checks; none for any other form or a string without the flag, which take `Resolve`
/// and `SpanIn`.
export Cells.FlatUtf8Bytes(self, idx: u32): ?[]u8 from self {
    return self.FlatFlaggedBytes(idx, FlagUtf8)
}

/// Bytes of ASCII text in a flat cell, possibly reached through the two
/// thin links permitted by Resolve. Slices and ropes use SpanOf or Flatten.
export Cells.AsciiBytes(self, idx: u32): ?[]u8 from self {
    return self.FlatFlaggedBytes(idx, FlagAscii)
}

/// The bytes of span `s`, in place; none when HV4 refuses its cell.
export Cells.SpanBytes(self, s: Span): ?[]u8 from self {
    return self.bt.CellBytes(self.c, s.idx, s.size, s.off, s.len)
}

/// Copies `dst.Len()` bytes of cell `idx` (of `size` bytes) starting at byte `off` (>= 16) into `dst`; zeroes when HV4
/// refuses the cell.
export Cells.ReadBytes(&self, idx: u32, size: u64, off: u64, dst: mut []u8) {
    src := self.Bytes(idx, size, off, Cast[u64](dst.Len())) else {
        for i in 0..dst.Len() {
            dst[i] = 0
        }
        return
    }
    dst.CopyFrom(src)
}

/// Writes `src` into fresh cell `idx` (of `size` bytes) at byte `off` (>= 16), leaving the bytes around it as they
/// were, so the writes of a fresh cell may follow each other at any offset; bytes past the last one written stay as
/// they were, zero in a fresh cell's final word (`ZeroTail`). Nothing is written when HV4 refuses the cell.
export Cells.WriteBytes(&self, idx: u32, size: u64, off: u64, src: []u8) {
    _ = self.bt.CellWriteBytes(self.c, idx, size, off, src)
}

/// Zeroes the last word of a fresh flat cell, so its padding is zero and two flat strings compare word by word.
Cells.ZeroTail(&self, idx: u32, size: u64) {
    _ = self.bt.CellInitValue(self.c, idx, size, size -% 8, 0)
}

/// Copies `n` bytes from cell `src` (of `src_size` bytes) at `src_off` into fresh cell `dst` at `dst_off`: the source's
/// bytes in place, one copy.
export Cells.CopyBytes(&self, src: u32, src_size: u64, src_off: u64, dst: u32, dst_size: u64, dst_off: u64, n: u64) {
    b := self.Bytes(src, src_size, src_off, n) else {
        return
    }
    self.WriteBytes(dst, dst_size, dst_off, b)
}

/// The first byte offset at or after `from` where `needle` occurs in `hay`, or none; an empty needle occurs at `from`
/// when `from <= hay.Len()`. std.simd's byte search for the needle's first byte, then a vector comparison of the rest
/// (used by string searches and regex literal prefix matching).
export FindBytes(hay: []u8, needle: []u8, from: int): ?int {
    if needle.Len() == 0 {
        return if from <= hay.Len() { some(from) } else { none }
    }
    last := hay.Len() - needle.Len()
    var i := from
    for i <= last {
        off := simd.IndexByte(hay[i..last + 1], needle[0]) else {
            return none
        }
        at := i + off
        if simd.Equal(hay[at..at + needle.Len()], needle) {
            return some(at)
        }
        i = at + 1
    }
    return none
}

/// True when the `b.Len()` bytes of cell `idx` at `off` equal `b` (an atom probe's hot path), compared in place.
export Cells.BytesEqual(&self, idx: u32, size: u64, off: u64, b: []u8): bool {
    s := self.Bytes(idx, size, off, Cast[u64](b.Len())) else {
        return false
    }
    return simd.Equal(s, b)
}
