// Why: O(1)-amortized UTF-16 indexing and substring slicing over variable-width WTF-8 requires breadcrumbs and a per-agent cursor cache.
// What: InstanceInternalStringIndex, StrHeap.CharCodeAt, CrumbScan, CrumbBatch, Cells.ScanCrumbs, CrumbScan.Next/At/Done, and StrHeap.Substring.
// How: indexes ASCII strings by byte directly and navigates non-ASCII flat/slice strings using an agent-local cursor plus 64-unit breadcrumb checkpoints packed into InstanceInternalStringIndex cells.

import oct_heap.cage
import tuning

// Random access and slicing. An ASCII string indexes by byte. Any other string reaches unit i
// from the closer of two starts, the agent's cursor for the string (T13's one-entry cursor, in the object-state
// record) and breadcrumb i >> 6, and scans forward at most 63 units: no read allocates once the breadcrumbs
// exist, and a sequential loop scans one unit per access.

/// Instance type of a breadcrumb index cell (T13): word 0 (no word 1), word 1 the count of 8-byte entry words, raw,
/// then the u32 breadcrumbs, two per word. This module owns the row (`RegisterTypes`).
export const InstanceInternalStringIndex: u16 = 139

/// Byte offset of an index cell's count of 8-byte entry words, the raw field that sizes the cell (O1).
const OffCrumbWords: u64 = 8

/// Byte offset of the first breadcrumb in an index cell.
const OffCrumbs: u64 = 16

/// T13: a string past this many bytes keeps no breadcrumbs, since bit 31 of a breadcrumb is the odd bit and its byte
/// offset must fit in 31 bits (strings above 2 GiB of WTF-8 bytes are not indexed by 31-bit crumbs).
const MaxCrumbedBytes: u64 = 0x8000_0000

/// Breadcrumbs a string of `units` units keeps: one per `tuning.CrumbStride` units, the first at unit 0.
CrumbCount(units: u64): u64 {
    return (units +% tuning.CrumbStride -% 1) >> tuning.CrumbShift
}

/// The size of an index cell holding `count` breadcrumbs.
IndexCellSize(count: u64): u64 {
    return OffCrumbs +% (((count +% 1) >> 1) << 3)
}

/// The code unit at index `i` of string `idx` (ECMA-262 22.1.3.2 String.prototype.charCodeAt, esid
/// sec-string.prototype.charcodeat, steps 5 and 6: none when `i` is past the end, else the code unit at `i`; the
/// conversions of steps 1 to 4 are the builtin's). A rope flattens first.
export StrHeap.CharCodeAt(mut self, idx: u32, i: u64): OutOfMemory!?u16 {
    s := try self.Flattened(idx)
    cl := self.Cells()
    if i >= u64(cl.Units(s.idx)) {
        return none
    }
    // INVARIANT T11: a flattened string is flat or a slice, and both have a span.
    span := cl.SpanIn(s).Must()
    if (cl.Flags(s.idx) & FlagAscii) != 0 {
        // T1: unit i is byte i.
        var b: [1]u8 = [0; 1]
        cl.ReadBytes(span.idx, span.size, span.off +% i, mut b[0..1])
        return some(u16(b[0]))
    }
    var ui := i
    if s.form == FormSlice {
        ui = ui +% u64(cl.Word3Hi(s.idx))
    }
    at := self.Locate(span.idx, ui)
    // The string's end as a byte offset into the flat cell: the unit's sequence lies before it.
    end := span.off -% OffData +% span.len
    var buf: [4]u8 = [0; 4]
    k := ChunkLen(Min4(end -% at.byte))
    self.Cells().ReadBytes(span.idx, span.size, OffData +% at.byte, mut buf[0..k])
    return UnitAt(buf[0..k], Pos(byte: 0, odd: at.odd))
}

/// Read one UTF-16 unit without flattening a rope or creating an index.
/// The JIT uses this only when flattening ran out of space. Child lengths
/// select one leaf, so the walk takes constant space at any valid depth.
export Cells.CodeUnitNoAlloc(&self, idx: u32, i: u64): ?u16 {
    var cur := self.Resolve(idx)
    if i >= u64(self.Units(cur.idx)) { return none }
    var at := i
    var depth: u32 = 0
    for cur.form == FormRope {
        if depth >= u32(tuning.MaxRopeDepth) { return none }
        depth += 1
        left := self.Ref(cur.idx)
        units := u64(self.Units(left))
        if at < units {
            cur = self.Resolve(left)
        } else {
            at = at -% units
            cur = self.Resolve(self.Word3(cur.idx))
        }
    }
    span := self.SpanIn(cur) else { return none }
    bytes := self.SpanBytes(span) else { return none }
    if (self.Flags(cur.idx) & FlagAscii) != 0 {
        if at >= Cast[u64](bytes.Len()) { return none }
        return some(u16(bytes[Cast[int](at)]))
    }
    return UnitAt(bytes, Advance(bytes, Pos(byte: 0, odd: false), at))
}

/// The smaller of `n` and 4.
Min4(n: u64): u64 {
    if n < 4 {
        return n
    }
    return 4
}

/// The cursor-cache slot of a flat string: a multiplicative hash of its cage index (T13; 64 entries).
CursorSlot(flat: u32): u32 {
    return (flat *% 0x9E37_79B1) >> 26
}

/// A cursor entry: the byte offset in bits 0 to 31, the unit in bits 32 to 62, the odd bit in bit 63.
PackCursor(unit: u64, p: Pos): u64 {
    odd: u64 = if p.odd { 1 << 63 } else { 0 }
    return (p.byte & 0xFFFF_FFFF) | ((unit & 0x7FFF_FFFF) << 32) | odd
}

/// The position of unit `ui` of flat string `flat` (T2, T13), from the closer of the agent's cursor and the
/// breadcrumb before it, and the cursor moved there.
StrHeap.Locate(mut self, flat: u32, ui: u64): Pos {
    units := u64(self.Cells().Units(flat))
    // The end of the string is past its last sequence, with no breadcrumb of its own.
    if ui >= units {
        return Pos(byte: u64(self.Cells().ByteLen(flat)), odd: false)
    }
    slot := CursorSlot(flat)
    var from_unit: u64 = 0
    var from := Pos(byte: 0, odd: false)
    entry := self.state.GetCursorCache(slot)
    if entry.ok && entry.str_key == u64(flat) {
        cu := (entry.packed_cursor >> 32) & 0x7FFF_FFFF
        if cu <= ui {
            from_unit = cu
            from = Pos(byte: entry.packed_cursor & 0xFFFF_FFFF, odd: (entry.packed_cursor >> 63) != 0)
        }
    }
    if ui -% from_unit >= tuning.CrumbStride {
        crumbs := self.Crumbs(flat)
        if crumbs != 0 {
            cu := ui & ~(tuning.CrumbStride -% 1)
            cl := self.Cells()
            c := cl.bt.CellLoadRef32(cl.c, crumbs, IndexCellSize(CrumbCount(units)), OffCrumbs +% ((ui >> tuning.CrumbShift) << 2))
            from_unit = cu
            from = UnpackCrumb(c)
        }
    }
    at := self.Cells().Scan(flat, from, ui -% from_unit)
    _ = self.state.SetCursorCache(slot, u64(flat), PackCursor(ui, at))
    return at
}

/// Steps `n` units forward from `from` in flat string `flat`, over its bytes in place; `from` when HV4 refuses the
/// cell.
Cells.Scan(&self, flat: u32, from: Pos, n: u64): Pos {
    b := self.SpanBytes(self.FlatSpan(flat)) else {
        return from
    }
    return Advance(b, from, n)
}

/// The breadcrumb index of flat string `flat`, built on the first need (T13) while the string is private; 0 when it
/// has none, and a failed allocation leaves it without, so reads scan instead.
StrHeap.Crumbs(mut self, flat: u32): u32 {
    cl := self.Cells()
    if (cl.Flags(flat) & FlagHasIndex) != 0 {
        return cl.Ref(flat)
    }
    if !cl.WantsCrumbs(flat) || (cl.Gc(flat) & cage.GcPublic) != 0 {
        return 0
    }
    return self.BuildCrumbs(flat, false)
}

/// T13: a string keeps breadcrumbs when it is neither ASCII nor at most `tuning.CrumbStride` units long (a scan from 0
/// is cheaper), and fits their 31-bit offsets.
Cells.WantsCrumbs(&self, flat: u32): bool {
    return (self.Flags(flat) & FlagAscii) == 0 && u64(self.Units(flat)) > tuning.CrumbStride && u64(self.ByteLen(flat)) < MaxCrumbedBytes
}

/// Builds `flat`'s breadcrumb index, public and pinned beside a public string (an atom, T13's rule for strings made
/// public), else private; 0 when the allocation fails.
StrHeap.BuildCrumbs(mut self, flat: u32, public: bool): u32 {
    count := CrumbCount(u64(self.Cells().Units(flat)))
    size := IndexCellSize(count)
    form := u32(InstanceInternalStringIndex)
    var crumbs: u32 = 0
    if public {
        crumbs = self.AllocPublicPinned(size, form, 0) else {
            return 0
        }
    } else {
        placed := self.AllocPrivate(size, form, 0, 0) else {
            return 0
        }
        crumbs = placed.idx
    }
    out := self.Cells()
    _ = out.bt.CellStoreRef32(out.c, crumbs, size, OffCrumbWords, Trunc[u32]((count +% 1) >> 1))
    out.FillCrumbs(flat, crumbs, size)
    // The index is complete before the ref names it, and the flag follows the ref.
    if !self.StoreRef(flat, OffRef, crumbs) {
        return 0
    }
    self.Cells().SetFlags(flat, FlagHasIndex)
    return crumbs
}

/// Breadcrumbs one chunk can give: a chunk holds at most `ChunkBytes` units, one breadcrumb per `tuning.CrumbStride`
/// (64) units, and the first may fall on its first unit. A test ties the 64 to the target, since an array length takes
/// no conversion of the u64 target (E0705), and a smaller stride would drop breadcrumbs past the buffer.
const ChunkCrumbs: int = ChunkBytes / 64 + 1

/// A walk over a flat string's bytes in place, a chunk at a time, giving its breadcrumbs (T13) in order: the one walk
/// that builds an index (`FillCrumbs`) and that HV1-lite checks an index against (`CrumbsAgree`).
export struct CrumbScan {
    fs: Span
    w: CrumbWalk
    found: [ChunkCrumbs]u32
}

/// The breadcrumbs of one chunk: `CrumbScan.At(0 .. count)` are breadcrumbs `first ..` of the string.
export struct CrumbBatch {
    export first: u64
    export count: u64
}

/// A scan of flat string `flat` from its first byte.
export Cells.ScanCrumbs(&self, flat: u32): CrumbScan {
    return CrumbScan(fs: self.FlatSpan(flat), w: CrumbWalk(unit: 0, at: Pos(byte: 0, odd: false)), found: [0; ChunkCrumbs])
}

/// The next chunk's breadcrumbs; none at the end of the string, or where a sequence runs past it (bytes that are not
/// canonical WTF-8, T9) or HV4 refuses the cell (`Done` tells the end from the other two).
export CrumbScan.Next(mut self, cl: Cells): ?CrumbBatch {
    if self.w.at.byte >= self.fs.len {
        return none
    }
    k := ChunkLen(self.fs.len -% self.w.at.byte)
    chunk := cl.Bytes(self.fs.idx, self.fs.size, OffData +% self.w.at.byte, Cast[u64](k)) else {
        return none
    }
    first := CrumbCount(self.w.unit)
    used := CrumbChunk(chunk, self.w.at.byte, mut self.w, mut self.found[0..ChunkCrumbs], first)
    if used == 0 {
        return none
    }
    return some(CrumbBatch(first: first, count: CrumbCount(self.w.unit) -% first))
}

/// Breadcrumb `j` of the last batch.
export CrumbScan.At(&self, j: u64): u32 {
    return self.found[Cast[int](j)]
}

/// True once every byte of the string was walked.
export CrumbScan.Done(&self): bool {
    return self.w.at.byte >= self.fs.len
}

/// Writes every breadcrumb of flat string `flat` into index cell `crumbs`, walking the bytes a chunk at a time.
Cells.FillCrumbs(&self, flat: u32, crumbs: u32, size: u64) {
    var scan := self.ScanCrumbs(flat)
    for {
        batch := scan.Next(*self) else {
            break
        }
        for j in 0..batch.count {
            _ = self.bt.CellStoreRef32(self.c, crumbs, size, OffCrumbs +% ((batch.first +% j) << 2), scan.At(j))
        }
    }
}

/// The substring of units [from, to) of string `idx` (ECMA-262 22.1.3.25 String.prototype.substring, esid
/// sec-string.prototype.substring, step 10: the substring of S from from to to; clamping and ordering, steps 1 to 9,
/// are the builtin's), with 0 <= from <= to <= the length. T11: a long result whose ends are byte boundaries shares
/// the parent's bytes as a slice; anything else is copied, a cut pair's half re-encoded as a lone surrogate.
export StrHeap.Substring(mut self, idx: u32, from: u64, to: u64): StrError!u32 {
    cl := self.Cells()
    var cur_idx := idx
    var form: u32 = 0
    var flags: u8 = 0
    var units: u64 = 0
    var byte_len: u64 = 0
    var word3: u32 = 0
    var word3hi: u32 = 0
    var ref_field: u32 = 0
    for _ in 0..3 {
        if r := cl.bt.ReadCell(cl.c, cur_idx, FixedCellBytes) {
            form = r.U32(cage.OffShapeId)
            if form == FormThin {
                cur_idx = r.U32(OffRef)
                continue
            }
            flags = r.U8(cage.OffAux8)
            units = u64(r.U32(OffUnits))
            byte_len = u64(r.U32(OffByteLen))
            ref_field = r.U32(OffRef)
            word3 = r.U32(OffWord3)
            word3hi = r.U32(OffWord3Hi)
            break
        }
        break
    }
    var s := Resolved(idx: cur_idx, form: form)
    if form == FormRope {
        s = try self.Flattened(cur_idx)
        cl2 := self.Cells()
        if r2 := cl2.bt.ReadCell(cl2.c, s.idx, FixedCellBytes) {
            flags = r2.U8(cage.OffAux8)
            units = u64(r2.U32(OffUnits))
            byte_len = u64(r2.U32(OffByteLen))
            ref_field = r2.U32(OffRef)
            word3 = r2.U32(OffWord3)
            word3hi = r2.U32(OffWord3Hi)
        } else {
            flags = cl2.Flags(s.idx)
            units = u64(cl2.Units(s.idx))
            byte_len = u64(cl2.ByteLen(s.idx))
            ref_field = cl2.Ref(s.idx)
            word3 = cl2.Word3(s.idx)
            word3hi = cl2.Word3Hi(s.idx)
        }
    }
    if from == 0 && to == units {
        return s.idx
    }
    if to <= from {
        // The empty string needs no position; at a pair's second half both ends would locate inside one sequence.
        e := try self.AllocFlat(0, 0, FlagAscii | FlagUtf8)
        self.Cells().CheckCreated(e)
        return e
    }
    var flat := s.idx
    var base: u64 = 0
    var uoff: u64 = 0
    if s.form == FormSlice {
        flat = self.Cells().Unthin(ref_field)
        base = u64(word3)
        uoff = u64(word3hi)
    }
    var pf := Pos(byte: base +% from, odd: false)
    var pt := Pos(byte: base +% to, odd: false)
    if (flags & FlagAscii) == 0 && byte_len != units {
        pf = self.Locate(flat, uoff +% from)
        pt = self.Locate(flat, uoff +% to)
    }
    if !pf.odd && !pt.odd && pt.byte -% pf.byte >= tuning.SliceMinBytes {
        return try self.NewSlice(flat, pf.byte, uoff +% from, pt.byte -% pf.byte, to -% from, flags & (FlagAscii | FlagUtf8))
    }
    return try self.CopyRange(flat, pf, pt, to -% from)
}

/// T11: a slice of flat `parent` sharing its bytes from `boff` (and unit `uoff`).
StrHeap.NewSlice(mut self, parent: u32, boff: u64, uoff: u64, bytes: u64, units: u64, flags: u8): OutOfMemory!u32 {
    placed := try self.AllocPrivate(FixedCellBytes, FormSlice, flags, 0)
    cl := self.Cells()
    cl.InitHeader(placed.idx, Trunc[u32](units), 0, Trunc[u32](bytes))
    cl.InitSliceOffsets(placed.idx, Trunc[u32](boff), Trunc[u32](uoff))
    self.InitRef(placed, OffRef, parent)
    self.Cells().CheckCreated(placed.idx)
    return placed.idx
}

/// T11: copies the units between `pf` and `pt` of flat `flat`, `pf` at least one unit before `pt`, into a new flat
/// string; a pair cut at either end gives the half kept as a lone surrogate's three bytes. Its flags are exact: a kept
/// half makes both 0, and an uncut copy is short (under `tuning.SliceMinBytes`), so reading it again costs little.
StrHeap.CopyRange(mut self, flat: u32, pf: Pos, pt: Pos, units: u64): OutOfMemory!u32 {
    cl := self.Cells()
    r_flat := cl.bt.ReadCell(cl.c, flat, FixedCellBytes)
    flat_len := if rf := r_flat { u64(rf.U32(OffByteLen)) } else { u64(cl.ByteLen(flat)) }
    flat_size := FlatCellSize(flat_len)
    parent_flags := (if rf := r_flat { rf.U8(cage.OffAux8) } else { cl.Flags(flat) }) & (FlagAscii | FlagUtf8)
    // Fast path for flat ASCII substrings: every contiguous slice of a pure-ASCII string is guaranteed FlagAscii|FlagUtf8,
    // packing header + data + zero tail into one `CellWriteBytes` call when <= 64 bytes (skipping SummarizeSpan & 6 HV4 checks).
    if !pf.odd && !pt.odd && parent_flags == (FlagAscii | FlagUtf8) {
        bytes := pt.byte -% pf.byte
        size := FlatCellSize(bytes)
        if bytes <= 64 {
            if src := cl.Bytes(flat, flat_size, OffData +% pf.byte, bytes) {
                n32 := Trunc[u32](bytes)
                if bytes <= 8 {
                    var pack: [24]u8 = [0; 24]
                    WriteLeU32(mut pack, 0, n32)
                    WriteLeU32(mut pack, 8, n32)
                    for i in 0..src.Len() {
                        pack[16 + i] = src[i]
                    }
                    placed := try self.AllocPrivate(FixedCellBytes, FormFlat, FlagAscii | FlagUtf8, 0)
                    idx := placed.idx
                    _ = self.bt.CellWriteBytes(self.c, idx, FixedCellBytes, OffUnits, pack[0..24])
                    self.Cells().CheckCreated(idx)
                    return idx
                }
                var pack: [80]u8 = [0; 80]
                WriteLeU32(mut pack, 0, n32)
                WriteLeU32(mut pack, 8, n32)
                (mut pack[16..16 + src.Len()]).CopyFrom(src)
                body_len := Cast[int](size -% 8)
                placed := try self.AllocPrivate(size, FormFlat, FlagAscii | FlagUtf8, 0)
                idx := placed.idx
                _ = self.bt.CellWriteBytes(self.c, idx, size, OffUnits, pack[0..body_len])
                self.Cells().CheckCreated(idx)
                return idx
            }
        }
        r := try self.AllocFlat(bytes, units, FlagAscii | FlagUtf8)
        out := self.Cells()
        out.CopyBytes(flat, flat_size, OffData +% pf.byte, r, size, OffData, bytes)
        out.CheckCreated(r)
        return r
    }
    fs := Span(idx: flat, size: flat_size, off: OffData, len: flat_len)
    var head: [3]u8 = [0; 3]
    var tail: [3]u8 = [0; 3]
    var four: [4]u8 = [0; 4]
    var body_from := pf.byte
    if pf.odd {
        cl.ReadBytes(flat, fs.size, OffData +% pf.byte, mut four[0..4])
        SplitPair(four[0..4], false, mut head[0..3])
        body_from = body_from +% 4
    }
    if pt.odd {
        cl.ReadBytes(flat, fs.size, OffData +% pt.byte, mut four[0..4])
        SplitPair(four[0..4], true, mut tail[0..3])
    }
    hb: u64 = if pf.odd { 3 } else { 0 }
    tb: u64 = if pt.odd { 3 } else { 0 }
    body := pt.byte -% body_from
    bytes := hb +% body +% tb
    r := try self.AllocFlat(bytes, units, 0)
    size := FlatCellSize(bytes)
    out := self.Cells()
    if hb != 0 {
        out.WriteBytes(r, size, OffData, head[0..Cast[int](hb)])
    }
    out.CopyBytes(flat, fs.size, OffData +% body_from, r, size, OffData +% hb, body)
    if tb != 0 {
        out.WriteBytes(r, size, OffData +% hb +% body, tail[0..Cast[int](tb)])
    }
    if hb == 0 && tb == 0 {
        out.SetExactFlags(r)
    }
    out.CheckCreated(r)
    return r
}
