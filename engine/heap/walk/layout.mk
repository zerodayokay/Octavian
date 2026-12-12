// Why: heap walking must decode every cell's size, header width, variable length, and placement rules directly from word 0 and trusted shape/instance tables.
// What: module-private `Layout`, `Resolved`, `ShapeCache`, `ResolveLayout`, `ResolveLayoutCached`, and `Walker` placement checks.
// How: caches shape lookups in a 64-entry direct-mapped cache and verifies filler alignment, large-cell page spans, block flags, and gc-byte consistency.

import cage
import halo
import trusted

/// A cell's layout, as word 0 and the layout's one length field give it (O1, O9): the size, where its word 1 and
/// fixed internal words end, the variable part (its count of units and its padded bytes), and how many inline
/// property slots follow.
struct Layout {
    /// The cell's size in 8-byte granules.
    granules: u32
    /// 8 for a layout without word 1, else 16.
    header: u64
    /// The instance type's fixed internal words.
    fixed: u32
    /// The variable part's units after the fixed words, of the instance type's `var_kind` and `var_unit` (QR6).
    var_count: u32
    /// The variable part's bytes, padded to whole words.
    var_bytes: u64
    /// Inline property slots after the internal words (O7).
    slots: u32
    /// The instance type; the invalid descriptor for a filler.
    itype: trusted.InstanceTypeDesc
    /// True for a filler cell, which holds no fields (AL2).
    filler: bool
    /// The gc byte (O3).
    gc: u8
    /// The cell's shape/layout id (word 0).
    sid: u32
    /// The cell's word 0, read through bounds checks; its fields are read through it resized.
    cell: trusted.CellReader
}

/// `ResolveLayout`'s result: a fault, or the layout.
struct Resolved {
    fault: Fault
    layout: Layout
}

const FillerLayout: Layout = Layout(
    granules: 1,
    header: 8,
    fixed: 0,
    var_count: 0,
    var_bytes: 0,
    slots: 0,
    itype: trusted.InvalidInstanceTypeDesc,
    filler: true,
    gc: 0,
    sid: 0,
    cell: trusted.NoCellReader,
)

Unresolved(f: Fault): Resolved {
    return Resolved(fault: f, layout: FillerLayout)
}

const ShapeCacheSize: int = 64
const SharedArrayInstanceType: u16 = 50

/// Cached static shape and instance-type resolution for `sid` (all fields independent of cell placement or `var_count`).
struct CachedShape {
    sid: u32
    is_dynamic: bool
    internal_words: u8
    slots: u32
    min_bytes: u64
    header: u64
    fixed: u32
    itype: trusted.InstanceTypeDesc
}

const EmptyCachedShape: CachedShape = CachedShape(
    sid: 0,
    is_dynamic: false,
    internal_words: 0,
    slots: 0,
    min_bytes: 0,
    header: 8,
    fixed: 0,
    itype: trusted.InvalidInstanceTypeDesc,
)

struct ShapeCache {
    entries: [64]CachedShape
}

const EmptyShapeCache: ShapeCache = ShapeCache(entries: [EmptyCachedShape; 64])

/// Sizes the cell at `idx` from word 0 alone, or word 0 and its layout's one length field (01 O1), through the shape
/// table and the instance-type table (O9): shape id 0 with a filler tag is a filler (AL2); ids 1 to 255 are internal
/// layouts whose instance type is the id itself; every other id names a live shape whose
/// instance type gives the internal words, and whose own record must size the cell the same way (HV1). Reads stay
/// below `limit`, the end of the cell's block, until the size is known. HV4's check runs once, here; every later read
/// of the cell goes through its reader.
ResolveLayout(v: &HeapView, idx: u32, limit: u32): Resolved {
    cell := v.bt.ReadCell(v.c, idx, cage.CellHeaderBytes) else {
        return Unresolved(Fault.BadShape)
    }
    gc := cell.U8(cage.OffGc)
    if (gc & cage.GcForwarded) != 0 {
        return Unresolved(Fault.Forwarded)
    }
    var r := ResolveShape(v, &cell, idx, limit, cell.U32(cage.OffShapeId))
    r.layout.gc = gc
    r.layout.cell = cell
    return r
}

/// `ResolveLayout` using a per-walk direct-mapped shape/instance-type cache.
ResolveLayoutCached(v: &HeapView, idx: u32, limit: u32, cache: mut ShapeCache): Resolved {
    cell := v.bt.ReadCell(v.c, idx, cage.CellHeaderBytes) else {
        return Unresolved(Fault.BadShape)
    }
    gc := cell.U8(cage.OffGc)
    if (gc & cage.GcForwarded) != 0 {
        return Unresolved(Fault.Forwarded)
    }
    sid := cell.U32(cage.OffShapeId)
    if sid == trusted.InvalidShapeId {
        var r := ResolveFiller(&cell, idx, limit)
        r.layout.gc = gc
        r.layout.sid = sid
        r.layout.cell = cell
        return r
    }
    slot := Cast[int](sid & Trunc[u32](ShapeCacheSize - 1))
    var cached := cache.entries[slot]
    if cached.sid != sid {
        loaded := LoadCachedShape(v, sid)
        if loaded.fault != Fault.None {
            return Unresolved(loaded.fault)
        }
        cached = loaded.entry
        cache.entries[slot] = cached
    }
    var r := ResolveFromCached(&cell, idx, limit, &cached, v.c.ObjUsableSize())
    r.layout.gc = gc
    r.layout.sid = sid
    r.layout.cell = cell
    return r
}

struct LoadedShape {
    fault: Fault
    entry: CachedShape
}

LoadCachedShape(v: &HeapView, sid: u32): LoadedShape {
    var t := trusted.InvalidInstanceTypeDesc
    var is_dynamic := false
    var internal_words: u8 = 0
    var slots: u32 = 0
    if sid < trusted.FirstDynamicShapeId {
        t = v.types.Get(Trunc[u16](sid))
        if u32(t.instance_type) != sid || (t.flags & trusted.InstFlagInternalLayout) == 0 {
            return LoadedShape(fault: Fault.BadShape, entry: EmptyCachedShape)
        }
    } else {
        shape := v.shapes.RefExact(sid) else {
            return LoadedShape(fault: Fault.BadShape, entry: EmptyCachedShape)
        }
        rec := shape.Record()
        t = v.types.Get(rec.instance_type)
        if t.instance_type != rec.instance_type || !t.IsValid() || (t.flags & trusted.InstFlagInternalLayout) != 0 {
            return LoadedShape(fault: Fault.BadShape, entry: EmptyCachedShape)
        }
        is_dynamic = true
        internal_words = rec.internal_words
        slots = u32(rec.inline_cap)
    }
    fixed := u32(t.fixed_internal_words)
    if fixed > Trunc[u32](trusted.MaxFixedInternalWords) {
        return LoadedShape(fault: Fault.BadShape, entry: EmptyCachedShape)
    }
    if t.var_kind != trusted.VarNone && !t.VarRuleValid() {
        return LoadedShape(fault: Fault.BadShape, entry: EmptyCachedShape)
    }
    if t.var_kind == trusted.VarNone && is_dynamic && u64(internal_words) != u64(fixed) {
        return LoadedShape(fault: Fault.SizeMismatch, entry: EmptyCachedShape)
    }
    header: u64 = if (t.flags & trusted.InstFlagNoWord1) != 0 { cage.CellHeaderBytes } else { cage.ObjectHeaderBytes }
    return LoadedShape(
        fault: Fault.None,
        entry: CachedShape(
            sid: sid,
            is_dynamic: is_dynamic,
            internal_words: internal_words,
            slots: slots,
            min_bytes: t.CellSize(0),
            header: header,
            fixed: fixed,
            itype: t,
        ),
    )
}

ResolveFromCached(cell: &trusted.CellReader, idx: u32, limit: u32, cached: &CachedShape, usable_size: u64): Resolved {
    var count: u32 = 0
    var var_bytes: u64 = 0
    if cached.itype.var_kind != trusted.VarNone {
        if u64(limit -% idx) < (cached.min_bytes >> 3) {
            return Unresolved(Fault.BadShape)
        }
        fixed_part := cell.Resize(cached.min_bytes) else {
            return Unresolved(Fault.BadShape)
        }
        count = fixed_part.U32(u64(cached.itype.var_count_offset))
        var_bytes = cached.itype.VarBytes(count) else {
            return Unresolved(Fault.BadShape)
        }
        if cached.is_dynamic {
            expected_words := if cached.itype.instance_type == SharedArrayInstanceType {
                u64(cached.fixed)
            } else {
                u64(cached.fixed) +% (var_bytes >> 3)
            }
            if u64(cached.internal_words) != expected_words {
                return Unresolved(Fault.SizeMismatch)
            }
        }
    }
    bytes := cached.min_bytes +% var_bytes +% (u64(cached.slots) << 3)
    if bytes >= usable_size {
        return Unresolved(Fault.BadShape)
    }
    lay := Layout(
        granules: Trunc[u32](bytes >> 3),
        header: cached.header,
        fixed: cached.fixed,
        var_count: count,
        var_bytes: var_bytes,
        slots: cached.slots,
        itype: cached.itype,
        filler: false,
        gc: 0,
        sid: cached.sid,
        cell: trusted.NoCellReader,
    )
    return Resolved(fault: Fault.None, layout: lay)
}

/// Resolves shape id `sid` of the cell at `idx` to its layout: a filler, an internal layout or a live shape's.
ResolveShape(v: &HeapView, cell: &trusted.CellReader, idx: u32, limit: u32, sid: u32): Resolved {
    if sid == trusted.InvalidShapeId {
        return ResolveFiller(cell, idx, limit)
    }
    if sid < trusted.FirstDynamicShapeId {
        t := v.types.Get(Trunc[u16](sid))
        if u32(t.instance_type) != sid || (t.flags & trusted.InstFlagInternalLayout) == 0 {
            return Unresolved(Fault.BadShape)
        }
        return ResolveTyped(cell, idx, limit, t, 0, v.c.ObjUsableSize())
    }
    shape := v.shapes.RefExact(sid) else {
        return Unresolved(Fault.BadShape)
    }
    rec := shape.Record()
    t := v.types.Get(rec.instance_type)
    if t.instance_type != rec.instance_type || !t.IsValid() || (t.flags & trusted.InstFlagInternalLayout) != 0 {
        return Unresolved(Fault.BadShape)
    }
    r := ResolveTyped(cell, idx, limit, t, u32(rec.inline_cap), v.c.ObjUsableSize())
    if r.fault != Fault.None {
        return r
    }
    // O1: the shape's own record sizes the cell the same way: its internal words include the captures (S9, CL1).
    // SharedArray: `internal_words` counts the fixed header/length/lock/hash words (3), while elements are variable.
    expected_words := if t.instance_type == SharedArrayInstanceType {
        u64(r.layout.fixed)
    } else {
        u64(r.layout.fixed) +% (r.layout.var_bytes >> 3)
    }
    if u64(rec.internal_words) != expected_words {
        return Unresolved(Fault.SizeMismatch)
    }
    return r
}

/// A filler: 8 bytes for `InternalLayoutFiller8`, else the granule count its word 1 holds (AL2).
ResolveFiller(cell: &trusted.CellReader, idx: u32, limit: u32): Resolved {
    tag := cell.U8(cage.OffAux8)
    if tag == halo.InternalLayoutFiller8 {
        return Resolved(fault: Fault.None, layout: FillerLayout)
    }
    if tag != halo.InternalLayoutFillerVar || limit -% idx < 2 {
        return Unresolved(Fault.BadShape)
    }
    word1 := cell.Resize(cage.ObjectHeaderBytes) else {
        return Unresolved(Fault.BadShape)
    }
    granules := word1.U32(cage.OffElements)
    if granules < 2 {
        return Unresolved(Fault.BadShape)
    }
    var lay := FillerLayout
    lay.granules = granules
    return Resolved(fault: Fault.None, layout: lay)
}

/// Sizes a cell of instance type `t` with `slots` inline slots: the fixed size, plus, for a variable layout, the
/// variable part its count field gives (`InstanceTypeDesc.VarBytes`: units, a presence bitmap, a minimum word, or a
/// size word), padded to words (O1, O9, QR6, halo-followups Q3). A size word that is no cell is a fault.
ResolveTyped(cell: &trusted.CellReader, idx: u32, limit: u32, t: trusted.InstanceTypeDesc, slots: u32, usable_size: u64): Resolved {
    header: u64 = if (t.flags & trusted.InstFlagNoWord1) != 0 { cage.CellHeaderBytes } else { cage.ObjectHeaderBytes }
    fixed := u32(t.fixed_internal_words)
    if fixed > Trunc[u32](trusted.MaxFixedInternalWords) {
        return Unresolved(Fault.BadShape)
    }
    min_bytes := t.CellSize(0)
    var count: u32 = 0
    var var_bytes: u64 = 0
    if t.var_kind != trusted.VarNone {
        // The count is a raw 32-bit internal field inside the fixed part, read only once that part fits the block.
        if !t.VarRuleValid() || u64(limit -% idx) < (min_bytes >> 3) {
            return Unresolved(Fault.BadShape)
        }
        fixed_part := cell.Resize(min_bytes) else {
            return Unresolved(Fault.BadShape)
        }
        count = fixed_part.U32(u64(t.var_count_offset))
        var_bytes = t.VarBytes(count) else {
            return Unresolved(Fault.BadShape)
        }
    }
    bytes := min_bytes +% var_bytes +% (u64(slots) << 3)
    // No cell spans the whole usable cage (its null region alone is no cell), and its granule count must fit a u32.
    if bytes >= usable_size {
        return Unresolved(Fault.BadShape)
    }
    lay := Layout(
        granules: Trunc[u32](bytes >> 3),
        header: header,
        fixed: fixed,
        var_count: count,
        var_bytes: var_bytes,
        slots: slots,
        itype: t,
        filler: false,
        gc: 0,
        sid: 0,
        cell: trusted.NoCellReader,
    )
    return Resolved(fault: Fault.None, layout: lay)
}

/// Checks where the cell sits against its size (IM1, AL2, AL4, AL6) and its gc byte against its block (HV1);
/// false when the cell lies outside what the walk may read, so its fields are skipped.
Walker.CheckPlacement(mut self, idx: u32, b: u32, d: &BlockMeta, lay: &Layout, limit: u32): bool {
    gc := lay.gc
    bytes := u64(lay.granules) << 3
    is_large := (gc & cage.GcLarge) != 0
    // AL2: every cell above 8 KiB, and no other, is large; a filler is sized by the hole it covers.
    if !lay.filler && (bytes > halo.MediumMaxBytes) != is_large {
        self.report.Add(Fault.SizeClass, idx, 0)
        return false
    }
    if is_large != ((d.flags & trusted.BlockFlagLarge) != 0) {
        self.report.Add(Fault.SizeClass, idx, 0)
        return false
    }
    if is_large {
        if !self.CheckLargeSpan(idx, b, d, gc, bytes) {
            return false
        }
    } else if lay.granules > limit -% idx {
        self.report.Add(Fault.CrossesBlock, idx, 0)
        return false
    }
    self.CheckGcAgainstBlock(idx, d, gc)
    if !lay.filler {
        // AL4: an overflow block holds only medium cells, a pinned-only block only pinned ones.
        if (d.flags & trusted.BlockFlagOverflow) != 0 && halo.ClassifySize(bytes) != halo.SizeClass.Medium {
            self.report.Add(Fault.OverflowBlock, idx, 0)
        }
        if (d.flags & trusted.BlockFlagPinnedOnly) != 0 && (gc & cage.GcPinned) == 0 {
            self.report.Add(Fault.PinnedBlock, idx, 0)
        }
    }
    return true
}

/// The gc byte agrees with the block (HV1): `public` only in public or mixed blocks, and every cell of a public
/// block public (H1, IM2).
Walker.CheckGcAgainstBlock(mut self, idx: u32, d: &BlockMeta, gc: u8) {
    public := (gc & cage.GcPublic) != 0
    if public {
        if d.state != trusted.BlockStatePublic && d.state != trusted.BlockStateMixed {
            self.report.Add(Fault.GcBlock, idx, 0)
        }
    } else if d.state == trusted.BlockStatePublic {
        self.report.Add(Fault.GcBlock, idx, 0)
    }
}

/// AL6: a large cell lies inside the committed page run its block descriptor records for it (so its start is a page
/// start), and every block it spans is a large block in the same state with the same owner as its first, the agent
/// for a private cell and the cluster for a public one.
Walker.CheckLargeSpan(mut self, idx: u32, b: u32, d: &BlockMeta, gc: u8, bytes: u64): bool {
    start := u64(idx) << 3
    usable := self.v.c.ObjUsableSize()
    if start >= usable || bytes > (u64(self.v.bt.LoadLargeRun(idx)) *% halo.LargePageBytes) || bytes > usable -% start {
        self.report.Add(Fault.LargeCell, idx, 0)
        return false
    }
    want_state := if (gc & cage.GcPublic) != 0 { trusted.BlockStatePublic } else { trusted.BlockStateOldPrivate }
    if d.state != want_state {
        self.report.Add(Fault.LargeCell, idx, 0)
        return false
    }
    last := Trunc[u32]((start +% bytes -% 1) >> 15)
    if last >= self.committed_len {
        self.report.Add(Fault.LargeCell, idx, 0)
        return false
    }
    var nb := b +% 1
    for nb <= last {
        nd := &self.blocks[Cast[int](nb)]
        if nd.state != d.state || nd.owner != d.owner || (nd.flags & trusted.BlockFlagLarge) == 0 {
            self.report.Add(Fault.LargeCell, idx, 0)
            return false
        }
        nb = nb +% 1
    }
    return true
}
