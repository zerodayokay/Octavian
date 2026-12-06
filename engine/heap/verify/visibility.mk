// Why: cluster concurrency depends on strict ownership isolation between private heaps and published/shared cells that must be checked after publication and collections.
// What: visibility fault codes (`H1Failed`..`EX10Failed`), `PublicChecksums`, `CheckVisibility`, `CheckVisibilityWithUnswept`, `CheckPublicChecksums`, and `CheckMixedStarts`.
// How: scans live cells, mixed-block start bitmaps, published string layouts, and shapes to report the first violated visibility or immutability rule.

import cage
import cx
import halo
import std.math
import trusted
import walk
import word

/// HV1 invariant code: H1 violation (private cell refers to another owner's private cell).
export const H1Failed: u32 = cx.InvariantCode(0x48, 1)
/// HV1 invariant code: H2 violation (public cell refers to private cell or holds `GcRemembered`).
export const H2Failed: u32 = cx.InvariantCode(0x48, 2)
/// HV1 invariant code: H8 violation (mixed-block public-start bitmap disagrees with cell `GcPublic` / `GcPinned` bits).
export const H8Failed: u32 = cx.InvariantCode(0x48, 8)
/// HV1 invariant code: T15 violation (public rope/thin string or missing prepared string flags/breadcrumbs/parent).
export const T15VisFailed: u32 = cx.InvariantCode(0x54, 15)
/// HV1 invariant code: publication checksum mismatch on a published cell (`HV1`).
export const PubChecksumFailed: u32 = cx.InvariantCode(0x48, 7)
/// HV1 invariant code: S12 violation (agent-local shape used by wrong-owner/public cell, or cluster shape naming a private cell).
export const S12Failed: u32 = cx.InvariantCode(0x53, 12)
/// HV1 invariant code: EX10 violation (invalid shared struct/array/mutex/condition placement or immutable shape invariant).
export const EX10Failed: u32 = cx.InvariantCode(0x45, 10)

/// Internal layout instance types (`oct_object.cell` / `oct_object.string` / `oct_object.symbol` / `oct_object.bigint`).
const LayoutAccessorPair: u16 = 131
const LayoutStringFlat: u16 = 132
const LayoutStringRope: u16 = 133
const LayoutStringSlice: u16 = 134
const LayoutStringThin: u16 = 135
const LayoutSymbol: u16 = 136
const LayoutBigInt: u16 = 137
const LayoutStringIndex: u16 = 139
const StringFlagAscii: u8 = 1 << 0
const StringFlagHash: u8 = 1 << 2
const StringFlagHasIndex: u8 = 1 << 5
const StringFlagCanonicalNumericComputed: u8 = 1 << 6
const OffStringRef: u64 = 20
const StringCrumbStride: u32 = 64
const StringMaxCrumbedBytes: u64 = 0x8000_0000
/// Shape flag `ShapeFlagExtensible` (`01 3.1` / `oct_object.shape`).
const PubShapeFlagExtensible: u16 = 1 << 0
/// Shape flag `ShapeFlagFrozen` (`01 3.1` / `oct_object.shape`).
const PubShapeFlagFrozen: u16 = 1 << 2
/// Shape flag `ShapeFlagNoTransitions` (`01 EX10` / `oct_object.shape`).
const PubShapeFlagNoTransitions: u16 = 1 << 14
/// Shared-exotic instance type ids (`oct_object.shape` / `oct_object.exotic`).
const InstSharedStruct: u16 = 49
const InstSharedArray: u16 = 50
const InstMutex: u16 = 51
const InstCondition: u16 = 52

IsSharedImmutableInst(t: u16): bool {
    return t == InstSharedStruct || t == InstSharedArray || t == InstMutex || t == InstCondition
}

/// Side table storing the publication checksum of every published cell's immutable header/shape/body (`HV1`).
export linear view struct PublicChecksums {
    by_cell: Map[u32, u64]
    cells: List[u32]
}

/// Creates an empty publication checksum table backed by `a`.
export PublicChecksums.New(a: &Arena): PublicChecksums from a {
    return PublicChecksums(
        by_cell: Map[u32, u64].New(a),
        cells: List[u32].New(a),
    )
}

/// Releases arena-backed lists owned by `PublicChecksums`.
export PublicChecksums.Done(self) {
    PublicChecksums(by_cell, cells) := self
    _ = by_cell
    _ = cells.Done()
}

/// FNV-1a 64-bit step over a byte.
FnvByte(h: u64, b: u8): u64 {
    return (h ^ u64(b)) *% 0x0000_0100_0000_01B3
}

/// FNV-1a 64-bit step over a `u32`.
FnvU32(h: u64, v: u32): u64 {
    var x := FnvByte(h, Trunc[u8](v & 0xFF))
    x = FnvByte(x, Trunc[u8]((v >> 8) & 0xFF))
    x = FnvByte(x, Trunc[u8]((v >> 16) & 0xFF))
    return FnvByte(x, Trunc[u8]((v >> 24) & 0xFF))
}

/// FNV-1a 64-bit step over a `u64`.
FnvU64(h: u64, v: u64): u64 {
    var x := FnvU32(h, Trunc[u32](v & 0xFFFF_FFFF))
    return FnvU32(x, Trunc[u32](v >> 32))
}

/// Computes the publication checksum of published cell `idx` (`HV1`: immutable header fields `shape_id`, `aux8`,
/// `aux16`, `GcPublic | GcPinned` visibility bits, cell size, word 1, and full payload for immutable/frozen cells).
/// Note: returns `none` if `idx` cannot be sized or lies outside committed/valid starts.
export ComputeCellChecksum(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    shapes: &trusted.ShapeTable,
    types: &trusted.InstanceTypeTable,
    idx: u32,
): ?u64 {
    if u64(idx) < (cage.NullRegionSize >> 3) {
        return none
    }
    b := idx >> 12
    if b >= bt.CommittedLen() {
        return none
    }
    sf := bt.LoadStateFlags(b)
    if sf.state == trusted.BlockStateFree || sf.state == trusted.BlockStateNursery {
        return none
    }
    if !bt.HasStartBit(idx) {
        return none
    }
    hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) else {
        return none
    }
    layouts := halo.Layouts(shapes: shapes, types: types)
    limit := halo.OldLimit(bt, idx)
    plan := layouts.Plan(&hdr, idx, limit) else {
        return none
    }
    if plan.filler {
        return none
    }
    sid := hdr.U32(cage.OffShapeId)
    aux8 := hdr.U8(cage.OffAux8)
    gc := hdr.U8(cage.OffGc) & (cage.GcPublic | cage.GcPinned)
    aux16_lo := hdr.U8(cage.OffAux16)
    aux16_hi := hdr.U8(cage.OffAux16 +% 1)

    var h: u64 = 0xCBF2_9CE4_8422_2325
    h = FnvU32(h, sid)
    h = FnvByte(h, aux8)
    h = FnvByte(h, gc)
    h = FnvByte(h, aux16_lo)
    h = FnvByte(h, aux16_hi)
    h = FnvU64(h, plan.bytes)
    if plan.bytes >= cage.ObjectHeaderBytes {
        if r16 := bt.ReadCell(c, idx, cage.ObjectHeaderBytes) {
            h = FnvU64(h, r16.Value(8))
        }
    }
    // For immutable cells (strings, symbols, bigints, accessor pairs, breadcrumb index, or frozen dynamic-shape objects)
    // include body words in the checksum.
    var immutable := sid == u32(LayoutStringFlat) || sid == u32(LayoutStringSlice) || sid == u32(LayoutAccessorPair) || sid == u32(LayoutSymbol) || sid == u32(LayoutBigInt) || sid == u32(LayoutStringIndex)
    if sid >= trusted.FirstDynamicShapeId {
        if sr := shapes.RefExact(sid) {
            rec := sr.Record()
            if (rec.flags & PubShapeFlagFrozen) != 0 {
                immutable = true
            }
        }
    }
    if immutable && plan.bytes > cage.ObjectHeaderBytes {
        if body := bt.CellBytes(c, idx, plan.bytes, cage.ObjectHeaderBytes, plan.bytes -% cage.ObjectHeaderBytes) {
            for byte in body {
                h = FnvByte(h, byte)
            }
        }
    }
    return some(h)
}

/// Records the publication checksum for published cell `idx` in `self`.
export PublicChecksums.RecordCell(
    mut self,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    shapes: &trusted.ShapeTable,
    types: &trusted.InstanceTypeTable,
    idx: u32,
): bool {
    sum := ComputeCellChecksum(c, bt, shapes, types, idx) else {
        return false
    }
    if !self.by_cell.Has(&idx) {
        self.cells.Push(idx) else {
            return false
        }
    }
    self.by_cell.Set(idx, sum) else {
        return false
    }
    return true
}

/// Records publication checksums for every cell index in `cells`.
export PublicChecksums.RecordCells(
    mut self,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    shapes: &trusted.ShapeTable,
    types: &trusted.InstanceTypeTable,
    cells: []u32,
): bool {
    for idx in cells {
        if !self.RecordCell(c, bt, shapes, types, idx) {
            return false
        }
    }
    return true
}

/// Returns the recorded publication checksum for `idx`, if any.
export PublicChecksums.Get(&self, idx: u32): ?u64 {
    p := self.by_cell.Get(&idx) else {
        return none
    }
    return some(*p)
}

/// Visitor checking H1 & H2 visibility on every traced `Value` and `ref32` slot of a single cell.
view struct VisFieldChecker {
    v: &walk.HeapView
    committed: u32
    src: u32
    src_public: bool
    src_owner: u32
    bytes: u64
    h1_fail: bool
    h2_fail: bool
}

impl halo.FieldVisitor for VisFieldChecker {
    ValueField(mut self, off: u64) {
        w := self.v.bt.CellLoadValue(self.v.c, self.src, self.bytes, off)
        if word.IsReference(w) {
            self.CheckTarget(word.RefIndex(w))
        }
    }

    Ref32Field(mut self, off: u64) {
        r := self.v.bt.CellLoadRef32(self.v.c, self.src, self.bytes, off)
        if r != 0 {
            self.CheckTarget(r)
        }
    }
}

VisFieldChecker.CheckTarget(mut self, t: u32) {
    if u64(t) < (cage.NullRegionSize >> 3) {
        return
    }
    tb := t >> 12
    if tb >= self.committed {
        return
    }
    tsf := self.v.bt.LoadStateFlags(tb)
    if tsf.state == trusted.BlockStateFree {
        return
    }
    if tsf.state == trusted.BlockStateImage {
        return
    }
    var target_public := tsf.state == trusted.BlockStatePublic
    if tsf.state == trusted.BlockStateMixed {
        tgc := self.v.bt.CellLoadGc(self.v.c, t, cage.CellHeaderBytes)
        target_public = (tgc & cage.GcPublic) != 0
    }
    if self.src_public {
        // H2: a public cell refers only to public or image cells.
        if !target_public {
            self.h2_fail = true
        }
    } else if !target_public {
        // H1: a private cell refers only to private cells of the same owner (or public/image).
        t_owner := self.v.bt.GetDesc(tb).owner
        if t_owner != self.src_owner {
            self.h1_fail = true
        }
    }
}

/// Checks H1, H2, and basic T15 (no public rope/thin string) on a single cell `idx`.
CheckCellVisibility(
    v: &walk.HeapView,
    layouts: halo.Layouts,
    committed: u32,
    b: u32,
    state: u8,
    owner: u32,
    idx: u32,
    limit: u32,
    check_t15_full: bool,
    report: mut walk.Report,
) {
    hdr := v.bt.ReadCell(v.c, idx, cage.CellHeaderBytes) else {
        return
    }
    plan := layouts.Plan(&hdr, idx, limit) else {
        return
    }
    if plan.filler {
        return
    }
    gc := hdr.U8(cage.OffGc)
    if state == trusted.BlockStateNursery && (gc & cage.GcPublic) != 0 {
        report.Add(walk.Fault.ObjectCheck, idx, H2Failed)
    }
    if state == trusted.BlockStatePublic && (gc & cage.GcPublic) == 0 {
        report.Add(walk.Fault.ObjectCheck, idx, H2Failed)
    }
    src_public := (gc & cage.GcPublic) != 0 || state == trusted.BlockStatePublic
    if src_public && (gc & cage.GcRemembered) != 0 {
        report.Add(walk.Fault.ObjectCheck, idx, H2Failed)
    }
    if src_public {
        it := plan.instance_type
        if it == LayoutStringRope || it == LayoutStringThin {
            report.Add(walk.Fault.ObjectCheck, idx, T15VisFailed)
        } else if check_t15_full && (it == LayoutStringFlat || it == LayoutStringSlice) {
            flags := hdr.U8(cage.OffAux8)
            if (flags & (StringFlagHash | StringFlagCanonicalNumericComputed)) != (StringFlagHash | StringFlagCanonicalNumericComputed) {
                report.Add(walk.Fault.ObjectCheck, idx, T15VisFailed)
            }
            if it == LayoutStringFlat {
                if (flags & StringFlagAscii) == 0 {
                    if hdr24 := v.bt.ReadCell(v.c, idx, 24) {
                        units := hdr24.U32(8)
                        byte_len := hdr24.U32(16)
                        if units > StringCrumbStride && u64(byte_len) < StringMaxCrumbedBytes && (flags & StringFlagHasIndex) == 0 {
                            report.Add(walk.Fault.ObjectCheck, idx, T15VisFailed)
                        }
                    }
                }
                if (flags & StringFlagHasIndex) != 0 {
                    crumbs := v.bt.CellLoadRef32(v.c, idx, plan.bytes, OffStringRef)
                    if crumbs == 0 || v.bt.CellLoadShapeId(v.c, crumbs, cage.CellHeaderBytes) != u32(LayoutStringIndex) || (v.bt.CellLoadGc(v.c, crumbs, cage.CellHeaderBytes) & (cage.GcPublic | cage.GcPinned)) != (cage.GcPublic | cage.GcPinned) {
                        report.Add(walk.Fault.ObjectCheck, idx, T15VisFailed)
                    }
                }
            }
            if it == LayoutStringSlice {
                parent := v.bt.CellLoadRef32(v.c, idx, plan.bytes, OffStringRef)
                if parent == 0 || v.bt.CellLoadShapeId(v.c, parent, cage.CellHeaderBytes) != u32(LayoutStringFlat) || (v.bt.CellLoadGc(v.c, parent, cage.CellHeaderBytes) & cage.GcPublic) == 0 {
                    report.Add(walk.Fault.ObjectCheck, idx, T15VisFailed)
                }
            }
        }
    }
    var checker := VisFieldChecker(
        v: v,
        committed: committed,
        src: idx,
        src_public: src_public,
        src_owner: owner,
        bytes: plan.bytes,
        h1_fail: false,
        h2_fail: false,
    )
    plan.Fields(0, 0xFFFF_FFFF_FFFF_FFFF, mut checker)
    if checker.h1_fail {
        report.Add(walk.Fault.ObjectCheck, idx, H1Failed)
    }
    if checker.h2_fail {
        report.Add(walk.Fault.ObjectCheck, idx, H2Failed)
    }
    sid := hdr.U32(cage.OffShapeId)
    if sid >= trusted.FirstDynamicShapeId {
        if sr := v.shapes.RefExact(sid) {
            srec := sr.Record()
            if srec.owner != 0 {
                // S12: every agent-local shape is used ONLY by private cells belonging to its owner.
                if src_public || owner != srec.owner {
                    report.Add(walk.Fault.ObjectCheck, idx, S12Failed)
                }
            }
            if IsSharedImmutableInst(srec.instance_type) {
                // EX10 / 04 5.1-5.2: allocated public and pinned with a cluster-shared non-transitioning shape.
                if !src_public || (gc & cage.GcPinned) == 0 || (state != trusted.BlockStatePublic && state != trusted.BlockStateMixed) {
                    report.Add(walk.Fault.ObjectCheck, idx, EX10Failed)
                } else if srec.owner != 0 || (srec.flags & PubShapeFlagNoTransitions) == 0 || (srec.flags & PubShapeFlagExtensible) != 0 {
                    report.Add(walk.Fault.ObjectCheck, idx, EX10Failed)
                } else if (srec.instance_type == InstMutex || srec.instance_type == InstCondition) && (srec.prop_count != 0 || srec.inline_cap != 0) {
                    report.Add(walk.Fault.ObjectCheck, idx, EX10Failed)
                }
            }
        }
    }
}

/// Checks H1, H2, and T15 rope/thin exclusion across all committed blocks in `v`.
export CheckVisibility(v: &walk.HeapView, report: mut walk.Report) {
    CheckVisibilityMode(v, none, false, mut *report)
}

/// Checks H1, H2, and T15 rope/thin exclusion across committed blocks in `v`, skipping unmarked dead cells in `unswept`.
export CheckVisibilityWithUnswept(v: &walk.HeapView, unswept: ?&Map[u32, bool], report: mut walk.Report) {
    CheckVisibilityMode(v, unswept, false, mut *report)
}

/// Checks H1, H2, and (when `check_t15_full` is true) full T15 string preparation bits across `v`.
CheckVisibilityMode(v: &walk.HeapView, unswept: ?&Map[u32, bool], check_t15_full: bool, report: mut walk.Report) {
    layouts := halo.Layouts(shapes: v.shapes, types: v.types)
    committed := v.bt.CommittedLen()
    var b: u32 = 0
    for b < committed {
        d := v.bt.GetDesc(b)
        state := d.state
        if state == trusted.BlockStateFree {
            b = b +% 1
            continue
        }
        is_unswept := if u := unswept { u.Has(&b) } else { false }
        base := b *% trusted.GranulesPerBlock
        if state == trusted.BlockStateNursery {
            var end := base +% trusted.GranulesPerBlock
            if b == v.open_block {
                if v.open_top -% base <= trusted.GranulesPerBlock {
                    end = v.open_top
                } else if v.open_top < base {
                    end = base
                }
            }
            var idx := base
            for idx < end {
                hdr := v.bt.ReadCell(v.c, idx, cage.CellHeaderBytes) else {
                    break
                }
                plan := layouts.Plan(&hdr, idx, end) else {
                    break
                }
                gran := Trunc[u32](plan.bytes >> 3)
                if gran == 0 || gran > end -% idx {
                    break
                }
                if !plan.filler {
                    CheckCellVisibility(v, layouts, committed, b, state, d.owner, idx, end, check_t15_full, mut *report)
                }
                idx = idx +% gran
            }
        } else {
            var w: u32 = 0
            for w < trusted.BitmapWordsPerBlock {
                var starts := v.bt.StartBitsWord(b, w)
                for starts != 0 {
                    idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
                    starts = starts & (starts -% 1)
                    if is_unswept && !v.bt.HasMarkBit(idx) {
                        continue
                    }
                    limit := halo.OldLimit(v.bt, idx)
                    CheckCellVisibility(v, layouts, committed, b, state, d.owner, idx, limit, check_t15_full, mut *report)
                }
                w = w +% 1
            }
        }
        b = b +% 1
    }
    CheckShapesS12(v, committed, mut *report)
}

/// Ownership classification of a cage reference named by a shape record (`S12`).
struct ShapeRefOwnership {
    in_cage: bool
    is_public: bool
    owner: u32
    pinned: bool
}

ClassifyShapeRef(v: &walk.HeapView, committed: u32, idx: u32): ShapeRefOwnership {
    if u64(idx) < (cage.NullRegionSize >> 3) {
        return ShapeRefOwnership(in_cage: false, is_public: false, owner: 0, pinned: false)
    }
    b := idx >> 12
    if b >= committed {
        return ShapeRefOwnership(in_cage: false, is_public: false, owner: 0, pinned: false)
    }
    sf := v.bt.LoadStateFlags(b)
    if sf.state == trusted.BlockStateFree {
        return ShapeRefOwnership(in_cage: false, is_public: false, owner: 0, pinned: false)
    }
    if sf.state == trusted.BlockStatePublic || sf.state == trusted.BlockStateImage {
        return ShapeRefOwnership(in_cage: true, is_public: true, owner: 0, pinned: true)
    }
    if sf.state == trusted.BlockStateNursery {
        gc := v.bt.CellLoadGc(v.c, idx, cage.CellHeaderBytes)
        return ShapeRefOwnership(
            in_cage: true,
            is_public: (gc & cage.GcPublic) != 0,
            owner: v.bt.GetDesc(b).owner,
            pinned: (gc & cage.GcPinned) != 0,
        )
    }
    if !v.bt.HasStartBit(idx) {
        return ShapeRefOwnership(in_cage: false, is_public: false, owner: 0, pinned: false)
    }
    gc := v.bt.CellLoadGc(v.c, idx, cage.CellHeaderBytes)
    is_pub := (gc & cage.GcPublic) != 0
    return ShapeRefOwnership(
        in_cage: true,
        is_public: is_pub,
        owner: if is_pub { 0 } else { v.bt.GetDesc(b).owner },
        pinned: (gc & cage.GcPinned) != 0,
    )
}

/// HV1 S12 & EX10 shape-table invariants:
/// - No cluster shape (`owner == 0`) names a private cell in its prototype or descriptors (`S12`).
/// - Every agent-local shape (`owner != 0`) names only public cells or pinned cells of `owner` (`S12`).
/// - Every `EX10` / `ShapeFlagNoTransitions` shape is cluster-shared, non-extensible, and has zero transitions (`EX10`).
CheckShapesS12(v: &walk.HeapView, committed: u32, report: mut walk.Report) {
    n := v.shapes.CommittedLen()
    var id := trusted.FirstDynamicShapeId
    for id < n {
        if sr := v.shapes.RefExact(id) {
            rec := sr.Record()
            if rec.IsValid() {
                var s12_bad := false
                if word.IsObject(rec.prototype) {
                    po := ClassifyShapeRef(v, committed, word.RefIndex(rec.prototype))
                    if po.in_cage && !po.is_public {
                        if rec.owner == 0 || po.owner != rec.owner || !po.pinned {
                            s12_bad = true
                        }
                    }
                }
                if !s12_bad && rec.prop_count > 0 && !rec.descriptors.IsNone() {
                    desc_limit := if u32(rec.prop_count) < rec.descriptors.Len() { u32(rec.prop_count) } else { rec.descriptors.Len() }
                    var i: u32 = 0
                    for i < desc_limit {
                        key := Trunc[u32](rec.descriptors.At(i))
                        ko := ClassifyShapeRef(v, committed, key)
                        if ko.in_cage && !ko.is_public {
                            if rec.owner == 0 || ko.owner != rec.owner || !ko.pinned {
                                s12_bad = true
                                break
                            }
                        }
                        i = i +% 1
                    }
                }
                if s12_bad {
                    report.Add(walk.Fault.ShapeCheck, id, S12Failed)
                }
                if (rec.flags & PubShapeFlagNoTransitions) != 0 || IsSharedImmutableInst(rec.instance_type) {
                    var ex10_bad := rec.owner != 0 || (rec.flags & PubShapeFlagNoTransitions) == 0 || (rec.flags & PubShapeFlagExtensible) != 0 || v.shapes.ChildCount(id) != 0
                    if (rec.instance_type == InstMutex || rec.instance_type == InstCondition) && (rec.prop_count != 0 || rec.inline_cap != 0) {
                        ex10_bad = true
                    }
                    if ex10_bad {
                        report.Add(walk.Fault.ShapeCheck, id, EX10Failed)
                    }
                }
            }
        }
        id = id +% 1
    }
}

/// HV1: recomputes the publication checksum of every cell in `pub_sums` and reports `Fault.Checksum` with
/// `PubChecksumFailed` on any mismatch or missing/reclaimed cell.
export CheckPublicChecksums(v: &walk.HeapView, pub_sums: &PublicChecksums, report: mut walk.Report) {
    for idx in pub_sums.cells.Items() {
        expected := pub_sums.Get(idx) else {
            continue
        }
        now := ComputeCellChecksum(v.c, v.bt, v.shapes, v.types, idx) else {
            report.Add(walk.Fault.Checksum, idx, PubChecksumFailed)
            continue
        }
        if now != expected {
            report.Add(walk.Fault.Checksum, idx, PubChecksumFailed)
        }
    }
}

/// HV1 / H8: checks that every `BlockStateMixed` block's public-start bitmap (`pub_starts`) matches every cell in the
/// block with `GcPublic`, that every public cell in a mixed block also has `GcPinned` and a cage start bit, and that
/// non-mixed blocks have empty `pub_starts`.
export CheckMixedStarts(v: &walk.HeapView, pub_starts: &halo.PublicStarts, report: mut walk.Report) {
    committed := v.bt.CommittedLen()
    var b: u32 = 0
    for b < committed {
        state := v.bt.LoadState(b)
        if state != trusted.BlockStateMixed {
            if !pub_starts.IsBlockEmpty(b) {
                report.Add(walk.Fault.ObjectCheck, b *% trusted.GranulesPerBlock, H8Failed)
            }
            b = b +% 1
            continue
        }
        base := b *% trusted.GranulesPerBlock
        var w: u32 = 0
        for w < trusted.BitmapWordsPerBlock {
            starts := v.bt.StartBitsWord(b, w)
            pstarts := pub_starts.StartWord(b, w)
            // Any pub_start bit must correspond to a valid cell start bit.
            if (pstarts & ~starts) != 0 {
                bad := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(pstarts & ~starts))
                report.Add(walk.Fault.ObjectCheck, bad, H8Failed)
            }
            var cur := starts
            for cur != 0 {
                idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(cur))
                cur = cur & (cur -% 1)
                hdr := v.bt.ReadCell(v.c, idx, cage.CellHeaderBytes) else {
                    continue
                }
                if hdr.U32(cage.OffShapeId) == trusted.InvalidShapeId {
                    continue
                }
                gc := hdr.U8(cage.OffGc)
                is_pub := (gc & cage.GcPublic) != 0
                has_pstart := pub_starts.Has(idx)
                if is_pub != has_pstart || (is_pub && (gc & cage.GcPinned) == 0) {
                    report.Add(walk.Fault.ObjectCheck, idx, H8Failed)
                }
            }
            w = w +% 1
        }
        b = b +% 1
    }
}
