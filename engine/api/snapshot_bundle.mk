// Why: Restored functions need fresh code indices, atoms and module links.
// What: Decoding and verification of the app code bundle.
// How: Check each record against the current cluster before installing its code.

import oct_base.bits
import oct_exec.runtime
import oct_front.lumen
import oct_front.lumen.cache
import oct_front.lumen.verify
import oct_heap.image
import oct_heap.trusted
import oct_object.cell
import oct_object.closure
import oct_object.realm
import oct_object.shape
import oct_object.string

struct RestoredModRecLink {
    fn_idx: u32
    mod_rec_cell_idx: u32
}

struct RestoredNativeClassLink {
    class_id: u32
    parent_idx: int
    brand_min: u32
    brand_max: u32
    member_count: u32
    weak_slot_mask: u64
    shape_id: u32
    cell_size: u64
    proto_cell_idx: u32
    ctor_cell_idx: u32
    sealed_children: bool
    name_bytes: [64]u8
    name_len: u8
}

struct RehashTarget {
    cell_idx: u32
    kind: u8
}

// Live-agent post-restore metadata produced by `RestoreSnapshotIntoRealm` and consumed by `FinishAppSnapshotRestore`.
view struct RestoredAppState {
    mod_recs: List[RestoredModRecLink]
    native_classes: List[RestoredNativeClassLink]
    rehash_targets: List[RehashTarget]
}

RestoredAppState.New(a: &Arena): RestoredAppState from a {
    return RestoredAppState(
        mod_recs: List[RestoredModRecLink].New(a),
        native_classes: List[RestoredNativeClassLink].New(a),
        rehash_targets: List[RehashTarget].New(a),
    )
}

// Adapter implementing `cache.AtomInterner` directly over `(s, atoms)` during snapshot restore.
view struct SnapAtomInterner {
    s: mut string.StrHeap
    atoms: &string.AtomTable
}

impl cache.AtomInterner for SnapAtomInterner {
    Intern(mut self, bytes: []u8): OutOfMemory!u32 {
        return self.s.InternBytes(self.atoms, bytes) else {
            fail OutOfMemory
        }
    }
}

// Local `RecordSink` + `ChildCaptures` for verifying Section 8 app-snapshot functions via `VerifyAndPublish` (LB7/SX19).
view struct SnapCodeSink {
    inner: lumen.TrustedSink
    made: List[u32]
    cap_end: List[u32]
    caps: List[lumen.CaptureDesc]
}

impl lumen.RecordSink for SnapCodeSink {
    Make(mut self, rec: &lumen.CodeRecord, body_id: u32): lumen.LumenError!u32 {
        idx := try self.inner.Make(rec, body_id)
        for c in rec.captures.Items() {
            try self.caps.Push(c)
        }
        try self.made.Push(idx)
        try self.cap_end.Push(Trunc[u32](Cast[u64](self.caps.Len())))
        return idx
    }
}

impl verify.ChildCaptures for SnapCodeSink {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        made := self.made.Items()
        end := self.cap_end.Items()
        for i in 0..made.Len() {
            if made[i] == fn_index {
                start := if i == 0 { 0 } else { Cast[int](end[i - 1]) }
                return some(self.caps.Items()[start..Cast[int](end[i])])
            }
        }
        return none
    }
}

ReadBundleU32(buf: []u8, pos: mut int): image.ImageError!u32 {
    if *pos + 4 > buf.Len() {
        fail image.Truncated
    }
    v := bits.ReadU32LE(buf, *pos) else { fail image.Truncated }
    *pos += 4
    return v
}

ReadBundleU64(buf: []u8, pos: mut int): image.ImageError!u64 {
    if *pos + 8 > buf.Len() {
        fail image.Truncated
    }
    v := bits.ReadU64LE(buf, *pos) else { fail image.Truncated }
    *pos += 8
    return v
}

ReadBundleU8(buf: []u8, pos: mut int): image.ImageError!u8 {
    if *pos >= buf.Len() {
        fail image.Truncated
    }
    v := buf[*pos]
    *pos += 1
    return v
}

ReadBundleNodeRef(buf: []u8, pos: mut int): image.ImageError!image.NodeRef {
    kb := try ReadBundleU8(buf, pos)
    id := try ReadBundleU32(buf, pos)
    kind := if kb == u8(image.RefKind.Null) {
        image.RefKind.Null
    } else if kb == u8(image.RefKind.Atom) {
        image.RefKind.Atom
    } else if kb == u8(image.RefKind.Symbol) {
        image.RefKind.Symbol
    } else if kb == u8(image.RefKind.Cell) {
        image.RefKind.Cell
    } else {
        fail image.InvalidReference
    }
    return image.NodeRef(kind: kind, id: id)
}

view struct DecodedCodeBundle {
    code_fn_map: []u32
    raw_mod_recs: List[CapturedModRec]
    raw_native_classes: List[CapturedNativeClass]
}

// Decodes Section 8 `code_bundle`, re-interns all atoms, validates all ordinals BEFORE emitting any
// function, emits into `code_table`, and verifies EVERY function via `verify.VerifyAndPublish` (LB7/SX19).
DecodeAndVerifyAppCodeBundle(
    a: &Arena,
    snap: &image.SnapshotData,
    s: mut string.StrHeap,
    atoms: &string.AtomTable,
    code_table: mut trusted.CodeTable,
    verify_cap: &trusted.VerifyCap,
    cta: &trusted.ClusterTrustedAlloc,
): SnapshotError!DecodedCodeBundle from a {
    bundle := snap.code_bundle
    shape_count := snap.shapes.Len()
    cell_count := snap.cells.Len()
    var empty_mr := List[CapturedModRec].New(a)
    var empty_nc := List[CapturedNativeClass].New(a)
    if bundle.Len() == 0 {
        empty_map := try a.Slice[u32](0)
        return DecodedCodeBundle(
            code_fn_map: empty_map[..],
            raw_mod_recs: empty_mr,
            raw_native_classes: empty_nc,
        )
    }
    var pos := 0
    magic := try ReadBundleU32(bundle, mut pos)
    if magic != AppCodeBundleMagic {
        fail image.CorruptPayload
    }
    ver := try ReadBundleU32(bundle, mut pos)
    if ver != AppCodeBundleVersion {
        fail image.UnsupportedVersion
    }
    fn_cnt := try ReadBundleU32(bundle, mut pos)
    mr_cnt := try ReadBundleU32(bundle, mut pos)
    nc_cnt := try ReadBundleU32(bundle, mut pos)
    atom_sec_len := try ReadBundleU32(bundle, mut pos)
    if fn_cnt > MaxAppCodeFns || mr_cnt > MaxAppModRecs || nc_cnt > MaxAppNativeClasses {
        fail image.LimitExceeded
    }
    if Cast[int](atom_sec_len) < 4 || Cast[int](atom_sec_len) > bundle.Len() - pos {
        fail image.Truncated
    }
    atom_sec := bundle[pos..pos + Cast[int](atom_sec_len)]
    pos += Cast[int](atom_sec_len)

    var interner := SnapAtomInterner(s: mut *s, atoms: atoms)
    remap := (try cache.DecodeAtomTable(a, atom_sec, mut interner)) else {
        fail image.CorruptPayload
    }

    var recs := List[lumen.CodeRecord].New(a)
    var mvcs := List[u32].New(a)
    for i in 0..Cast[int](fn_cnt) {
        mvc := try ReadBundleU32(bundle, mut pos)
        ilen := try ReadBundleU32(bundle, mut pos)
        if Cast[int](ilen) <= 0 || Cast[int](ilen) > bundle.Len() - pos {
            fail image.Truncated
        }
        rec := lumen.ReadImage(a, bundle[pos..pos + Cast[int](ilen)]) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail image.CorruptPayload }
            }
        }
        pos += Cast[int](ilen)
        if !cache.CheckRecordOrdinals(&rec, remap.Len(), i) {
            fail image.CorruptPayload
        }
        try recs.Push(rec)
        try mvcs.Push(mvc)
    }

    for _ in 0..Cast[int](mr_cnt) {
        ford := try ReadBundleU32(bundle, mut pos)
        mref := try ReadBundleNodeRef(bundle, mut pos)
        if ford >= fn_cnt || mref.kind != image.RefKind.Cell || Cast[int](mref.id) >= cell_count {
            fail image.InvalidReference
        }
        // B-3: require every runtime module slot before registering restored code.
        mr_ce := snap.cells[Cast[int](mref.id)]
        if mr_ce.is_string_bytes || mr_ce.is_dynamic_shape || mr_ce.shape_id != closure.CaptureListLayout || u64(mr_ce.cell_bytes) < closure.CaptureListBytes(runtime.ModRecLen) {
            fail image.CorruptPayload
        }
        mr_pay := snap.CellPayload(mref.id)
        mr_len := bits.ReadU32LE(mr_pay, 0) else {
            fail image.CorruptPayload
        }
        if mr_len < runtime.ModRecLen || u64(mr_ce.cell_bytes) < closure.CaptureListBytes(mr_len) {
            fail image.CorruptPayload
        }
        try empty_mr.Push(CapturedModRec(fn_ord: ford, mr_ref: mref))
    }

    for nc_i in 0..Cast[int](nc_cnt) {
        cid := try ReadBundleU32(bundle, mut pos)
        pidx := Trunc[i32](try ReadBundleU32(bundle, mut pos))
        bmin := try ReadBundleU32(bundle, mut pos)
        bmax := try ReadBundleU32(bundle, mut pos)
        mcnt := try ReadBundleU32(bundle, mut pos)
        wmask := try ReadBundleU64(bundle, mut pos)
        scanon := try ReadBundleU32(bundle, mut pos)
        csz := try ReadBundleU64(bundle, mut pos)
        pref := try ReadBundleNodeRef(bundle, mut pos)
        cref := try ReadBundleNodeRef(bundle, mut pos)
        sealed_b := try ReadBundleU8(bundle, mut pos)
        nlen := try ReadBundleU8(bundle, mut pos)
        if nlen == 0 || Cast[int](nlen) > 64 || Cast[int](nlen) > bundle.Len() - pos || sealed_b > 1 {
            fail image.CorruptPayload
        }
        if Cast[int](scanon) >= shape_count || pref.kind != image.RefKind.Cell || Cast[int](pref.id) >= cell_count ||
            cref.kind != image.RefKind.Cell || Cast[int](cref.id) >= cell_count {
            fail image.InvalidReference
        }
        // B-3: validate proto/ctor cells are non-string objects, parent_idx is in range, and shape/layout match ValidateNativeClassDesc.
        if snap.cells[Cast[int](pref.id)].is_string_bytes || snap.cells[Cast[int](cref.id)].is_string_bytes {
            fail image.CorruptPayload
        }
        if pidx < -1 || Cast[int](pidx) >= Cast[int](nc_cnt) || Cast[int](pidx) == nc_i {
            fail image.CorruptPayload
        }
        if cid == 0 || bmin == 0 || bmin > bmax {
            fail image.CorruptPayload
        }
        nse := &snap.shapes[Cast[int](scanon)]
        if nse.instance_type != cell.InstanceNativeClass {
            fail image.CorruptPayload
        }
        if mcnt > u32(shape.MaxInlineCap) || (mcnt +% 2) > u32(shape.MaxInlineCap) {
            fail image.CorruptPayload
        }
        if u32(nse.inline_cap) != (mcnt +% 2) || u32(nse.internal_words) != NativeClassInternalWords {
            fail image.CorruptPayload
        }
        if csz != cell.ObjectCellSize(NativeClassInternalWords, u32(nse.inline_cap)) {
            fail image.CorruptPayload
        }
        if mcnt < 64 && (wmask >> mcnt) != 0 {
            fail image.CorruptPayload
        }
        var nb: [64]u8 = [0; 64]
        for ni in 0..Cast[int](nlen) {
            nb[ni] = bundle[pos + ni]
        }
        pos += Cast[int](nlen)
        try empty_nc.Push(CapturedNativeClass(
            class_id: cid,
            parent_idx: pidx,
            brand_min: bmin,
            brand_max: bmax,
            member_count: mcnt,
            weak_slot_mask: wmask,
            shape_canon: scanon,
            cell_size: csz,
            proto_ref: pref,
            ctor_ref: cref,
            sealed_children: sealed_b != 0,
            name_bytes: nb,
            name_len: nlen,
        ))
    }

    // B-3: verify NativeClass parent graph is strictly acyclic and satisfies monotonic member/weak bounds.
    ncs := empty_nc.Items()
    for ci in 0..ncs.Len() {
        var cur := ncs[ci].parent_idx
        if cur >= 0 {
            pnc := ncs[Cast[int](cur)]
            if ncs[ci].member_count < pnc.member_count || (ncs[ci].weak_slot_mask & pnc.weak_slot_mask) != pnc.weak_slot_mask {
                fail image.CorruptPayload
            }
        }
        var steps := 0
        for cur >= 0 {
            if steps >= ncs.Len() {
                fail image.CorruptPayload
            }
            cur = ncs[Cast[int](cur)].parent_idx
            steps += 1
        }
    }

    if pos != bundle.Len() {
        fail image.TrailingBytes
    }

    // All records & metadata validated! Now emit into `code_table` and run `verify.VerifyAndPublish` (LB7/SX19).
    var sink := SnapCodeSink(
        inner: lumen.TrustedSink(code_table: mut *code_table, store: cta, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
    made_map := try a.Slice[u32](Cast[int](fn_cnt))
    for i in 0..Cast[int](fn_cnt) {
        cache.ApplyRemap(mut recs.ItemsMut()[i], remap, made_map[..])
        made_map[i] = sink.Make(&recs.Items()[i], lumen.NoSourceBody) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail image.CorruptPayload }
            }
        }
    }
    var v := verify.Verifier.New(a)
    var record := try a.Sub()
    defer record.Free()
    for i in 0..Cast[int](fn_cnt) {
        limits := verify.Limits(
            intrinsics: realm.IntrinsicCount,
            runtime_fns: 0,
            messages: lumen.MessageCount,
            module_vars: mvcs.Items()[i],
        )
        verify.VerifyAndPublish(mut v, &record, verify_cap, sink.inner.code_table.States(), made_map[i], &limits, &sink) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail image.CorruptPayload }
            }
        }
        record.Reset()
    }
    return DecodedCodeBundle(
        code_fn_map: made_map[..],
        raw_mod_recs: empty_mr,
        raw_native_classes: empty_nc,
    )
}

// Validates a restored dictionary-mode `PropertyDict` overflow cell BEFORE reading/writing (`B-2`, G1 panic-free).
