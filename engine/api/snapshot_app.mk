// App Snapshot Capture, Code Bundle Codec, Post-Restore Rehash, and NativeClass Rebind.

import oct_base.bits
import oct_exec.builtins.collections
import oct_exec.runtime
import oct_front.lumen
import oct_front.lumen.cache
import oct_front.lumen.verify
import oct_heap.cage
import oct_heap.image
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_platform.vm

/// Re-exported prepared (decoded + verified) `"OCTI"` snapshot ready for zero-copy multi-agent restore.
export type PreparedSnapshot = image.SnapshotData

/// Bit 31 flag on `OffFunctionIndex` distinguishing captured JS bytecode functions (`1`) from native functions (`0`).
const FnIndexCodeFlag: u32 = 0x8000_0000

/// Magic `"OACB"` (Octavian App Code Bundle) for Section 8 of `"OCTI"` app snapshots.
const AppCodeBundleMagic: u32 = 0x4243_414F
// Version 2 includes declaration instantiation and evaluation state in module records.
const AppCodeBundleVersion: u32 = 2
const MaxAppCodeFns: u32 = 256_000
const MaxAppModRecs: u32 = 256_000
const MaxAppNativeClasses: u32 = 65_536

const RehashKindMap: u8 = 1
const RehashKindSet: u8 = 2
const RehashKindDictObj: u8 = 3

/// Computes the ABI, feature, and cluster host-function fingerprint for an app snapshot.
/// Matches `BootSnapshotFingerprint(opts)` identically when `host_fns.Len() == 0`.
export AppSnapshotFingerprint(opts: ClusterOptions, host_fns: &HostFnTable): u64 {
    return AppSnapshotFingerprintFlags(opts.shared_memory, opts.experimental_structs, opts.proposals, host_fns)
}

AppSnapshotFingerprintFlags(
    shared_memory: bool,
    experimental_structs: bool,
    proposals: u32,
    host_fns: &HostFnTable,
): u64 {
    var fp := BootSnapshotFingerprintFlags(shared_memory, experimental_structs, proposals)
    n := host_fns.Len()
    if n == 0 {
        return fp
    }
    fp = image.MixFingerprint(fp, 0x484F_5354_464E_5331)
    fp = image.MixFingerprint(fp, u64(n))
    var i: u32 = 0
    for i < n {
        if hb := host_fns.Get(i) {
            fp = image.MixFingerprint(fp, u64(hb.arity))
            fp = image.MixFingerprint(fp, u64(hb.name_len))
            var acc: u64 = 0x9E37_79B9_7F4A_7C15
            for k in 0..Cast[int](hb.name_len) {
                acc = (acc *% 0x100_0000_01B3) ^ u64(hb.name_bytes[k])
            }
            fp = image.MixFingerprint(fp, acc)
        }
        i = i +% 1
    }
    return fp
}

/// Returns this cluster's exact app snapshot fingerprint (incorporating its registered `host_fns`).
export Cluster.AppSnapshotFingerprint(&self): u64 {
    return AppSnapshotFingerprintFlags(self.shared_memory, self.experimental_structs, self.proposals, &self.host_fns)
}

/// Verifies a binary `"OCTI"` app snapshot against `opts` (with zero cluster host functions).
export VerifyAppSnapshot(bytes: []u8, opts: ClusterOptions): image.ImageError!image.SnapshotInfo {
    return try image.VerifySnapshot(bytes, some(BootSnapshotFingerprint(opts)))
}

/// Verifies and decodes a binary `"OCTI"` app snapshot into `a` (with zero cluster host functions).
export PrepareAppSnapshot(a: &Arena, bytes: []u8, opts: ClusterOptions): image.ImageError!PreparedSnapshot from a, bytes {
    return try image.DecodeSnapshot(a, bytes, some(BootSnapshotFingerprint(opts)))
}

/// Verifies a binary `"OCTI"` snapshot against this cluster's ABI, feature flags, and registered host functions
/// (accepting either an app snapshot matching `self.host_fns` or a 0-host-fn boot snapshot).
export Cluster.VerifySnapshot(&self, bytes: []u8): image.ImageError!image.SnapshotInfo {
    app_fp := self.AppSnapshotFingerprint()
    info := image.VerifySnapshot(bytes, some(app_fp)) else err {
        if self.host_fns.Len() > 0 {
            boot_fp := BootSnapshotFingerprintFlags(self.shared_memory, self.experimental_structs, self.proposals)
            return try image.VerifySnapshot(bytes, some(boot_fp))
        }
        fail err
    }
    return info
}

/// Verifies and decodes a binary `"OCTI"` snapshot into `a` for this cluster.
export Cluster.PrepareSnapshot(&self, a: &Arena, bytes: []u8): image.ImageError!PreparedSnapshot from a, bytes {
    app_fp := self.AppSnapshotFingerprint()
    snap := image.DecodeSnapshot(a, bytes, some(app_fp)) else err {
        if self.host_fns.Len() > 0 {
            boot_fp := BootSnapshotFingerprintFlags(self.shared_memory, self.experimental_structs, self.proposals)
            return try image.DecodeSnapshot(a, bytes, some(boot_fp))
        }
        fail err
    }
    return snap
}

struct CapturedCodeFn {
    module_var_count: u32
    img_off: u32
    img_len: u32
}

struct CapturedModRec {
    fn_ord: u32
    mr_ref: image.NodeRef
}

struct CapturedNativeClass {
    class_id: u32
    parent_idx: i32
    brand_min: u32
    brand_max: u32
    member_count: u32
    weak_slot_mask: u64
    shape_canon: u32
    cell_size: u64
    proto_ref: image.NodeRef
    ctor_ref: image.NodeRef
    sealed_children: bool
    name_bytes: [64]u8
    name_len: u8
}

// Accumulates normalized JS bytecode CodeRecords, ES module record links, and NativeClass descriptors
// during `CaptureState` traversal for Section 8 (`code_bundle`).
view struct AppCodeCapture {
    a: &Arena
    atoms: cache.AtomTableBuilder
    fn_to_ord: Map[u32, u32]
    visiting: Map[u32, bool]
    fns: List[CapturedCodeFn]
    img_blob: List[u8]
    mod_recs: List[CapturedModRec]
    native_classes: List[CapturedNativeClass]
}

AppCodeCapture.New(a: &Arena): AppCodeCapture from a {
    return AppCodeCapture(
        a: a,
        atoms: cache.AtomTableBuilder.New(a),
        fn_to_ord: Map[u32, u32].New(a),
        visiting: Map[u32, bool].New(a),
        fns: List[CapturedCodeFn].New(a),
        img_blob: List[u8].New(a),
        mod_recs: List[CapturedModRec].New(a),
        native_classes: List[CapturedNativeClass].New(a),
    )
}

AppCodeCapture.IsEmpty(&self): bool {
    return self.fns.Len() == 0 && self.mod_recs.Len() == 0 && self.native_classes.Len() == 0
}

// Reads atom WTF-8 bytes from `s.Cells()` and registers `atom_id -> bytes` into `lk`.
RegisterLiveAtom(s: &string.StrHeap, lk: mut cache.MapAtomLookup, atom_id: u32): OutOfMemory!void {
    if atom_id == 0 || atom_id == lumen.ImageNoAtom {
        return
    }
    cl := s.Cells()
    span := cl.SpanOf(atom_id) else {
        return
    }
    bytes := cl.SpanBytes(span) else {
        return
    }
    try lk.Put(atom_id, bytes)
}

// Populates `lk` with every live atom referenced anywhere inside `rec` (all 9 CodeRecord atom sites).
CollectRecordAtomsFromHeap(s: &string.StrHeap, rec: &lumen.CodeRecord, lk: mut cache.MapAtomLookup): OutOfMemory!void {
    try RegisterLiveAtom(s, lk, rec.name_atom)
    for nm in rec.names.Items() {
        try RegisterLiveAtom(s, lk, nm.atom)
    }
    entries := rec.consts.entries.Items()
    blob := rec.consts.blob.Items()
    for e in entries {
        boff := int(e.blob_off)
        blen := int(e.blob_len)
        if boff + blen > blob.Len() {
            continue
        }
        match e.tag {
            .GlobalDecls | .ScopeDesc {
                cnt := int(e.u32_a)
                if cnt * 5 <= blen {
                    for k in 0..cnt {
                        a_id := bits.ReadU32LE(blob, boff + k * 5) else { 0 }
                        try RegisterLiveAtom(s, lk, a_id)
                    }
                }
            }
            .ClassBlueprint {
                if blen >= 13 {
                    na := bits.ReadU32LE(blob, boff) else { 0 }
                    try RegisterLiveAtom(s, lk, na)
                    pc := int(bits.ReadU32LE(blob, boff + 5) else { 0 })
                    fc := int(bits.ReadU32LE(blob, boff + 9) else { 0 })
                    if 13 + pc * 7 + fc * 11 <= blen {
                        for k in 0..pc {
                            pa := bits.ReadU32LE(blob, boff + 13 + k * 7) else { 0 }
                            try RegisterLiveAtom(s, lk, pa)
                        }
                        fbase := boff + 13 + pc * 7
                        for k in 0..fc {
                            fa := bits.ReadU32LE(blob, fbase + k * 11 + 1) else { 0 }
                            try RegisterLiveAtom(s, lk, fa)
                        }
                    }
                }
            }
            .StructBlueprint {
                if blen >= 5 {
                    na := bits.ReadU32LE(blob, boff) else { 0 }
                    try RegisterLiveAtom(s, lk, na)
                    fc := int(e.u32_a)
                    if 5 + fc * 5 <= blen {
                        for k in 0..fc {
                            at := boff + 5 + k * 5
                            if (blob[at] & 1) == 0 {
                                fa := bits.ReadU32LE(blob, at + 1) else { 0 }
                                try RegisterLiveAtom(s, lk, fa)
                            }
                        }
                    }
                }
            }
            .SwitchTable {
                cnt := int(e.u32_b)
                if cnt * 9 <= blen {
                    for k in 0..cnt {
                        at := boff + k * 9
                        if blob[at] != 0 {
                            sa := bits.ReadU32LE(blob, at + 1) else { 0 }
                            try RegisterLiveAtom(s, lk, sa)
                        }
                    }
                }
            }
            .ImportCell {
                ia := Trunc[u32](Cast[u64](e.i32_val))
                try RegisterLiveAtom(s, lk, ia)
            }
            _ {}
        }
    }
}

// Recursively interns a verified JS bytecode function `fn_idx` (children before parents!) into `cap`,
// returning its dense ordinal `0..fn_count-1`, and records any attached ES module `mod_rec`.
CaptureCodeFn(
    cs: mut CaptureState,
    cap: mut AppCodeCapture,
    env: mut runtime.Env,
    fn_idx: u32,
): SnapshotError!u32 {
    if existing := cap.fn_to_ord.Get(&fn_idx) {
        return *existing
    }
    if cap.visiting.Has(&fn_idx) {
        fail image.CorruptPayload
    }
    try cap.visiting.Set(fn_idx, true)

    img_bytes := env.code.States().Verified(fn_idx) else {
        fail image.CorruptPayload
    }
    raw_img := img_bytes.Bytes()
    rec := lumen.ReadImage(cap.a, raw_img) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail image.CorruptPayload }
        }
    }

    // 1. Intern child bytecode functions first so every Function/ClassBlueprint ordinal is `< parent_ord`.
    entries := rec.consts.entries.Items()
    blob := rec.consts.blob.Items()
    for e in entries {
        boff := int(e.blob_off)
        blen := int(e.blob_len)
        match e.tag {
            .Function {
                _ = try CaptureCodeFn(cs, cap, env, e.u32_a)
            }
            .ClassBlueprint {
                if blen >= 13 && boff + blen <= blob.Len() {
                    pc := int(bits.ReadU32LE(blob, boff + 5) else { 0 })
                    fc := int(bits.ReadU32LE(blob, boff + 9) else { 0 })
                    if 13 + pc * 7 + fc * 11 <= blen {
                        fbase := boff + 13 + pc * 7
                        for k in 0..fc {
                            init_fn := bits.ReadU32LE(blob, fbase + k * 11 + 7) else { 0xFFFF_FFFF }
                            if init_fn != 0xFFFF_FFFF {
                                _ = try CaptureCodeFn(cs, cap, env, init_fn)
                            }
                        }
                        tbase := fbase + fc * 11
                        if tbase + 4 <= boff + blen {
                            pm_cnt := int(bits.ReadU32LE(blob, tbase) else { 0 })
                            if tbase + 4 + pm_cnt * 9 <= boff + blen {
                                for k in 0..pm_cnt {
                                    mfn := bits.ReadU32LE(blob, tbase + 4 + k * 9 + 5) else { 0xFFFF_FFFF }
                                    if mfn != 0xFFFF_FFFF {
                                        _ = try CaptureCodeFn(cs, cap, env, mfn)
                                    }
                                }
                            }
                        }
                    }
                }
            }
            _ {}
        }
    }

    // 2. Collect all live atoms used by `rec`, normalize via `cache.NormalizeRecord`, and serialize image.
    var lk := cache.MapAtomLookup.New(cap.a)
    try CollectRecordAtomsFromHeap(&*env.s, &rec, mut lk)
    norm := cache.NormalizeRecord(cap.a, &rec, &lk, mut cap.atoms, &cap.fn_to_ord) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail image.CorruptPayload }
        }
    }
    norm_bytes := lumen.WriteImage(cap.a, &norm) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail image.CorruptPayload }
        }
    }

    // 3. Check if `fn_idx` belongs to an ES module; if so, intern its `mod_rec` CaptureList into `cs`!
    var mvc: u32 = 0
    var mr_ref := image.NullNodeRef
    var has_mr := false
    if mrec := runtime.LookupModuleRecForFn(env, fn_idx) {
        mvc = mrec.module_var_count
        mr_ref = try cs.InternNode(mut *env.s, mrec.mod_rec_idx)
        has_mr = true
    }

    ord := Trunc[u32](Cast[u64](cap.fns.Len()))
    img_off := Trunc[u32](Cast[u64](cap.img_blob.Len()))
    try cap.img_blob.Extend(norm_bytes)
    try cap.fns.Push(CapturedCodeFn(
        module_var_count: mvc,
        img_off: img_off,
        img_len: Trunc[u32](Cast[u64](norm_bytes.Len())),
    ))
    try cap.fn_to_ord.Set(fn_idx, ord)
    if has_mr {
        try cap.mod_recs.Push(CapturedModRec(fn_ord: ord, mr_ref: mr_ref))
    }
    return ord
}

PushBundleU32(out: mut List[u8], v: u32): OutOfMemory!void {
    try out.Push(Trunc[u8](v & 0xFF))
    try out.Push(Trunc[u8]((v >> 8) & 0xFF))
    try out.Push(Trunc[u8]((v >> 16) & 0xFF))
    try out.Push(Trunc[u8]((v >> 24) & 0xFF))
}

PushBundleU64(out: mut List[u8], v: u64): OutOfMemory!void {
    try PushBundleU32(out, Trunc[u32](v & 0xFFFF_FFFF))
    try PushBundleU32(out, Trunc[u32](v >> 32))
}

PushBundleNodeRef(out: mut List[u8], r: image.NodeRef): OutOfMemory!void {
    try out.Push(u8(r.kind))
    try PushBundleU32(out, r.id)
}

// Encodes `AppCodeCapture` into Section 8 `code_bundle` bytes (empty slice if nothing captured).
EncodeAppCodeBundle(a: &Arena, cap: &AppCodeCapture): SnapshotError![]u8 from a {
    if cap.IsEmpty() {
        empty := try a.Slice[u8](0)
        return empty[..]
    }
    atom_sec := try cap.atoms.Encode(a)
    var out := List[u8].New(a)
    try PushBundleU32(mut out, AppCodeBundleMagic)
    try PushBundleU32(mut out, AppCodeBundleVersion)
    try PushBundleU32(mut out, Trunc[u32](Cast[u64](cap.fns.Len())))
    try PushBundleU32(mut out, Trunc[u32](Cast[u64](cap.mod_recs.Len())))
    try PushBundleU32(mut out, Trunc[u32](Cast[u64](cap.native_classes.Len())))
    try PushBundleU32(mut out, Trunc[u32](Cast[u64](atom_sec.Len())))
    try out.Extend(atom_sec)

    blob := cap.img_blob.Items()
    for f in cap.fns.Items() {
        try PushBundleU32(mut out, f.module_var_count)
        try PushBundleU32(mut out, f.img_len)
        s := Cast[int](f.img_off)
        try out.Extend(blob[s..s + Cast[int](f.img_len)])
    }
    for mr in cap.mod_recs.Items() {
        try PushBundleU32(mut out, mr.fn_ord)
        try PushBundleNodeRef(mut out, mr.mr_ref)
    }
    for nc in cap.native_classes.Items() {
        try PushBundleU32(mut out, nc.class_id)
        try PushBundleU32(mut out, if nc.parent_idx < 0 { u32(0xFFFF_FFFF) } else { Trunc[u32](nc.parent_idx) })
        try PushBundleU32(mut out, nc.brand_min)
        try PushBundleU32(mut out, nc.brand_max)
        try PushBundleU32(mut out, nc.member_count)
        try PushBundleU64(mut out, nc.weak_slot_mask)
        try PushBundleU32(mut out, nc.shape_canon)
        try PushBundleU64(mut out, nc.cell_size)
        try PushBundleNodeRef(mut out, nc.proto_ref)
        try PushBundleNodeRef(mut out, nc.ctor_ref)
        try out.Push(if nc.sealed_children { u8(1) } else { u8(0) })
        try out.Push(nc.name_len)
        try out.Extend(nc.name_bytes[0..Cast[int](nc.name_len)])
    }
    return out.Done()[..]
}

// --- Section 8 Decode, VerifyAndPublish, and Post-Restore State ---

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
    for i in 0..Cast[int](fn_cnt) {
        limits := verify.Limits(
            intrinsics: realm.IntrinsicCount,
            runtime_fns: 0,
            messages: lumen.MessageCount,
            module_vars: mvcs.Items()[i],
        )
        verify.VerifyAndPublish(mut v, a, verify_cap, sink.inner.code_table.States(), made_map[i], &limits, &sink) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail image.CorruptPayload }
            }
        }
    }
    return DecodedCodeBundle(
        code_fn_map: made_map[..],
        raw_mod_recs: empty_mr,
        raw_native_classes: empty_nc,
    )
}

// Validates a restored dictionary-mode `PropertyDict` overflow cell BEFORE reading/writing (`B-2`, G1 panic-free).
ValidateDictOverflowTable(env: &runtime.Env, tbl_idx: u32): bool {
    if tbl_idx == 0 {
        return false
    }
    if env.s.bt.CheckCellAccess(tbl_idx, 0, 8, cell.OverflowHeaderBytes) != cage.Hv4Status.Ok {
        return false
    }
    st := env.s.bt.LoadState(tbl_idx >> 12)
    if st == trusted.BlockStateFree || st == trusted.BlockStatePublic || st == trusted.BlockStateImage {
        return false
    }
    if env.s.bt.CellLoadShapeId(env.s.c, tbl_idx, cell.OverflowHeaderBytes) != cell.InternalShapeOverflowStore {
        return false
    }
    slots := env.s.bt.CellLoadRef32(env.s.c, tbl_idx, cell.OverflowHeaderBytes, cell.OffOverflowCap)
    if slots < 3 {
        return false
    }
    cap := (slots -% 3) / 5
    if cap == 0 || cap > 0x1000_0000 || (cap & (cap -% 1)) != 0 {
        return false
    }
    if elements.TableSlots(cap) > slots {
        return false
    }
    return env.s.bt.CheckCellAccess(tbl_idx, 0, 8, elements.TableCellBytes(slots)) == cage.Hv4Status.Ok
}

// Rehashes a single dictionary-mode object's `PropertyDict` overflow table under `env.s.secret` (`IMG3`, `B-2`).
RehashDictionaryObject(env: mut runtime.Env, obj_idx: u32): SnapshotError!void {
    if env.s.bt.CheckCellAccess(obj_idx, cage.OffOverflow, 4, cage.ObjectHeaderBytes) != cage.Hv4Status.Ok {
        fail image.CorruptPayload
    }
    t := runtime.ReserveTop(env, 2) else {
        fail OutOfMemory
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(obj_idx))
    t.Store(mut *env.vs, 1, word.Undefined)
    cur_obj := word.RefIndex(t.Load(&*env.vs, 0))
    old_tbl := env.s.bt.CellLoadRef32(env.s.c, cur_obj, cage.ObjectHeaderBytes, cage.OffOverflow)
    if old_tbl == 0 {
        return
    }
    if !ValidateDictOverflowTable(&*env, old_tbl) {
        fail image.CorruptPayload
    }
    var h := runtime.HeapOf(mut *env.s)
    old_tbl_h := h.LoadU32(word.RefIndex(t.Load(&*env.vs, 0)), cage.ObjectHeaderBytes, cage.OffOverflow)
    old_v := elements.ViewTable(&h, old_tbl_h)
    used := elements.TableUsed(&h, &old_v)
    if used == 0 {
        return
    }
    hash32 := h.LoadU32(old_tbl_h, cell.OverflowHeaderBytes, cell.OffOverflowHash)
    cap := elements.TableCapFor(used +% (used >> 1) +% 1) else {
        fail OutOfMemory
    }
    new_t := elements.NewTableCell(mut h, cell.InternalShapeOverflowStore, cap, hash32, 0) else {
        fail OutOfMemory
    }
    t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(new_t.idx))
    // Reload `cur_obj` and `old_tbl` after `NewTableCell` in case GC moved cells.
    cur_obj2 := word.RefIndex(t.Load(&*env.vs, 0))
    old_tbl2 := h.LoadU32(cur_obj2, cage.ObjectHeaderBytes, cage.OffOverflow)
    old_v2 := elements.ViewTable(&h, old_tbl2)
    used2 := elements.TableUsed(&h, &old_v2)
    var i: u32 = 0
    for i < used2 {
        if e := elements.TableEntryAt(&h, &old_v2, i) {
            cl := string.Cells(c: h.Cage(), bt: h.Blocks())
            var kh: u32 = 0
            if word.IsString(e.key) {
                if span := cl.SpanOf(word.RefIndex(e.key)) {
                    if sb := cl.SpanBytes(span) {
                        hi := string.InfoOfBytes(sb, h.Secret())
                        kh = hi.Key(h.Secret())
                    }
                }
            } else if word.IsSymbol(e.key) {
                kh = symbol.KeyHash(cl, word.RefIndex(e.key))
            }
            if !elements.TableFill(mut h, &new_t, e.key, kh, e.prop) {
                fail image.CorruptPayload
            }
        }
        i = i +% 1
    }
    final_obj := word.RefIndex(t.Load(&*env.vs, 0))
    final_tbl := word.RefIndex(t.Load(&*env.vs, 1))
    if !h.StoreRef32(final_obj, cage.ObjectHeaderBytes, cage.OffOverflow, final_tbl) {
        fail image.CorruptPayload
    }
}

// Finishes post-restore app-snapshot setup on a live `Inside`:
//   1. Pins & registers restored ES module `mod_rec`s in `InternalRegistry`.
//   2. Reconstructs `w.classes` from restored `NativeClass` metadata.
//   3. Rehashes all restored `Map`/`Set` tables and dictionary-mode objects under the target secret (`IMG3`).
FinishAppSnapshotRestore(w: mut Inside, a: &Arena, restored: &RestoredAppState): SnapshotError!void {
    // 1. Pin all unique `mod_rec` cells BEFORE any allocating `InternalRegistry` write (100% moving-GC safe).
    var mr_cell_to_pin := Map[u32, u32].New(a)
    for link in restored.mod_recs.Items() {
        if !mr_cell_to_pin.Has(&link.mod_rec_cell_idx) {
            p := runtime.PinJobRoot(mut w.env, word.EncodeObjectUnchecked(link.mod_rec_cell_idx)) else {
                fail OutOfMemory
            }
            try mr_cell_to_pin.Set(link.mod_rec_cell_idx, p)
        }
    }

    // 2. Pin all restored `NativeClass` proto & ctor cells BEFORE any allocating calls.
    for nc in restored.native_classes.Items() {
        proto_pin := runtime.PinJobRoot(mut w.env, word.EncodeObjectUnchecked(nc.proto_cell_idx)) else {
            fail OutOfMemory
        }
        ctor_pin := runtime.PinJobRoot(mut w.env, word.EncodeObjectUnchecked(nc.ctor_cell_idx)) else {
            fail OutOfMemory
        }
        w.classes.classes.Push(RegisteredNativeClass(
            class_id: nc.class_id,
            parent_idx: nc.parent_idx,
            name_bytes: nc.name_bytes,
            name_len: nc.name_len,
            brand: BrandRange(min: nc.brand_min, max: nc.brand_max),
            member_count: nc.member_count,
            weak_slot_mask: nc.weak_slot_mask,
            shape_id: nc.shape_id,
            cell_size: nc.cell_size,
            proto_pin: proto_pin,
            ctor_pin: ctor_pin,
            trace: none,
            sealed_children: nc.sealed_children,
        )) else {
            fail OutOfMemory
        }
    }

    // 3. Pin every Map/Set/Dict object BEFORE rehashing so moving GC updates every pointer cleanly!
    var rehash_pins := List[u32].New(a)
    var rehash_kinds := List[u8].New(a)
    for rt in restored.rehash_targets.Items() {
        p := runtime.PinJobRoot(mut w.env, word.EncodeObjectUnchecked(rt.cell_idx)) else {
            fail OutOfMemory
        }
        try rehash_pins.Push(p)
        try rehash_kinds.Push(rt.kind)
    }

    // Now safe to allocate! Register module records in `InternalRegistry`.
    for link in restored.mod_recs.Items() {
        if pin := mr_cell_to_pin.Get(&link.mod_rec_cell_idx) {
            if !runtime.RegisterModuleRecPinForFn(mut w.env, link.fn_idx, *pin) {
                fail OutOfMemory
            }
        }
    }

    // Rehash every restored Map, Set, and dictionary-mode object under the target agent's fresh secret.
    for i in 0..rehash_pins.Len() {
        p := rehash_pins.Items()[i]
        k := rehash_kinds.Items()[i]
        obj_w := runtime.GetPinnedJobRoot(&w.env, p)
        var rehash_err: u8 = 0 // 0=ok, 1=oom, 2=corrupt
        if word.IsObject(obj_w) {
            obj_idx := word.RefIndex(obj_w)
            if k == RehashKindMap {
                collections.RehashCollectionTable(mut w.env, obj_idx, true) else err {
                    rehash_err = match err {
                        OutOfMemory { u8(1) }
                        _ { u8(2) }
                    }
                }
            } else if k == RehashKindSet {
                collections.RehashCollectionTable(mut w.env, obj_idx, false) else err {
                    rehash_err = match err {
                        OutOfMemory { u8(1) }
                        _ { u8(2) }
                    }
                }
            } else {
                RehashDictionaryObject(mut w.env, obj_idx) else err {
                    rehash_err = match err {
                        OutOfMemory { u8(1) }
                        _ { u8(2) }
                    }
                }
            }
        }
        runtime.UnpinJobRoot(mut w.env, rehash_pins.Items()[i])
        if rehash_err == 1 {
            fail OutOfMemory
        }
        if rehash_err == 2 {
            fail image.CorruptPayload
        }
    }
}

/// Rebinds host Mk function pointers (`ctor`, `methods`, `trace`) on `NativeClass`es restored from
/// an app snapshot (matches each `desc.name` to its restored class entry; `BrandSlot` accessors
/// work immediately after restore even without calling `RebindNativeClasses`;, `B-1`).
export Inside.RebindNativeClasses(mut self, descs: []NativeClassDesc): vm.Error!void {
    for i in 0..descs.Len() {
        desc := &descs[i]
        idx := self.classes.FindIndexByName(desc.name)
        if idx < 0 {
            continue
        }
        entry := self.classes.classes.Items()[idx]
        self.classes.classes.ItemsMut()[idx].trace = desc.trace

        // Rebind constructor dynamic native index in ctor function's CaptureList[0].
        ctor_fn := desc.ctor else { DefaultNativeClassCtor }
        ctor_dyn := self.env.jobs.RegisterDynamicNative(ctor_fn) else { fail OutOfMemory }
        ctor_w := runtime.GetPinnedJobRoot(&self.env, entry.ctor_pin)
        if word.IsObject(ctor_w) {
            PatchCapturedDynId(mut self.env, word.RefIndex(ctor_w), ctor_dyn)
        }

        // Rebind own prototype methods' dynamic native indices (never walks prototype chain or touches JS closures; B-1).
        for m in desc.methods {
            mdyn := self.env.jobs.RegisterDynamicNative(m.native_fn) else { fail OutOfMemory }
            matom := try Atom(mut self.env, m.name)
            proto_w := runtime.GetPinnedJobRoot(&self.env, entry.proto_pin)
            if !word.IsObject(proto_w) {
                continue
            }
            pkey := prop.AtomPropertyKey(self.env.s.Cells(), matom)
            own := runtime.GetOwnPropertyStatus(mut self.env, word.RefIndex(proto_w), pkey)
            if own.outcome == runtime.ProxyOwnOutcome.Found &&
                (own.desc.present & runtime.DescValue) != 0 &&
                (own.desc.present & (runtime.DescGet | runtime.DescSet)) == 0 &&
                word.IsObject(own.desc.value) {
                PatchCapturedDynId(mut self.env, word.RefIndex(own.desc.value), mdyn)
            }
        }
    }
}

PatchCapturedDynId(env: mut runtime.Env, fn_obj_idx: u32, new_dyn_id: u32) {
    sid := env.s.bt.CellLoadShapeId(env.s.c, fn_obj_idx, cage.CellHeaderBytes)
    rec := env.ss.GetShape(sid)
    if !rec.IsValid() || !cell.IsFunctionType(rec.instance_type) {
        return
    }
    sz := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    if sz < closure.FunctionCellSize(1, 2) {
        return
    }
    // B-1: ONLY patch genuine `HostDynamicNative` wrappers; never overwrite a shadowing JS closure's capture slot!
    if env.s.bt.CellLoadRef32(env.s.c, fn_obj_idx, sz, closure.OffFunctionIndex) != env.natives.Index(HostNative(NativeDynamicHost)) {
        return
    }
    cap_cnt := env.s.bt.CellLoadRef32(env.s.c, fn_obj_idx, sz, closure.OffCaptureCount)
    if cap_cnt < 1 {
        return
    }
    _ = env.s.bt.CellStoreValue(env.s.c, fn_obj_idx, sz, closure.CaptureOffset(0), word.BoxInt32(Cast[i32](new_dyn_id)))
}

// --- Public App Snapshot Capture APIs ---

struct EmptySnapCtx {}

NoopSnapInit(w: mut Inside, ctx: mut EmptySnapCtx) {
    _ = w
    _ = ctx
}

/// Captures a deterministic, relocatable `"OCTI"` app snapshot after optionally evaluating `pre_eval`
/// in a freshly created cluster configured by `opts`.
export CaptureAppSnapshot(e: mut Engine, a: &Arena, opts: ClusterOptions, pre_eval: ?str): SnapshotError![]u8 from a {
    var cl := e.NewCluster(a, opts) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail vm.Unsupported }
        }
    }
    defer cl.Close(mut *e)
    return try cl.CaptureAppSnapshot(&*e, a, opts, pre_eval)
}

/// Captures a deterministic, relocatable `"OCTI"` app snapshot using `self`'s address space,
/// registered host functions (`Cluster.RegisterHostFunction`), and optional `pre_eval` script.
export Cluster.CaptureAppSnapshot(mut self, e: &Engine, a: &Arena, opts: ClusterOptions, pre_eval: ?str): SnapshotError![]u8 from a {
    _ = opts
    if src := pre_eval {
        var pe := SnapPreEvalCtx(src: src, err: false)
        bytes := try self.CaptureAppSnapshotWith(e, a, NoEnterHooks, mut pe, RunSnapPreEvalBodyCheck)
        if pe.err {
            fail image.CorruptPayload
        }
        return bytes
    }
    var empty := EmptySnapCtx()
    return try self.CaptureAppSnapshotWith(e, a, NoEnterHooks, mut empty, NoopSnapInit)
}

RunSnapPreEvalBodyCheck(w: mut Inside, ctx: mut SnapPreEvalCtx) {
    _ = w.Eval("<snapshot-pre-eval>", ctx.src) else {
        ctx.err = true
    }
}

/// Captures a deterministic, relocatable `"OCTI"` app snapshot after running host `init` callback
/// under `hooks` (`EnterHooks` — e.g. custom `module_hooks` / `BuildPure` bindings) in a freshly
/// created cluster configured by `opts`.
export CaptureAppSnapshotWith[C](
    e: mut Engine,
    a: &Arena,
    opts: ClusterOptions,
    hooks: EnterHooks into a,
    ctx: mut C,
    init: InsideBody[C],
): SnapshotError![]u8 from a {
    var cl := e.NewCluster(a, opts) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail vm.Unsupported }
        }
    }
    defer cl.Close(mut *e)
    return try cl.CaptureAppSnapshotWith(&*e, a, hooks, ctx, init)
}

/// Captures a deterministic, relocatable `"OCTI"` app snapshot using `self`'s address space and
/// registered host functions (`Cluster.RegisterHostFunction`), running `init(mut w, mut ctx)` under
/// `hooks` and capturing all created JS objects, globals, bytecode functions, ES module live bindings,
/// and `NativeClass` layouts into the BLAKE3-authenticated `"OCTI"` envelope.
export Cluster.CaptureAppSnapshotWith[C](
    mut self,
    e: &Engine,
    a: &Arena,
    hooks: EnterHooks into a,
    ctx: mut C,
    init: InsideBody[C],
): SnapshotError![]u8 from a {
    var blk := try trusted.AgentBlock.NewUnpublished()
    defer {
        _ = blk.Free()
    }
    cfg := EnterClusterCfg(
        c_id: self.c_id,
        backstop: self.backstop,
        shared_memory: self.shared_memory,
        experimental_structs: self.experimental_structs,
        proposals: self.proposals,
        mutex_policy: self.mutex_policy,
        atomics_hooks: self.atomics_hooks,
        hooks_block: self.hooks_block,
        agents_module: self.agents_module,
        frame_loop: self.frame_loop,
        use_env_ray: self.use_env_ray,
        lockdown: self.lockdown,
        tier_mode: self.tier_mode,
        features: self.features,
        spectre_index_mask: self.spectre_index_mask,
        jsx: self.jsx,
        velox_schema_lowering: self.velox_schema_lowering,
        nursery_blocks: self.nursery_blocks,
        regex_limit: self.regex_limit,
        freeze_intrinsics: self.freeze_intrinsics,
        replay_hooks: self.replay_hooks,
    )
    fp := self.AppSnapshotFingerprint()
    if c := &self.cage_val.inner {
        if ts := mut self.trusted_space {
            return try CaptureAppInSpace(c, ts, &*e.reservations, mut self.code_table, &self.verify_cap, &self.gc_requests, &self.host_fns, cfg, e, a, fp, hooks, mut blk, ctx, init)
        }
    }
    var local_tbl := vm.ReservationTable.New(a)
    defer local_tbl.Close()
    var local_c := try cage.Cage.Reserve(mut local_tbl, self.c_id, self.c_preset, self.image_region_size)
    defer local_c.Release(mut local_tbl)
    var local_ts := try trusted.TrustedSpace.New(a, mut local_tbl, self.c_id, self.trusted_space_size)
    defer {
        _ = local_ts.Teardown(mut local_tbl)
    }
    return try CaptureAppInSpace(&local_c, mut local_ts, &local_tbl, mut self.code_table, &self.verify_cap, &self.gc_requests, &self.host_fns, cfg, e, a, fp, hooks, mut blk, ctx, init)
}
