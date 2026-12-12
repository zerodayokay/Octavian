// Why: Boot images and host captures must serialize the same object graph.
// What: Inside.CaptureSnapshot and the shared heap encoder.
// How: Trace from intrinsics and global properties, then write cells, relocations and code together.

import oct_exec.runtime
import oct_heap.cage
import oct_heap.image
import oct_heap.trusted
import oct_heap.word
import oct_object.realm
import oct_object.shape
import oct_object.symbol
import oct_platform.vm

plain view struct SnapshotSource {
    wk: &symbol.WellKnownSymbols
    native_count: u32
    fingerprint: u64
}

/// Encode a quiescent single-agent realm as an OCTI snapshot owned by out_a.
/// Restore copies the global properties and reachable objects. Host handles stay local.
export Inside.CaptureSnapshot(mut self, out_a: &Arena): SnapshotError![]u8 from out_a {
    source := self.snapshot else { fail vm.Unsupported }
    if !self.VmStackEmpty() || self.HasPendingMicrotasks() || self.HeapLost() || self.ext_buffers.LiveCount() != 0 {
        fail vm.Unsupported
    }
    ss := self.env.ss
    base := self.env.natives.Index(0)
    return try EncodeHeapSnapshot(out_a, self.a, self.hv.c, mut self.env, &self.classes, ss, self.hv.types, source.wk, base, source.native_count, source.fingerprint)
}

EncodeHeapSnapshot(
    out_a: &Arena,
    parent_scratch: &Arena,
    c: &cage.Cage,
    env: mut runtime.Env,
    classes: &NativeClassRegistry,
    ss: &shape.ShapeSpace,
    types: &trusted.InstanceTypeTable,
    wk: &symbol.WellKnownSymbols,
    native_base: u32,
    native_count: u32,
    fp: u64,
): SnapshotError![]u8 from out_a {
    var cap := try parent_scratch.Sub()
    defer cap.Free()
    var cs := CaptureState(
        a: &cap,
        c: c,
        ss: ss,
        types: types,
        wk: wk,
        native_base: native_base,
        native_count: native_count,
        node_map: try IdMap.New(&cap, 4096),
        shape_map: try IdMap.New(&cap, 1024),
        blob: List[u8].New(&cap),
        atoms: List[image.AtomEntry].New(&cap),
        symbols: List[image.SymbolEntry].New(&cap),
        shapes: List[image.ShapeEntry].New(&cap),
        cells: List[image.CellEntry].New(&cap),
        relocs: List[image.FieldReloc].New(&cap),
        cell_src: List[u32].New(&cap),
        sym_src: List[u32].New(&cap),
        work_cells: List[u32].New(&cap),
    )
    var app_cap := AppCodeCapture.New(&cap)

    for wki in 0..symbol.WellKnownCount {
        id := WellKnownIdFromByte(Trunc[u8](Cast[u64](wki))) else { fail image.CorruptPayload }
        _ = try cs.InternNode(mut *env.s, wk.Get(id))
    }

    intrinsics := try cap.Slice[image.EncodedValue](Cast[int](realm.IntrinsicCount))
    for i in 0..Cast[int](realm.IntrinsicCount) {
        id := realm.IntrinsicFromIndex(Cast[u32](i)) else { fail image.CorruptPayload }
        val := env.realm.GetIntrinsic(id)
        intrinsics[i] = try cs.EncodeVal(mut *env.s, val)
    }

    var globals := List[image.GlobalEntry].New(&cap)
    dict_len := env.realm.GlobalObject().Dict().Len()
    for slot in 0..Cast[int](dict_len) {
        if gcell := env.realm.GlobalObject().ReadGlobalCellAt(Cast[u32](slot)) {
            if !gcell.deleted && gcell.key != 0 {
                kref := try cs.InternNode(mut *env.s, gcell.key)
                eval := try cs.EncodeVal(mut *env.s, gcell.val)
                try globals.Push(image.GlobalEntry(key: kref, attrs: gcell.attrs, val: eval))
            }
        }
    }

    // Capture registered NativeClasses.
    for cls in classes.classes.Items() {
        s_canon := try cs.InternShape(mut *env.s, cls.shape_id)
        proto_w := runtime.GetPinnedJobRoot(&*env, cls.proto_pin)
        if !word.IsObject(proto_w) {
            continue
        }
        p_ref := try cs.InternNode(mut *env.s, word.RefIndex(proto_w))
        ctor_w := runtime.GetPinnedJobRoot(&*env, cls.ctor_pin)
        if !word.IsObject(ctor_w) {
            continue
        }
        c_ref := try cs.InternNode(mut *env.s, word.RefIndex(ctor_w))
        try app_cap.native_classes.Push(CapturedNativeClass(
            class_id: cls.class_id,
            parent_idx: Trunc[i32](Cast[i64](cls.parent_idx)),
            brand_min: cls.brand.min,
            brand_max: cls.brand.max,
            member_count: cls.member_count,
            weak_slot_mask: cls.weak_slot_mask,
            shape_canon: s_canon,
            cell_size: cls.cell_size,
            proto_ref: p_ref,
            ctor_ref: c_ref,
            sealed_children: cls.sealed_children,
            name_bytes: cls.name_bytes,
            name_len: cls.name_len,
        ))
    }

    var gpk := image.ShapeProtoKind.Raw
    var gproto_raw := env.realm.GlobalObject().Prototype()
    var gproto_ref := image.NullNodeRef
    if realm.IsObjectProto(gproto_raw) {
        gpk = image.ShapeProtoKind.ObjectCell
        gproto_ref = try cs.InternNode(mut *env.s, word.RefIndex(gproto_raw))
        gproto_raw = 0
    }
    gext := env.realm.GlobalObject().IsExtensible()

    try cs.DrainWorklist(env, mut app_cap)

    cb := try EncodeAppCodeBundle(&cap, &app_cap)

    snap := image.SnapshotData(
        abi_fingerprint: fp,
        global_proto_kind: gpk,
        global_proto_raw: gproto_raw,
        global_proto_ref: gproto_ref,
        global_extensible: gext,
        blob: cs.blob.Items(),
        atoms: cs.atoms.Items(),
        symbols: cs.symbols.Items(),
        shapes: cs.shapes.Items(),
        cells: cs.cells.Items(),
        relocs: cs.relocs.Items(),
        intrinsics: intrinsics[..],
        globals: globals.Items(),
        code_bundle: cb,
    )
    return try image.EncodeSnapshot(out_a, &snap)
}
