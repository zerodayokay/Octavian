import oct_base.bits
import oct_base.hash
import oct_exec.agents
import oct_exec.builtins.collections
import oct_exec.builtins.install
import oct_exec.builtins.json
import oct_exec.builtins.proxy
import oct_exec.ray
import oct_exec.runtime
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.data
import oct_heap.halo
import oct_heap.image
import oct_heap.stack
import oct_heap.trusted
import oct_heap.verify
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_platform.vm
import std.atomic
import stdrt = std.runtime

const EmptyU32Slice: [0]u32 = []

/// Enters the cluster's agent bootstrapped from a verified binary `"OCTI"` snapshot (`IMG5`, `< 3 ms` startup).
/// Verifies magic, version, flags, ABI/feature fingerprint, and BLAKE3 checksum before allocating any realm state.
export Cluster.EnterFromSnapshot[C](
    mut self,
    e: &Engine,
    a: &Arena,
    snap_bytes: []u8,
    seed: ?u64,
    ctx: mut C,
    body: InsideBody[C],
): SnapshotError!trusted.LeakCensus {
    return try self.EnterFromSnapshotWithHooks(e, a, snap_bytes, seed, NoEnterHooks, ctx, body)
}

/// Enters the cluster's agent bootstrapped from a verified binary `"OCTI"` snapshot with pre-installed
/// `EnterHooks` (`event_loop`, `module_hooks`, `promise_rejection`, `buffer_host`).
export Cluster.EnterFromSnapshotWithHooks[C](
    mut self,
    e: &Engine,
    a: &Arena,
    snap_bytes: []u8,
    seed: ?u64,
    hooks: EnterHooks into a,
    ctx: mut C,
    body: InsideBody[C],
): SnapshotError!trusted.LeakCensus {
    var dec_arena := try a.Sub()
    defer dec_arena.Free()
    snap := try self.PrepareSnapshot(&dec_arena, snap_bytes)
    return try self.EnterFromPreparedSnapshotWithHooks(e, a, &snap, seed, hooks, ctx, body)
}

/// Enters the cluster's agent bootstrapped from a pre-verified `PreparedSnapshot` (`IMG5`).
export Cluster.EnterFromPreparedSnapshot[C](
    mut self,
    e: &Engine,
    a: &Arena,
    snap: &image.SnapshotData,
    seed: ?u64,
    ctx: mut C,
    body: InsideBody[C],
): SnapshotError!trusted.LeakCensus {
    return try self.EnterFromPreparedSnapshotWithHooks(e, a, snap, seed, NoEnterHooks, ctx, body)
}

/// Enters the cluster's agent bootstrapped from a pre-verified `PreparedSnapshot` with pre-installed
/// `EnterHooks` (`event_loop`, `module_hooks`, `promise_rejection`, `buffer_host`).
export Cluster.EnterFromPreparedSnapshotWithHooks[C](
    mut self,
    e: &Engine,
    a: &Arena,
    snap: &image.SnapshotData,
    seed: ?u64,
    hooks: EnterHooks into a,
    ctx: mut C,
    body: InsideBody[C],
): SnapshotError!trusted.LeakCensus {
    app_fp := self.AppSnapshotFingerprint()
    boot_fp := BootSnapshotFingerprintFlags(self.shared_memory, self.experimental_structs, self.proposals)
    var snap_has_host_fns := false
    if snap.abi_fingerprint == app_fp {
        snap_has_host_fns = self.host_fns.Len() > 0
    } else if snap.abi_fingerprint == boot_fp {
        snap_has_host_fns = false
    } else {
        fail image.FingerprintMismatch
    }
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
    secret := SecretOf(seed)
    if c := &self.cage_val.inner {
        if ts := mut self.trusted_space {
            return try EnterSnapshotWithSpace(c, ts, &*e.reservations, mut self.code_table, &self.verify_cap, &self.gc_requests, &self.host_fns, cfg, e, a, secret, snap, snap_has_host_fns, hooks, mut blk, ctx, body)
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
    return try EnterSnapshotWithSpace(&local_c, mut local_ts, &local_tbl, mut self.code_table, &self.verify_cap, &self.gc_requests, &self.host_fns, cfg, e, a, secret, snap, snap_has_host_fns, hooks, mut blk, ctx, body)
}

ResolveNodeMap(r: image.NodeRef, atom_map: []u32, sym_map: []u32, cell_map: []u32): image.ImageError!u32 {
    return match r.kind {
        .Null { 0 }
        .Atom {
            if Cast[int](r.id) >= atom_map.Len() {
                fail image.InvalidReference
            }
            atom_map[Cast[int](r.id)]
        }
        .Symbol {
            if Cast[int](r.id) >= sym_map.Len() {
                fail image.InvalidReference
            }
            sym_map[Cast[int](r.id)]
        }
        .Cell {
            if Cast[int](r.id) >= cell_map.Len() {
                fail image.InvalidReference
            }
            cell_map[Cast[int](r.id)]
        }
    }
}

ResolveValWord(ev: image.EncodedValue, atom_map: []u32, sym_map: []u32, cell_map: []u32): image.ImageError!word.Value {
    if ev.kind == image.ValKind.Raw {
        return ev.raw
    }
    idx := try ResolveNodeMap(ev.target, atom_map, sym_map, cell_map)
    if idx == 0 {
        fail image.InvalidReference
    }
    return match ev.kind {
        .Object { word.EncodeObjectUnchecked(idx) }
        .String { word.EncodeStringUnchecked(idx) }
        .Symbol { word.EncodeSymbolUnchecked(idx) }
        .BigInt { word.EncodeBigIntUnchecked(idx) }
        .Raw { ev.raw }
    }
}

IsRestoredShapeLocal(snap: &image.SnapshotData, se: &image.ShapeEntry, parent_owner: u32): bool {
    if se.is_agent_local || parent_owner != 0 {
        return true
    }
    if se.proto_kind == image.ShapeProtoKind.ObjectCell {
        return true
    }
    if se.key_kind == image.ShapeKeyKind.NodeRef {
        if se.key_ref.kind == image.RefKind.Cell {
            return true
        }
        if se.key_ref.kind == image.RefKind.Symbol && Cast[int](se.key_ref.id) < snap.symbols.Len() {
            if snap.symbols[Cast[int](se.key_ref.id)].kind == image.SymbolKind.Private {
                return true
            }
        }
    }
    return false
}

BuildRestoredShape(
    snap: &image.SnapshotData,
    ss: &shape.ShapeSpace,
    agent: &shape.AgentShapes,
    owner_id: u32,
    subspace: u16,
    se: &image.ShapeEntry,
    shape_map: []u32,
    atom_map: []u32,
    sym_map: []u32,
    cell_map: []u32,
): SnapshotError!u32 {
    if se.parent == image.NoParentShape {
        is_local := IsRestoredShapeLocal(snap, se, 0)
        ag: ?&shape.AgentShapes = if is_local { some(agent) } else { none }
        var proto := se.proto_raw
        if se.proto_kind == image.ShapeProtoKind.ObjectCell {
            pidx := try ResolveNodeMap(se.proto_ref, atom_map, sym_map, cell_map)
            if pidx == 0 {
                fail image.InvalidShapeGraph
            }
            proto = realm.EncodeObjectProto(pidx)
        }
        owner: u32 = if is_local { owner_id } else { 0 }
        var key := shape.MakeRootShapeKey(se.instance_type, proto, se.inline_cap, se.internal_words, subspace, owner)
        if se.instance_type == cell.InstanceProxy {
            key.target_callable = (se.flags & shape.ShapeFlagCallable) != 0
            key.target_constructs = (se.flags & shape.ShapeFlagConstructor) != 0
        } else if se.instance_type == cell.InstanceBoundFunction {
            key.target_constructs = (se.flags & shape.ShapeFlagConstructor) != 0
        }
        key.html_dda = (se.flags & shape.ShapeFlagIsHtmlDda) != 0
        key.immutable_proto = (se.flags & shape.ShapeFlagImmutableProto) != 0
        return try ss.GetOrCreateRootShape(ag, key)
    }
    if Cast[int](se.parent) >= shape_map.Len() {
        fail image.InvalidShapeGraph
    }
    parent_sid := shape_map[Cast[int](se.parent)]
    if parent_sid == 0 {
        fail image.InvalidShapeGraph
    }
    parent_owner := ss.GetShape(parent_sid).owner
    is_local := IsRestoredShapeLocal(snap, se, parent_owner)
    ag: ?&shape.AgentShapes = if is_local { some(agent) } else { none }
    if se.transition_kind == shape.EdgeToPrototype {
        return try ss.PrototypeShape(ag, parent_sid)
    }
    if se.transition_kind == shape.EdgeToDictionary {
        var did := try ss.DictionaryShape(ag, parent_sid)
        if (se.flags & shape.ShapeFlagFrozen) != 0 {
            did = try ss.DictionaryIntegrityShape(ag, did, shape.EdgeFreeze)
        } else if (se.flags & shape.ShapeFlagSealed) != 0 {
            did = try ss.DictionaryIntegrityShape(ag, did, shape.EdgeSeal)
        } else if (se.flags & shape.ShapeFlagExtensible) == 0 {
            did = try ss.DictionaryIntegrityShape(ag, did, shape.EdgePreventExtensions)
        }
        if !shape.LengthWritable(se.flags) && shape.LengthWritable(ss.GetShape(did).flags) {
            did = try ss.DictionaryIntegrityShape(ag, did, shape.EdgeLengthReadOnly)
        }
        return did
    }
    // B-7: EdgeChangeProto's proto_kind must agree with key_kind, and NodeRef targets must be non-string cells.
    if se.transition_kind == shape.EdgeChangeProto {
        if (se.proto_kind == image.ShapeProtoKind.ObjectCell) != (se.key_kind == image.ShapeKeyKind.NodeRef) {
            fail image.InvalidShapeGraph
        }
        if se.key_kind == image.ShapeKeyKind.NodeRef {
            if se.key_ref.kind != image.RefKind.Cell || Cast[int](se.key_ref.id) >= snap.cells.Len() || snap.cells[Cast[int](se.key_ref.id)].is_string_bytes {
                fail image.InvalidShapeGraph
            }
        }
    }
    var ekey := se.key_raw
    if se.key_kind == image.ShapeKeyKind.NodeRef {
        kidx := try ResolveNodeMap(se.key_ref, atom_map, sym_map, cell_map)
        if kidx == 0 {
            fail image.InvalidShapeGraph
        }
        ekey = if se.transition_kind == shape.EdgeChangeProto { realm.EncodeObjectProto(kidx) } else { u64(kidx) }
    }
    edge := trusted.ShapeEdge(kind: se.transition_kind, attrs: se.transition_attrs, key: ekey)
    priv := is_local && parent_owner == 0
    return try ss.Transition(ag, parent_sid, edge, priv)
}

RestoreSnapshotIntoRealm(
    a: &Arena,
    out_a: &Arena,
    snap: &image.SnapshotData,
    s: mut string.StrHeap,
    ss: &shape.ShapeSpace,
    agent: &shape.AgentShapes,
    owner_id: u32,
    types: &trusted.InstanceTypeTable,
    atoms: &string.AtomTable,
    sym_reg: &symbol.SymbolRegistry,
    hash_gen: &cell.AgentHashGen,
    pinned_syms: mut halo.PinnedSymbolAllocator,
    wk: &symbol.WellKnownSymbols,
    code_table: mut trusted.CodeTable,
    verify_cap: &trusted.VerifyCap,
    cta: &trusted.ClusterTrustedAlloc,
    native_base: u32,
    native_count: u32,
    r1: mut realm.Realm,
): SnapshotError!RestoredAppState from out_a {
    var restored_app := RestoredAppState.New(out_a)
    decoded_code := try DecodeAndVerifyAppCodeBundle(a, snap, mut *s, atoms, mut *code_table, verify_cap, cta)

    atom_map := try a.Slice[u32](snap.atoms.Len())
    for i in 0..snap.atoms.Len() {
        atom_map[i] = try s.InternBytes(atoms, snap.AtomBytes(Cast[u32](i)))
    }

    sym_map := try a.Slice[u32](snap.symbols.Len())
    for i in 0..snap.symbols.Len() {
        se := snap.symbols[i]
        if se.kind == image.SymbolKind.WellKnown {
            id := WellKnownIdFromByte(se.wk_id) else { fail image.CorruptPayload }
            sym_map[i] = wk.Get(id)
        }
    }

    shape_map := try a.Slice[u32](snap.shapes.Len())
    var has_deferred_shapes := false
    for i in 0..snap.shapes.Len() {
        se := &snap.shapes[i]
        parent_ready := se.parent == image.NoParentShape || shape_map[Cast[int](se.parent)] != 0
        // `[B-12]`: defer shapes whose `key_ref` is a `Cell` OR an unallocated private/registered `Symbol`.
        key_ready := if se.key_kind == image.ShapeKeyKind.NodeRef {
            match se.key_ref.kind {
                .Atom { true }
                .Symbol { Cast[int](se.key_ref.id) < sym_map.Len() && sym_map[Cast[int](se.key_ref.id)] != 0 }
                _ { false }
            }
        } else {
            true
        }
        if parent_ready && se.proto_kind == image.ShapeProtoKind.Raw && key_ready {
            shape_map[i] = try BuildRestoredShape(snap, ss, agent, owner_id, r1.Subspace(), se, shape_map[..], atom_map[..], sym_map[..], &EmptyU32Slice)
        } else {
            has_deferred_shapes = true
        }
    }

    cell_map := try a.Slice[u32](snap.cells.Len())
    is_dyn_host := try a.Slice[bool](snap.cells.Len())
    dyn_host_rel := HostNative(NativeDynamicHost)
    for i in 0..snap.cells.Len() {
        ce := snap.cells[i]
        if ce.is_string_bytes {
            cell_map[i] = try s.NewFlat(snap.CellPayload(Cast[u32](i)))
            continue
        }
        var sid := ce.shape_id
        if ce.is_dynamic_shape {
            if Cast[int](ce.shape_id) >= shape_map.Len() {
                fail image.InvalidShapeGraph
            }
            mapped := shape_map[Cast[int](ce.shape_id)]
            if mapped != 0 {
                sid = mapped
            } else {
                se := &snap.shapes[Cast[int](ce.shape_id)]
                tmp_key := shape.MakeRootShapeKey(se.instance_type, realm.ProtoNull, se.inline_cap, se.internal_words, r1.Subspace(), 0)
                sid = try ss.GetOrCreateRootShape(none, tmp_key)
            }
        } else if ce.shape_id >= trusted.FirstDynamicShapeId {
            // `[B-12]`: fixed-form cell must never forge a raw dynamic shape id.
            fail image.InvalidShapeGraph
        }
        sz := u64(ce.cell_bytes)
        var new_idx: u32 = 0
        if halo.ClassifySize(sz) == halo.SizeClass.Large {
            new_idx = s.large.AllocLarge(s.c, s.tbl, s.pool, mut *s.bt, mut *s.chunks, &*s.agent_cx, sz, sid, ce.aux8, false, none) else {
                fail OutOfMemory
            }
        } else {
            new_idx = s.old.AllocPretenured(s.c, s.tbl, s.pool, mut *s.bt, mut *s.chunks, &*s.agent_cx, sz, sid, ce.aux8, none) else {
                fail OutOfMemory
            }
        }
        payload := snap.CellPayload(Cast[u32](i))
        if payload.Len() > 0 {
            if !s.bt.CellWriteBytes(s.c, new_idx, sz, 8, payload) {
                fail image.CorruptPayload
            }
        }
        if ce.is_dynamic_shape && Cast[int](ce.shape_id) < snap.shapes.Len() {
            se := &snap.shapes[Cast[int](ce.shape_id)]
            inst_ty := se.instance_type
            if cell.IsFunctionType(inst_ty) {
                if sz < closure.OffFunctionIndex +% 4 {
                    fail image.CorruptPayload
                }
                rel_fn := s.bt.CellLoadRef32(s.c, new_idx, sz, closure.OffFunctionIndex)
                if (rel_fn & FnIndexCodeFlag) != 0 {
                    code_ord := rel_fn & ~FnIndexCodeFlag
                    if Cast[int](code_ord) >= decoded_code.code_fn_map.Len() {
                        fail image.CorruptPayload
                    }
                    if !s.bt.CellStoreRef32(s.c, new_idx, sz, closure.OffFunctionIndex, decoded_code.code_fn_map[Cast[int](code_ord)]) {
                        fail image.CorruptPayload
                    }
                } else {
                    if rel_fn >= native_count {
                        fail image.CorruptPayload
                    }
                    if !s.bt.CellStoreRef32(s.c, new_idx, sz, closure.OffFunctionIndex, native_base +% rel_fn) {
                        fail image.CorruptPayload
                    }
                    // B-1: scrub CaptureOffset(0) to -1 on every HostDynamicNative wrapper so unrebound/forged
                    // dynamic natives fail closed cleanly and never dispatch to an unrelated registered native.
                    if rel_fn == dyn_host_rel {
                        if sz < closure.FunctionCellSize(1, 2) {
                            fail image.CorruptPayload
                        }
                        if s.bt.CellLoadRef32(s.c, new_idx, sz, closure.OffCaptureCount) < 1 {
                            fail image.CorruptPayload
                        }
                        if !s.bt.CellStoreValue(s.c, new_idx, sz, closure.CaptureOffset(0), word.BoxInt32(-1)) {
                            fail image.CorruptPayload
                        }
                        is_dyn_host[i] = true
                    }
                }
            } else if inst_ty == cell.InstanceRegExp {
                // `[B-2]`: defensively scrub cached MatchArray shape id (`OffFlags >> 32`) and cached regex
                // `CodeTable` code index / metadata (`OffReserved`) on every restored `InstanceRegExp` cell.
                if sz < cage.ObjectHeaderBytes +% 24 {
                    fail image.CorruptPayload
                }
                flags_w := s.bt.CellLoadValue(s.c, new_idx, sz, cage.ObjectHeaderBytes +% 8)
                if !s.bt.CellStoreValue(s.c, new_idx, sz, cage.ObjectHeaderBytes +% 8, flags_w & 0x1FF) {
                    fail image.CorruptPayload
                }
                if !s.bt.CellStoreValue(s.c, new_idx, sz, cage.ObjectHeaderBytes +% 16, 0) {
                    fail image.CorruptPayload
                }
            } else if inst_ty == cell.InstanceMap {
                try restored_app.rehash_targets.Push(RehashTarget(cell_idx: new_idx, kind: RehashKindMap))
            } else if inst_ty == cell.InstanceSet {
                try restored_app.rehash_targets.Push(RehashTarget(cell_idx: new_idx, kind: RehashKindSet))
            }
            if (se.flags & shape.ShapeFlagDictionary) != 0 {
                try restored_app.rehash_targets.Push(RehashTarget(cell_idx: new_idx, kind: RehashKindDictObj))
            }
        }
        if ce.aux16 != 0 {
            _ = s.bt.CellCasAux16(s.c, new_idx, sz, 0, ce.aux16)
        }
        cell_map[i] = new_idx
    }

    for i in 0..snap.symbols.Len() {
        se := snap.symbols[i]
        if se.kind == image.SymbolKind.WellKnown {
            continue
        }
        if se.kind == image.SymbolKind.Registered {
            desc := try ResolveValWord(se.desc, atom_map[..], sym_map[..], cell_map[..])
            if !word.IsString(desc) {
                fail image.CorruptPayload
            }
            sym_map[i] = try symbol.SymbolFor(mut *s, atoms, sym_reg, hash_gen, word.RefIndex(desc))
        } else {
            desc := try ResolveValWord(se.desc, atom_map[..], sym_map[..], cell_map[..])
            sym_map[i] = try symbol.NewSymbol(mut *s, mut *pinned_syms, hash_gen, desc)
        }
    }

    if has_deferred_shapes {
        for i in 0..snap.shapes.Len() {
            if shape_map[i] == 0 {
                se := &snap.shapes[i]
                if se.proto_kind == image.ShapeProtoKind.ObjectCell {
                    if se.proto_ref.kind != image.RefKind.Cell || Cast[int](se.proto_ref.id) >= snap.cells.Len() || snap.cells[Cast[int](se.proto_ref.id)].is_string_bytes {
                        fail image.InvalidShapeGraph
                    }
                    pidx := try ResolveNodeMap(se.proto_ref, atom_map[..], sym_map[..], cell_map[..])
                    if pidx != 0 {
                        _ = s.bt.CellFetchOrGc(s.c, pidx, cage.CellHeaderBytes, cage.GcPinned)
                    }
                }
                // B-7: pin EdgeChangeProto object target cell and reject string/non-cell targets.
                if se.transition_kind == shape.EdgeChangeProto && se.key_kind == image.ShapeKeyKind.NodeRef {
                    if se.key_ref.kind != image.RefKind.Cell || Cast[int](se.key_ref.id) >= snap.cells.Len() || snap.cells[Cast[int](se.key_ref.id)].is_string_bytes {
                        fail image.InvalidShapeGraph
                    }
                    kidx := try ResolveNodeMap(se.key_ref, atom_map[..], sym_map[..], cell_map[..])
                    if kidx != 0 {
                        _ = s.bt.CellFetchOrGc(s.c, kidx, cage.CellHeaderBytes, cage.GcPinned)
                    }
                }
                shape_map[i] = try BuildRestoredShape(snap, ss, agent, owner_id, r1.Subspace(), se, shape_map[..], atom_map[..], sym_map[..], cell_map[..])
            }
        }
        for i in 0..snap.cells.Len() {
            ce := snap.cells[i]
            if ce.is_dynamic_shape && !ce.is_string_bytes {
                final_sid := shape_map[Cast[int](ce.shape_id)]
                if !s.bt.CellStoreShapeId(s.c, cell_map[i], u64(ce.cell_bytes), final_sid) {
                    fail image.CorruptPayload
                }
            }
        }
    }

    // `[B-12]` IMG4 layout & GC-soundness validation: verify every restored cell against `halo.Layouts.Plan`
    // (exact `cell_bytes` and valid `shape_id`) and confirm every pre-relocation `ValueField`/`Ref32Field`
    // holds a safe non-reference primitive / `0` before exposing the heap to relocations or GC!
    layouts := halo.Layouts(shapes: ss.Table(), types: types)
    cell_field_start := try a.Slice[u32](snap.cells.Len())
    cell_field_len := try a.Slice[u32](snap.cells.Len())
    var all_fields := List[CapturedField].New(a)
    for i in 0..snap.cells.Len() {
        ce := snap.cells[i]
        if ce.is_string_bytes {
            continue
        }
        cidx := cell_map[i]
        sz := u64(ce.cell_bytes)
        hdr := s.bt.ReadCell(s.c, cidx, cage.CellHeaderBytes) else {
            fail image.CorruptPayload
        }
        limit_g := cidx +% Trunc[u32](sz >> 3)
        plan := layouts.Plan(&hdr, cidx, limit_g) else {
            fail image.CorruptPayload
        }
        if plan.filler || plan.bytes != sz {
            fail image.CorruptPayload
        }
        var fc := FieldCollector(out: List[CapturedField].New(a), failed: false)
        plan.Fields(0, plan.bytes, mut fc)
        if fc.failed {
            fail OutOfMemory
        }
        fstart := Trunc[u32](Cast[u64](all_fields.Len()))
        for fi in 0..fc.out.Len() {
            fld := fc.out.Items()[fi]
            if fld.is_ref32 {
                if s.bt.CellLoadRef32(s.c, cidx, sz, u64(fld.off)) != 0 {
                    fail image.CorruptPayload
                }
            } else {
                v := s.bt.CellLoadValue(s.c, cidx, sz, u64(fld.off))
                if word.IsReference(v) || word.IsSentinel(v) || bits.High16(v) == word.TagReserved {
                    fail image.CorruptPayload
                }
            }
            try all_fields.Push(fld)
        }
        cell_field_start[i] = fstart
        cell_field_len[i] = Trunc[u32](Cast[u64](fc.out.Len()))
    }

    af := all_fields.Items()
    for i in 0..snap.relocs.Len() {
        r := snap.relocs[i]
        cid_i := Cast[int](r.cell_id)
        // Verify relocation lands on an actual `ValueField`/`Ref32Field` of the cell's `halo.Layouts.Plan`!
        fstart := Cast[int](cell_field_start[cid_i])
        flen := Cast[int](cell_field_len[cid_i])
        want_ref32 := r.kind == image.RelocKind.Ref32
        var matched_field := false
        for fi in fstart..(fstart + flen) {
            if af[fi].off == r.off && af[fi].is_ref32 == want_ref32 {
                matched_field = true
                break
            }
        }
        if !matched_field {
            fail image.InvalidRelocation
        }
        // B-1: never allow a Section 5 relocation to overwrite the scrubbed HostDynamicNative dyn_id slot!
        if is_dyn_host[cid_i] && u64(r.off) == closure.CaptureOffset(0) {
            fail image.InvalidRelocation
        }
        cidx := cell_map[cid_i]
        cbytes := u64(snap.cells[cid_i].cell_bytes)
        if want_ref32 {
            target_idx := try ResolveNodeMap(r.target, atom_map[..], sym_map[..], cell_map[..])
            if target_idx == 0 {
                fail image.InvalidRelocation
            }
            if !s.bt.CellStoreRef32(s.c, cidx, cbytes, u64(r.off), target_idx) {
                fail image.InvalidRelocation
            }
        } else {
            ev := image.EncodedValue(kind: r.val_kind, raw: 0, target: r.target)
            val := try ResolveValWord(ev, atom_map[..], sym_map[..], cell_map[..])
            if !s.bt.CellInitValue(s.c, cidx, cbytes, u64(r.off), val) {
                fail image.InvalidRelocation
            }
        }
    }

    // B-2: validate every restored Map/Set/Dict backing table cell against its exact snapshot allocation
    // BEFORE FinishAppSnapshotRestore touches the heap (rejects non-OverflowStore, public cells, non-pow2 cap, and OOB slots).
    if restored_app.rehash_targets.Len() > 0 {
        var idx_to_snap := Map[u32, u32].New(a)
        for ci in 0..snap.cells.Len() {
            try idx_to_snap.Set(cell_map[ci], Trunc[u32](Cast[u64](ci)))
        }
        for rt in restored_app.rehash_targets.Items() {
            obj_sid := idx_to_snap.Get(&rt.cell_idx) else {
                fail image.CorruptPayload
            }
            obj_ce := snap.cells[Cast[int](*obj_sid)]
            var tbl_idx: u32 = 0
            if rt.kind == RehashKindMap || rt.kind == RehashKindSet {
                if u64(obj_ce.cell_bytes) < 24 {
                    fail image.CorruptPayload
                }
                tbl_idx = s.bt.CellLoadRef32(s.c, rt.cell_idx, u64(obj_ce.cell_bytes), 16)
            } else {
                if u64(obj_ce.cell_bytes) < cage.ObjectHeaderBytes {
                    fail image.CorruptPayload
                }
                tbl_idx = s.bt.CellLoadRef32(s.c, rt.cell_idx, u64(obj_ce.cell_bytes), cage.OffOverflow)
            }
            if tbl_idx != 0 {
                t_sid := idx_to_snap.Get(&tbl_idx) else {
                    fail image.CorruptPayload
                }
                tce := snap.cells[Cast[int](*t_sid)]
                if tce.is_string_bytes || tce.is_dynamic_shape || tce.shape_id != cell.InternalShapeOverflowStore || u64(tce.cell_bytes) < cell.OverflowHeaderBytes {
                    fail image.CorruptPayload
                }
                actual_slots := (u64(tce.cell_bytes) -% cell.OverflowHeaderBytes) >> 3
                slots := s.bt.CellLoadRef32(s.c, tbl_idx, u64(tce.cell_bytes), cell.OffOverflowCap)
                if slots < 3 || u64(slots) > actual_slots {
                    fail image.CorruptPayload
                }
                denom: u32 = if rt.kind == RehashKindMap { 6 } else { 5 }
                cap := (slots -% 3) / denom
                max_cap: u32 = if rt.kind == RehashKindDictObj { 0x1000_0000 } else { 0x0800_0000 }
                if cap == 0 || cap > max_cap || (cap & (cap -% 1)) != 0 {
                    fail image.CorruptPayload
                }
                if (u64(3) +% u64(denom) *% u64(cap)) > u64(slots) || cell.OverflowCellSize(slots) > u64(tce.cell_bytes) {
                    fail image.CorruptPayload
                }
            }
        }
    }

    if snap.global_proto_kind == image.ShapeProtoKind.ObjectCell {
        gp := try ResolveNodeMap(snap.global_proto_ref, atom_map[..], sym_map[..], cell_map[..])
        if gp == 0 {
            fail image.InvalidReference
        }
        _ = s.bt.CellFetchOrGc(s.c, gp, cage.CellHeaderBytes, cage.GcPinned)
        _ = try r1.GlobalObjectMut().SetPrototype(ss, some(agent), realm.EncodeObjectProto(gp))
    } else if snap.global_proto_raw != r1.GlobalObject().Prototype() {
        _ = try r1.GlobalObjectMut().SetPrototype(ss, none, snap.global_proto_raw)
    }
    if !snap.global_extensible {
        r1.GlobalObjectMut().PreventExtensions()
    }

    for i in 0..snap.intrinsics.Len() {
        id := realm.IntrinsicFromIndex(Cast[u32](i)) else {
            fail image.CorruptPayload
        }
        val := try ResolveValWord(snap.intrinsics[i], atom_map[..], sym_map[..], cell_map[..])
        if val != word.Undefined {
            if !r1.SetIntrinsic(id, val) {
                fail image.CorruptPayload
            }
        }
    }

    for i in 0..snap.globals.Len() {
        g := snap.globals[i]
        key_idx := try ResolveNodeMap(g.key, atom_map[..], sym_map[..], cell_map[..])
        if key_idx == 0 {
            fail image.InvalidReference
        }
        val := try ResolveValWord(g.val, atom_map[..], sym_map[..], cell_map[..])
        obj_shape: u32 = if word.IsObject(val) {
            s.bt.CellLoadShapeId(s.c, word.RefIndex(val), cage.CellHeaderBytes)
        } else {
            0
        }
        _ = try r1.DefineGlobalProperty(key_idx, val, g.attrs, obj_shape, 0)
    }

    // Resolve Section 8 ES module record links and NativeClass links against `shape_map` and `cell_map`.
    for mr in decoded_code.raw_mod_recs.Items() {
        mr_cell := try ResolveNodeMap(mr.mr_ref, atom_map[..], sym_map[..], cell_map[..])
        if mr_cell == 0 {
            fail image.InvalidReference
        }
        try restored_app.mod_recs.Push(RestoredModRecLink(
            fn_idx: decoded_code.code_fn_map[Cast[int](mr.fn_ord)],
            mod_rec_cell_idx: mr_cell,
        ))
    }
    for nc in decoded_code.raw_native_classes.Items() {
        pcell := try ResolveNodeMap(nc.proto_ref, atom_map[..], sym_map[..], cell_map[..])
        ccell := try ResolveNodeMap(nc.ctor_ref, atom_map[..], sym_map[..], cell_map[..])
        if pcell == 0 || ccell == 0 || Cast[int](nc.shape_canon) >= shape_map.Len() {
            fail image.InvalidReference
        }
        try restored_app.native_classes.Push(RestoredNativeClassLink(
            class_id: nc.class_id,
            parent_idx: Cast[int](nc.parent_idx),
            brand_min: nc.brand_min,
            brand_max: nc.brand_max,
            member_count: nc.member_count,
            weak_slot_mask: nc.weak_slot_mask,
            shape_id: shape_map[Cast[int](nc.shape_canon)],
            cell_size: nc.cell_size,
            proto_cell_idx: pcell,
            ctor_cell_idx: ccell,
            sealed_children: nc.sealed_children,
            name_bytes: nc.name_bytes,
            name_len: nc.name_len,
        ))
    }
    return restored_app
}

EnterSnapshotWithSpace[C](
    c: &cage.Cage,
    ts: mut trusted.TrustedSpace,
    tbl: &vm.ReservationTable,
    code_table: mut trusted.CodeTable,
    verify_cap: &trusted.VerifyCap,
    gc_requests: &atomic.Atomic[u32],
    host_fns: &HostFnTable,
    cfg: EnterClusterCfg,
    e: &Engine,
    a: &Arena,
    secret: hash.Secret,
    snap: &image.SnapshotData,
    snap_has_host_fns: bool,
    hooks: EnterHooks,
    blk: mut trusted.AgentBlock,
    ctx: mut C,
    body: InsideBody[C],
): SnapshotError!trusted.LeakCensus {
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(ts, tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.NewDefault()
    bt.SetObjUsableSize(c.ObjUsableSize())
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(a, c)
    defer chunks.Close()
    var large := halo.LargeAllocator.New(a, InsideAgent, 3)
    defer large.Close()
    large.SetBackstop(cfg.backstop)
    var public := halo.PublicBlockAllocator.New(a, 3)
    defer public.Close()
    public.SetBackstop(cfg.backstop)
    var views := blk.Split()
    pk := views.AgentPoke()
    agent_cx := views.CxMut()
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = InsideAgent
    agent_cx.stress = e.Options().checks.stress
    var nursery := halo.Nursery.New(a, InsideAgent)
    defer {
        _ = nursery.Release(c, tbl, mut bt, mut chunks, mut *agent_cx, none)
    }
    var talloc := trusted.AgentTrustedAlloc.New(&pool, AgentTrustedBytes)
    defer {
        _ = talloc.Release()
    }
    var state := try halo.AgentObjectState.New(&talloc, ts_base, secret.k0, 0, mut *agent_cx)
    defer state.Release(mut *agent_cx)
    var bctx := try barrier.BarrierContext.New(a, &pool, mut *agent_cx)
    defer bctx.Release()
    bctx.SetBackstop(cfg.backstop)
    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    var types := try NewInstanceTypes()
    defer types.Release()
    var sums := try verify.ShapeChecksums.New(ShapesMax, ShapesInit)
    defer sums.Release()
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    vs.Own(cfg.c_id, InsideAgent)
    if !runtime.StartAgentLimits(mut *agent_cx, pk, &vs) {
        fail vm.Unsupported
    }
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    onerr {
        _ = cta.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &cta, ShapesMax, ShapesInit, cx.NoChecksHooks)
    onerr {
        _ = ss.Release()
    }
    var agent := try shape.AgentShapes.New(&talloc, &state, InsideAgent)
    defer agent.Release()
    var old := halo.OldAllocator.New(a, InsideAgent, 1)
    defer old.Close()
    var pinned_syms := halo.PinnedSymbolAllocator.New(a, InsideAgent, old.SweepEpoch())
    defer {
        pinned_syms.ReleasePrivate(c, tbl, mut bt, mut chunks, none)
        pinned_syms.Close()
    }
    var sym_reg := try symbol.SymbolRegistry.New(&pool)
    defer sym_reg.Release(&pool)
    var root_scope := stdrt.RootScope.New()
    defer root_scope.Free()
    host_clock := HostClock.New(a, e.Io())
    var cycle := try halo.OldCycle.New(a, &pool, InsideAgent, old.SweepEpoch(), trusted.DefaultMarkWorklistEntries)
    defer cycle.Release()
    cycle.AttachExternalRequests(gc_requests)
    var cluster_stores := try data.Stores.NewClusterFromUsable(c.DataUsableSize(), 4096)
    defer {
        _ = cluster_stores.ReleaseAll(c, tbl)
        cluster_stores.Close()
    }
    var r1 := (try realm.Realm.New(a, &ss, none, FirstRealm, 0, InsideAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)).WithSharedStores(&cluster_stores)
    defer {
        r1.DetachSharedStores()
        _ = cluster_stores.SweepAllAgentNonShared(c, tbl, InsideAgent)
        _ = cluster_stores.AgentEnded(InsideAgent) else {}
        r1.Release()
    }
    r1.SetSharedMemory(cfg.shared_memory)
    r1.SetExperimentalStructs(cfg.experimental_structs)
    r1.SetProposalsMask(RealmProposalsMask(cfg.proposals))
    var entered_ah := cfg.atomics_hooks
    entered_ah.mutex_policy = MutexPolicyCode(cfg.mutex_policy)
    r1.SetAtomicsHooks(entered_ah)
    r1.SetPublishHooks(cfg.hooks_block.publish)
    if pr := hooks.promise_rejection {
        r1.SetPromiseRejectionHooks(pr)
    }
    runtime.EnterRealm(mut *agent_cx, &r1)
    var s := string.StrHeap(
        c: c,
        tbl: tbl,
        pool: &pool,
        bt: mut bt,
        chunks: mut chunks,
        agent_cx: mut *agent_cx,
        nursery: mut nursery,
        old: mut old,
        large: mut large,
        public: mut public,
        bctx: mut bctx,
        state: &state,
        secret: secret,
    )
    var hash_gen := cell.AgentHashGen.New(&state, InsideAgent, secret)
    wk := try symbol.NewWellKnownSymbols(mut s, &atoms, &hash_gen)

    var fns := List[runtime.NativeFn].New(a)
    for f in install.Natives {
        try fns.Push(WrapNative(f))
    }
    for f in HostNatives {
        try fns.Push(f)
    }
    hfn_n := host_fns.Len()
    var hi: u32 = 0
    for hi < hfn_n {
        if hb := host_fns.Get(hi) {
            try fns.Push(hb.slow)
        }
        hi = hi +% 1
    }
    natives := try runtime.RegisterNatives(mut *code_table, fns.Items())

    var names := try runtime.InternNames(mut s, &atoms)
    WireWellKnownNames(mut names, &wk)

    var tmp_restore := try a.Sub()
    boot_native_count := Trunc[u32](Cast[u64](install.Natives.Len() + HostNatives.Len()))
    native_limit := if snap_has_host_fns { boot_native_count +% host_fns.Len() } else { boot_native_count }
    nat_base := natives.Index(0)
    restored_app := RestoreSnapshotIntoRealm(&tmp_restore, a, snap, mut s, &ss, &agent, InsideAgent, &types, &atoms, &sym_reg, &hash_gen, mut pinned_syms, &wk, mut *code_table, verify_cap, &cta, nat_base, native_limit, mut r1) else err {
        tmp_restore.Free()
        // B-5: free any Section 8 images allocated from `cta` before `onerr { cta.Release() }` runs!
        _ = code_table.FreeImages(&cta)
        fail err
    }
    tmp_restore.Free()

    var out := List[u8].New(a)
    var ext_alloc_backing := trusted.AgentTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ext_alloc_backing.Release()
    }
    ext_alloc := ext_alloc_backing.AsAlloc()
    var regex_cache := runtime.NewRegexProgramCache(a, &ext_alloc)
    defer regex_cache.Close()
    var jobs := runtime.JobQueue.NewWithRegexCache(a, mut regex_cache)
    jobs.SetDefaultBufferHost(hooks.buffer_host)
    jobs.SetCanBlock(true)
    jobs.SetAgentsModule(cfg.agents_module)
    jobs.SetExperimentalStructs(cfg.experimental_structs)
    jobs.SetProposals(cfg.proposals)
    jobs.SetJsxOptions(cfg.jsx.ToJsxOptions())
    jobs.SetVeloxSchemaLowering(cfg.velox_schema_lowering)
    jobs.SetRegexStepLimit(cfg.regex_limit)
    jobs.SetNativeBase(HostNativeBase())
    RegisterHostJobMeta(mut jobs, natives, host_fns)
    jobs.SetOctAgentsBuilder(some(agents.BuildOctAgentsNamespace))
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    code := runtime.ScriptCode(cap: verify_cap, store: &cta)
    var w := Inside(
        env: runtime.Env(
            s: mut s,
            pk: pk,
            cycle: mut cycle,
            ss: &ss,
            agent: some(&agent),
            atoms: &atoms,
            realm: mut r1,
            names: names,
            call: runtime.Call,
            vs: mut vs,
            code: mut *code_table,
            ray: some(runtime.RayEntry(step: ray.Step, frame: cfg.frame_loop, run_env: if cfg.use_env_ray { some(ray.RunInEnv) } else { none })),
            tier: none,
            first_glint_budget: none,
            natives: natives,
            out: mut out,
            script: some(runtime.HostScript(code: code, a: a)),
            scratch: a,
            jobs: mut jobs,
            trusted_rem: mut trem,
            types: &types,
            after_collect: AfterCollectCheck(e.Options().checks.stress),
            proxy: some(proxy.BuildProxyHooks()),
            clock: some(BuildClockHooks(&host_clock)),
            symbol_reg: some(&sym_reg),
            hash_gen: some(&hash_gen),
            pinned_syms: some(mut pinned_syms),
            random_state: runtime.RandomState.Seed(secret, InsideAgent, u64(FirstRealm)),
            global_object: word.Undefined,
            root_scope: some(&root_scope),
            interrupt_hooks: cfg.hooks_block.interrupt,
            host_event_loop: hooks.event_loop,
            module_hooks: hooks.module_hooks,
        ),
        code: code,
        a: a,
        hv: VerifyView(c: c, types: &types, sums: &sums),
        classes: NativeClassRegistry.New(a),
        ext_buffers: ExternalBufferTable.NewWithHostAndAlloc(a, hooks.buffer_host, &ext_alloc, &ext_alloc_backing),
        replay_hooks: none,
        cluster_replay_hooks: cfg.replay_hooks,
    )
    FinishAppSnapshotRestore(mut w, a, &restored_app) else err {
        // B-5: free Section 8 images before `onerr { ss.Release(); cta.Release() }` runs!
        _ = w.env.code.FreeImages(&cta)
        w.Close()
        fail err
    }
    if host_fns.Len() > 0 && !snap_has_host_fns {
        InstallClusterHostBindings(mut w.env, host_fns) else err {
            _ = w.env.code.FreeImages(&cta)
            w.Close()
            fail err
        }
    }
    w.env.jobs.cleanup_fr = some(collections.CleanupFinalizationRegistryJob)
    w.env.jobs.json_parse_utf8 = some(json.ParseJsonUtf8)
    eff_nursery := if cfg.nursery_blocks > 0 { cfg.nursery_blocks } else { e.Options().nursery_blocks }
    AttachNursery(mut w.env, eff_nursery)
    if cfg.freeze_intrinsics {
        _ = w.FreezeIntrinsics()
    }
    RunWithLiveTier(mut w, pk, cfg.lockdown, cfg.tier_mode, cfg.features, cfg.c_id, secret.k0, cfg.spectre_index_mask, some(&e.reg_host.jit_code), ctx, body)
    w.Close()
    _ = code_table.FreeImages(&cta)
    kept := ss.Release()
    return cta.Release().Excluding(kept)
}

view struct SpawnedSnapRestoreOut {
    ra: RestoredAppState
    has_host_fns: bool
}

// Restores an installed cluster snapshot (`snap_id >= 1`) directly into a spawned agent's `r1`
// without running `install.Install` from scratch. Uses the zero-copy `sup.boot_snap`
// fast path for `snap_id == 1` when pre-installed before supervisor startup, and otherwise decodes
// from `sup.mb.CopySnapshot` inside a short-lived sub-arena freed immediately on return.
RestoreSpawnedAgentSnapshot(
    agent_a: &Arena,
    sup: &ClusterSupervisorShared,
    snap_id: u32,
    s: mut string.StrHeap,
    agent_shapes: &shape.AgentShapes,
    owner_id: u32,
    hash_gen: &cell.AgentHashGen,
    pinned_syms: mut halo.PinnedSymbolAllocator,
    code_table: mut trusted.CodeTable,
    verify_cap: &trusted.VerifyCap,
    cta: &trusted.ClusterTrustedAlloc,
    native_base: u32,
    r1: mut realm.Realm,
): SnapshotError!SpawnedSnapRestoreOut from agent_a {
    var tmp_restore := try agent_a.Sub()
    defer tmp_restore.Free()
    boot_native_count := Trunc[u32](Cast[u64](install.Natives.Len() + HostNatives.Len()))
    if snap_id == 1 {
        if bs := sup.boot_snap {
            // B-8: enforce current cluster (app_fp, boot_fp) on the supervisor fast path.
            if bs.abi_fingerprint != sup.app_fp && bs.abi_fingerprint != sup.boot_fp {
                fail image.FingerprintMismatch
            }
            has_hf := sup.host_fns.Len() > 0 && bs.abi_fingerprint == sup.app_fp
            native_limit := if has_hf { boot_native_count +% sup.host_fns.Len() } else { boot_native_count }
            ra := try RestoreSnapshotIntoRealm(&tmp_restore, agent_a, bs, s, sup.ss, agent_shapes, owner_id, sup.types, sup.atoms, sup.sym_reg, hash_gen, pinned_syms, &sup.well_known, code_table, verify_cap, cta, native_base, native_limit, r1)
            return SpawnedSnapRestoreOut(ra: ra, has_host_fns: has_hf)
        }
    }
    var snap_buf := List[u8].New(&tmp_restore)
    _ = (try sup.mb.CopySnapshot(snap_id, mut snap_buf)) else {
        fail image.CorruptPayload
    }
    dec := try image.DecodeSnapshot(&tmp_restore, snap_buf.Items(), none)
    // B-8: verify decoded snapshot fingerprint against the supervisor's active (app_fp, boot_fp).
    if dec.abi_fingerprint != sup.app_fp && dec.abi_fingerprint != sup.boot_fp {
        fail image.FingerprintMismatch
    }
    has_hf := sup.host_fns.Len() > 0 && dec.abi_fingerprint == sup.app_fp
    native_limit := if has_hf { boot_native_count +% sup.host_fns.Len() } else { boot_native_count }
    ra := try RestoreSnapshotIntoRealm(&tmp_restore, agent_a, &dec, s, sup.ss, agent_shapes, owner_id, sup.types, sup.atoms, sup.sym_reg, hash_gen, pinned_syms, &sup.well_known, code_table, verify_cap, cta, native_base, native_limit, r1)
    return SpawnedSnapRestoreOut(ra: ra, has_host_fns: has_hf)
}
