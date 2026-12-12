import oct_base.bits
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

/// Combined error type for snapshot capture, verification, decoding, and snapshot-bootstrapped agent entry (`IMG4`, `O12B`).
export type SnapshotError = EngineError | EnterError | image.ImageError

const CanonicalCaptureSeed: u64 = 0x4F43_5449_424F_4F54

/// Computes the ABI and cluster-feature fingerprint for a pre-bootstrapped realm snapshot (`IMG4` step 1).
export BootSnapshotFingerprint(opts: ClusterOptions): u64 {
    return BootSnapshotFingerprintFlags(opts.shared_memory, opts.experimental_structs, opts.proposals)
}

BootSnapshotFingerprintFlags(shared_memory: bool, experimental_structs: bool, proposals: u32): u64 {
    var fp := image.BaseAbiFingerprint()
    fp = image.MixFingerprint(fp, u64(realm.IntrinsicCount))
    fp = image.MixFingerprint(fp, Cast[u64](install.Natives.Len()))
    fp = image.MixFingerprint(fp, Cast[u64](HostNatives.Len()))
    fp = image.MixFingerprint(fp, u64(symbol.WellKnownCount))
    var flags: u64 = 0
    if shared_memory {
        flags = flags | 1
    }
    if experimental_structs {
        flags = flags | 2
    }
    flags = flags | (u64(proposals) << 8)
    fp = image.MixFingerprint(fp, flags)
    return fp
}

/// Verifies a binary `"OCTI"` boot snapshot against the running engine's ABI and `opts` fingerprint without allocating
/// decoded tables (`IMG4`, G1 panic-free).
export VerifyBootSnapshot(bytes: []u8, opts: ClusterOptions): image.ImageError!image.SnapshotInfo {
    return try image.VerifySnapshot(bytes, some(BootSnapshotFingerprint(opts)))
}

/// Verifies and decodes a binary `"OCTI"` boot snapshot into `a` for repeated low-latency agent boots (`IMG5`).
export PrepareBootSnapshot(a: &Arena, bytes: []u8, opts: ClusterOptions): image.ImageError!image.SnapshotData from a, bytes {
    return try image.DecodeSnapshot(a, bytes, some(BootSnapshotFingerprint(opts)))
}

// Fast O(1) open-addressing u32 -> u32 table (key 0 = empty slot; all valid cage indices and shape ids are >= 1).
struct IdMap {
    keys: mut []u32
    vals: mut []u32
    mask: u32
    count: u32
}

IdMap.New(a: &Arena, cap_pow2: int): OutOfMemory!IdMap from a {
    keys := try a.Slice[u32](cap_pow2)
    vals := try a.Slice[u32](cap_pow2)
    return IdMap(keys: keys, vals: vals, mask: Trunc[u32](Cast[u64](cap_pow2 - 1)), count: 0)
}

IdMapHash(k: u32): u32 {
    var x := k
    x = (x ^ (x >> 16)) *% 0x45D9_F3B
    x = (x ^ (x >> 16)) *% 0x45D9_F3B
    return x ^ (x >> 16)
}

IdMap.Get(&self, k: u32): ?u32 {
    if k == 0 {
        return none
    }
    var slot := IdMapHash(k) & self.mask
    for _ in 0..self.keys.Len() {
        cur := self.keys[Cast[int](slot)]
        if cur == k {
            return some(self.vals[Cast[int](slot)])
        }
        if cur == 0 {
            return none
        }
        slot = (slot +% 1) & self.mask
    }
    return none
}

IdMap.Set(mut self, a: &Arena, k: u32, v: u32): OutOfMemory!void {
    if k == 0 {
        return
    }
    if u64(self.count) *% 10 >= Cast[u64](self.keys.Len()) *% 7 {
        try self.Grow(a)
    }
    var slot := IdMapHash(k) & self.mask
    for _ in 0..self.keys.Len() {
        cur := self.keys[Cast[int](slot)]
        if cur == 0 {
            self.keys[Cast[int](slot)] = k
            self.vals[Cast[int](slot)] = v
            self.count = self.count +% 1
            return
        }
        if cur == k {
            self.vals[Cast[int](slot)] = v
            return
        }
        slot = (slot +% 1) & self.mask
    }
}

IdMap.Grow(mut self, a: &Arena): OutOfMemory!void {
    new_cap := self.keys.Len() * 2
    var next := try IdMap.New(a, new_cap)
    for i in 0..self.keys.Len() {
        k := self.keys[i]
        if k != 0 {
            try next.Set(a, k, self.vals[i])
        }
    }
    *self = next
}

PackNodeRef(r: image.NodeRef): u32 {
    return (u32(r.kind) << 29) | (r.id & 0x1FFF_FFFF)
}

UnpackNodeRef(packed: u32): image.NodeRef {
    k := packed >> 29
    id := packed & 0x1FFF_FFFF
    kind := if k == u32(image.RefKind.Atom) {
        image.RefKind.Atom
    } else if k == u32(image.RefKind.Symbol) {
        image.RefKind.Symbol
    } else if k == u32(image.RefKind.Cell) {
        image.RefKind.Cell
    } else {
        image.RefKind.Null
    }
    return image.NodeRef(kind: kind, id: id)
}

WellKnownIndexOf(wk: &symbol.WellKnownSymbols, sym_idx: u32): ?u8 {
    ids: [symbol.WellKnownCount]symbol.WellKnownId = [
        symbol.WellKnownId.AsyncIterator,
        symbol.WellKnownId.HasInstance,
        symbol.WellKnownId.IsConcatSpreadable,
        symbol.WellKnownId.Iterator,
        symbol.WellKnownId.Match,
        symbol.WellKnownId.MatchAll,
        symbol.WellKnownId.Replace,
        symbol.WellKnownId.Search,
        symbol.WellKnownId.Species,
        symbol.WellKnownId.Split,
        symbol.WellKnownId.ToPrimitive,
        symbol.WellKnownId.ToStringTag,
        symbol.WellKnownId.Unscopables,
        symbol.WellKnownId.Dispose,
        symbol.WellKnownId.AsyncDispose,
    ]
    for i in 0..symbol.WellKnownCount {
        if wk.Get(ids[i]) == sym_idx {
            return some(Trunc[u8](Cast[u64](i)))
        }
    }
    return none
}

WellKnownIdFromByte(b: u8): ?symbol.WellKnownId {
    return match b {
        0 { some(symbol.WellKnownId.AsyncIterator) }
        1 { some(symbol.WellKnownId.HasInstance) }
        2 { some(symbol.WellKnownId.IsConcatSpreadable) }
        3 { some(symbol.WellKnownId.Iterator) }
        4 { some(symbol.WellKnownId.Match) }
        5 { some(symbol.WellKnownId.MatchAll) }
        6 { some(symbol.WellKnownId.Replace) }
        7 { some(symbol.WellKnownId.Search) }
        8 { some(symbol.WellKnownId.Species) }
        9 { some(symbol.WellKnownId.Split) }
        10 { some(symbol.WellKnownId.ToPrimitive) }
        11 { some(symbol.WellKnownId.ToStringTag) }
        12 { some(symbol.WellKnownId.Unscopables) }
        13 { some(symbol.WellKnownId.Dispose) }
        14 { some(symbol.WellKnownId.AsyncDispose) }
        _ { none }
    }
}

ValKindOfWord(v: word.Value): image.ValKind {
    if word.IsObject(v) {
        return image.ValKind.Object
    }
    if word.IsString(v) {
        return image.ValKind.String
    }
    if word.IsSymbol(v) {
        return image.ValKind.Symbol
    }
    if word.IsBigInt(v) {
        return image.ValKind.BigInt
    }
    return image.ValKind.Raw
}

struct CapturedField {
    off: u32
    is_ref32: bool
}

struct FieldCollector {
    out: List[CapturedField]
    failed: bool
}

impl halo.FieldVisitor for FieldCollector {
    ValueField(mut self, off: u64) {
        self.out.Push(CapturedField(off: Trunc[u32](off), is_ref32: false)) else {
            self.failed = true
        }
    }

    Ref32Field(mut self, off: u64) {
        self.out.Push(CapturedField(off: Trunc[u32](off), is_ref32: true)) else {
            self.failed = true
        }
    }
}

struct CaptureState {
    a: &Arena
    c: &cage.Cage
    ss: &shape.ShapeSpace
    types: &trusted.InstanceTypeTable
    wk: &symbol.WellKnownSymbols
    native_base: u32
    native_count: u32
    node_map: IdMap
    shape_map: IdMap
    blob: List[u8]
    atoms: List[image.AtomEntry]
    symbols: List[image.SymbolEntry]
    shapes: List[image.ShapeEntry]
    cells: List[image.CellEntry]
    relocs: List[image.FieldReloc]
    cell_src: List[u32]
    sym_src: List[u32]
    work_cells: List[u32]
}

CaptureState.InternNode(mut self, s: mut string.StrHeap, idx: u32): SnapshotError!image.NodeRef {
    if idx == 0 {
        return image.NullNodeRef
    }
    if hit := self.node_map.Get(idx) {
        return UnpackNodeRef(hit)
    }
    sid := s.bt.CellLoadShapeId(self.c, idx, cage.CellHeaderBytes)
    if sid == symbol.FormSymbol {
        id := Trunc[u32](Cast[u64](self.symbols.Len()))
        ref := image.NodeRef(kind: image.RefKind.Symbol, id: id)
        try self.node_map.Set(self.a, idx, PackNodeRef(ref))
        cl := s.Cells()
        fl := symbol.SymbolFlags(cl, idx)
        var sk := image.SymbolKind.Private
        var wk_id: u8 = 0
        if wid := WellKnownIndexOf(self.wk, idx) {
            sk = image.SymbolKind.WellKnown
            wk_id = wid
        } else if (fl & symbol.FlagRegistered) != 0 {
            sk = image.SymbolKind.Registered
        }
        try self.symbols.Push(image.SymbolEntry(kind: sk, wk_id: wk_id, flags: fl, desc: image.RawEncodedValue(word.Undefined)))
        try self.sym_src.Push(idx)
        return ref
    }
    if sid == string.FormFlat || sid == string.FormSlice || sid == string.FormRope || sid == string.FormThin {
        cl := s.Cells()
        if sid == string.FormFlat && (cl.Flags(idx) & string.FlagAtom) != 0 {
            span := cl.SpanOf(idx) else { fail image.CorruptPayload }
            bytes := cl.SpanBytes(span) else { fail image.CorruptPayload }
            off := Trunc[u32](Cast[u64](self.blob.Len()))
            for b in bytes {
                try self.blob.Push(b)
            }
            id := Trunc[u32](Cast[u64](self.atoms.Len()))
            ref := image.NodeRef(kind: image.RefKind.Atom, id: id)
            try self.atoms.Push(image.AtomEntry(off: off, len: Trunc[u32](Cast[u64](bytes.Len()))))
            try self.node_map.Set(self.a, idx, PackNodeRef(ref))
            return ref
        }
        flat := try s.Flatten(idx)
        cl2 := s.Cells()
        span := cl2.SpanOf(flat) else { fail image.CorruptPayload }
        bytes := cl2.SpanBytes(span) else { fail image.CorruptPayload }
        off := Trunc[u32](Cast[u64](self.blob.Len()))
        for b in bytes {
            try self.blob.Push(b)
        }
        id := Trunc[u32](Cast[u64](self.cells.Len()))
        ref := image.NodeRef(kind: image.RefKind.Cell, id: id)
        try self.cells.Push(image.CellEntry(
            is_dynamic_shape: false,
            is_string_bytes: true,
            shape_id: string.FormFlat,
            aux8: 0,
            aux16: 0,
            cell_bytes: 0,
            payload_off: off,
            payload_len: Trunc[u32](Cast[u64](bytes.Len())),
        ))
        try self.cell_src.Push(idx)
        try self.node_map.Set(self.a, idx, PackNodeRef(ref))
        return ref
    }
    id := Trunc[u32](Cast[u64](self.cells.Len()))
    ref := image.NodeRef(kind: image.RefKind.Cell, id: id)
    try self.node_map.Set(self.a, idx, PackNodeRef(ref))
    try self.cells.Push(image.CellEntry(
        is_dynamic_shape: false,
        is_string_bytes: false,
        shape_id: 0,
        aux8: 0,
        aux16: 0,
        cell_bytes: 8,
        payload_off: 0,
        payload_len: 0,
    ))
    try self.cell_src.Push(idx)
    try self.work_cells.Push(id)
    return ref
}

CaptureState.EncodeVal(mut self, s: mut string.StrHeap, v: word.Value): SnapshotError!image.EncodedValue {
    vk := ValKindOfWord(v)
    if vk == image.ValKind.Raw {
        return image.RawEncodedValue(v)
    }
    target := try self.InternNode(mut *s, word.RefIndex(v))
    return image.EncodedValue(kind: vk, raw: 0, target: target)
}

CaptureState.InternShape(mut self, s: mut string.StrHeap, sid: u32): SnapshotError!u32 {
    if hit := self.shape_map.Get(sid) {
        return hit
    }
    var chain := List[u32].New(self.a)
    var cur := sid
    for cur != trusted.InvalidShapeId {
        if !self.shape_map.Get(cur).IsNone() {
            break
        }
        try chain.Push(cur)
        r := self.ss.GetShape(cur)
        if !r.IsValid() {
            fail image.InvalidShapeGraph
        }
        cur = r.parent
        if chain.Len() > 65_536 {
            fail image.InvalidShapeGraph
        }
    }
    var k := chain.Len()
    for k > 0 {
        k -= 1
        cur_id := chain.Items()[k]
        rec := self.ss.GetShape(cur_id)
        var parent_canon := image.NoParentShape
        if rec.parent != trusted.InvalidShapeId {
            parent_canon = self.shape_map.Get(rec.parent) else { fail image.InvalidShapeGraph }
        }
        var pk := image.ShapeProtoKind.Raw
        var praw := rec.prototype
        var pref := image.NullNodeRef
        if realm.IsObjectProto(rec.prototype) {
            pk = image.ShapeProtoKind.ObjectCell
            praw = 0
            pref = try self.InternNode(mut *s, word.RefIndex(rec.prototype))
        }
        var kk := image.ShapeKeyKind.Raw
        var kraw := rec.transition_key
        var kref := image.NullNodeRef
        if rec.parent != trusted.InvalidShapeId {
            tk := rec.transition_kind
            if tk == shape.EdgeAddData || tk == shape.EdgeAddAccessor || tk == shape.EdgeAddPrivate {
                kk = image.ShapeKeyKind.NodeRef
                kraw = 0
                kref = try self.InternNode(mut *s, Trunc[u32](rec.transition_key))
            } else if tk == shape.EdgeChangeProto && realm.IsObjectProto(rec.transition_key) {
                kk = image.ShapeKeyKind.NodeRef
                kraw = 0
                kref = try self.InternNode(mut *s, word.RefIndex(rec.transition_key))
            }
        }
        canon_id := Trunc[u32](Cast[u64](self.shapes.Len()))
        try self.shapes.Push(image.ShapeEntry(
            parent: parent_canon,
            instance_type: rec.instance_type,
            flags: rec.flags,
            inline_cap: rec.inline_cap,
            internal_words: rec.internal_words,
            transition_kind: rec.transition_kind,
            transition_attrs: rec.transition_attrs,
            proto_kind: pk,
            key_kind: kk,
            is_agent_local: rec.owner != 0,
            proto_raw: praw,
            proto_ref: pref,
            key_raw: kraw,
            key_ref: kref,
        ))
        try self.shape_map.Set(self.a, cur_id, canon_id)
    }
    return self.shape_map.Get(sid) else { fail image.InvalidShapeGraph }
}

CaptureState.DrainWorklist(mut self, env: mut runtime.Env, app_cap: mut AppCodeCapture): SnapshotError!void {
    layouts := halo.Layouts(shapes: self.ss.Table(), types: self.types)
    var sym_cursor := 0
    var cell_cursor := 0
    for sym_cursor < self.sym_src.Len() || cell_cursor < self.work_cells.Len() {
        for sym_cursor < self.sym_src.Len() {
            src_idx := self.sym_src.Items()[sym_cursor]
            desc := symbol.Description(env.s.Cells(), src_idx)
            enc_desc := try self.EncodeVal(mut *env.s, desc)
            self.symbols.ItemsMut()[sym_cursor].desc = enc_desc
            sym_cursor += 1
        }
        for cell_cursor < self.work_cells.Len() {
            cid := self.work_cells.Items()[cell_cursor]
            cell_cursor += 1
            src_idx := self.cell_src.Items()[Cast[int](cid)]
            hdr := env.s.bt.ReadCell(self.c, src_idx, cage.CellHeaderBytes) else {
                fail image.CorruptPayload
            }
            plan := layouts.Plan(&hdr, src_idx, halo.OldLimit(&*env.s.bt, src_idx)) else {
                fail image.CorruptPayload
            }
            if plan.filler || plan.bytes < 8 || plan.bytes > u64(image.MaxSnapshotCellBytes) {
                fail image.CorruptPayload
            }
            sid := env.s.bt.CellLoadShapeId(self.c, src_idx, plan.bytes)
            aux8 := env.s.bt.CellLoadAux8(self.c, src_idx, plan.bytes)
            aux16 := env.s.bt.CellLoadAux16(self.c, src_idx, plan.bytes)
            is_dyn := sid >= trusted.FirstDynamicShapeId
            var out_sid := sid
            if is_dyn {
                out_sid = try self.InternShape(mut *env.s, sid)
            }
            payload_len := plan.bytes -% 8
            payload_off := Trunc[u32](Cast[u64](self.blob.Len()))
            if payload_len > 0 {
                raw_bytes := env.s.bt.CellBytes(self.c, src_idx, plan.bytes, 8, payload_len) else {
                    fail image.CorruptPayload
                }
                for b in raw_bytes {
                    try self.blob.Push(b)
                }
            }
            // Normalize native function table index to 0-based offset, or capture JS bytecode function
            // into Section 8 `code_bundle` tagged with `FnIndexCodeFlag`.
            if cell.IsFunctionType(plan.instance_type) && payload_len >= 12 {
                fn_idx := env.s.bt.CellLoadRef32(self.c, src_idx, plan.bytes, closure.OffFunctionIndex)
                if fn_idx >= self.native_base && fn_idx < self.native_base +% self.native_count {
                    blob_mut := self.blob.ItemsMut()
                    _ = bits.WriteU32LE(blob_mut, Cast[int](payload_off) + 8, fn_idx -% self.native_base)
                } else {
                    code_ord := try CaptureCodeFn(self, app_cap, env, fn_idx)
                    blob_mut := self.blob.ItemsMut()
                    _ = bits.WriteU32LE(blob_mut, Cast[int](payload_off) + 8, FnIndexCodeFlag | code_ord)
                }
            }
            // `[B-2]`: scrub cluster-local cached MatchArray shape id (`OffFlags >> 32`) and cached regex
            // `CodeTable` code index / metadata (`OffReserved`) on every `InstanceRegExp` cell.
            if plan.instance_type == cell.InstanceRegExp && payload_len >= 32 {
                flags_w := env.s.bt.CellLoadValue(self.c, src_idx, plan.bytes, cage.ObjectHeaderBytes +% 8)
                blob_mut := self.blob.ItemsMut()
                _ = bits.WriteU64LE(blob_mut, Cast[int](payload_off) + 16, flags_w & 0x1FF)
                _ = bits.WriteU64LE(blob_mut, Cast[int](payload_off) + 24, 0)
            }
            var fc := FieldCollector(out: List[CapturedField].New(self.a), failed: false)
            plan.Fields(0, plan.bytes, mut fc)
            if fc.failed {
                fail OutOfMemory
            }
            for fi in 0..fc.out.Len() {
                f := fc.out.Items()[fi]
                if f.is_ref32 {
                    ref_idx := env.s.bt.CellLoadRef32(self.c, src_idx, plan.bytes, u64(f.off))
                    if ref_idx != 0 {
                        target := try self.InternNode(mut *env.s, ref_idx)
                        try self.relocs.Push(image.FieldReloc(
                            cell_id: cid,
                            off: f.off,
                            kind: image.RelocKind.Ref32,
                            val_kind: image.ValKind.Raw,
                            target: target,
                        ))
                        base := Cast[int](payload_off) + Cast[int](f.off -% 8)
                        blob_mut := self.blob.ItemsMut()
                        for z in 0..4 {
                            blob_mut[base + z] = 0
                        }
                    }
                } else {
                    v := env.s.bt.CellLoadValue(self.c, src_idx, plan.bytes, u64(f.off))
                    vk := ValKindOfWord(v)
                    if vk != image.ValKind.Raw {
                        target := try self.InternNode(mut *env.s, word.RefIndex(v))
                        try self.relocs.Push(image.FieldReloc(
                            cell_id: cid,
                            off: f.off,
                            kind: image.RelocKind.Value,
                            val_kind: vk,
                            target: target,
                        ))
                        base := Cast[int](payload_off) + Cast[int](f.off -% 8)
                        blob_mut := self.blob.ItemsMut()
                        for z in 0..8 {
                            blob_mut[base + z] = 0
                        }
                    }
                }
            }
            self.cells.ItemsMut()[Cast[int](cid)] = image.CellEntry(
                is_dynamic_shape: is_dyn,
                is_string_bytes: false,
                shape_id: out_sid,
                aux8: aux8,
                aux16: aux16,
                cell_bytes: Trunc[u32](plan.bytes),
                payload_off: payload_off,
                payload_len: Trunc[u32](payload_len),
            )
        }
    }
}

/// Captures a deterministic, relocatable `"OCTI"` boot snapshot for a realm configured by `opts` (`IMG6`, `O12B`).
export CaptureBootSnapshot(e: mut Engine, a: &Arena, opts: ClusterOptions): SnapshotError![]u8 from a {
    return try CaptureBootSnapshotWithEval(e, a, opts, none)
}

/// Internal test helper: captures a snapshot after optionally evaluating `pre_eval` with live tiering attached.
CaptureBootSnapshotWithEval(e: mut Engine, a: &Arena, opts: ClusterOptions, pre_eval: ?str): SnapshotError![]u8 from a {
    var cl := e.NewCluster(a, opts) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail vm.Unsupported }
        }
    }
    defer cl.Close(mut *e)
    return try cl.CaptureBootSnapshotIn(&*e, a, opts, pre_eval)
}

/// Captures a deterministic, relocatable `"OCTI"` boot snapshot using `self`'s address space and `opts` (`IMG6`, `O12B`).
export Cluster.CaptureBootSnapshot(mut self, e: &Engine, a: &Arena, opts: ClusterOptions): SnapshotError![]u8 from a {
    return try self.CaptureBootSnapshotIn(e, a, opts, none)
}

Cluster.CaptureBootSnapshotIn(mut self, e: &Engine, a: &Arena, opts: ClusterOptions, pre_eval: ?str): SnapshotError![]u8 from a {
    var empty_hf := HostFnTable.New()
    defer empty_hf.Close()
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
    fp := BootSnapshotFingerprint(opts)
    if src := pre_eval {
        var pe := SnapPreEvalCtx(src: src, err: false)
        bytes := if c := &self.cage_val.inner {
            if ts := mut self.trusted_space {
                try CaptureAppInSpace(c, ts, &*e.reservations, mut self.code_table, &self.verify_cap, &self.gc_requests, &empty_hf, cfg, e, a, fp, NoEnterHooks, mut blk, mut pe, RunSnapPreEvalBody)
            } else {
                var local_tbl := vm.ReservationTable.New(a)
                defer local_tbl.Close()
                var local_c := try cage.Cage.Reserve(mut local_tbl, self.c_id, self.c_preset, self.image_region_size)
                defer local_c.Release(mut local_tbl)
                var local_ts := try trusted.TrustedSpace.New(a, mut local_tbl, self.c_id, self.trusted_space_size)
                defer {
                    _ = local_ts.Teardown(mut local_tbl)
                }
                try CaptureAppInSpace(&local_c, mut local_ts, &local_tbl, mut self.code_table, &self.verify_cap, &self.gc_requests, &empty_hf, cfg, e, a, fp, NoEnterHooks, mut blk, mut pe, RunSnapPreEvalBody)
            }
        } else {
            var local_tbl := vm.ReservationTable.New(a)
            defer local_tbl.Close()
            var local_c := try cage.Cage.Reserve(mut local_tbl, self.c_id, self.c_preset, self.image_region_size)
            defer local_c.Release(mut local_tbl)
            var local_ts := try trusted.TrustedSpace.New(a, mut local_tbl, self.c_id, self.trusted_space_size)
            defer {
                _ = local_ts.Teardown(mut local_tbl)
            }
            try CaptureAppInSpace(&local_c, mut local_ts, &local_tbl, mut self.code_table, &self.verify_cap, &self.gc_requests, &empty_hf, cfg, e, a, fp, NoEnterHooks, mut blk, mut pe, RunSnapPreEvalBody)
        }
        if pe.err {
            fail image.CorruptPayload
        }
        return bytes
    }
    var empty := EmptySnapCtx()
    if c := &self.cage_val.inner {
        if ts := mut self.trusted_space {
            return try CaptureAppInSpace(c, ts, &*e.reservations, mut self.code_table, &self.verify_cap, &self.gc_requests, &empty_hf, cfg, e, a, fp, NoEnterHooks, mut blk, mut empty, NoopSnapInit)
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
    return try CaptureAppInSpace(&local_c, mut local_ts, &local_tbl, mut self.code_table, &self.verify_cap, &self.gc_requests, &empty_hf, cfg, e, a, fp, NoEnterHooks, mut blk, mut empty, NoopSnapInit)
}

struct SnapPreEvalCtx {
    src: str
    err: bool
}

RunSnapPreEvalBody(w: mut Inside, ctx: mut SnapPreEvalCtx) {
    res := w.Eval("snap-preeval.js", ctx.src) else {
        ctx.err = true
        return
    }
    if word.IsSentinel(res) {
        ctx.err = true
    }
}

CaptureAppInSpace[C](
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
    fp: u64,
    hooks: EnterHooks,
    blk: mut trusted.AgentBlock,
    ctx: mut C,
    init: InsideBody[C],
): SnapshotError![]u8 from a {
    var scratch := try a.Sub()
    defer scratch.Free()
    secret := SecretOf(some(CanonicalCaptureSeed))
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(ts, tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.NewDefault()
    bt.SetObjUsableSize(c.ObjUsableSize())
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&scratch, c)
    defer chunks.Close()
    var large := halo.LargeAllocator.New(&scratch, InsideAgent, 3)
    defer large.Close()
    var public := halo.PublicBlockAllocator.New(&scratch, 3)
    defer public.Close()
    var views := blk.Split()
    pk := views.AgentPoke()
    agent_cx := views.CxMut()
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = InsideAgent
    agent_cx.stress = 0
    var nursery := halo.Nursery.New(&scratch, InsideAgent)
    defer {
        _ = nursery.Release(c, tbl, mut bt, mut chunks, mut *agent_cx, none)
    }
    var talloc := trusted.AgentTrustedAlloc.New(&pool, AgentTrustedBytes)
    defer {
        _ = talloc.Release()
    }
    var state := try halo.AgentObjectState.New(&talloc, ts_base, secret.k0, 0, mut *agent_cx)
    defer state.Release(mut *agent_cx)
    var bctx := try barrier.BarrierContext.New(&scratch, &pool, mut *agent_cx)
    defer bctx.Release()
    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    var types := try NewInstanceTypes()
    defer types.Release()
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    vs.Own(cfg.c_id, InsideAgent)
    if !runtime.StartAgentLimits(mut *agent_cx, pk, &vs) {
        fail vm.Unsupported
    }
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = cta.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &cta, ShapesMax, ShapesInit, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var agent := try shape.AgentShapes.New(&talloc, &state, InsideAgent)
    defer agent.Release()
    var old := halo.OldAllocator.New(&scratch, InsideAgent, 1)
    defer old.Close()
    var pinned_syms := halo.PinnedSymbolAllocator.New(&scratch, InsideAgent, old.SweepEpoch())
    defer {
        pinned_syms.ReleasePrivate(c, tbl, mut bt, mut chunks, none)
        pinned_syms.Close()
    }
    var sym_reg := try symbol.SymbolRegistry.New(&pool)
    defer sym_reg.Release(&pool)
    var root_scope := stdrt.RootScope.New()
    defer root_scope.Free()
    host_clock := HostClock.New(&scratch, e.Io())
    var cycle := try halo.OldCycle.New(&scratch, &pool, InsideAgent, old.SweepEpoch(), trusted.DefaultMarkWorklistEntries)
    defer cycle.Release()
    cycle.AttachExternalRequests(gc_requests)
    var cluster_stores := try data.Stores.NewClusterFromUsable(c.DataUsableSize(), 4096)
    defer {
        _ = cluster_stores.ReleaseAll(c, tbl)
        cluster_stores.Close()
    }
    var r1 := (try realm.Realm.New(&scratch, &ss, none, FirstRealm, 0, InsideAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)).WithSharedStores(&cluster_stores)
    defer {
        r1.DetachSharedStores()
        _ = cluster_stores.SweepAllAgentNonShared(c, tbl, InsideAgent)
        _ = cluster_stores.AgentEnded(InsideAgent) else {}
        r1.Release()
    }
    r1.SetSharedMemory(cfg.shared_memory)
    r1.SetExperimentalStructs(cfg.experimental_structs)
    r1.SetProposalsMask(RealmProposalsMask(cfg.proposals))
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
    var names := try runtime.InternNames(mut s, &atoms)
    var hash_gen := cell.AgentHashGen.New(&state, InsideAgent, secret)
    wk := try symbol.NewWellKnownSymbols(mut s, &atoms, &hash_gen)
    WireWellKnownNames(mut names, &wk)
    var fns := List[runtime.NativeFn].New(&scratch)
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
    native_count := Trunc[u32](Cast[u64](fns.Len()))
    natives := try runtime.RegisterNatives(mut *code_table, fns.Items())
    var ih := InstallHeap(s: mut s, ss: &ss, atoms: &atoms, names: &names, well_known: &wk, natives: natives, types: &types, subspace: r1.Subspace())
    try install.Install(mut ih, &ss, &types, mut r1)
    var out := List[u8].New(&scratch)
    var ext_alloc_backing := trusted.AgentTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ext_alloc_backing.Release()
    }
    ext_alloc := ext_alloc_backing.AsAlloc()
    var regex_cache := runtime.NewRegexProgramCache(&scratch, &ext_alloc)
    defer regex_cache.Close()
    var jobs := runtime.JobQueue.NewWithRegexCache(&scratch, mut regex_cache)
    jobs.SetDefaultBufferHost(hooks.buffer_host)
    jobs.SetCanBlock(true)
    jobs.SetAgentsModule(cfg.agents_module)
    jobs.SetExperimentalStructs(cfg.experimental_structs)
    jobs.SetProposals(cfg.proposals)
    jobs.SetJsxOptions(cfg.jsx.ToJsxOptions())
    jobs.SetVeloxSchemaLowering(cfg.velox_schema_lowering)
    jobs.SetNativeBase(HostNativeBase())
    RegisterHostJobMeta(mut jobs, natives, host_fns)
    jobs.SetOctAgentsBuilder(some(agents.BuildOctAgentsNamespace))
    jobs.cleanup_fr = some(collections.CleanupFinalizationRegistryJob)
    jobs.json_parse_utf8 = some(json.ParseJsonUtf8)
    var trem := halo.TrustedRemembered.New(&scratch)
    defer trem.Close()
    code := runtime.ScriptCode(cap: verify_cap, store: &cta)
    var sums := try verify.ShapeChecksums.New(ShapesMax, ShapesInit)
    defer sums.Release()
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
            script: some(runtime.HostScript(code: code, a: &scratch)),
            scratch: &scratch,
            jobs: mut jobs,
            trusted_rem: mut trem,
            types: &types,
            after_collect: none,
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
        a: &scratch,
        hv: VerifyView(c: c, types: &types, sums: &sums),
        classes: NativeClassRegistry.New(&scratch),
        ext_buffers: ExternalBufferTable.NewWithHostAndAlloc(&scratch, hooks.buffer_host, &ext_alloc, &ext_alloc_backing),
        replay_hooks: none,
        cluster_replay_hooks: none,
    )
    defer w.Close()
    InstallHost(mut w.env) else err {
        _ = w.env.code.FreeImages(&cta)
        fail err
    }
    if host_fns.Len() > 0 {
        InstallClusterHostBindings(mut w.env, host_fns) else err {
            _ = w.env.code.FreeImages(&cta)
            fail err
        }
    }
    RunWithLiveTier(mut w, pk, cfg.lockdown, cfg.tier_mode, cfg.features, cfg.c_id, secret.k0, cfg.spectre_index_mask, some(&e.reg_host.jit_code), ctx, init)
    w.FinalizeExternalBuffers()
    encoded := EncodeBootHeapSnapshot(a, &scratch, c, mut w.env, &w.classes, &ss, &types, &wk, natives.Index(0), native_count, fp) else err {
        _ = w.env.code.FreeImages(&cta)
        fail err
    }
    _ = w.env.code.FreeImages(&cta)
    return encoded
}

EncodeBootHeapSnapshot(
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

WireWellKnownNames(names: mut runtime.Names, wk: &symbol.WellKnownSymbols) {
    names.to_primitive = wk.Get(symbol.WellKnownId.ToPrimitive)
    names.has_instance = wk.Get(symbol.WellKnownId.HasInstance)
    names.iterator = wk.Get(symbol.WellKnownId.Iterator)
    names.async_iterator = wk.Get(symbol.WellKnownId.AsyncIterator)
    names.to_string_tag = wk.Get(symbol.WellKnownId.ToStringTag)
    names.species = wk.Get(symbol.WellKnownId.Species)
    names.dispose = wk.Get(symbol.WellKnownId.Dispose)
    names.async_dispose = wk.Get(symbol.WellKnownId.AsyncDispose)
    names.is_concat_spreadable = wk.Get(symbol.WellKnownId.IsConcatSpreadable)
    names.match_ = wk.Get(symbol.WellKnownId.Match)
    names.match_all = wk.Get(symbol.WellKnownId.MatchAll)
    names.replace = wk.Get(symbol.WellKnownId.Replace)
    names.search = wk.Get(symbol.WellKnownId.Search)
    names.split = wk.Get(symbol.WellKnownId.Split)
    names.unscopables = wk.Get(symbol.WellKnownId.Unscopables)
}
