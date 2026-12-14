import oct_heap.cage
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.string
import runtime
import stdrt = std.runtime

// Zero-allocation fast path for `JSON.stringify` (ECMA-262 25.5.4): every traversal function takes a shared
// `&FastReadCtx` (never `mut Env`), so no GC collection or script execution can happen during traversal, eliminating
// intermediate `EnumerableKeys` arrays, `GenericGetKeyed` calls, `IndexString` atom interning, `Reserve`/`Release`
// pairs, and repeated HV4 checks (`CellReader.Resize` validates each object cell once). Clean compact plain shapes
// persist across calls on `env.jobs.json_stringify_cache`, keyed by realm, prototype, public shape epoch,
// and prototype cleanliness, with pre-quoted key slices, `slots_identity`, and `total_key_bytes`.

/// Read-only heap/shape/poke view for non-allocating `JSON.stringify` fast traversal, disjoint from `env.jobs` so
/// `env.jobs.json_stringify_cache` can be updated in place with zero allocation/GC capability and zero CS38 risk.
view struct FastReadCtx {
    c: &cage.Cage
    bt: &trusted.BlockTable
    agent_cx: &cx.Cx
    ss: &shape.ShapeSpace
    pk: trusted.AgentPoke
}

/// Returns the read-only `string.Cells` view for this fast context.
FastReadCtx.Cells(&self): string.Cells from self {
    return string.Cells(c: self.c, bt: self.bt)
}

/// Non-allocating CT1.8 native stack room check over `FastReadCtx`.
FastReadCtx.HasStackRoom(&self, reserve: u64): bool {
    limit := self.agent_cx.stack_limit
    if limit == 0 {
        return true
    }
    lo := u64(stdrt.StackBounds().lo)
    floor := (limit -% lo) +% reserve
    return u64(stdrt.StackRemaining()) >= floor
}

/// Non-allocating BI3 termination poll over `FastReadCtx`.
FastReadCtx.TermPending(&self): bool {
    return self.pk.Has(runtime.InterruptTermBit) && self.pk.Pairs(self.agent_cx)
}

/// Result of a fast-path serialization attempt.
enum FastOutcome {
    Ok
    Omitted
    Bail
    Circular
    RangeError
    Term
    Oom
}

/// Pre-checked prototype cleanliness and cached `"toJSON"` atom for one `JSON.stringify` call (re-validated after any
/// slow-path script execution).
struct FastProtos {
    to_json_atom: u32
    to_json_hash: u32
    subspace: u16
    obj_proto_intr: u64
    obj_proto_obj: u64
    arr_proto_intr: u64
    arr_proto_obj: u64
    obj_proto_sid: u32
    arr_proto_sid: u32
    obj_proto_clean: bool
    arr_proto_clean: bool
}

/// Non-allocating fast-path serializer state (borrows `aux` for rare miss scratch and `pcache` for persistent compact
/// clean-shape metadata). Output spills and traversal scratch share one call lifetime.
view struct FastState {
    aux: &Arena
    protos: FastProtos
    pcache: mut runtime.JsonStringifyCache
    use_persist: bool
    local_init: bool
    local_meta: List[runtime.JsonCleanShapeMeta]
    local_bytes: List[u8]
    local_offs: List[u32]
    local_slots: List[u16]
    cycle_inline: [64]u32
    cycle_spill: List[u32]
    cycle_len: int
    gap: [40]u8
    gap_len: int
    gap_ascii: bool
    has_gap: bool
    depth: u64
    members: u64
    next_poll: u64
    last_clean_sid: u32
    last_clean_meta: ?runtime.JsonCleanShapeMeta
}

/// Initializes a `FastState` with zero eager `aux` allocations: compact (`!has_gap`) calls reuse `pcache` directly,
/// while pretty-printed (`has_gap`) calls lazily allocate scratch tables in `aux` only on first object miss.
NewFastState(
    aux: &Arena,
    protos: FastProtos,
    pcache: mut runtime.JsonStringifyCache,
    use_persist: bool,
    depth: u64,
    members: u64,
): FastState from aux, pcache {
    return FastState(
        aux: aux,
        protos: protos,
        pcache: pcache,
        use_persist: use_persist,
        local_init: false,
        local_meta: List[runtime.JsonCleanShapeMeta].New(aux),
        local_bytes: List[u8].New(aux),
        local_offs: List[u32].New(aux),
        local_slots: List[u16].New(aux),
        cycle_inline: [0; 64],
        cycle_spill: List[u32].New(aux),
        cycle_len: 0,
        gap: [0; 40],
        gap_len: 0,
        gap_ascii: true,
        has_gap: false,
        depth: depth,
        members: members,
        next_poll: members +% 4096,
        last_clean_sid: 0,
        last_clean_meta: none,
    )
}

/// Non-allocating CT1.8 native stack room check taking `&runtime.Env` (same formula as `runtime.CheckStack`).
HasStackRoom(env: &runtime.Env, reserve: u64): bool {
    limit := env.s.agent_cx.stack_limit
    if limit == 0 {
        return true
    }
    lo := u64(stdrt.StackBounds().lo)
    floor := (limit -% lo) +% reserve
    return u64(stdrt.StackRemaining()) >= floor
}

/// True when `rec` is a `JSON.rawJSON` object's shape (matches `revive.mk`'s `IsRawJson`).
IsRawJsonShape(rec: &trusted.ShapeRecord): bool {
    return rec.instance_type == cell.InstanceOrdinary && rec.inline_cap == RawInlineCap && rec.prototype == realm.ProtoNull && rec.prop_count == 1 && (rec.flags & shape.ShapeFlagFrozen) != 0
}

/// Non-allocating check that object `obj` holds zero own elements in a lattice store.
ObjElementFree(env: &runtime.Env, oh: &trusted.CellReader): bool {
    c := env.s.c
    bt := &*env.s.bt
    kind := oh.U8(cage.OffAux8) & cage.KindMask
    if !elements.IsLatticeKind(kind) {
        return false
    }
    el := oh.U32(cage.OffElements)
    if el == 0 {
        return true
    }
    sh := bt.ReadCell(c, el, elements.StoreHeaderBytes) else {
        return false
    }
    return sh.U32(elements.OffStoreLength) == 0
}

/// Checks whether `%Object.prototype%` and `%Array.prototype%` of the current realm are unmodified for JSON
/// serialization (no `"toJSON"`, no inherited elements, unmodified prototype chain).
CheckProtosClean(env: &runtime.Env): FastProtos {
    to_json_atom := env.names.to_json
    c := env.s.c
    bt := &*env.s.bt
    cl := env.s.Cells()
    to_json_hash := cl.HashField(to_json_atom)
    subspace := env.realm.Subspace()
    obj_proto_intr := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
    arr_proto_intr := realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto)
    var fp := FastProtos(
        to_json_atom: to_json_atom,
        to_json_hash: to_json_hash,
        subspace: subspace,
        obj_proto_intr: obj_proto_intr,
        obj_proto_obj: 0,
        arr_proto_intr: arr_proto_intr,
        arr_proto_obj: 0,
        obj_proto_sid: 0,
        arr_proto_sid: 0,
        obj_proto_clean: false,
        arr_proto_clean: false,
    )
    obj_proto := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    if !word.IsObject(obj_proto) {
        return fp
    }
    op_idx := word.RefIndex(obj_proto)
    fp.obj_proto_obj = realm.EncodeObjectProto(op_idx)
    oh := bt.ReadCell(c, op_idx, cage.ObjectHeaderBytes) else {
        return fp
    }
    op_sid := oh.U32(0)
    // Indexed properties may change without a named-property transition.
    // Validate their absence on the live cells even on a cache hit.
    pcache := &env.jobs.json_stringify_cache
    clean := pcache.initialized && op_sid != 0 && pcache.object_proto_sid == op_sid &&
        pcache.realm_id == env.realm.Id() && pcache.subspace == subspace &&
        pcache.obj_proto_obj == fp.obj_proto_obj && pcache.pub_shape_epoch == env.cycle.PublicShapeEpoch()
    if !clean {
        op_rec := env.ss.GetShape(op_sid)
        if op_rec.instance_type != cell.InstanceOrdinary || op_rec.prototype != realm.ProtoNull {
            return fp
        }
        if (op_rec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagDictionary)) != 0 {
            return fp
        }
        if env.ss.LookupPropertyIn(op_sid, &op_rec, to_json_atom, to_json_hash).IsSome() {
            return fp
        }
    }
    fp.obj_proto_clean = true
    fp.obj_proto_sid = op_sid
    if !ObjElementFree(env, &oh) {
        return fp
    }
    arr_proto := env.realm.GetIntrinsic(realm.IntrinsicId.ArrayProto)
    if !word.IsObject(arr_proto) {
        return fp
    }
    ap_idx := word.RefIndex(arr_proto)
    fp.arr_proto_obj = realm.EncodeObjectProto(ap_idx)
    ah := bt.ReadCell(c, ap_idx, cage.ObjectHeaderBytes) else {
        return fp
    }
    ap_sid := ah.U32(0)
    if !clean || ap_sid == 0 || pcache.array_proto_sid != ap_sid {
        ap_rec := env.ss.GetShape(ap_sid)
        if ap_rec.instance_type != cell.InstanceArray || ap_rec.realm_subspace != subspace {
            return fp
        }
        if ap_rec.prototype != obj_proto_intr && ap_rec.prototype != fp.obj_proto_obj {
            return fp
        }
        if (ap_rec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagDictionary)) != 0 {
            return fp
        }
        if env.ss.LookupPropertyIn(ap_sid, &ap_rec, to_json_atom, to_json_hash).IsSome() {
            return fp
        }
    }
    if !ObjElementFree(env, &ah) {
        return fp
    }
    fp.arr_proto_clean = true
    fp.arr_proto_sid = ap_sid
    return fp
}

// Record the pair immediately after Prepare has checked the realm and epoch.
// Nested serialization can run user code, so it never installs this pair.
FastProtos.Remember(&self, cache: mut runtime.JsonStringifyCache) {
    if self.arr_proto_clean {
        cache.object_proto_sid = self.obj_proto_sid
        cache.array_proto_sid = self.arr_proto_sid
    }
}

/// Copies the gap JS string (at most 10 UTF-16 code units, <= 40 WTF-8 bytes) into `self.gap` for fast-path indentation.
FastState.LoadGap(mut self, cl: string.Cells, gap_w: word.Value): bool {
    if gap_w == word.Undefined {
        self.has_gap = false
        self.gap_len = 0
        self.gap_ascii = true
        return true
    }
    idx := Trunc[u32](gap_w)
    res := cl.Resolve(idx)
    self.gap_ascii = (cl.Flags(res.idx) & string.FlagAscii) != 0
    var n := 0
    if span := cl.SpanIn(res) {
        if span.len > 40 {
            return false
        }
        raw := cl.SpanBytes(span) else {
            return false
        }
        for i in 0..raw.Len() {
            self.gap[i] = raw[i]
        }
        n = raw.Len()
    } else {
        var leaves := string.NewLeaves(res.idx)
        for {
            span := leaves.Next(cl) else {
                break
            }
            if n + Cast[int](span.len) > 40 {
                return false
            }
            raw := cl.SpanBytes(span) else {
                return false
            }
            for i in 0..raw.Len() {
                self.gap[n + i] = raw[i]
            }
            n += raw.Len()
        }
    }
    self.gap_len = n
    self.has_gap = n > 0
    if self.has_gap {
        self.use_persist = false
    }
    return true
}

/// Non-allocating check that object `v` is a plain object or plain array with no `toJSON` (and not a wrapper/callable),
/// allowing the slow path's `SerializeArray` to skip `IndexKeyString` and `Resolve` when `!s.replacer`.
FastHasNoToJson(env: &runtime.Env, fp: &FastProtos, v: word.Value): bool {
    hi := Trunc[u32](v >> 32)
    if hi != word.HiObject {
        return hi != word.HiBigInt
    }
    c := env.s.c
    bt := &*env.s.bt
    obj := Trunc[u32](v)
    sid := bt.CellLoadShapeId(c, obj, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    if (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagCallable)) != 0 {
        return false
    }
    if rec.instance_type == cell.InstanceOrdinary {
        if rec.prototype != realm.ProtoNull {
            if !fp.obj_proto_clean || rec.realm_subspace != fp.subspace || (rec.prototype != fp.obj_proto_intr && rec.prototype != fp.obj_proto_obj) {
                return false
            }
        }
        return rec.prop_count == 0 || env.ss.LookupPropertyIn(sid, &rec, fp.to_json_atom, fp.to_json_hash).IsNone()
    }
    if rec.instance_type == cell.InstanceArray {
        if !fp.arr_proto_clean || rec.realm_subspace != fp.subspace || (rec.prototype != fp.arr_proto_intr && rec.prototype != fp.arr_proto_obj) {
            return false
        }
        return rec.prop_count == 0 || env.ss.LookupPropertyIn(sid, &rec, fp.to_json_atom, fp.to_json_hash).IsNone()
    }
    return false
}

/// Decodes array length word from `OffArrayLength` (same logic as `elements.ArrayLength`, non-allocating).
ReadArrayLenWord(w: word.Value): u32 {
    if Trunc[u32](w >> 32) == word.HiInt32 {
        return Trunc[u32](w)
    }
    d := f64.FromBits(w)
    return if d >= 0.0 && d <= 4294967295.0 { Trunc[u32](Cast[u64](d)) } else { 0 }
}

/// Reads slot `s` from an already-validated lattice store `CellReader` `sr` with zero extra HV4 checks; none for a hole.
ReadLatticeSlotFast(sr: &trusted.CellReader, kind: u8, cap: u32, s: u32): ?word.Value {
    c := elements.CellOf(kind)
    off := elements.StoreHeaderBytes +% elements.SlotWidth(c) *% u64(s)
    if c == elements.CellRef32 {
        raw := sr.U32(off)
        return if raw == 0 { none } else { some((u64(word.TagObject) << 48) | u64(raw)) }
    }
    if c == elements.CellAny {
        w := sr.Value(off)
        return if w == word.Hole { none } else { some(w) }
    }
    if c == elements.CellDouble {
        w := sr.Value(off)
        return if w == elements.HoleNaN { none } else { some(w) }
    }
    raw := sr.U32(off)
    if kind == elements.KindHoleyInt32 {
        bm_off := elements.StoreHeaderBytes +% 4 *% u64(cap) +% 4 *% u64(s >> 5)
        bm := sr.U32(bm_off)
        if (bm & (u32(1) << (s & 31))) == 0 {
            return none
        }
    }
    return some((u64(word.TagInt32) << 48) | u64(raw))
}

/// Pushes `obj` onto the inline-first fast cycle stack (zero function calls for depth < 64).
FastState.PushCycle(mut self, obj: u32): OutOfMemory!void {
    if self.cycle_len < 64 {
        self.cycle_inline[self.cycle_len] = obj
    } else {
        try self.cycle_spill.Push(obj)
    }
    self.cycle_len += 1
}

/// Pops the top object off the fast cycle stack.
FastState.PopCycle(mut self) {
    self.cycle_len -= 1
    if self.cycle_len >= 64 {
        _ = self.cycle_spill.Pop()
    }
}

/// True when `obj` is already on the fast cycle stack.
FastState.OnCycle(&self, obj: u32): bool {
    n := self.cycle_len
    if n == 0 {
        return false
    }
    lim := if n < 64 { n } else { 64 }
    for i in 0..lim {
        if self.cycle_inline[i] == obj {
            return true
        }
    }
    if n > 64 {
        for x in self.cycle_spill.Items() {
            if x == obj {
                return true
            }
        }
    }
    return false
}

/// Looks up `sid` in the 1-entry MRU cache first, then the active 2-way `JsonCleanShapeMeta` table.
FastState.LookupCleanMeta(mut self, sid: u32): ?runtime.JsonCleanShapeMeta {
    if self.last_clean_sid == sid {
        if m := self.last_clean_meta {
            return some(m)
        }
    }
    way := self.FindCleanShape(sid)
    if way < 0 {
        return none
    }
    meta := self.CleanMetaAt(way)
    self.last_clean_sid = sid
    self.last_clean_meta = some(meta)
    return some(meta)
}

/// Looks up `sid` in the active 2-way `JsonCleanShapeMeta` table, verifying prototype cleanliness on persistent hits.
FastState.FindCleanShape(&self, sid: u32): int {
    b := Cast[int](((sid ^ (sid >> 6)) & runtime.JsonCleanShapeBucketMask) << 1)
    if self.use_persist {
        cm := self.pcache.clean_meta.Items()
        m0 := cm[b]
        if m0.shape_id == sid && (m0.proto_is_null || self.protos.obj_proto_clean) {
            return b
        }
        m1 := cm[b + 1]
        if m1.shape_id == sid && (m1.proto_is_null || self.protos.obj_proto_clean) {
            return b + 1
        }
        return -1
    }
    if !self.local_init {
        return -1
    }
    cm := self.local_meta.Items()
    if cm[b].shape_id == sid {
        return b
    }
    if cm[b + 1].shape_id == sid {
        return b + 1
    }
    return -1
}

/// Reads the `JsonCleanShapeMeta` entry at bucket index `way` from the active cache.
FastState.CleanMetaAt(&self, way: int): runtime.JsonCleanShapeMeta {
    return if self.use_persist {
        self.pcache.clean_meta.Items()[way]
    } else {
        self.local_meta.Items()[way]
    }
}

/// Reads key byte offset `idx` from the active clean-shape offset pool.
FastState.CleanOffAt(&self, idx: int): u32 {
    return if self.use_persist {
        self.pcache.clean_offs.Items()[idx]
    } else {
        self.local_offs.Items()[idx]
    }
}

/// Reads property slot index `idx` from the active clean-shape slot pool.
FastState.CleanSlotAt(&self, idx: int): u16 {
    return if self.use_persist {
        self.pcache.clean_slots.Items()[idx]
    } else {
        self.local_slots.Items()[idx]
    }
}

/// Borrows pre-quoted key byte slice `[lo..hi]` from the active clean-shape byte pool.
FastState.CleanBytesSlice(&self, lo: int, hi: int): []u8 from self {
    return if self.use_persist {
        self.pcache.clean_bytes.Items()[lo..hi]
    } else {
        self.local_bytes.Items()[lo..hi]
    }
}

/// Caches a verified `all_clean` shape `sid` with pre-quoted key bytes, `slots_identity`, and `total_key_bytes`
/// into either `self.pcache` (compact `!has_gap`) or `self.local_*` (`has_gap`); returns entry index or `-1`.
FastState.CacheCleanShape(mut self, rc: &FastReadCtx, sid: u32, rec: &trusted.ShapeRecord): OutOfMemory!int {
    int_words := u32(rec.internal_words)
    inline_cap := u32(rec.inline_cap)
    obj_size := cell.ObjectCellSize(int_words, inline_cap)
    base_off := cell.InlineSlotOffset(int_words, 0)
    cur_bytes := if self.use_persist { self.pcache.clean_bytes.Len() } else { self.local_bytes.Len() }
    if obj_size > 65535 || base_off > 65535 || cur_bytes >= runtime.JsonMaxCleanKeyBytes {
        return -1
    }
    n := Cast[int](rec.prop_count)
    // Format keys once into a tiny scratch `JsonBuf` on cache miss (only once per shape in the agent's lifetime).
    var kb := try NewJsonBuf(self.aux, n * 16 + 32)
    rel_offs := try self.aux.Slice[u32](n + 1)
    slots_tmp := try self.aux.Slice[u16](if n > 0 { n } else { 1 })
    cl := rc.Cells()
    var slots_identity := true
    for i in 0..n {
        d := rec.descriptors.At(Trunc[u32](Cast[u64](i)))
        key := shape.DescriptorKey(d)
        slot := shape.DescriptorSlot(d)
        if slot != Trunc[u32](Cast[u64](i)) {
            slots_identity = false
        }
        rel_offs[i] = Trunc[u32](Cast[u64](kb.len))
        if !self.has_gap {
            try kb.PushByte(0x2C)
        }
        try QuoteKeyColon(mut kb, cl, key, self.has_gap)
        slots_tmp[i] = Trunc[u16](slot)
    }
    rel_offs[n] = Trunc[u32](Cast[u64](kb.len))
    if cur_bytes + kb.len > runtime.JsonMaxCleanKeyBytes {
        return -1
    }
    total_key_bytes := Trunc[u32](Cast[u64](kb.len))
    key_ascii := kb.ascii
    proto_is_null := rec.prototype == realm.ProtoNull
    b := Cast[int](((sid ^ (sid >> 6)) & runtime.JsonCleanShapeBucketMask) << 1)
    if self.use_persist {
        bytes_base := Trunc[u32](Cast[u64](self.pcache.clean_bytes.Len()))
        offs_base := self.pcache.clean_offs.Len()
        slots_base := self.pcache.clean_slots.Len()
        self.pcache.clean_bytes.Extend(kb.Slice()) else {
            return -1
        }
        for i in 0..n + 1 {
            self.pcache.clean_offs.Push(bytes_base +% rel_offs[i]) else {
                self.pcache.clean_bytes.Truncate(Cast[int](bytes_base))
                self.pcache.clean_offs.Truncate(offs_base)
                return -1
            }
        }
        for i in 0..n {
            self.pcache.clean_slots.Push(slots_tmp[i]) else {
                self.pcache.clean_bytes.Truncate(Cast[int](bytes_base))
                self.pcache.clean_offs.Truncate(offs_base)
                self.pcache.clean_slots.Truncate(slots_base)
                return -1
            }
        }
        cm := self.pcache.clean_meta.ItemsMut()
        way := if cm[b].shape_id == 0 { b } else if cm[b + 1].shape_id == 0 { b + 1 } else { b }
        cm[way] = runtime.JsonCleanShapeMeta(
            shape_id: sid,
            prop_count: rec.prop_count,
            inline_cap: u16(rec.inline_cap),
            base_off: Trunc[u16](base_off),
            obj_size: Trunc[u16](obj_size),
            offs_base: Trunc[u32](Cast[u64](offs_base)),
            slots_base: Trunc[u32](Cast[u64](slots_base)),
            total_key_bytes: total_key_bytes,
            key_ascii: key_ascii,
            slots_identity: slots_identity,
            proto_is_null: proto_is_null,
        )
        return way
    }
    if !self.local_init {
        self.local_meta.Resize(runtime.JsonCleanShapeCacheSize, runtime.EmptyCleanShapeMeta) else {
            return -1
        }
        self.local_init = true
    }
    bytes_base := Trunc[u32](Cast[u64](self.local_bytes.Len()))
    offs_base := self.local_offs.Len()
    slots_base := self.local_slots.Len()
    self.local_bytes.Extend(kb.Slice()) else {
        return -1
    }
    for i in 0..n + 1 {
        self.local_offs.Push(bytes_base +% rel_offs[i]) else {
            self.local_bytes.Truncate(Cast[int](bytes_base))
            self.local_offs.Truncate(offs_base)
            return -1
        }
    }
    for i in 0..n {
        self.local_slots.Push(slots_tmp[i]) else {
            self.local_bytes.Truncate(Cast[int](bytes_base))
            self.local_offs.Truncate(offs_base)
            self.local_slots.Truncate(slots_base)
            return -1
        }
    }
    cm := self.local_meta.ItemsMut()
    way := if cm[b].shape_id == 0 { b } else if cm[b + 1].shape_id == 0 { b + 1 } else { b }
    cm[way] = runtime.JsonCleanShapeMeta(
        shape_id: sid,
        prop_count: rec.prop_count,
        inline_cap: u16(rec.inline_cap),
        base_off: Trunc[u16](base_off),
        obj_size: Trunc[u16](obj_size),
        offs_base: Trunc[u32](Cast[u64](offs_base)),
        slots_base: Trunc[u32](Cast[u64](slots_base)),
        total_key_bytes: total_key_bytes,
        key_ascii: key_ascii,
        slots_identity: slots_identity,
        proto_is_null: proto_is_null,
    )
    return way
}

/// Writes `"\n"` and `depth` copies of `s.gap[0..s.gap_len]` into `out`.
FastIndent(out: mut JsonBuf, s: &FastState, depth: u64): OutOfMemory!void {
    try out.PushByte(0x0A)
    if depth == 0 {
        return
    }
    g := s.gap[0..s.gap_len]
    if s.gap_ascii {
        for _ in 0..depth {
            try out.AppendAsciiBytes(g)
        }
        return
    }
    out.ascii = false
    for _ in 0..depth {
        try out.AppendWtf8(g)
    }
}

/// Writes `,` (when `!first`) and indentation (when `s.has_gap`).
FastSep(out: mut JsonBuf, s: &FastState, first: bool): OutOfMemory!void {
    if !first {
        try out.PushByte(0x2C)
    }
    if s.has_gap {
        try FastIndent(out, s, s.depth)
    }
}

/// Writes a closing bracket `}` or `]` with stepback indentation when `any && s.has_gap`.
FastClose(out: mut JsonBuf, s: &FastState, any: bool, bracket: u8): OutOfMemory!void {
    if any && s.has_gap {
        try FastIndent(out, s, s.depth -% 1)
    }
    try out.PushByte(bracket)
}
