// Why: Isolate fast-path JSON.stringify buffer management, cycle detection, and fallback state from the traversal logic.
// What: State structs and byte-buffer append helpers for fast JSON serialization.
// How: Tracks visited object indices in a small inline stack before spilling and preserves exact formatting options.

import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.string
import runtime
import stdrt = std.runtime

// Zero-allocation fast path for `JSON.stringify` (ECMA-262 25.5.4): every function here takes a shared `&runtime.Env`
// (never `mut`), so no GC collection or script execution can happen during traversal, eliminating all intermediate
// `EnumerableKeys` arrays, `GenericGetKeyed` calls, `IndexString` atom interning, `Reserve`/`Release` pairs, and
// repeated HV4 checks (`CellReader.Resize` validates each object cell once). Clean plain shapes are cached in a
// 256-entry 2-way `CleanShapeMeta` table with pre-quoted key byte slices in `aux_sc`, so repeated objects skip
// `GetShape`, descriptor walks, and key quoting completely. Any exotic/proxy/getter/callable/wrapper/BigInt/`toJSON`/
// dictionary value bails cleanly to the full specification path in `stringify.mk`.

/// 2-way set-associative cache capacity (128 buckets x 2 ways) for verified plain, `toJSON`-free, all-enumerable shapes.
const CleanShapeCacheSize: int = 256
const CleanShapeBucketMask: u32 = 127

/// Cap on pre-rendered key bytes cached per `JSON.stringify` call (avoids memory blowup on unique-shape workloads).
const MaxCleanKeyBytes: int = 65536

/// Compact shape-id cache size inside `FastProtos` (shared with slow-path `FastHasNoToJson`).
const ProtoCleanShapeSize: int = 64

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
    obj_proto_clean: bool
    arr_proto_clean: bool
    clean_shapes: [ProtoCleanShapeSize]u32
}

/// Cached metadata for one verified plain, `toJSON`-free, all-enumerable-data-property shape with pre-quoted keys.
/// Key `i` spans `clean_bytes.buf[clean_offs[offs_base + i]..clean_offs[offs_base + i + 1]]`: `,"<key>":` when
/// `!has_gap` (skip byte 0 for first member) or `"<key>": ` when `has_gap`.
struct CleanShapeMeta {
    shape_id: u32
    prop_count: u16
    inline_cap: u16
    base_off: u16
    obj_size: u16
    offs_base: u32
    slots_base: u32
    key_ascii: bool
}

/// Non-allocating fast-path serializer state over `&runtime.Env` (borrows ONLY `aux`; `out: mut JsonBuf` is passed
/// separately so `out_sc` and `aux_sc` lifetimes remain strictly disjoint).
view struct FastState {
    aux: &Arena
    protos: FastProtos
    clean_meta: mut []CleanShapeMeta
    clean_bytes: JsonBuf
    clean_offs: mut []u32
    clean_offs_len: int
    clean_slots: mut []u16
    clean_slots_len: int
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
}

/// Initializes a `FastState` backed by `aux` with a 256-entry 2-way pre-quoted `CleanShapeMeta` cache.
NewFastState(aux: &Arena, protos: FastProtos, depth: u64, members: u64): OutOfMemory!FastState from aux {
    cm := try aux.Slice[CleanShapeMeta](CleanShapeCacheSize)
    for i in 0..CleanShapeCacheSize {
        cm[i] = CleanShapeMeta(
            shape_id: 0,
            prop_count: 0,
            inline_cap: 0,
            base_off: 0,
            obj_size: 0,
            offs_base: 0,
            slots_base: 0,
            key_ascii: true,
        )
    }
    cb := try NewJsonBuf(aux, 256)
    co := try aux.Slice[u32](64)
    cs := try aux.Slice[u16](64)
    return FastState(
        aux: aux,
        protos: protos,
        clean_meta: cm,
        clean_bytes: cb,
        clean_offs: co,
        clean_offs_len: 0,
        clean_slots: cs,
        clean_slots_len: 0,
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
ObjElementFree(env: &runtime.Env, obj: u32): bool {
    c := env.s.c
    bt := &*env.s.bt
    oh := bt.ReadCell(c, obj, cage.ObjectHeaderBytes) else {
        return false
    }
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
CheckProtosClean(env: &runtime.Env, to_json_atom: u32): FastProtos {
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
        obj_proto_clean: false,
        arr_proto_clean: false,
        clean_shapes: [0; ProtoCleanShapeSize],
    )
    obj_proto := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    if !word.IsObject(obj_proto) {
        return fp
    }
    op_idx := word.RefIndex(obj_proto)
    fp.obj_proto_obj = realm.EncodeObjectProto(op_idx)
    op_sid := bt.CellLoadShapeId(c, op_idx, cage.ObjectHeaderBytes)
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
    fp.obj_proto_clean = true
    if !ObjElementFree(env, op_idx) {
        return fp
    }
    arr_proto := env.realm.GetIntrinsic(realm.IntrinsicId.ArrayProto)
    if !word.IsObject(arr_proto) {
        return fp
    }
    ap_idx := word.RefIndex(arr_proto)
    fp.arr_proto_obj = realm.EncodeObjectProto(ap_idx)
    ap_sid := bt.CellLoadShapeId(c, ap_idx, cage.ObjectHeaderBytes)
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
    if !ObjElementFree(env, ap_idx) {
        return fp
    }
    fp.arr_proto_clean = true
    return fp
}

/// Copies the gap JS string (at most 10 UTF-16 code units, <= 40 WTF-8 bytes) into `self.gap` for fast-path indentation.
FastState.LoadGap(mut self, env: &runtime.Env, gap_w: word.Value): bool {
    if gap_w == word.Undefined {
        self.has_gap = false
        self.gap_len = 0
        self.gap_ascii = true
        return true
    }
    cl := env.s.Cells()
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
    slot := (sid ^ (sid >> 6)) & 63
    if fp.clean_shapes[slot] == sid {
        return true
    }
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

/// Looks up `sid` in the 2-way `clean_meta` table, returning its index or `-1`.
FastState.FindCleanShape(&self, sid: u32): int {
    b := Cast[int](((sid ^ (sid >> 6)) & CleanShapeBucketMask) << 1)
    if self.clean_meta[b].shape_id == sid {
        return b
    }
    if self.clean_meta[b + 1].shape_id == sid {
        return b + 1
    }
    return -1
}

/// Grows `self.clean_offs` to hold at least `need` more `u32` entries.
FastState.EnsureCleanOffs(mut self, need: int): OutOfMemory!void {
    if need <= self.clean_offs.Len() - self.clean_offs_len {
        return
    }
    var next := self.clean_offs.Len() * 2
    if next < self.clean_offs_len + need {
        next = self.clean_offs_len + need
    }
    nb := try self.aux.Slice[u32](next)
    if self.clean_offs_len > 0 {
        (mut nb[0..self.clean_offs_len]).CopyFrom(self.clean_offs[0..self.clean_offs_len])
    }
    self.clean_offs = nb
}

/// Grows `self.clean_slots` to hold at least `need` more `u16` entries.
FastState.EnsureCleanSlots(mut self, need: int): OutOfMemory!void {
    if need <= self.clean_slots.Len() - self.clean_slots_len {
        return
    }
    var next := self.clean_slots.Len() * 2
    if next < self.clean_slots_len + need {
        next = self.clean_slots_len + need
    }
    nb := try self.aux.Slice[u16](next)
    if self.clean_slots_len > 0 {
        (mut nb[0..self.clean_slots_len]).CopyFrom(self.clean_slots[0..self.clean_slots_len])
    }
    self.clean_slots = nb
}

/// Caches a verified `all_clean` shape `sid` with pre-quoted key bytes into `self.clean_meta`; returns its entry index
/// or `-1` if the pre-quoted byte cap is reached.
FastState.CacheCleanShape(mut self, env: &runtime.Env, sid: u32, rec: &trusted.ShapeRecord): OutOfMemory!int {
    int_words := u32(rec.internal_words)
    inline_cap := u32(rec.inline_cap)
    obj_size := cell.ObjectCellSize(int_words, inline_cap)
    base_off := cell.InlineSlotOffset(int_words, 0)
    if obj_size > 65535 || base_off > 65535 || self.clean_bytes.len >= MaxCleanKeyBytes {
        return -1
    }
    n := Cast[int](rec.prop_count)
    try self.EnsureCleanOffs(n + 1)
    try self.EnsureCleanSlots(n)
    offs_base := self.clean_offs_len
    slots_base := self.clean_slots_len
    bytes_before := self.clean_bytes.len
    self.clean_bytes.ascii = true
    cl := env.s.Cells()
    for i in 0..n {
        d := rec.descriptors.At(Trunc[u32](Cast[u64](i)))
        key := shape.DescriptorKey(d)
        slot := shape.DescriptorSlot(d)
        self.clean_offs[offs_base + i] = Trunc[u32](Cast[u64](self.clean_bytes.len))
        if !self.has_gap {
            try self.clean_bytes.PushByte(0x2C)
        }
        try QuoteKeyColon(mut self.clean_bytes, cl, key, self.has_gap)
        self.clean_slots[slots_base + i] = Trunc[u16](slot)
    }
    self.clean_offs[offs_base + n] = Trunc[u32](Cast[u64](self.clean_bytes.len))
    key_ascii := self.clean_bytes.ascii
    if self.clean_bytes.len > MaxCleanKeyBytes {
        self.clean_bytes.Truncate(bytes_before)
        return -1
    }
    self.clean_offs_len = offs_base + n + 1
    self.clean_slots_len = slots_base + n
    b := Cast[int](((sid ^ (sid >> 6)) & CleanShapeBucketMask) << 1)
    way := if self.clean_meta[b].shape_id == 0 { b } else if self.clean_meta[b + 1].shape_id == 0 { b + 1 } else { b }
    self.clean_meta[way] = CleanShapeMeta(
        shape_id: sid,
        prop_count: rec.prop_count,
        inline_cap: u16(rec.inline_cap),
        base_off: Trunc[u16](base_off),
        obj_size: Trunc[u16](obj_size),
        offs_base: Trunc[u32](Cast[u64](offs_base)),
        slots_base: Trunc[u32](Cast[u64](slots_base)),
        key_ascii: key_ascii,
    )
    self.protos.clean_shapes[(sid ^ (sid >> 6)) & 63] = sid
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
