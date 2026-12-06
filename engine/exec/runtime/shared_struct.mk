// Why: SharedStruct and SharedArray types let concurrent agents share fixed-layout
// objects and primitive fields safely across agent heaps.
// What: SharedSlotTarget, IsSharedStructOrArray, SharedStructShapeOfCtor,
// CreateSharedStruct*, NewSharedStructIn, PublishSharedFieldValue, ResolveSharedSlotKey,
// SharedReadByTarget, SharedGetNamed, SharedSetNamed, SharedGetKeyed, SharedSetKeyed.
// How: interns cluster shapes from StructBlueprint payloads, publishes primitives/shared
// refs atomically, and enforces strict TypeErrors on invalid writes.

import oct_base.bits
import oct_front.lumen
import oct_heap.cage
import oct_heap.halo
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_object.value
import std.atomic

/// Magic tag stored in capture 0 of a SharedStruct constructor function cell.
const SharedStructCtorTag: i32 = 0x5348_5354

/// Offset of a constant entry's blob offset/length pair in `ConstPool` (`lumen/image.mk`).
const StructConstBlobAt: int = 20

/// Temps slot holding the target shared struct/array object across property-key conversion and value publication.
const SlotSharedObj: u64 = 0

/// Temps slot holding the value argument across publication.
const SlotSharedVal: u64 = 1

/// Shared target layout resolved from a `SharedStruct` or `SharedArray`.
export struct SharedSlotTarget {
    /// True when the receiver is `InstanceSharedArray`, false for `InstanceSharedStruct`.
    export is_array: bool
    /// True when the named property or element index exists (`SharedStruct` declared field or `0 <= idx < length`).
    export found: bool
    /// True when the property is `SharedArray.length` (read-only).
    export is_length: bool
    /// Shared struct field slot index or shared array element index.
    export slot_or_index: u32
    /// Cached array length for `SharedArray`.
    export array_len: u32
}

const NotSharedTarget: SharedSlotTarget = SharedSlotTarget(
    is_array: false,
    found: false,
    is_length: false,
    slot_or_index: 0,
    array_len: 0,
)

/// Returns true when `idx` is an object cell whose instance type is `InstanceSharedStruct` or `InstanceSharedArray`.
IsSharedStructOrArrayObj(env: &Env, idx: u32): bool {
    if u64(idx) < (cage.NullRegionSize >> 3) {
        return false
    }
    if (idx >> 12) >= env.s.bt.CommittedLen() {
        return false
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        return false
    }
    it := env.ss.GetShape(sid).instance_type
    return it == exotic.InstanceSharedStruct || it == exotic.InstanceSharedArray
}

/// Returns true when `v` is a `SharedStruct` or `SharedArray` object (`EX10`, `04 5`).
export IsSharedStructOrArray(env: &Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    return IsSharedStructOrArrayObj(env, word.RefIndex(v))
}

/// Returns the cluster-interned `shape_id` of SharedStruct constructor `ctor`, or `none` if `ctor` is not one.
export SharedStructShapeOfCtor(env: &Env, ctor: word.Value): ?u32 {
    if !word.IsObject(ctor) {
        return none
    }
    idx := word.RefIndex(ctor)
    if u64(idx) < (cage.NullRegionSize >> 3) || (idx >> 12) >= env.s.bt.CommittedLen() {
        return none
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        return none
    }
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceFunction || (rec.flags & shape.ShapeFlagConstructor) == 0 {
        return none
    }
    var cap_cnt: u32 = 0
    if u32(rec.internal_words) == closure.FunctionInternalWords(2) {
        cap_cnt = 2
    } else if u32(rec.internal_words) == closure.FunctionInternalWords(3) {
        cap_cnt = 3
    } else {
        return none
    }
    sz := closure.FunctionCellSize(cap_cnt, u32(rec.inline_cap))
    if env.s.bt.CellLoadRef32(env.s.c, idx, sz, closure.OffFunctionIndex) != env.natives.ScopeIndex() {
        return none
    }
    if env.s.bt.CellLoadRef32(env.s.c, idx, sz, closure.OffCaptureCount) != cap_cnt {
        return none
    }
    if env.s.bt.CellLoadValue(env.s.c, idx, sz, closure.CaptureOffset(0)) != word.BoxInt32(SharedStructCtorTag) {
        return none
    }
    sw := env.s.bt.CellLoadValue(env.s.c, idx, sz, closure.CaptureOffset(1))
    if !word.IsNumber(sw) {
        return none
    }
    n := value.NumberValue(sw)
    if !(n >= f64(trusted.FirstDynamicShapeId) && n <= 4294967295.0) {
        return none
    }
    shape_id := Cast[u32](n)
    if f64(shape_id) != n {
        return none
    }
    srec := env.ss.GetShape(shape_id)
    if !srec.IsValid() || srec.instance_type != exotic.InstanceSharedStruct {
        return none
    }
    return some(shape_id)
}

IsPublicAtom(env: &Env, idx: u32): bool {
    if !IsPublicCell(env, idx) {
        return false
    }
    if env.s.bt.CellLoadShapeId(env.s.c, idx, cage.CellHeaderBytes) != string.FormFlat {
        return false
    }
    return (env.s.Cells().Flags(idx) & string.FlagAtom) != 0
}

/// Evaluates a `shared struct` declaration (`CreateSharedStruct`), reading the `StructBlueprint`
/// payload (`u32 name_atom, u8 has_super, N * (u8 computed, u32 field_atom)`), interning the cluster shape when
/// `eval_token != 0`, and returning a new SharedStruct constructor function object (`null` prototype).
export CreateSharedStructIn(
    env: mut Env,
    super_ctor: word.Value,
    blob: []u8,
    eval_token: u64,
): word.Value {
    if !env.jobs.ExperimentalStructs() {
        return ThrowIn(env, ErrorKind.TypeError, "shared struct requires experimental_structs")
    }
    if blob.Len() < 5 || ((blob.Len() - 5) % 5) != 0 {
        return InternalIn(env)
    }
    name_atom := bits.ReadU32LE(blob, 0) else {
        return InternalIn(env)
    }
    if name_atom != 0 && !IsPublicAtom(&*env, name_atom) {
        return InternalIn(env)
    }
    has_super := blob[4] != 0

    t := ReserveTopWith(env, [super_ctor][..]) else {
        return word.Exc
    }
    defer Release(env, t)

    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()

    var field_keys := List[u32].New(&sc)
    defer {
        _ = field_keys.Done()
    }

    if has_super {
        super_sid := SharedStructShapeOfCtor(&*env, t.Load(&*env.vs, 0)) else {
            return ThrowIn(env, ErrorKind.TypeError, "shared struct can only extend a shared struct")
        }
        srec := env.ss.GetShape(super_sid)
        var si: u32 = 0
        for si < u32(srec.prop_count) {
            d := srec.descriptors.At(si)
            field_keys.Push(shape.DescriptorKey(d)) else {
                return InternalIn(env)
            }
            si = si +% 1
        }
    } else if !word.IsUndefined(t.Load(&*env.vs, 0)) && !word.IsNull(t.Load(&*env.vs, 0)) {
        return ThrowIn(env, ErrorKind.TypeError, "shared struct can only extend a shared struct")
    }

    own_count := (blob.Len() - 5) / 5
    for i in 0..own_count {
        base := 5 + i * 5
        if blob[base] != 0 {
            return ThrowIn(env, ErrorKind.TypeError, "shared struct computed field key is unsupported")
        }
        fatom := bits.ReadU32LE(blob, base + 1) else {
            return InternalIn(env)
        }
        if fatom == 0 {
            return ThrowIn(env, ErrorKind.TypeError, "shared struct dynamic field key is unsupported")
        }
        if !IsPublicAtom(&*env, fatom) {
            return InternalIn(env)
        }
        for existing in field_keys.Items() {
            if existing == fatom {
                return ThrowIn(env, ErrorKind.SyntaxError, "duplicate shared struct field")
            }
        }
        field_keys.Push(fatom) else {
            return InternalIn(env)
        }
    }

    if field_keys.Items().Len() > Cast[int](shape.MaxInlineCap) {
        return ThrowIn(env, ErrorKind.RangeError, "shared struct exceeds maximum field count")
    }

    // Shared struct fields are writable + enumerable data properties, non-configurable (sealed layout, 04 5).
    field_attrs := shape.AttrWritable | shape.AttrEnumerable
    shape_id := env.ss.CreateSharedStructShape(eval_token, word.Null, field_keys.Items(), field_attrs) else err {
        return Fault(env, err)
    }

    // Build constructor function cell holding (SharedStructCtorTag, shape_id) in captures and own length/name/prototype.
    // Bind `ScopeIndex` as the native code-table entry and dispatch `Kind.SharedStruct` in `invoke.mk` (`04 5`).
    proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto)
    root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceFunction, proto, 3, Trunc[u8](closure.FunctionInternalWords(2)), env.realm.Subspace(), 0)) else err {
        return Fault(env, err)
    }
    with_len := env.ss.AddDataProperty(root, env.names.length, shape.AttrConfigurable) else err {
        return Fault(env, err)
    }
    with_name := env.ss.AddDataProperty(with_len, env.names.name, shape.AttrConfigurable) else err {
        return Fault(env, err)
    }
    ctor_sid := env.ss.AddDataProperty(with_name, env.names.prototype, 0) else err {
        return Fault(env, err)
    }
    rec := env.ss.GetShape(ctor_sid)
    captures: [2]word.Value = [word.BoxInt32(SharedStructCtorTag), value.FromNumber(f64(shape_id))]
    var h := HeapOf(mut *env.s)
    f := closure.NewFunction(mut h, ctor_sid, &rec, env.natives.ScopeIndex(), word.Undefined, captures[..]) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(f))
    words := u32(rec.internal_words)
    sz := closure.FunctionCellSize(2, u32(rec.inline_cap))
    if !h.InitValue(word.RefIndex(t.Load(&*env.vs, 0)), sz, cell.InlineSlotOffset(words, 0), word.BoxInt32(0)) {
        return InternalIn(env)
    }
    name_w := if name_atom != 0 { word.EncodeStringUnchecked(name_atom) } else { word.EncodeStringUnchecked(env.names.empty) }
    if !h.InitValue(word.RefIndex(t.Load(&*env.vs, 0)), sz, cell.InlineSlotOffset(words, 1), name_w) {
        return InternalIn(env)
    }
    if !h.InitValue(word.RefIndex(t.Load(&*env.vs, 0)), sz, cell.InlineSlotOffset(words, 2), word.Null) {
        return InternalIn(env)
    }
    return t.Load(&*env.vs, 0)
}

// Extracts a copy of the `StructBlueprint` blob bytes at `const_idx` from verified image `img_bytes` into `sc`.
CopyStructBlueprintBlob(img_bytes: []u8, const_idx: u32, sc: &Arena): ?[]u8 from sc {
    sec := bits.ReadU32LE(img_bytes, lumen.ImageDirOffset + 8 * lumen.ImageSecBlob) else {
        return none
    }
    consts := RayRt.Consts(img_bytes)
    at := lumen.ImageConstBytes * Cast[int](const_idx)
    if at < 0 || at + lumen.ImageConstBytes > consts.Len() || consts[at + 28] != lumen.ConstTagToU8(lumen.ConstTag.StructBlueprint) {
        return none
    }
    off := bits.ReadU32LE(consts, at + StructConstBlobAt) else {
        return none
    }
    len := bits.ReadU32LE(consts, at + StructConstBlobAt + 4) else {
        return none
    }
    start := Cast[int](sec) + Cast[int](off)
    end := start + Cast[int](len)
    if start < Cast[int](sec) || end < start || end > img_bytes.Len() {
        return none
    }
    n := end - start
    out := sc.Slice[u8](n) else {
        return none
    }
    for i in 0..n {
        out[i] = img_bytes[start + i]
    }
    return some(out[..])
}

// Copies the `StructBlueprint` blob bytes for `const_idx` from the frame at `fp` while `env.code` is borrowed shared.
CopyStructBlueprintFromFrame(env: &Env, fp: u64, const_idx: u32, sc: &Arena): ?[]u8 from sc {
    img := FrameImage(&*env.code, &*env.vs, fp) else {
        return none
    }
    return CopyStructBlueprintBlob(img.Bytes(), const_idx, sc)
}

/// Evaluates `CreateSharedStruct` from the active frame `fp` at constant index `const_idx` (`StructBlueprint`).
export CreateSharedStructFromFrame(env: mut Env, fp: u64, const_idx: u32): word.Value {
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    blob := CopyStructBlueprintFromFrame(&*env, fp, const_idx, &sc) else {
        return InternalIn(env)
    }
    fn_index := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    eval_token := ((u64(fn_index) +% 1) << 32) | u64(const_idx)
    if blob.Len() >= 5 && (blob[4] & 0x02) != 0 {
        return CreateSharedStructV2(env, fp, blob, eval_token)
    }
    return CreateSharedStructIn(env, word.Undefined, blob, eval_token)
}

/// Evaluates `CreateSharedStruct` from verified image bytes `img_bytes` at constant index `const_idx` (`StructBlueprint`).
export CreateSharedStructFromConst(
    env: mut Env,
    img_bytes: []u8,
    const_idx: u32,
    super_ctor: word.Value,
    eval_token: u64,
): word.Value {
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    blob := CopyStructBlueprintBlob(img_bytes, const_idx, &sc) else {
        return InternalIn(env)
    }
    return CreateSharedStructIn(env, super_ctor, blob, eval_token)
}

/// Instantiates a `SharedStruct` in public space (`PC2`, `04 5.1`, `EX10`, `A9`) from constructor `ctor_val`.
export NewSharedStructIn(env: mut Env, ctor_val: word.Value, args: []word.Value): word.Value {
    _ = args
    if !env.jobs.ExperimentalStructs() {
        return ThrowIn(env, ErrorKind.TypeError, "shared struct requires experimental_structs")
    }
    shape_id := SharedStructShapeOfCtor(&*env, ctor_val) else {
        return ThrowIn(env, ErrorKind.TypeError, "target is not a shared struct constructor")
    }
    rec := env.ss.GetShape(shape_id)
    t := ReserveTopWith(env, [ctor_val, word.Undefined][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    idx := exotic.SharedStructCreate(
        mut *env.s.public,
        env.s.c,
        env.s.tbl,
        env.s.pool,
        mut *env.s.bt,
        mut *env.s.chunks,
        &*env.s.agent_cx,
        shape_id,
        &rec,
    ) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(idx))
    // Apply published v2 field initializers when present on the constructor (capture 2).
    if init_list := SharedStructInitsOfCtor(&*env, t.Load(&*env.vs, 0)) {
        sz := exotic.SharedStructCellSize(u32(rec.inline_cap))
        ApplySharedStructInits(env, word.RefIndex(t.Load(&*env.vs, 1)), sz, u32(rec.prop_count), init_list)
    }
    return t.Load(&*env.vs, 1)
}

/// Evaluates `Op.NewSharedStruct` (`d, s, args, f`) from frame `fp`.
NewSharedStructAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    ctor_val := In(&*env, fp, x, 1)
    o := x.ins.operands[2]
    count := Cast[int](o.count)
    if count <= 0 {
        no_args: [0]word.Value = []
        return NewSharedStructIn(env, ctor_val, no_args[..])
    }
    first := Trunc[u32](o.val)
    if count <= 16 {
        var stack_args: [16]word.Value = [word.Undefined; 16]
        for j in 0..count {
            stack_args[j] = env.vs.ReadReg(fp, first +% Trunc[u32](Cast[u64](j)))
        }
        return NewSharedStructIn(env, ctor_val, stack_args[0..count])
    }
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    args := sc.Slice[word.Value](count) else {
        return Fault(env, OutOfMemory)
    }
    for j in 0..count {
        args[j] = env.vs.ReadReg(fp, first +% Trunc[u32](Cast[u64](j)))
    }
    return NewSharedStructIn(env, ctor_val, args[..])
}

/// Returns true when `idx` already lives in an image block or has `GcPublic` set (`02 H2/H3`).
IsPublicCell(env: &Env, idx: u32): bool {
    if u64(idx) < (cage.NullRegionSize >> 3) {
        return false
    }
    blk := idx >> 12
    if blk >= env.s.bt.CommittedLen() {
        return false
    }
    st := env.s.bt.LoadState(blk)
    if st == trusted.BlockStatePublic || st == trusted.BlockStateImage {
        return true
    }
    return (env.s.bt.CellLoadGc(env.s.c, idx, cage.CellHeaderBytes) & cage.GcPublic) != 0
}

// Appends publish entries for a flat/slice string and its breadcrumbs (`02 H7`, `T15`).
PushStringPublishEntries(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    cl: string.Cells,
    idx: u32,
    added: mut Map[u32, bool],
    entries: mut List[halo.PublishEntry],
    ref_slots: mut List[halo.PublishRefSlot],
): int {
    if (cl.Gc(idx) & cage.GcPublic) != 0 {
        return -1
    }
    form := cl.Form(idx)
    sz := cl.CellSize(idx)
    if form == string.FormSlice {
        par := cl.SliceParent(idx) else { 0 }
        if par != 0 && (cl.Gc(par) & cage.GcPublic) == 0 {
            psz := cl.CellSize(par)
            if !added.Has(&par) {
                added.Set(par, true) else { return -2 }
                entries.Push(halo.PublishEntry(idx: par, size_bytes: psz, is_string: true, is_slice: false, slice_parent: 0)) else { return -2 }
            }
            if crumbs := cl.FlatCrumbs(par) {
                if (cl.Gc(crumbs) & cage.GcPublic) == 0 && !added.Has(&crumbs) {
                    added.Set(crumbs, true) else { return -2 }
                    csz := u64(bt.CellLoadRef32(c, crumbs, cage.ObjectHeaderBytes, 8)) *% 8 +% 16
                    entries.Push(halo.PublishEntry(idx: crumbs, size_bytes: csz, is_string: false, is_slice: false, slice_parent: 0)) else { return -2 }
                }
                if (cl.Gc(crumbs) & cage.GcPublic) == 0 {
                    ref_slots.Push(halo.PublishRefSlot(holder: par, holder_bytes: psz, offset: 20, is_ref32: true, is_bigint: false, target: crumbs)) else { return -2 }
                }
            }
            ref_slots.Push(halo.PublishRefSlot(holder: idx, holder_bytes: sz, offset: 20, is_ref32: true, is_bigint: false, target: par)) else { return -2 }
        }
        var pos := -1
        if !added.Has(&idx) {
            pos = entries.Items().Len()
            added.Set(idx, true) else { return -2 }
            entries.Push(halo.PublishEntry(idx: idx, size_bytes: sz, is_string: true, is_slice: true, slice_parent: par)) else { return -2 }
        }
        return pos
    }
    var pos := -1
    if !added.Has(&idx) {
        pos = entries.Items().Len()
        added.Set(idx, true) else { return -2 }
        entries.Push(halo.PublishEntry(idx: idx, size_bytes: sz, is_string: true, is_slice: false, slice_parent: 0)) else { return -2 }
    }
    if crumbs := cl.FlatCrumbs(idx) {
        if (cl.Gc(crumbs) & cage.GcPublic) == 0 && !added.Has(&crumbs) {
            added.Set(crumbs, true) else { return -2 }
            csz := u64(bt.CellLoadRef32(c, crumbs, cage.ObjectHeaderBytes, 8)) *% 8 +% 16
            entries.Push(halo.PublishEntry(idx: crumbs, size_bytes: csz, is_string: false, is_slice: false, slice_parent: 0)) else { return -2 }
        }
        if (cl.Gc(crumbs) & cage.GcPublic) == 0 {
            ref_slots.Push(halo.PublishRefSlot(holder: idx, holder_bytes: sz, offset: 20, is_ref32: true, is_bigint: false, target: crumbs)) else { return -2 }
        }
    }
    return pos
}

// Publishes a non-public String, BigInt, or Symbol cell into public space (`04 3.2`, `02 H5/H7`, `A9`).
PublishPrimitiveRef(env: mut Env, val: word.Value): ?word.Value {
    t := ReserveTopWith(env, [val][..]) else {
        return none
    }
    defer Release(env, t)

    if word.IsString(t.Load(&*env.vs, 0)) {
        cur_s := t.Load(&*env.vs, 0)
        prep := env.s.PrepareForPublish(word.RefIndex(cur_s)) else err {
            _ = ThrowIn(env, ErrorKind.RangeError, "out of memory preparing shared string")
            _ = err
            return none
        }
        t.Store(mut *env.vs, 0, word.EncodeStringUnchecked(prep))
        if IsPublicCell(&*env, prep) {
            // release; pairs with the acquire in SharedReadByTarget (A9)
            atomic.Fence(atomic.Release)
            return some(t.Load(&*env.vs, 0))
        }
    } else {
        cur_sym := t.Load(&*env.vs, 0)
        if word.IsSymbol(cur_sym) {
            sidx := word.RefIndex(cur_sym)
            if !IsPublicCell(&*env, sidx) {
                symbol.PrepareSymbolForPublish(mut *env.s, sidx) else err {
                    _ = ThrowIn(env, ErrorKind.RangeError, "out of memory preparing shared symbol")
                    _ = err
                    return none
                }
            }
        }
    }

    if IsPublicCell(&*env, word.RefIndex(t.Load(&*env.vs, 0))) {
        // release; pairs with the acquire in SharedReadByTarget (A9)
        atomic.Fence(atomic.Release)
        return some(t.Load(&*env.vs, 0))
    }

    var sc := env.scratch.Sub() else {
        _ = ThrowIn(env, ErrorKind.RangeError, "out of memory publishing shared primitive")
        return none
    }
    defer sc.Free()

    var added := Map[u32, bool].New(&sc)
    var entries := List[halo.PublishEntry].New(&sc)
    var ref_slots := List[halo.PublishRefSlot].New(&sc)
    defer {
        _ = entries.Done()
        _ = ref_slots.Done()
    }

    var root_pos: int = 0
    if word.IsString(t.Load(&*env.vs, 0)) {
        idx := word.RefIndex(t.Load(&*env.vs, 0))
        pos := PushStringPublishEntries(env.s.c, &*env.s.bt, env.s.Cells(), idx, mut added, mut entries, mut ref_slots)
        if pos == -2 {
            _ = ThrowIn(env, ErrorKind.RangeError, "out of memory publishing shared string")
            return none
        }
        if pos >= 0 {
            root_pos = pos
        }
    } else if word.IsBigInt(t.Load(&*env.vs, 0)) {
        idx := word.RefIndex(t.Load(&*env.vs, 0))
        limbs := env.s.bt.CellLoadRef32(env.s.c, idx, 16, 8)
        bsz := u64(16) +% (u64(limbs) << 3)
        added.Set(idx, true) else {
            _ = ThrowIn(env, ErrorKind.RangeError, "out of memory publishing shared BigInt")
            return none
        }
        entries.Push(halo.PublishEntry(idx: idx, size_bytes: bsz, is_string: false, is_slice: false, slice_parent: 0)) else {
            _ = ThrowIn(env, ErrorKind.RangeError, "out of memory publishing shared BigInt")
            return none
        }
    } else if word.IsSymbol(t.Load(&*env.vs, 0)) {
        idx := word.RefIndex(t.Load(&*env.vs, 0))
        added.Set(idx, true) else {
            _ = ThrowIn(env, ErrorKind.RangeError, "out of memory publishing shared symbol")
            return none
        }
        entries.Push(halo.PublishEntry(idx: idx, size_bytes: symbol.SymbolCellBytes, is_string: false, is_slice: false, slice_parent: 0)) else {
            _ = ThrowIn(env, ErrorKind.RangeError, "out of memory publishing shared symbol")
            return none
        }
        idx_sym := word.RefIndex(t.Load(&*env.vs, 0))
        cl := env.s.Cells()
        desc := symbol.Description(cl, idx_sym)
        if word.IsString(desc) {
            d_idx := word.RefIndex(desc)
            if (cl.Gc(d_idx) & cage.GcPublic) == 0 {
                if PushStringPublishEntries(env.s.c, &*env.s.bt, cl, d_idx, mut added, mut entries, mut ref_slots) == -2 {
                    _ = ThrowIn(env, ErrorKind.RangeError, "out of memory publishing shared symbol description")
                    return none
                }
                ref_slots.Push(halo.PublishRefSlot(holder: word.RefIndex(t.Load(&*env.vs, 0)), holder_bytes: symbol.SymbolCellBytes, offset: 16, is_ref32: false, is_bigint: false, target: d_idx)) else {
                    _ = ThrowIn(env, ErrorKind.RangeError, "out of memory publishing shared symbol description")
                    return none
                }
            }
        }
    } else {
        _ = ThrowIn(env, ErrorKind.TypeError, "shared struct fields may hold only primitives, shared structs, or shared arrays")
        return none
    }

    if !env.pk.Pairs(&*env.s.agent_cx) {
        _ = ThrowIn(env, ErrorKind.RangeError, "out of memory committing public bits")
        return none
    }
    for e in entries.Items() {
        blk := e.idx >> 12
        st := env.s.bt.LoadState(blk)
        if st == trusted.BlockStateOldPrivate || st == trusted.BlockStateMixed {
            if !env.cycle.pub_starts.EnsureBlock(blk) {
                _ = ThrowIn(env, ErrorKind.RangeError, "out of memory tracking public start")
                return none
            }
        }
    }

    _ = RunPublishStep3(&sc, env, mut entries, ref_slots.Items()) else {
        _ = ThrowIn(env, ErrorKind.RangeError, "out of memory moving primitive to public space")
        return none
    }
    backstop := env.s.bctx.BackstopEnabled()
    pub_cycle := env.cycle.ActivePublicCycle()
    hp := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        _ = ThrowIn(env, ErrorKind.RangeError, "out of memory committing public bits")
        return none
    }
    _ = halo.CommitPublishBitsInCycle(&hp, env.s.c, mut *env.s.bt, mut env.cycle.pub_starts, entries.Items(), backstop, env.cycle.pub_gc, pub_cycle)
    pub_idx := entries.Items()[root_pos].idx
    cur_after := t.Load(&*env.vs, 0)
    pub_word := if word.IsString(cur_after) {
        word.EncodeStringUnchecked(pub_idx)
    } else if word.IsBigInt(cur_after) {
        word.EncodeBigIntUnchecked(pub_idx)
    } else {
        word.EncodeSymbolUnchecked(pub_idx)
    }
    // release; pairs with the acquire in SharedReadByTarget (A9)
    atomic.Fence(atomic.Release)
    return some(pub_word)
}

/// Validates `val` against `A13` and publishes non-public Strings, BigInts, or Symbols (`04 3.2`, `02 H5/H7`).
/// Throws `TypeError` (returns `none`) BEFORE any field store on disallowed values.
export PublishSharedFieldValue(env: mut Env, val: word.Value): ?word.Value {
    if word.IsSentinel(val) || word.IsInternalSpecial(val) {
        _ = ThrowIn(env, ErrorKind.TypeError, "invalid value for shared struct field")
        return none
    }
    if !word.IsReference(val) {
        return some(val)
    }
    if word.IsObject(val) {
        if !exotic.IsAllowedSharedFieldValue(env.s.c, &*env.s.bt, env.ss.Table(), val) {
            _ = ThrowIn(env, ErrorKind.TypeError, "shared struct field may hold only primitives, shared structs, shared arrays, mutexes, or conditions")
            return none
        }
        return some(val)
    }
    if word.IsString(val) || word.IsBigInt(val) || word.IsSymbol(val) {
        return PublishPrimitiveRef(env, val)
    }
    _ = ThrowIn(env, ErrorKind.TypeError, "invalid reference value for shared struct field")
    return none
}

// Formats u32 `n` into `buf` and looks up an already-interned atom in `env` without allocating.
FindIndexAtom(env: &Env, n: u32): ?u32 {
    var buf: [16]u8 = [0; 16]
    var pos: int = 16
    var v := n
    if v == 0 {
        pos -= 1
        buf[pos] = 48
    } else {
        for v > 0 {
            pos -= 1
            buf[pos] = 48 +% Trunc[u8](v % 10)
            v = v / 10
        }
    }
    slice := buf[pos..16]
    info := string.InfoOfBytes(slice, env.s.secret)
    p := string.BytesProbe(slice)
    return env.atoms.Find(env.s.Cells(), &p, info.Key(env.s.secret))
}

/// Resolves property key `k` on a `SharedStruct` or `SharedArray` (`obj` is already validated to be one).
/// Never allocates or interns atoms on property misses.
export ResolveSharedSlotKey(env: &Env, obj: u32, k: prop.PropertyKey): SharedSlotTarget {
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        return NotSharedTarget
    }
    rec := env.ss.GetShape(sid)
    if rec.instance_type == exotic.InstanceSharedArray {
        len := exotic.SharedArrayLength(env.s.c, &*env.s.bt, obj)
        match k {
            prop.PropertyKey.Index(i) {
                return SharedSlotTarget(
                    is_array: true,
                    found: i < len,
                    is_length: false,
                    slot_or_index: i,
                    array_len: len,
                )
            }
            prop.PropertyKey.Named(k: pk) {
                key_idx := word.RefIndex(pk.word)
                return SharedSlotTarget(
                    is_array: true,
                    found: key_idx == env.names.length,
                    is_length: key_idx == env.names.length,
                    slot_or_index: 0,
                    array_len: len,
                )
            }
        }
    }
    if rec.instance_type != exotic.InstanceSharedStruct || u32(rec.prop_count) == 0 {
        return NotSharedTarget
    }
    var key_idx: u32 = 0
    var key_hash: u32 = 0
    match k {
        prop.PropertyKey.Named(k: pk) {
            key_idx = word.RefIndex(pk.word)
            key_hash = pk.hash
        }
        prop.PropertyKey.Index(i) {
            key_idx = FindIndexAtom(env, i) else {
                return NotSharedTarget
            }
            key_hash = env.s.Cells().HashField(key_idx)
        }
    }
    if desc := env.ss.LookupOwn(sid, &rec, key_idx, key_hash).found {
        return SharedSlotTarget(
            is_array: false,
            found: true,
            is_length: false,
            slot_or_index: desc.slot,
            array_len: 0,
        )
    }
    if u32(rec.prop_count) > 0 {
        var di: u32 = 0
        for di < u32(rec.prop_count) {
            d := rec.descriptors.At(di)
            if shape.DescriptorKey(d) == key_idx {
                return SharedSlotTarget(
                    is_array: false,
                    found: true,
                    is_length: false,
                    slot_or_index: shape.DescriptorSlot(d),
                    array_len: 0,
                )
            }
            di = di +% 1
        }
    }
    return NotSharedTarget
}

/// Converts arbitrary JS key `raw_key` into a `prop.PropertyKey` without losing roots (caller holds `obj` in Temps).
ResolveSharedPropertyKey(env: mut Env, raw_key: word.Value): ?prop.PropertyKey {
    if k := prop.KeyNoAlloc(env.s.Cells(), raw_key) {
        return some(k)
    }
    pk := ToPropertyKey(env, raw_key)
    if word.IsSentinel(pk) {
        return none
    }
    res := prop.ToPropertyKey(mut *env.s, env.atoms, pk) else err {
        _ = err
        _ = ThrowIn(env, ErrorKind.RangeError, "property key conversion failed")
        return none
    }
    if res.IsNone() {
        _ = ThrowIn(env, ErrorKind.TypeError, "invalid property key")
        return none
    }
    return res
}

/// Reads a `SharedStruct` field or `SharedArray` property/element using `A12` relaxed aligned 8-byte load + `A9` acquire fence.
export SharedReadByTarget(env: &Env, obj: u32, target: SharedSlotTarget): word.Value {
    if !target.found {
        return word.Undefined
    }
    if target.is_array {
        if target.is_length {
            return value.FromNumber(f64(target.array_len))
        }
        sz := exotic.SharedArrayCellSize(target.array_len)
        off := exotic.SharedArrayElementOffset(target.slot_or_index)
        r := env.s.c.LoadAlignedWordRelaxed(obj, sz, off)
        if !r.ok {
            return word.Undefined
        }
        if word.IsReference(r.val) {
            // acquire; pairs with release fence on publication and stores (A9)
            atomic.Fence(atomic.Acquire)
        }
        return r.val
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    sz := exotic.SharedStructCellSize(u32(rec.inline_cap))
    off := exotic.SharedStructFieldOffset(target.slot_or_index)
    r := env.s.c.LoadAlignedWordRelaxed(obj, sz, off)
    if !r.ok {
        return word.Undefined
    }
    if word.IsReference(r.val) {
        // acquire; pairs with release fence on publication and stores (A9)
        atomic.Fence(atomic.Acquire)
    }
    return r.val
}

/// Stores `val` (in `t[val_slot]`) into `t[obj_slot]` at resolved `key` after `A13` validation + `04 3.2` publication.
/// Returns `word.True` if written, `word.False` if missing/read-only/OOB, or `word.Exc` on `A13` `TypeError`/OOM.
SharedStoreRooted(
    env: mut Env,
    t: &Temps,
    obj_slot: u64,
    val_slot: u64,
    key: prop.PropertyKey,
): word.Value {
    obj := word.RefIndex(t.Load(&*env.vs, obj_slot))
    target := ResolveSharedSlotKey(&*env, obj, key)
    if !target.found || target.is_length {
        return word.False
    }
    pub_val := PublishSharedFieldValue(env, t.Load(&*env.vs, val_slot)) else {
        return word.Exc
    }
    t.Store(mut *env.vs, val_slot, pub_val)
    if !exotic.IsAllowedSharedFieldValue(env.s.c, &*env.s.bt, env.ss.Table(), t.Load(&*env.vs, val_slot)) {
        return ThrowIn(env, ErrorKind.TypeError, "disallowed value for shared struct field")
    }
    obj_after := word.RefIndex(t.Load(&*env.vs, obj_slot))
    var sz: u64 = 0
    var off: u64 = 0
    if target.is_array {
        len := exotic.SharedArrayLength(env.s.c, &*env.s.bt, obj_after)
        if target.slot_or_index >= len {
            return word.False
        }
        sz = exotic.SharedArrayCellSize(len)
        off = exotic.SharedArrayElementOffset(target.slot_or_index)
    } else {
        sid := env.s.bt.CellLoadShapeId(env.s.c, obj_after, cage.ObjectHeaderBytes)
        rec := env.ss.GetShape(sid)
        sz = exotic.SharedStructCellSize(u32(rec.inline_cap))
        off = exotic.SharedStructFieldOffset(target.slot_or_index)
    }
    val_to_store := t.Load(&*env.vs, val_slot)
    if word.IsReference(val_to_store) {
        // release; pairs with the acquire in SharedReadByTarget (A9)
        atomic.Fence(atomic.Release)
    }
    if !env.s.c.StoreAlignedWordRelaxed(obj_after, sz, off, val_to_store) {
        return InternalIn(env)
    }
    return word.True
}

// Writes `t[val_slot]` into `t[obj_slot]` at `key`, throwing TypeError on missing/read-only when `strict` is true,
// and returning the stored value word (or `word.Exc`).
SharedWriteRooted(
    env: mut Env,
    t: &Temps,
    obj_slot: u64,
    val_slot: u64,
    key: prop.PropertyKey,
    strict: bool,
): word.Value {
    status := SharedStoreRooted(env, t, obj_slot, val_slot, key)
    if word.IsSentinel(status) {
        return status
    }
    if status == word.False && strict {
        return ThrowIn(env, ErrorKind.TypeError, "cannot assign to non-existent or read-only property on shared object")
    }
    return t.Load(&*env.vs, val_slot)
}

/// Named property read on `SharedStruct` / `SharedArray` (`A12`, `A9`).
export SharedGetNamed(env: &Env, base: word.Value, atom: u32): word.Value {
    obj := word.RefIndex(base)
    pk := prop.AtomPropertyKey(env.s.Cells(), atom)
    target := ResolveSharedSlotKey(env, obj, pk)
    return SharedReadByTarget(env, obj, target)
}

/// Named property write on `SharedStruct` / `SharedArray` (`A13` + `04 3.2` + `A12` + `A9`).
export SharedSetNamed(env: mut Env, base: word.Value, atom: u32, v: word.Value, strict: bool): word.Value {
    t := ReserveTopWith(env, [base, v][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    pk := prop.AtomPropertyKey(env.s.Cells(), atom)
    return SharedWriteRooted(env, &t, SlotSharedObj, SlotSharedVal, pk, strict)
}

/// Keyed property read on `SharedStruct` / `SharedArray` (`A12`, `A9`).
export SharedGetKeyed(env: mut Env, base: word.Value, key: word.Value): word.Value {
    t := ReserveTopWith(env, [base, key][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    pk := ResolveSharedPropertyKey(env, t.Load(&*env.vs, 1)) else {
        return word.Exc
    }
    obj := word.RefIndex(t.Load(&*env.vs, 0))
    target := ResolveSharedSlotKey(&*env, obj, pk)
    return SharedReadByTarget(&*env, obj, target)
}

/// Keyed property write on `SharedStruct` / `SharedArray` (`A13` + `04 3.2` + `A12` + `A9`).
export SharedSetKeyed(env: mut Env, base: word.Value, key: word.Value, v: word.Value, strict: bool): word.Value {
    t := ReserveTopWith(env, [base, v, key][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    pk := ResolveSharedPropertyKey(env, t.Load(&*env.vs, 2)) else {
        return word.Exc
    }
    return SharedWriteRooted(env, &t, SlotSharedObj, SlotSharedVal, pk, strict)
}

/// `[[HasProperty]]` helper for `SharedStruct` / `SharedArray` (`access.mk`).
SharedHasOwnKey(env: &Env, obj: u32, key: prop.PropertyKey): bool {
    return ResolveSharedSlotKey(env, obj, key).found
}

/// Returns the attribute byte of an own property/element `key` on `SharedStruct` / `SharedArray`,
/// or `none` when absent (allocates nothing and loads no field reference values).
SharedOwnAttrs(env: &Env, obj: u32, key: prop.PropertyKey): ?u8 {
    target := ResolveSharedSlotKey(env, obj, key)
    if !target.found {
        return none
    }
    return some(if target.is_length { u8(0) } else { shape.AttrWritable | shape.AttrEnumerable })
}

/// `[[GetOwnProperty]]` helper for `SharedStruct` / `SharedArray` (`objects.mk`).
SharedGetOwnProperty(env: &Env, obj: u32, key: prop.PropertyKey): ?elements.Property {
    target := ResolveSharedSlotKey(env, obj, key)
    if !target.found {
        return none
    }
    val := SharedReadByTarget(env, obj, target)
    attrs := if target.is_length { u8(0) } else { shape.AttrWritable | shape.AttrEnumerable }
    return some(elements.Property(value: val, attrs: attrs))
}

/// `[[Set]]` / `StoreOwn` helper for `SharedStruct` / `SharedArray` (`access.mk`), returning `True`, `False`, or `Exc`.
SharedSetKey(env: mut Env, obj: u32, key: prop.PropertyKey, v: word.Value): word.Value {
    obj_val := word.EncodeObjectUnchecked(obj)
    t := ReserveTopWith(env, [obj_val, v][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    return SharedStoreRooted(env, &t, SlotSharedObj, SlotSharedVal, key)
}

/// `[[DefineOwnProperty]]` helper for `SharedStruct` / `SharedArray` (`define.mk`), returning `True`, `False`, or `Exc`.
SharedDefineKey(env: mut Env, obj: u32, key: prop.PropertyKey, desc: &PropertyDescriptor): word.Value {
    target := ResolveSharedSlotKey(&*env, obj, key)
    if !target.found {
        return word.False
    }
    if target.is_length {
        if desc.Has(DescConfigurable) && (desc.attrs & shape.AttrConfigurable) != 0 {
            return word.False
        }
        if desc.Has(DescEnumerable) && (desc.attrs & shape.AttrEnumerable) != 0 {
            return word.False
        }
        if IsAccessorDescriptor(desc) {
            return word.False
        }
        if desc.Has(DescWritable) && (desc.attrs & shape.AttrWritable) != 0 {
            return word.False
        }
        if desc.Has(DescValue) {
            same := SameValue(mut *env.s, desc.value, value.FromNumber(f64(target.array_len))) else err {
                return Fault(env, err)
            }
            return word.BoxBool(same)
        }
        return word.True
    }
    if desc.Has(DescConfigurable) && (desc.attrs & shape.AttrConfigurable) != 0 {
        return word.False
    }
    if desc.Has(DescEnumerable) && (desc.attrs & shape.AttrEnumerable) == 0 {
        return word.False
    }
    if IsAccessorDescriptor(desc) {
        return word.False
    }
    if desc.Has(DescWritable) && (desc.attrs & shape.AttrWritable) == 0 {
        return word.False
    }
    if desc.Has(DescValue) {
        return SharedSetKey(env, obj, key, desc.value)
    }
    return word.True
}

/// `[[OwnPropertyKeys]]` helper for `SharedStruct` / `SharedArray` (`access.mk`).
SharedOwnKeys(env: &Env, obj: u32, indexes: mut List[u32], names: mut List[word.Value]): OutOfMemory!void {
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        return
    }
    rec := env.ss.GetShape(sid)
    if rec.instance_type == exotic.InstanceSharedArray {
        len := exotic.SharedArrayLength(env.s.c, &*env.s.bt, obj)
        var i: u32 = 0
        for i < len {
            try indexes.Push(i)
            i = i +% 1
        }
        try names.Push(AtomWord(env.names.length))
        return
    }
    if rec.instance_type != exotic.InstanceSharedStruct {
        return
    }
    start_idx := indexes.Len()
    var di: u32 = 0
    for di < u32(rec.prop_count) {
        d := rec.descriptors.At(di)
        atom := shape.DescriptorKey(d)
        match prop.AtomPropertyKey(env.s.Cells(), atom) {
            prop.PropertyKey.Index(i) {
                try indexes.Push(i)
            }
            prop.PropertyKey.Named(k) {
                try names.Push(k.word)
            }
        }
        di = di +% 1
    }
    // Keep any numeric field keys in ascending array-index order per OrdinaryOwnPropertyKeys step 2.
    end_idx := indexes.Len()
    if end_idx - start_idx > 1 {
        items := indexes.ItemsMut()
        for a in (start_idx + 1)..end_idx {
            val := items[a]
            var b := a
            for b > start_idx && items[b - 1] > val {
                items[b] = items[b - 1]
                b -= 1
            }
            items[b] = val
        }
    }
}
