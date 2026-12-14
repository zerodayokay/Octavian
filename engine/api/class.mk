// Why: embedders need to expose hierarchical host structs to JS with O(1) brand checks, weak slots, and moving-GC tracing.
// What: Member, External, BrandRange, BrandSlotDesc, NativeClassMethod, EmbedderVisitor, NativeTraceFn, NativeClassDesc, NativeClassRegistry, and Inside.{AllocNativeInstance, AllocOldNativeInstance, NativeClassId, NativeIsInstance, NativeGetSlot, NativeSetSlot, NativeExternalHandle, TraceNativeGraph}.
// How: stores values in InstanceNativeClass inline slots behind write barriers, backs WeakMember slots with Halo InstanceWeakRef cells, and walks native graphs with an explicit worklist.

import oct_exec.agents
import oct_exec.runtime
import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.symbol
import oct_platform.vm

/// Byte offset of raw internal word 0 (`(member_count << 32) | class_id`) in `InstanceNativeClass` (`cell.mk:333`).
export const OffNativeClassMeta: u64 = cage.ObjectHeaderBytes

/// Byte offset of raw internal word 1 (`external_handle`) in `InstanceNativeClass`.
export const OffNativeExternalHandle: u64 = cage.ObjectHeaderBytes +% 8

/// Number of fixed raw internal words on `InstanceNativeClass` (`cell.mk:333`).
export const NativeClassInternalWords: u32 = 2

/// Inline slot offset of `Member` slot `slot_index` on `InstanceNativeClass` (`32 + 8 * slot_index`).
/// Matches ``/`O12A` `icc.CompileBrandSlotInlineGet` / `CompileBrandSlotInlineSet` (`>= 16`, 8-byte aligned).
export NativeMemberSlotOffset(slot_index: u32): u64 {
    return cell.InlineSlotOffset(NativeClassInternalWords, slot_index)
}

/// JS-heap edge field inside a `gen octavian.Class` struct (`06 N1`, `N2`).
/// Stored in an inline `InstanceNativeClass` slot traced and rewritten automatically by Halo moving GC.
export struct Member[T] {
    export raw: word.Value
}

/// Non-JS external handle field inside a `gen octavian.Class` struct (`06 N1`, `N4`).
export struct External[T] {
    export handle: u64
}

/// Contiguous DFS brand range `[min, max]` for O(1) native class receiver brand checks (`06 B10`).
export struct BrandRange {
    export min: u32
    export max: u32
}

/// Returns `true` when `class_id` falls inside `[self.min, self.max]`.
export BrandRange.Contains(&self, class_id: u32): bool {
    return class_id >= self.min && class_id <= self.max
}

/// Descriptor for an inline `BrandSlot` native-class property.
/// `member_offset` is `32 + 8 * slot_index`, 8-byte aligned and `>= 32`.
export type BrandSlotDesc = agents.BrandSlotDesc

/// Native method descriptor attached to a native class's prototype.
export type NativeClassMethod = agents.NativeClassMethod

/// Shared empty method slice spliced by `gen octavian.Class` so generated descriptors never return a local slice.
export const EmptyNativeClassMethods: []NativeClassMethod = agents.EmptyNativeClassMethods

/// Iterative embedder GC trace visitor using an explicit worklist with zero call-stack recursion.
export type EmbedderVisitor = agents.EmbedderVisitor

/// Iterative embedder trace callback for a native class.
export type NativeTraceFn = agents.NativeTraceFn

/// Complete native class descriptor emitted by `gen octavian.Class(T)`.
export type NativeClassDesc = agents.NativeClassDesc

struct SlotFnPin {
    entry_idx: int
    pin: u32
}

struct RegisteredNativeClass {
    class_id: u32
    parent_idx: int
    name_bytes: [64]u8
    name_len: u8
    brand: BrandRange
    member_count: u32
    weak_slot_mask: u64
    shape_id: u32
    cell_size: u64
    proto_pin: u32
    ctor_pin: u32
    trace: ?NativeTraceFn
    sealed_children: bool
}

RegisteredNativeClass.NameMatches(&self, name: str): bool {
    nb := name.AsBytes()
    n := Cast[int](self.name_len)
    if nb.Len() != n {
        return false
    }
    for i in 0..n {
        if self.name_bytes[i] != nb[i] {
            return false
        }
    }
    return true
}

/// Per-agent registry of installed native classes, DFS `BrandRange` assignments, and `InstanceNativeClass` shapes.
export view struct NativeClassRegistry {
    a: &Arena
    classes: List[RegisteredNativeClass]
    slot_fn_pins: List[SlotFnPin]
    instances_allocated: bool
}

/// Creates an empty `NativeClassRegistry` in arena `a`.
export NativeClassRegistry.New(a: &Arena): NativeClassRegistry from a {
    return NativeClassRegistry(
        a: a,
        classes: List[RegisteredNativeClass].New(a),
        slot_fn_pins: List[SlotFnPin].New(a),
        instances_allocated: false,
    )
}

NativeClassRegistry.FindIndexByName(&self, name: str): int {
    items := self.classes.Items()
    for i in 0..items.Len() {
        if items[i].NameMatches(name) {
            return i
        }
    }
    return -1
}

/// Finds a registered native class id by name (`0` when not found).
export NativeClassRegistry.FindByName(&self, name: str): u32 {
    idx := self.FindIndexByName(name)
    if idx < 0 {
        return 0
    }
    return self.classes.Items()[idx].class_id
}

/// Returns the `BrandRange` of `class_id`, or `none` if unknown.
export NativeClassRegistry.BrandOf(&self, class_id: u32): ?BrandRange {
    for c in self.classes.Items() {
        if c.class_id == class_id {
            return some(c.brand)
        }
    }
    return none
}

/// Returns the `shape_id` of `class_id`, or `none` if unknown.
export NativeClassRegistry.ShapeOf(&self, class_id: u32): ?u32 {
    for c in self.classes.Items() {
        if c.class_id == class_id {
            return some(c.shape_id)
        }
    }
    return none
}

/// Marks existing hierarchy as sealed against late subclassing of existing parents (`06 B10`).
/// Late root classes (`parent_name == ""`) remain permitted.
export NativeClassRegistry.SealHierarchy(mut self) {
    items := self.classes.ItemsMut()
    for i in 0..items.Len() {
        items[i].sealed_children = true
    }
}

// Runs iterative DFS over `parents[0..n]` and writes contiguous `[min, max]` brand ranges into `out_min`/`out_max`.
ComputeDfsBrands(a: &Arena, parents: []int, out_min: mut []u32, out_max: mut []u32): bool {
    n := parents.Len()
    if n == 0 {
        return true
    }
    var order := List[int].New(a)
    var stack_idx := List[int].New(a)
    var stack_state := List[u8].New(a)
    for i in 0..n {
        if parents[i] < 0 {
            stack_idx.Push(i) else { return false }
            stack_state.Push(0) else { return false }
            for stack_idx.Len() > 0 {
                top := stack_idx.Pop() else { break }
                st := stack_state.Pop() else { break }
                if st == 0 {
                    start_pos := Trunc[u32](order.Len()) +% 1
                    out_min[top] = start_pos
                    order.Push(top) else { return false }
                    stack_idx.Push(top) else { return false }
                    stack_state.Push(1) else { return false }
                    var j := n
                    for j > 0 {
                        j -= 1
                        if parents[j] == top {
                            stack_idx.Push(j) else { return false }
                            stack_state.Push(0) else { return false }
                        }
                    }
                } else {
                    out_max[top] = Trunc[u32](order.Len())
                }
            }
        }
    }
    return order.Len() == n
}

/// Recomputes contiguous DFS `BrandRange` values for every registered class (`06 B10`) and updates
/// previously installed `BrandSlot` accessor captures so parent accessors recognize newly added subclasses.
NativeClassRegistry.RecomputeBrands(mut self, env: mut runtime.Env) {
    n := self.classes.Len()
    if n == 0 {
        return
    }
    var sc := self.a.Sub() else { return }
    defer sc.Free()
    parents := sc.Slice[int](n) else { return }
    mins := sc.Slice[u32](n) else { return }
    maxs := sc.Slice[u32](n) else { return }
    for i in 0..n {
        parents[i] = self.classes.Items()[i].parent_idx
        mins[i] = 0
        maxs[i] = 0
    }
    if !ComputeDfsBrands(&sc, parents[..], mut mins[..], mut maxs[..]) {
        return
    }
    for i in 0..n {
        self.classes.ItemsMut()[i].brand = BrandRange(min: mins[i], max: maxs[i])
        self.classes.ItemsMut()[i].class_id = mins[i]
    }
    fn_size := closure.FunctionCellSize(4, 2)
    var updated := false
    for sp in self.slot_fn_pins.Items() {
        if sp.entry_idx >= 0 && sp.entry_idx < n {
            b := self.classes.Items()[sp.entry_idx].brand
            fv := runtime.GetPinnedJobRoot(&*env, sp.pin)
            if word.IsObject(fv) {
                fidx := word.RefIndex(fv)
                _ = env.s.bt.CellStoreValue(env.s.c, fidx, fn_size, closure.CaptureOffset(0), word.BoxInt32(Cast[i32](b.min)))
                _ = env.s.bt.CellStoreValue(env.s.c, fidx, fn_size, closure.CaptureOffset(1), word.BoxInt32(Cast[i32](b.max)))
                updated = true
            }
        }
    }
    if updated {
        _ = env.realm.InvalidateProtoChain(1)
    }
}

/// Reads the `class_id` stored in internal word 0 of `InstanceNativeClass` cell `obj_idx`.
export NativeClassIdOfCell(env: &runtime.Env, obj_idx: u32): ?u32 {
    or0 := env.s.bt.ReadCell(env.s.c, obj_idx, cage.ObjectHeaderBytes) else {
        return none
    }
    sid := or0.U32(cage.OffShapeId)
    if sid < trusted.FirstDynamicShapeId {
        return none
    }
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceNativeClass {
        return none
    }
    or1 := or0.Resize(cell.ObjectCellSize(NativeClassInternalWords, u32(rec.inline_cap))) else {
        return none
    }
    meta := or1.Value(OffNativeClassMeta)
    return some(Trunc[u32](meta & 0xFFFF_FFFF))
}

// Unwraps an `InstanceWeakRef` cell stored in a `WeakMember` inline slot, returning `undefined` if cleared.
DerefWeakSlotValue(env: &runtime.Env, raw: word.Value): word.Value {
    if !word.IsObject(raw) {
        return raw
    }
    wr_idx := word.RefIndex(raw)
    wsid := env.s.bt.CellLoadShapeId(env.s.c, wr_idx, cage.ObjectHeaderBytes)
    if wsid < trusted.FirstDynamicShapeId {
        return word.Undefined
    }
    wrec := env.ss.GetShape(wsid)
    if wrec.instance_type != cell.InstanceWeakRef {
        return raw
    }
    return env.s.bt.CellLoadValue(env.s.c, wr_idx, cage.ObjectHeaderBytes +% 8, cage.ObjectHeaderBytes)
}

/// Reads `Member` slot `slot_index` from `InstanceNativeClass` cell `obj_idx` (`06 B11`).
export NativeReadSlotCell(env: &runtime.Env, obj_idx: u32, slot_index: u32): word.Value {
    or0 := env.s.bt.ReadCell(env.s.c, obj_idx, cage.ObjectHeaderBytes) else {
        return word.Undefined
    }
    sid := or0.U32(cage.OffShapeId)
    if sid < trusted.FirstDynamicShapeId {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceNativeClass || slot_index >= u32(rec.inline_cap) {
        return word.Undefined
    }
    or1 := or0.Resize(cell.ObjectCellSize(NativeClassInternalWords, u32(rec.inline_cap))) else {
        return word.Undefined
    }
    return or1.Value(NativeMemberSlotOffset(slot_index))
}

/// Writes `Member` slot `slot_index` on `InstanceNativeClass` cell `obj_idx` through Halo's write barrier (`06 N1`/`B11`).
export NativeWriteSlotCell(env: mut runtime.Env, obj_idx: u32, slot_index: u32, val: word.Value): bool {
    t := runtime.ReserveTopWith(env, &[val]) else { return false }
    defer runtime.Release(env, t)
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj_idx, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceNativeClass || slot_index >= u32(rec.inline_cap) {
        return false
    }
    sz := cell.ObjectCellSize(NativeClassInternalWords, u32(rec.inline_cap))
    var h := runtime.HeapOf(mut *env.s)
    return h.StoreValue(obj_idx, sz, NativeMemberSlotOffset(slot_index), t.Load(&*env.vs, 0))
}

// Writes `val` into a `WeakMember` inline slot: wraps JS objects in a Halo `InstanceWeakRef` cell.
NativeWriteWeakSlotObj(env: mut runtime.Env, obj: word.Value, slot_index: u32, val: word.Value): bool {
    t := runtime.ReserveTopWith(env, &[obj, val, val]) else { return false }
    defer runtime.Release(env, t)
    if word.IsObject(t.Load(&*env.vs, 1)) {
        if !AllocTrackingWeakRef(env, &t, 1, 2) {
            return false
        }
    }
    obj_idx := word.RefIndex(t.Load(&*env.vs, 0))
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj_idx, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceNativeClass || slot_index >= u32(rec.inline_cap) {
        return false
    }
    sz := cell.ObjectCellSize(NativeClassInternalWords, u32(rec.inline_cap))
    var h := runtime.HeapOf(mut *env.s)
    return h.StoreValue(word.RefIndex(t.Load(&*env.vs, 0)), sz, NativeMemberSlotOffset(slot_index), t.Load(&*env.vs, 2))
}

// Loads a boxed `i32` capture slot from a 4-capture `BrandSlot` accessor function cell.
LoadBrandCaptureI32(env: &runtime.Env, fn_idx: u32, fn_size: u64, slot: u32): i32 {
    return word.UnboxInt32(env.s.bt.CellLoadValue(env.s.c, fn_idx, fn_size, closure.CaptureOffset(slot)))
}

// HostNatives[37]: brand-checked `BrandSlot` inline getter.
// Capture slots: [0] = brand_min, [1] = brand_max, [2] = member_offset, [3] = is_weak.
HostBrandSlotGet(env: mut runtime.Env, fp: u64): word.Value {
    env.jobs.brand_slot_slow_calls = env.jobs.brand_slot_slow_calls +% 1
    callee := runtime.CalleeArg(&*env, fp)
    if !word.IsObject(callee) {
        return runtime.InternalIn(env)
    }
    fn_idx := word.RefIndex(callee)
    fn_size := closure.FunctionCellSize(4, 2)
    bmin := LoadBrandCaptureI32(&*env, fn_idx, fn_size, 0)
    bmax := LoadBrandCaptureI32(&*env, fn_idx, fn_size, 1)
    moff := LoadBrandCaptureI32(&*env, fn_idx, fn_size, 2)
    is_weak := LoadBrandCaptureI32(&*env, fn_idx, fn_size, 3)
    if bmin < 0 || bmax < 0 || moff < 0 {
        return runtime.InternalIn(env)
    }

    recv := runtime.ThisArg(&*env, fp)
    if !word.IsObject(recv) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Illegal invocation: receiver is not a native class instance")
    }
    obj_idx := word.RefIndex(recv)
    cid := NativeClassIdOfCell(&*env, obj_idx) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Illegal invocation: receiver failed native brand check")
    }
    if cid < Trunc[u32](bmin) || cid > Trunc[u32](bmax) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Illegal invocation: receiver brand out of range")
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj_idx, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    sz := cell.ObjectCellSize(NativeClassInternalWords, u32(rec.inline_cap))
    moff_u64 := Trunc[u64](moff)
    if moff_u64 < NativeMemberSlotOffset(0) || (moff_u64 & 7) != 0 || moff_u64 +% 8 > sz || moff_u64 +% 8 < moff_u64 {
        return runtime.InternalIn(env)
    }
    raw := env.s.bt.CellLoadValue(env.s.c, obj_idx, sz, moff_u64)
    if is_weak != 0 {
        return DerefWeakSlotValue(&*env, raw)
    }
    return raw
}

// HostNatives[38]: brand-checked `BrandSlot` inline setter.
// Capture slots: [0] = brand_min, [1] = brand_max, [2] = member_offset, [3] = is_weak.
HostBrandSlotSet(env: mut runtime.Env, fp: u64): word.Value {
    env.jobs.brand_slot_slow_calls = env.jobs.brand_slot_slow_calls +% 1
    callee := runtime.CalleeArg(&*env, fp)
    if !word.IsObject(callee) {
        return runtime.InternalIn(env)
    }
    fn_idx := word.RefIndex(callee)
    fn_size := closure.FunctionCellSize(4, 2)
    bmin := LoadBrandCaptureI32(&*env, fn_idx, fn_size, 0)
    bmax := LoadBrandCaptureI32(&*env, fn_idx, fn_size, 1)
    moff := LoadBrandCaptureI32(&*env, fn_idx, fn_size, 2)
    is_weak := LoadBrandCaptureI32(&*env, fn_idx, fn_size, 3)
    if bmin < 0 || bmax < 0 || moff < 0 {
        return runtime.InternalIn(env)
    }

    recv := runtime.ThisArg(&*env, fp)
    if !word.IsObject(recv) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Illegal invocation: receiver is not a native class instance")
    }
    val := runtime.Arg(&*env, fp, 0)
    t := runtime.ReserveTopWith(env, &[recv, val, val]) else {
        return runtime.InternalIn(env)
    }
    defer runtime.Release(env, t)

    obj_idx := word.RefIndex(t.Load(&*env.vs, 0))
    cid := NativeClassIdOfCell(&*env, obj_idx) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Illegal invocation: receiver failed native brand check")
    }
    if cid < Trunc[u32](bmin) || cid > Trunc[u32](bmax) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Illegal invocation: receiver brand out of range")
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj_idx, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    sz := cell.ObjectCellSize(NativeClassInternalWords, u32(rec.inline_cap))
    moff_u64 := Trunc[u64](moff)
    if moff_u64 < NativeMemberSlotOffset(0) || (moff_u64 & 7) != 0 || moff_u64 +% 8 > sz || moff_u64 +% 8 < moff_u64 {
        return runtime.InternalIn(env)
    }
    if is_weak != 0 && word.IsObject(t.Load(&*env.vs, 1)) {
        if !AllocTrackingWeakRef(env, &t, 1, 2) {
            return runtime.InternalIn(env)
        }
    }
    var h := runtime.HeapOf(mut *env.s)
    if !h.StoreValue(word.RefIndex(t.Load(&*env.vs, 0)), sz, moff_u64, t.Load(&*env.vs, 2)) {
        return runtime.InternalIn(env)
    }
    return word.Undefined
}

DefaultNativeClassCtor(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Illegal constructor")
}

// Creates an ordinary JS prototype object whose [[Prototype]] is `t[parent_slot]` (`S9`/`S12`-safe via `PrototypeKey`).
NewProtoWithParent(env: mut runtime.Env, t: &runtime.Temps, parent_slot: u64): vm.Error!word.Value {
    agent_id := env.s.agent_cx.agent_id
    var h := runtime.HeapOf(mut *env.s)
    def_proto := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    parent_proto := t.Load(&*env.vs, parent_slot)
    var pkey := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
    var owner: u32 = 0
    if word.IsObject(parent_proto) && parent_proto != def_proto {
        info := try runtime.PrototypeKey(mut h, env.ss, word.RefIndex(parent_proto))
        pkey = info.key
        owner = if info.private { agent_id } else { 0 }
    }
    sid := try env.ss.GetOrCreateRootShape(
        env.agent,
        shape.MakeRootShapeKey(cell.InstanceOrdinary, pkey, 4, 0, env.realm.Subspace(), owner),
    )
    rec := env.ss.GetShape(sid)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)
    return word.EncodeObject(o.idx) else { fail vm.RangeError }
}

// Builds an `InstanceNativeClass` root shape whose `member_count` inline slots are reserved via pinned private names
// so Halo moving GC traces & rewrites them automatically and dynamic JS expandos start at slot `member_count`.
// When `is_htmldda` is true (`OCT_CLASS_HTMLDDA`), sets the `[[IsHTMLDDA]]` bit on the root shape key.
BuildNativeClassShape(env: mut runtime.Env, t: &runtime.Temps, proto_slot: u64, member_count: u32, is_htmldda: bool): vm.Error!(shape_id: u32, cell_size: u64) {
    inline_cap := member_count +% 2
    if member_count > u32(shape.MaxInlineCap) || inline_cap > u32(shape.MaxInlineCap) {
        fail vm.RangeError
    }
    agent_id := env.s.agent_cx.agent_id
    var pkey := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
    var owner: u32 = 0
    var h := runtime.HeapOf(mut *env.s)
    proto := t.Load(&*env.vs, proto_slot)
    if word.IsObject(proto) {
        info := try runtime.PrototypeKey(mut h, env.ss, word.RefIndex(proto))
        pkey = info.key
        owner = if info.private { agent_id } else { 0 }
    }
    base_key := shape.MakeRootShapeKey(
        cell.InstanceNativeClass,
        pkey,
        Trunc[u8](inline_cap),
        Trunc[u8](NativeClassInternalWords),
        env.realm.Subspace(),
        owner,
    )
    rkey := if is_htmldda { base_key.WithHtmlDda() } else { base_key }
    root := try env.ss.GetOrCreateRootShape(env.agent, rkey)
    var sid := root
    if member_count > 0 {
        ag := env.agent else { fail vm.RangeError }
        hg := env.hash_gen else { fail vm.RangeError }
        var i: u32 = 0
        for i < member_count {
            desc_atom := try Atom(env, "#slot")
            var pname: u32 = 0
            if pinned := mut env.pinned_syms {
                pname = symbol.NewPrivateName(mut *env.s, mut **pinned, hg, desc_atom) else {
                    fail OutOfMemory
                }
            } else {
                fail vm.RangeError
            }
            phash := symbol.KeyHash(env.s.Cells(), pname)
            add := try env.ss.AddPrivate(ag, sid, pname, phash, shape.PrivateKind.Field, false)
            sid = add.shape
            i = i +% 1
        }
    }
    rec := env.ss.GetShape(sid)
    return (shape_id: sid, cell_size: cell.ObjectCellSize(NativeClassInternalWords, u32(rec.inline_cap)))
}

// Registration (`RegisterNativeClasses`, `RegisterNativeClass`, `SealNativeClassHierarchy`) lives in `class_reg.mk`.

const MaxFastNativeInitSlots: u32 = 16

// Initializes an `InstanceNativeClass` cell's header words and inline Member slots.
InitNativeClassCell(env: mut runtime.Env, idx: u32, size: u64, class_id: u32, member_count: u32, inline_cap: u32, ext_handle: u64): bool {
    return InitNativeClassCellWith2(env, idx, size, class_id, member_count, inline_cap, ext_handle, false, word.Undefined, word.Undefined)
}

// Initializes an `InstanceNativeClass` cell's header words and inline Member slots, optionally writing slots 0 and 1
// directly (and invoking Halo's initializing barrier when writing heap references into a pretenured old-space cell).
InitNativeClassCellWith2(
    env: mut runtime.Env,
    idx: u32,
    size: u64,
    class_id: u32,
    member_count: u32,
    inline_cap: u32,
    ext_handle: u64,
    has_pair: bool,
    s0: word.Value,
    s1: word.Value,
): bool {
    meta := u64(class_id) | (u64(member_count) << 32)
    in_nursery := halo.IndexInNursery(&*env.s.bt, idx)
    pair_direct := !has_pair || in_nursery || (!word.IsReference(s0) && !word.IsReference(s1))
    if inline_cap <= MaxFastNativeInitSlots {
        var words: [3 + 16]u64 = [word.Undefined; 19]
        words[0] = 0
        words[1] = meta
        words[2] = ext_handle
        if has_pair && pair_direct {
            words[3] = s0
            words[4] = s1
        }
        nwords := 3 + Cast[int](inline_cap)
        if !env.s.bt.CellInitWords(env.s.c, idx, size, cage.OffElements, words[0..nwords]) {
            return false
        }
    } else {
        if !env.s.bt.CellInitWord1(env.s.c, idx, size, 0, 0) {
            return false
        }
        if !env.s.bt.CellInitValue(env.s.c, idx, size, OffNativeClassMeta, meta) {
            return false
        }
        if !env.s.bt.CellInitValue(env.s.c, idx, size, OffNativeExternalHandle, ext_handle) {
            return false
        }
        var i: u32 = 0
        for i < inline_cap {
            v := if has_pair && pair_direct && i == 0 {
                s0
            } else if has_pair && pair_direct && i == 1 {
                s1
            } else {
                word.Undefined
            }
            if !env.s.bt.CellInitValue(env.s.c, idx, size, NativeMemberSlotOffset(i), v) {
                return false
            }
            i = i +% 1
        }
    }
    if has_pair && !pair_direct {
        var pair: [2]word.Value = [s0, s1]
        t := runtime.ReserveTopWith(env, pair[..]) else {
            return false
        }
        defer runtime.Release(env, t)
        if !InitNativeOldMemberSlot(env, idx, size, 0, &t, 0) {
            return false
        }
        if !InitNativeOldMemberSlot(env, idx, size, 1, &t, 1) {
            return false
        }
    }
    return true
}

InitNativeOldMemberSlot(env: mut runtime.Env, idx: u32, size: u64, member: u32, t: &runtime.Temps, t_slot: u64): bool {
    var h := runtime.HeapOf(mut *env.s)
    return h.InitValue(idx, size, NativeMemberSlotOffset(member), t.Load(&*env.vs, t_slot))
}

/// Allocates a new `InstanceNativeClass` instance of `class_id` in the agent's nursery (`06 N1`).
export Inside.AllocNativeInstance(mut self, class_id: u32, ext_handle: u64): vm.Error!word.Value {
    entry := self.FindClassEntry(class_id) else { fail vm.RangeError }
    rec := self.env.ss.GetShape(entry.shape_id)
    var h := runtime.HeapOf(mut *self.env.s)
    idx := try h.Alloc(entry.cell_size, entry.shape_id, elements.KindPackedInt32)
    if !InitNativeClassCell(mut self.env, idx, entry.cell_size, entry.class_id, entry.member_count, u32(rec.inline_cap), ext_handle) {
        fail vm.RangeError
    }
    self.classes.instances_allocated = true
    return word.EncodeObject(idx) else { fail vm.RangeError }
}

/// Pre-tenured allocation (`octavian.AllocOld`, `06 N1`, `AL4`): allocates an `InstanceNativeClass` instance directly
/// in private old space via `OldAllocator.AllocOld`, bypassing the nursery completely for long-lived DOM / runtime
/// objects (e.g. `Element`, `Node`, `Socket`, `Stream`). 100% HV1-clean and Halo GC traced.
export Inside.AllocOldNativeInstance(mut self, class_id: u32, ext_handle: u64): vm.Error!word.Value {
    entry := self.FindClassEntry(class_id) else { fail vm.RangeError }
    rec := self.env.ss.GetShape(entry.shape_id)
    idx := self.env.s.old.AllocOld(
        self.env.s.c,
        self.env.s.tbl,
        self.env.s.pool,
        mut *self.env.s.bt,
        mut *self.env.s.chunks,
        &*self.env.s.agent_cx,
        entry.cell_size,
        entry.shape_id,
        elements.KindPackedInt32,
        none,
    ) else {
        fail OutOfMemory
    }
    if !InitNativeClassCell(mut self.env, idx, entry.cell_size, entry.class_id, entry.member_count, u32(rec.inline_cap), ext_handle) {
        fail vm.RangeError
    }
    self.classes.instances_allocated = true
    return word.EncodeObject(idx) else { fail vm.RangeError }
}

Inside.FindClassEntry(&self, class_id: u32): ?RegisteredNativeClass {
    for c in self.classes.classes.Items() {
        if c.class_id == class_id {
            return some(c)
        }
    }
    return none
}

/// Returns the cumulative number of slow-path `HostBrandSlotGet`/`HostBrandSlotSet` calls in this agent.
export Inside.BrandSlotSlowCalls(&self): u64 {
    return self.env.jobs.brand_slot_slow_calls
}

/// Returns the cumulative number of direct zero-`VmStack` `fast_ok` host calls dispatched by Helios in this agent.
export Inside.HostFastCalls(&self): u64 {
    return self.env.jobs.host_fast_calls
}

/// Returns the cumulative number of builtin calls (`Array.prototype.push`, `String`) Helios O2's direct builtin leaf
/// ran on its fast path in this agent.
export Inside.BuiltinDirectCalls(&self): u64 {
    return self.env.jobs.builtin_direct_calls
}

/// Returns the cumulative number of `String(int32)` calls Helios O2's dedicated `String(int32)` leaf formatted in this
/// agent.
export Inside.Int32StringCalls(&self): u64 {
    return self.env.jobs.int32_string_calls
}

/// Returns the native `class_id` of `val`, or `none` if `val` is not an `InstanceNativeClass`.
export Inside.NativeClassId(&self, val: word.Value): ?u32 {
    if !word.IsObject(val) {
        return none
    }
    return NativeClassIdOfCell(&self.env, word.RefIndex(val))
}

/// Returns `true` if `val` is an instance of `class_id` or any registered subclass (`O(1)` brand-range check, `B10`).
export Inside.NativeIsInstance(&self, val: word.Value, class_id: u32): bool {
    actual := self.NativeClassId(val) else { return false }
    entry := self.FindClassEntry(class_id) else { return false }
    return entry.brand.Contains(actual)
}

/// Returns the `Member` (or dereferenced `WeakMember`) value at `slot_index` on native instance `obj`.
export Inside.NativeGetSlot(&self, obj: word.Value, slot_index: u32): ?word.Value {
    if !word.IsObject(obj) {
        return none
    }
    idx := word.RefIndex(obj)
    cid := NativeClassIdOfCell(&self.env, idx) else {
        return none
    }
    raw := NativeReadSlotCell(&self.env, idx, slot_index)
    if entry := self.FindClassEntry(cid) {
        if slot_index >= entry.member_count {
            return none
        }
        if slot_index < 64 && ((entry.weak_slot_mask & (u64(1) << slot_index)) != 0) {
            return some(DerefWeakSlotValue(&self.env, raw))
        }
    }
    return some(raw)
}

/// Stores `val` into `Member` (or `InstanceWeakRef`-backed `WeakMember`) `slot_index` on native instance `obj`
/// through Halo's generational/SATB write barrier.
export Inside.NativeSetSlot(mut self, obj: word.Value, slot_index: u32, val: word.Value): bool {
    if !word.IsObject(obj) {
        return false
    }
    idx := word.RefIndex(obj)
    cid := NativeClassIdOfCell(&self.env, idx) else {
        return false
    }
    if entry := self.FindClassEntry(cid) {
        if slot_index >= entry.member_count {
            return false
        }
        if slot_index < 64 && ((entry.weak_slot_mask & (u64(1) << slot_index)) != 0) {
            return NativeWriteWeakSlotObj(mut self.env, obj, slot_index, val)
        }
    }
    return NativeWriteSlotCell(mut self.env, idx, slot_index, val)
}

/// Reads the raw `external_handle` word of native instance `obj`.
export Inside.NativeExternalHandle(&self, obj: word.Value): ?u64 {
    if !word.IsObject(obj) {
        return none
    }
    idx := word.RefIndex(obj)
    if NativeClassIdOfCell(&self.env, idx).IsNone() {
        return none
    }
    sid := self.env.s.bt.CellLoadShapeId(self.env.s.c, idx, cage.ObjectHeaderBytes)
    rec := self.env.ss.GetShape(sid)
    sz := cell.ObjectCellSize(NativeClassInternalWords, u32(rec.inline_cap))
    return some(self.env.s.bt.CellLoadValue(self.env.s.c, idx, sz, OffNativeExternalHandle))
}

/// Runs an iterative embedder GC trace starting from `root` using each class's registered `Trace` callback (`06 N2`).
/// Guaranteed zero call-stack recursion regardless of object-graph depth.
export Inside.TraceNativeGraph(&self, root: word.Value): OutOfMemory!(visited: u32, edges: u32) {
    var sc := try self.a.Sub()
    defer sc.Free()
    var v := EmbedderVisitor.New(&sc)
    v.VisitValue(root)
    for {
        idx := v.PopWork() else { break }
        if cid := NativeClassIdOfCell(&self.env, idx) {
            if entry := self.FindClassEntry(cid) {
                if tr := entry.trace {
                    tr(mut v, &self.env, idx)
                } else {
                    var s: u32 = 0
                    for s < entry.member_count {
                        if s >= 64 || ((entry.weak_slot_mask & (u64(1) << s)) == 0) {
                            v.VisitValue(NativeReadSlotCell(&self.env, idx, s))
                        }
                        s = s +% 1
                    }
                }
            }
        }
    }
    return v.Stats()
}
