// Env-level (`NativeEnv`) primitives for synchronous host functions.
//
// A `fn(env: mut NativeEnv, fp: u64)` host callback has no `Inside`, so an embedder runtime built on Octavian (Velox's
// native `ssrTpl`) could not allocate a branded native instance, read a pre-shaped object slot or a packed array
// element, view string bytes, build an Array from its arguments, or reach per-agent embedder state without
// re-entering script. Every `Inside` twin (`StringViewBytes`, `ObjectShapeId`, `ReadObjectSlotDirect`) delegates here,
// so both faces share one implementation. None of these run script or observe user-visible behaviour: they read only
// own data (no getters, no Proxy traps, no prototype walks), and every reader returns `none` instead of guessing.

import oct_exec.runtime
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.shape
import oct_object.string

/// A registered native class's allocation layout, captured once through `Inside.PrepareNativeAlloc` so a host
/// function can allocate instances with `NativeAllocInstanceInEnv`.
export struct NativeAllocPlan {
    export class_id: u32
    export shape_id: u32
    export cell_size: u64
    export member_count: u32
    export inline_cap: u32
}

/// Sets per-agent embedder data word `slot`; false when `slot >= runtime.EmbedderSlotCount`.
export Inside.SetEmbedderSlot(mut self, slot: u32, val: u64): bool {
    at := Cast[int](slot)
    if at >= runtime.EmbedderSlotCount {
        return false
    }
    self.env.jobs.embedder_slots[at] = val
    return true
}

/// Sets per-agent embedder data word `slot` from a host function, so script can signal its embedder (work queued for
/// the embedder's own loop) without the host function reaching embedder state; false when `slot >= runtime.EmbedderSlotCount`.
export NativeSetEmbedderSlotInEnv(env: mut NativeEnv, slot: u32, val: u64): bool {
    at := Cast[int](slot)
    if at >= runtime.EmbedderSlotCount {
        return false
    }
    env.jobs.embedder_slots[at] = val
    return true
}

/// Reads per-agent embedder data word `slot` from an entered `Inside`; 0 when unset or out of range.
export Inside.EmbedderSlot(&self, slot: u32): u64 {
    return NativeEmbedderSlotInEnv(&self.env, slot)
}

/// Reads per-agent embedder data word `slot` from a host function; 0 when unset or out of range.
export NativeEmbedderSlotInEnv(env: &NativeEnv, slot: u32): u64 {
    at := Cast[int](slot)
    if at >= runtime.EmbedderSlotCount {
        return 0
    }
    return env.jobs.embedder_slots[at]
}

/// Captures registered native class `class_id`'s allocation layout. Marks the class table as having
/// instances, exactly like `AllocNativeInstance`, so no later registration can re-lay out its brand range.
export Inside.PrepareNativeAlloc(mut self, class_id: u32): ?NativeAllocPlan {
    entry := self.FindClassEntry(class_id) else { return none }
    rec := self.env.ss.GetShape(entry.shape_id)
    if !rec.IsValid() || rec.instance_type != cell.InstanceNativeClass {
        return none
    }
    self.classes.instances_allocated = true
    return some(NativeAllocPlan(
        class_id: entry.class_id,
        shape_id: entry.shape_id,
        cell_size: entry.cell_size,
        member_count: entry.member_count,
        inline_cap: u32(rec.inline_cap),
    ))
}

/// Allocates one nursery `InstanceNativeClass` instance from `plan` carrying external handle `ext_handle`
///; `none` on a stale plan (shape no longer a native class of that inline capacity) or allocation failure.
/// May collect: callers must hold every other live value in rooted temps across this call.
export NativeAllocInstanceInEnv(env: mut NativeEnv, plan: &NativeAllocPlan, ext_handle: u64): ?word.Value {
    rec := env.ss.GetShape(plan.shape_id)
    if !rec.IsValid() || rec.instance_type != cell.InstanceNativeClass || u32(rec.inline_cap) != plan.inline_cap {
        return none
    }
    var h := runtime.HeapOf(mut *env.s)
    idx := h.Alloc(plan.cell_size, plan.shape_id, elements.KindPackedInt32) else { return none }
    if !InitNativeClassCell(env, idx, plan.cell_size, plan.class_id, plan.member_count, plan.inline_cap, ext_handle) {
        return none
    }
    enc := word.EncodeObject(idx) else { return none }
    return some(enc)
}

/// Returns the external handle of `val` when it is an `InstanceNativeClass` instance of exactly `class_id`
///; `none` for anything else, so plain data can never pass for a branded instance.
export NativeInstanceHandleInEnv(env: &NativeEnv, val: word.Value, class_id: u32): ?u64 {
    if !word.IsObject(val) {
        return none
    }
    idx := word.RefIndex(val)
    cid := NativeClassIdOfCell(env, idx) else { return none }
    if cid != class_id {
        return none
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    sz := cell.ObjectCellSize(NativeClassInternalWords, u32(rec.inline_cap))
    return some(env.s.bt.CellLoadValue(env.s.c, idx, sz, OffNativeExternalHandle))
}

/// Returns the current `shape_id` of JS object `val`, or `none` if `val` is not an object.
export NativeObjectShapeIdInEnv(env: &NativeEnv, val: word.Value): ?u32 {
    if !word.IsObject(val) {
        return none
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(val), cage.ObjectHeaderBytes)
    return if sid != 0 { some(sid) } else { none }
}

/// O(1) direct own data slot read when `val`'s shape is exactly `expected_shape_id`; `none`
/// on shape mismatch, dictionary/exotic shape, accessor or private slot, or out-of-range slot.
export NativeReadObjectSlotDirectInEnv(env: &NativeEnv, val: word.Value, expected_shape_id: u32, slot_index: u16): ?word.Value {
    if !word.IsObject(val) || expected_shape_id == 0 {
        return none
    }
    obj_idx := word.RefIndex(val)
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj_idx, cage.ObjectHeaderBytes)
    if sid != expected_shape_id {
        return none
    }
    rec := env.ss.GetShape(sid)
    if !rec.IsValid() || rec.instance_type == cell.InstanceSharedStruct || (rec.flags & BadFastReadShapeFlags) != 0 {
        return none
    }
    si := u32(slot_index)
    if si >= u32(rec.prop_count) {
        return none
    }
    d := rec.descriptors.At(si)
    if shape.DescriptorSlot(d) != si || (shape.DescriptorAttrs(d) & (shape.AttrAccessor | shape.AttrPrivate)) != 0 {
        return none
    }
    return ReadObjDataSlot(env, obj_idx, &rec, si)
}

/// Array shapes whose elements a native reader must not touch directly.
const BadPackedArrayShapeFlags: u16 = shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet

/// Returns the `length` of `val` when it is an ordinary `Array` whose elements live in a lattice (non-dictionary)
/// store; `none` otherwise (Proxy, typed arrays, dictionary elements, non-arrays).
export NativePackedArrayLenInEnv(env: mut NativeEnv, val: word.Value): ?u32 {
    if !word.IsObject(val) {
        return none
    }
    idx := word.RefIndex(val)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    // Frozen arrays (Prism's `Object.freeze`d template chunks) keep their element store and only gain the
    // `NoTransitions` integrity shape, so only dictionary and exotic-get shapes leave the fast path here.
    if !rec.IsValid() || rec.instance_type != cell.InstanceArray || (rec.flags & BadPackedArrayShapeFlags) != 0 {
        return none
    }
    h := runtime.HeapOf(mut *env.s)
    if elements.ReadStore(&h, idx).kind == elements.KindDictionary {
        return none
    }
    return some(elements.ArrayLength(&h, idx))
}

/// Returns own element `i` of an array accepted by `NativePackedArrayLenInEnv`, or `none` for a hole, an absent
/// element or a dictionary store: never consults the prototype chain.
export NativePackedArrayAtInEnv(env: mut NativeEnv, val: word.Value, i: u32): ?word.Value {
    if !word.IsObject(val) {
        return none
    }
    idx := word.RefIndex(val)
    h := runtime.HeapOf(mut *env.s)
    if elements.ReadStore(&h, idx).kind == elements.KindDictionary {
        return none
    }
    v := elements.GetElement(&h, idx, i) else { return none }
    return if v == word.Hole { none } else { some(v) }
}

/// Copies every element of an array accepted by `NativePackedArrayLenInEnv` into `out` and returns their count
///: one store read and one cell check for the whole range, where `NativePackedArrayAtInEnv` per element
/// repeats both. `none` when `val` is not such an array, its store is holey, or it has more than `out.Len()`
/// elements. Never consults the prototype chain; allocates nothing, so the words stay valid until the next allocation.
export NativePackedArrayCopyInEnv(env: mut NativeEnv, val: word.Value, out: mut []word.Value): ?u32 {
    n := NativePackedArrayLenInEnv(env, val) else {
        return none
    }
    if Cast[int](n) > out.Len() {
        return none
    }
    idx := word.RefIndex(val)
    h := runtime.HeapOf(mut *env.s)
    if !elements.CopyPackedElements(&h, idx, n, mut *out) {
        return none
    }
    return some(n)
}

/// Allocates a flat JS string holding the UTF-8 bytes `b`: all-ASCII bytes take one SIMD scan and the
/// trusted ASCII store; any other bytes are validated and summarised as `NewFlat` does. `word.Exc` with a TypeError
/// pending for bytes that are not valid UTF-8, a RangeError when the string cannot be allocated.
export NativeBoxUtf8BytesInEnv(env: mut NativeEnv, b: []u8): word.Value {
    idx := env.s.NewFlatUtf8(b) else err {
        return match err {
            string.InvalidWtf8 { runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "host string is not valid UTF-8") }
            _ { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "host string allocation failed") }
        }
    }
    return word.EncodeStringUnchecked(idx)
}

/// Returns a UTF-8 view of string `v` (`Borrowed` on flat valid UTF-8, `Copied` into `copy_arena` otherwise), with
/// lone surrogates replaced by U+FFFD. A borrowed view is valid until the next allocation.
export NativeStringViewBytesInEnv(env: &NativeEnv, v: word.Value, copy_arena: &Arena): OutOfMemory!?CapiStrView from env, copy_arena {
    if !word.IsString(v) {
        return none
    }
    cl := env.s.Cells()
    // a flat string carrying the valid-UTF-8 flag (the common case) is read through one HV4 check.
    if b := cl.FlatUtf8Bytes(word.RefIndex(v)) {
        return some(CapiStrView.Borrowed(bytes: b))
    }
    s := cl.Resolve(word.RefIndex(v))
    // a string carrying the valid-UTF-8 flag is handed out as is (T4). The flag is exact: it comes from a
    // validating summary, survives a concatenation only when both halves carry it, and a slice keeps it only when no
    // surrogate pair is cut (a cut copy clears it, `CopyRange`), so a per-view strict re-scan bought nothing.
    if (cl.Flags(s.idx) & string.FlagUtf8) != 0 {
        if span := cl.SpanIn(s) {
            if b := cl.SpanBytes(span) {
                return some(CapiStrView.Borrowed(bytes: b))
            }
        }
    }
    n := Cast[int](cl.ByteLen(s.idx))
    out := try copy_arena.Slice[u8](n)
    var at := 0
    var leaves := string.NewLeaves(s.idx)
    for {
        span := leaves.Next(cl) else {
            break
        }
        k := Cast[int](span.len)
        cl.ReadBytes(span.idx, span.size, span.off, mut out[at..at + k])
        at += k
    }
    ReplaceLoneSurrogateBytes(mut out[0..at])
    return some(CapiStrView.Copied(bytes: out[0..at]))
}

// Replaces each CESU-8 encoded lone surrogate (`ED A0..BF xx`) in place with U+FFFD (`EF BF BD`).
ReplaceLoneSurrogateBytes(out: mut []u8) {
    var i := 0
    n := out.Len()
    for i + 2 < n {
        if out[i] == 0xED && out[i + 1] >= 0xA0 {
            out[i] = 0xEF
            out[i + 1] = 0xBF
            out[i + 2] = 0xBD
            i += 3
        } else {
            i += 1
        }
    }
}

/// Returns a new `Array` of the current realm holding host-call arguments `from..argc` of frame `fp`, in order
///; a sentinel on allocation failure (pending exception set). The
/// arguments stay rooted in the host frame and the array in a temp across every growing store. `argc` MUST be the
/// count read at host-function entry: temporaries reserved on a native top frame extend its argc cell.
export NativeArgsArrayInEnv(env: mut NativeEnv, fp: u64, from: u32, argc: u32): word.Value {
    arr := runtime.NewArrayIn(env)
    if word.IsSentinel(arr) {
        return arr
    }
    t := runtime.ReserveTopWith(env, &[arr]) else {
        return runtime.Fault(env, OutOfMemory)
    }
    defer runtime.Release(env, t)
    var n: u32 = 0
    for i in from..argc {
        v := runtime.Arg(&*env, fp, i)
        _ = exotic.ArraySetIndex(mut runtime.HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 0)), n, v, true) else err {
            return runtime.Fault(env, err)
        }
        n +%= 1
    }
    return t.Load(&*env.vs, 0)
}

/// Returns the native `class_id` of `val`, or `none` if `val` is not an `InstanceNativeClass`.
export NativeClassIdOfValueInEnv(env: &NativeEnv, val: word.Value): ?u32 {
    if !word.IsObject(val) {
        return none
    }
    return NativeClassIdOfCell(env, word.RefIndex(val))
}

/// Reads `Member` slot `slot` of native instance `val`; `undefined` for non-instances or bad slots.
export NativeReadMemberInEnv(env: &NativeEnv, val: word.Value, slot: u32): word.Value {
    if !word.IsObject(val) || NativeClassIdOfCell(env, word.RefIndex(val)).IsNone() {
        return word.Undefined
    }
    return NativeReadSlotCell(env, word.RefIndex(val), slot)
}

/// Writes `Member` slot `slot` of native instance `val` through the write barrier.
export NativeWriteMemberInEnv(env: mut NativeEnv, val: word.Value, slot: u32, v: word.Value): bool {
    if !word.IsObject(val) || NativeClassIdOfCell(&*env, word.RefIndex(val)).IsNone() {
        return false
    }
    return NativeWriteSlotCell(env, word.RefIndex(val), slot, v)
}

/// Stores `v` into GC-rooted temp slot `slot` of `t`: a host function's way to keep a value alive and
/// relocated across an allocating call.
export NativeTempStore(env: mut NativeEnv, t: &runtime.Temps, slot: u64, v: word.Value) {
    t.Store(mut *env.vs, slot, v)
}

/// Loads the (possibly relocated) value in GC-rooted temp slot `slot` of `t`.
export NativeTempLoad(env: &NativeEnv, t: &runtime.Temps, slot: u64): word.Value {
    return t.Load(&*env.vs, slot)
}
