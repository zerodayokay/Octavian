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
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.shape
import oct_object.string
import std.simd

const MaxThinHops: int = 3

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

/// Allocates one nursery `InstanceNativeClass` instance from `plan` with slot 0 initialized to the flat UTF-8
/// string built from `env.embed_buf.Items()`, slot 1 initialized to `s1`, and external handle `ext_handle`.
/// Does not clear `env.embed_buf`. May collect: `s1` is GC-rooted across both allocations.
export NativeAllocInstance2FromEmbedBufInEnv(
    env: mut NativeEnv,
    plan: &NativeAllocPlan,
    ext_handle: u64,
    s1: word.Value,
): ?word.Value {
    if plan.member_count < 2 || plan.inline_cap < 2 {
        return none
    }
    rec := env.ss.GetShape(plan.shape_id)
    if !rec.IsValid() || rec.instance_type != cell.InstanceNativeClass || u32(rec.inline_cap) != plan.inline_cap {
        return none
    }
    t := runtime.ReserveTopWith(env, &[s1, word.Undefined]) else {
        return none
    }
    defer runtime.Release(env, t)
    str_idx := env.s.NewFlatUtf8(env.embed_buf.Items()) else {
        return none
    }
    t.Store(mut *env.vs, 1, word.EncodeStringUnchecked(str_idx))
    var h := runtime.HeapOf(mut *env.s)
    idx := h.Alloc(plan.cell_size, plan.shape_id, elements.KindPackedInt32) else {
        return none
    }
    s0_cur := t.Load(&*env.vs, 1)
    s1_cur := t.Load(&*env.vs, 0)
    if !InitNativeClassCellWith2(env, idx, plan.cell_size, plan.class_id, plan.member_count, plan.inline_cap, ext_handle, true, s0_cur, s1_cur) {
        return none
    }
    enc := word.EncodeObject(idx) else { return none }
    return some(enc)
}

/// Allocates one nursery `InstanceNativeClass` instance from `plan` carrying external handle `ext_handle`
/// and writing initial inline member slots 0 and 1 directly during cell initialization (avoiding two
/// `NativeWriteMemberInEnv` HV4 checks). Returns `none` on a stale plan, `member_count < 2`, or allocation failure.
export NativeAllocInstance2InEnv(
    env: mut NativeEnv,
    plan: &NativeAllocPlan,
    ext_handle: u64,
    s0: word.Value,
    s1: word.Value,
): ?word.Value {
    if plan.member_count < 2 || plan.inline_cap < 2 {
        return none
    }
    rec := env.ss.GetShape(plan.shape_id)
    if !rec.IsValid() || rec.instance_type != cell.InstanceNativeClass || u32(rec.inline_cap) != plan.inline_cap {
        return none
    }
    t := runtime.ReserveTopWith(env, &[s0, s1]) else { return none }
    defer runtime.Release(env, t)
    var h := runtime.HeapOf(mut *env.s)
    idx := h.Alloc(plan.cell_size, plan.shape_id, elements.KindPackedInt32) else { return none }
    if !InitNativeClassCellWith2(env, idx, plan.cell_size, plan.class_id, plan.member_count, plan.inline_cap, ext_handle, true, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1)) {
        return none
    }
    enc := word.EncodeObject(idx) else { return none }
    return some(enc)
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
    or0 := env.s.bt.ReadCell(env.s.c, word.RefIndex(val), cage.ObjectHeaderBytes) else {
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
    if Trunc[u32](or1.Value(OffNativeClassMeta)) != class_id {
        return none
    }
    return some(or1.Value(OffNativeExternalHandle))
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
    or0 := env.s.bt.ReadCell(env.s.c, word.RefIndex(val), cage.ObjectHeaderBytes) else {
        return none
    }
    sid := or0.U32(cage.OffShapeId)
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
    return ReadObjDataSlotFromReader(env, &or0, &rec, si)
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
    if !word.IsObject(val) {
        return none
    }
    if !word.IsObject(val) {
        return none
    }
    obj_idx := word.RefIndex(val)
    if or0 := env.s.bt.ReadCell(env.s.c, obj_idx, elements.ArrayLengthEnd) {
        rec := env.ss.GetShape(or0.U32(cage.OffShapeId))
        if !rec.IsValid() || rec.instance_type != cell.InstanceArray || (rec.flags & BadPackedArrayShapeFlags) != 0 {
            return none
        }
        kind := or0.U8(cage.OffAux8) & cage.KindMask
        if kind == elements.KindDictionary {
            return none
        }
    } else {
        return none
    }
    h := runtime.HeapOf(mut *env.s)
    n := elements.ArrayLength(&h, obj_idx)
    if Cast[int](n) > out.Len() {
        return none
    }
    if !elements.CopyPackedElements(&h, obj_idx, n, mut *out) {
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

/// Return status of `NativeAppendStringBytesToEmbedBuf`: UTF-8 bytes appended cleanly.
export const EmbedBufOk: i32 = 0
/// Return status of `NativeAppendStringBytesToEmbedBuf`: `v` is not a readable JS string.
export const EmbedBufNotString: i32 = -1
/// Return status of `NativeAppendStringBytesToEmbedBuf`: growing `env.embed_buf` ran out of memory.
export const EmbedBufOutOfMemory: i32 = -2

const HtmlSimd32: int = 32
const HtmlSimdWidth: int = 16
const HtmlSwarBytes: int = 8
const HtmlEscapeSlack: int = 8
const HtmlByteQuot: u8 = 0x22
const HtmlByteAmp: u8 = 0x26
const HtmlByteApos: u8 = 0x27
const HtmlByteLt: u8 = 0x3C
const HtmlByteGt: u8 = 0x3E
// Exact 2-character bitmasks: `(b & 0xFE) == 0x26` iff `&`/`'`; `(b & 0xFD) == 0x3C` iff `<`/`>`.
const HtmlMaskAmpApos: u8 = 0xFE
const HtmlMaskLtGt: u8 = 0xFD
const HtmlSwarLo8: u64 = 0x0101_0101_0101_0101
const HtmlSwarHi8: u64 = 0x8080_8080_8080_8080
const HtmlSwarQuot8: u64 = 0x2222_2222_2222_2222
const HtmlSwarAmp8: u64 = 0x2626_2626_2626_2626
const HtmlSwarLt8: u64 = 0x3C3C_3C3C_3C3C_3C3C
const HtmlSwarMaskAmp8: u64 = 0xFEFE_FEFE_FEFE_FEFE
const HtmlSwarMaskLt8: u64 = 0xFDFD_FDFD_FDFD_FDFD
const HtmlSwarPad8: u64 = 0x4040_4040_4040_4040
const HtmlEntityAmp: []u8 = b"&amp;"
const HtmlEntityLt: []u8 = b"&lt;"
const HtmlEntityGt: []u8 = b"&gt;"
const HtmlEntityQuot: []u8 = b"&quot;"
const HtmlEntityApos: []u8 = b"&#39;"

// True iff any byte in 8-byte little-endian word `w` is `&`, `<`, `>`, `"`, or `'`.
HtmlWordHasSpecial(w: u64): bool {
    xq := w ^ HtmlSwarQuot8
    xa := (w & HtmlSwarMaskAmp8) ^ HtmlSwarAmp8
    xl := (w & HtmlSwarMaskLt8) ^ HtmlSwarLt8
    m := (((xq -% HtmlSwarLo8) & ~xq) | ((xa -% HtmlSwarLo8) & ~xa) | ((xl -% HtmlSwarLo8) & ~xl)) & HtmlSwarHi8
    return m != 0
}

// Loads 8 little-endian bytes from `bs[i..i+8]`.
HtmlLoadU64(bs: []u8, i: int): u64 {
    return u64(bs[i]) |
        (u64(bs[i + 1]) << 8) |
        (u64(bs[i + 2]) << 16) |
        (u64(bs[i + 3]) << 24) |
        (u64(bs[i + 4]) << 32) |
        (u64(bs[i + 5]) << 40) |
        (u64(bs[i + 6]) << 48) |
        (u64(bs[i + 7]) << 56)
}

// Scans `bs[start..]` with 32/16-lane 3-mask SIMD and 8-byte SWAR for `&`, `<`, `>`, `"`, `'`, returning first hit or `bs.Len()`.
FindNextHtmlSpecial(bs: []u8, start: int): int {
    n := bs.Len()
    var i := start
    if i + HtmlSimd32 <= n {
        v32_quot := simd.Vec[u8, HtmlSimd32].Splat(HtmlByteQuot)
        v32_mamp := simd.Vec[u8, HtmlSimd32].Splat(HtmlMaskAmpApos)
        v32_amp := simd.Vec[u8, HtmlSimd32].Splat(HtmlByteAmp)
        v32_mlt := simd.Vec[u8, HtmlSimd32].Splat(HtmlMaskLtGt)
        v32_lt := simd.Vec[u8, HtmlSimd32].Splat(HtmlByteLt)
        for i + HtmlSimd32 <= n {
            chunk := simd.Vec[u8, HtmlSimd32].FromSlice(bs, i)
            m := (chunk == v32_quot) | ((chunk & v32_mamp) == v32_amp) | ((chunk & v32_mlt) == v32_lt)
            if off := m.FirstSet() {
                return i + off
            }
            i += HtmlSimd32
        }
    }
    if i + HtmlSimdWidth <= n {
        v16_quot := simd.Vec[u8, HtmlSimdWidth].Splat(HtmlByteQuot)
        v16_mamp := simd.Vec[u8, HtmlSimdWidth].Splat(HtmlMaskAmpApos)
        v16_amp := simd.Vec[u8, HtmlSimdWidth].Splat(HtmlByteAmp)
        v16_mlt := simd.Vec[u8, HtmlSimdWidth].Splat(HtmlMaskLtGt)
        v16_lt := simd.Vec[u8, HtmlSimdWidth].Splat(HtmlByteLt)
        for i + HtmlSimdWidth <= n {
            chunk := simd.Vec[u8, HtmlSimdWidth].FromSlice(bs, i)
            m := (chunk == v16_quot) | ((chunk & v16_mamp) == v16_amp) | ((chunk & v16_mlt) == v16_lt)
            if off := m.FirstSet() {
                return i + off
            }
            i += HtmlSimdWidth
        }
    }
    if i + HtmlSwarBytes <= n {
        w := HtmlLoadU64(bs, i)
        if !HtmlWordHasSpecial(w) {
            i += HtmlSwarBytes
        }
    }
    for i < n {
        b := bs[i]
        if b <= HtmlByteGt && (b == HtmlByteQuot || (b & HtmlMaskAmpApos) == HtmlByteAmp || (b & HtmlMaskLtGt) == HtmlByteLt) {
            return i
        }
        i += 1
    }
    return n
}

AppendHtmlEscapedBytes(out: mut List[u8], bs: []u8): OutOfMemory!void {
    n := bs.Len()
    first := FindNextHtmlSpecial(bs, 0)
    if first == n {
        try out.Extend(bs)
        return
    }
    try out.Reserve(n +% HtmlEscapeSlack)
    var run := 0
    var i := first
    for {
        if i > run {
            try out.Extend(bs[run..i])
        }
        b := bs[i]
        if b == HtmlByteAmp {
            try out.Extend(HtmlEntityAmp)
        } else if b == HtmlByteLt {
            try out.Extend(HtmlEntityLt)
        } else if b == HtmlByteGt {
            try out.Extend(HtmlEntityGt)
        } else if b == HtmlByteQuot {
            try out.Extend(HtmlEntityQuot)
        } else {
            try out.Extend(HtmlEntityApos)
        }
        i += 1
        run = i
        if i >= n {
            break
        }
        next := FindNextHtmlSpecial(bs, i)
        if next == n {
            try out.Extend(bs[run..n])
            break
        }
        i = next
    }
}

AppendEmbedBufChunk(out: mut List[u8], bs: []u8, html_escape: bool): OutOfMemory!void {
    if !html_escape {
        try out.Extend(bs)
        return
    }
    try AppendHtmlEscapedBytes(mut *out, bs)
}

// Appends the low `n` (`1..8`) bytes of little-endian word `w` directly into `out`.
AppendShortWordBytes(out: mut List[u8], w: u64, n: int): OutOfMemory!void {
    try out.Reserve(n)
    var cur := w
    for _ in 0..n {
        try out.Push(Trunc[u8](cur))
        cur = cur >> 8
    }
}

/// Appends the raw or HTML-escaped (`&`, `<`, `>`, `"`, `'`) UTF-8 bytes of JS string `v` directly from `env.s`
/// into `env.embed_buf` with zero `Arena.Sub` and zero intermediate `List[u8]`, replacing lone surrogates with U+FFFD.
/// Returns `EmbedBufOk` (`0`), `EmbedBufNotString` (`-1`), or `EmbedBufOutOfMemory` (`-2`, rewinding `env.embed_buf`).
export NativeAppendStringBytesToEmbedBuf(env: mut NativeEnv, v: word.Value, html_escape: bool): i32 {
    if !word.IsString(v) {
        return EmbedBufNotString
    }
    orig_len := env.embed_buf.Len()
    cl := env.s.Cells()
    var cur := word.RefIndex(v)
    for _ in 0..MaxThinHops {
        r := cl.bt.ReadCell(cl.c, cur, string.FixedCellBytes) else {
            return EmbedBufNotString
        }
        form := r.U32(cage.OffShapeId)
        if form == string.FormThin {
            cur = r.U32(string.OffRef)
            continue
        }
        is_utf8 := (r.U8(cage.OffAux8) & string.FlagUtf8) != 0
        if form == string.FormFlat {
            n := u64(r.U32(string.OffByteLen))
            if n == 0 {
                return EmbedBufOk
            }
            if n <= u64(HtmlSwarBytes) && is_utf8 {
                w := r.Value(string.OffData)
                if !html_escape {
                    AppendShortWordBytes(mut *env.embed_buf, w, Cast[int](n)) else {
                        env.embed_buf.Truncate(orig_len)
                        return EmbedBufOutOfMemory
                    }
                    return EmbedBufOk
                }
                wc := if n < u64(HtmlSwarBytes) {
                    mask := (u64(1) << (n << 3)) -% 1
                    (w & mask) | (HtmlSwarPad8 & ~mask)
                } else {
                    w
                }
                if !HtmlWordHasSpecial(wc) {
                    AppendShortWordBytes(mut *env.embed_buf, w, Cast[int](n)) else {
                        env.embed_buf.Truncate(orig_len)
                        return EmbedBufOutOfMemory
                    }
                    return EmbedBufOk
                }
            }
            full := r.Resize(string.FlatCellSize(n)) else {
                return EmbedBufNotString
            }
            b := cl.bt.ReaderBytes(&full, string.OffData, n) else {
                return EmbedBufNotString
            }
            AppendEmbedBufChunk(mut *env.embed_buf, b, html_escape) else {
                env.embed_buf.Truncate(orig_len)
                return EmbedBufOutOfMemory
            }
            if !is_utf8 {
                ReplaceLoneSurrogateBytes(mut env.embed_buf.ItemsMut()[orig_len..])
            }
            return EmbedBufOk
        }
        if form == string.FormSlice {
            slice_off := u64(r.U32(string.OffWord3))
            slice_len := u64(r.U32(string.OffByteLen))
            if slice_len == 0 {
                return EmbedBufOk
            }
            var p := r.U32(string.OffRef)
            for _ in 0..MaxThinHops {
                pr := cl.bt.ReadCell(cl.c, p, string.FixedCellBytes) else {
                    return EmbedBufNotString
                }
                pform := pr.U32(cage.OffShapeId)
                if pform == string.FormThin {
                    p = pr.U32(string.OffRef)
                    continue
                }
                if pform != string.FormFlat {
                    break
                }
                pn := u64(pr.U32(string.OffByteLen))
                pfull := pr.Resize(string.FlatCellSize(pn)) else {
                    return EmbedBufNotString
                }
                b := cl.bt.ReaderBytes(&pfull, string.OffData +% slice_off, slice_len) else {
                    return EmbedBufNotString
                }
                AppendEmbedBufChunk(mut *env.embed_buf, b, html_escape) else {
                    env.embed_buf.Truncate(orig_len)
                    return EmbedBufOutOfMemory
                }
                if !is_utf8 {
                    ReplaceLoneSurrogateBytes(mut env.embed_buf.ItemsMut()[orig_len..])
                }
                return EmbedBufOk
            }
            break
        }
        if form != string.FormRope {
            return EmbedBufNotString
        }
        var leaves := string.NewLeaves(cur)
        for {
            span := leaves.Next(cl) else {
                break
            }
            b := cl.SpanBytes(span) else {
                env.embed_buf.Truncate(orig_len)
                return EmbedBufNotString
            }
            AppendEmbedBufChunk(mut *env.embed_buf, b, html_escape) else {
                env.embed_buf.Truncate(orig_len)
                return EmbedBufOutOfMemory
            }
        }
        if !is_utf8 {
            ReplaceLoneSurrogateBytes(mut env.embed_buf.ItemsMut()[orig_len..])
        }
        return EmbedBufOk
    }
    // Fallback for deeper thin chains or non-flat slice parents.
    s := cl.Resolve(word.RefIndex(v))
    is_utf8 := (cl.Flags(s.idx) & string.FlagUtf8) != 0
    var leaves := string.NewLeaves(s.idx)
    for {
        span := leaves.Next(cl) else {
            break
        }
        b := cl.SpanBytes(span) else {
            env.embed_buf.Truncate(orig_len)
            return EmbedBufNotString
        }
        AppendEmbedBufChunk(mut *env.embed_buf, b, html_escape) else {
            env.embed_buf.Truncate(orig_len)
            return EmbedBufOutOfMemory
        }
    }
    if !is_utf8 {
        ReplaceLoneSurrogateBytes(mut env.embed_buf.ItemsMut()[orig_len..])
    }
    return EmbedBufOk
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
    if !word.IsObject(val) {
        return word.Undefined
    }
    or0 := env.s.bt.ReadCell(env.s.c, word.RefIndex(val), cage.ObjectHeaderBytes) else {
        return word.Undefined
    }
    sid := or0.U32(cage.OffShapeId)
    if sid < trusted.FirstDynamicShapeId {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceNativeClass || slot >= u32(rec.inline_cap) {
        return word.Undefined
    }
    or1 := or0.Resize(cell.ObjectCellSize(NativeClassInternalWords, u32(rec.inline_cap))) else {
        return word.Undefined
    }
    return or1.Value(NativeMemberSlotOffset(slot))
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

/// Walks active JS stack frames below native frame `fp` and returns the host-assigned
/// `mod_id` of the nearest caller belonging to a host ES module (`mod_id != 0`), or `0`
/// when called from classic script/eval or with no host module frame on the stack.
export NativeCallerModuleIdInEnv(env: mut NativeEnv, fp: u64): u32 {
    var frames: [runtime.MaxStackFrames]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: 0); runtime.MaxStackFrames]
    n := runtime.WalkStackBelow(&*env, fp, word.Undefined, none, mut frames)
    for i in 0..n {
        mid := runtime.LookupHostModuleIdForFn(env, frames[i].fn_index)
        if mid != 0 {
            return mid
        }
    }
    return 0
}
