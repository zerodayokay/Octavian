// Why: generated synchronous host bindings need moving-GC-safe runtime marshaling and zero-copy buffer view helpers.
// What: JsValue, SyncUndefinedVal, SyncExcVal, SyncThrow, SyncEval*, SyncBox*, SyncDecodeStr*, SyncBorrowUnsharedBytes, SyncBorrowSharedBytes*, SyncScratchSub, and SyncMakeHeap.
// How: separates argument coercion from live cage borrows so GC during coercion cannot invalidate words or borrowed byte slices.

import oct_base.bits
import oct_exec.agents
import oct_exec.builtins.buffer
import oct_exec.builtins.typedarray
import oct_exec.runtime
import oct_heap.cage
import oct_heap.cx
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.elements
import oct_object.realm
import oct_object.string
import stdmath = std.math

/// Nominal 8-byte wrapper around a NaN-boxed JS value word for `gen octavian.Bind` parameters and results.
/// Distinct from numeric `u64` at compile-time reflection so JS values pass verbatim without `ToNumber` coercion.
export struct JsValue {
    /// Underlying 64-bit NaN-boxed JS value word.
    export raw: word.Value
}

/// Exported undefined sentinel spliced by `gen octavian.Bind` so downstream callers only need `import octavian`.
export const SyncUndefinedVal: word.Value = word.Undefined
/// Exported exception sentinel spliced by `gen octavian.Bind` so downstream callers only need `import octavian`.
export const SyncExcVal: word.Value = word.Exc
/// Exported JS `null` for host functions returning a tri-state classification.
export const SyncNullVal: word.Value = word.Null

/// Throws JS error `(kind, msg)` on `env` and returns `word.Exc`.
export SyncThrow(env: mut runtime.Env, kind: runtime.ErrorKind, msg: str): word.Value {
    return runtime.ThrowIn(env, kind, msg)
}

/// Returns JS argument `idx` verbatim as a `word.Value`.
export SyncEvalValue(env: &runtime.Env, fp: u64, idx: u32): word.Value {
    return runtime.Arg(env, fp, idx)
}

/// Returns JS argument `idx` verbatim wrapped in nominal `JsValue` (loaded after coercions).
export SyncEvalJsValue(env: &runtime.Env, fp: u64, idx: u32): JsValue {
    return JsValue(raw: runtime.Arg(env, fp, idx))
}

/// Boxes a `bool` to a JS `word.Value`.
export SyncBoxBool(v: bool): word.Value {
    return word.BoxBool(v)
}

/// Boxes an `i32` to a JS `word.Value`.
export SyncBoxI32(v: i32): word.Value {
    return word.BoxInt32(v)
}

/// Boxes a `u32` to a JS `word.Value` (SMI when `<= 0x7FFF_FFFF`, else IEEE-754 f64).
export SyncBoxU32(v: u32): word.Value {
    if v <= 0x7FFF_FFFF {
        return word.BoxInt32(bits.U32AsI32(v))
    }
    return word.Box(f64(v))
}

/// Boxes an `i64` to a JS number `word.Value`.
export SyncBoxI64(v: i64): word.Value {
    if v >= -2147483648 && v <= 2147483647 {
        return word.BoxInt32(Trunc[i32](v))
    }
    return word.Box(Cast[f64](v))
}

/// Boxes a `u64` to a JS number `word.Value`.
export SyncBoxU64(v: u64): word.Value {
    if v <= 0x7FFF_FFFF {
        return word.BoxInt32(Trunc[i32](v))
    }
    return word.Box(Cast[f64](v))
}

/// Boxes an `f64` to a JS number `word.Value`.
export SyncBoxF64(v: f64): word.Value {
    return word.Box(v)
}

/// Allocates a flat JS string from UTF-8 `s` directly in `s_heap` (disjoint from `env.scratch`).
export SyncBoxStrInHeap(s_heap: mut string.StrHeap, s: str): ?word.Value {
    idx := s_heap.NewFlat(s.AsBytes()) else {
        return none
    }
    return some(word.EncodeStringUnchecked(idx))
}

/// Throws JS error `(kind, msg_w)` where `msg_w` is a pre-allocated JS string word.
export SyncThrowWord(env: mut runtime.Env, kind: runtime.ErrorKind, msg_w: word.Value): word.Value {
    if !word.IsString(msg_w) {
        return runtime.ThrowIn(env, kind, "host error")
    }
    var sc := env.scratch.Sub() else {
        return runtime.ThrowIn(env, kind, "host error")
    }
    defer sc.Free()
    flat := env.s.Flatten(word.RefIndex(msg_w)) else {
        return runtime.ThrowIn(env, kind, "host error")
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return runtime.ThrowIn(env, kind, "host error")
    }
    var buf := sc.Slice[u8](Cast[int](span.len)) else {
        return runtime.ThrowIn(env, kind, "host error")
    }
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[..])
    text := str.From(buf[..]) else { "host error" }
    return runtime.ThrowIn(env, kind, text)
}

/// Allocates a flat JS string from UTF-8 `s`, returning `word.Exc` on OOM.
export SyncBoxStr(env: mut runtime.Env, s: str): word.Value {
    idx := env.s.NewFlat(s.AsBytes()) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "host string allocation failed")
    }
    return word.EncodeStringUnchecked(idx)
}

/// Copies `data` into a temporary flat string rooted at `t[slot]` using only `(s_heap, vs)` (disjoint from `env.scratch`).
export SyncStageBytesToTemp(s_heap: mut string.StrHeap, vs: mut stack.VmStack, t: &runtime.Temps, slot: u64, data: []u8): bool {
    idx := s_heap.NewFlat(data) else {
        return false
    }
    t.Store(vs, slot, word.EncodeStringUnchecked(idx))
    return true
}

/// Materializes an `ArrayBuffer` from raw bytes previously staged as a flat string in `t[slot]`.
export SyncBoxStagedBytes(env: mut runtime.Env, t: &runtime.Temps, slot: u64): word.Value {
    sw := t.Load(&*env.vs, slot)
    if !word.IsString(sw) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "host ArrayBuffer stage failed")
    }
    var sc := env.scratch.Sub() else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "host ArrayBuffer scratch failed")
    }
    defer sc.Free()
    cl := env.s.Cells()
    span := cl.SpanOf(word.RefIndex(sw)) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "host ArrayBuffer span failed")
    }
    var buf := sc.Slice[u8](Cast[int](span.len)) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "host ArrayBuffer copy failed")
    }
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[..])
    return SyncBoxBytes(env, buf[..])
}

/// Allocates a fresh `ArrayBuffer` initialized with `data` using a single bulk `CellWriteBytes` copy.
export SyncBoxBytes(env: mut runtime.Env, data: []u8): word.Value {
    n := Cast[u64](data.Len())
    t := runtime.ReserveTop(env, 3) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "host ArrayBuffer root failed")
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    ab := buffer.AllocateArrayBuffer(env, &t, 0, 1, 2, n, false, n)
    if word.IsSentinel(ab) {
        return ab
    }
    if n > 0 {
        ab_idx := word.RefIndex(t.Load(&*env.vs, 1))
        store_idx := buffer.BufferStoreIdx(&*env, ab_idx)
        store_size := buffer.BufferStoreSize(&*env, store_idx)
        _ = env.s.bt.CellWriteBytes(env.s.c, store_idx, store_size, elements.StoreHeaderBytes, data)
    }
    return t.Load(&*env.vs, 1)
}

/// Copies a flattened JS string from `t[temp_slot]` into `a` (replacing lone surrogates with U+FFFD),
/// borrowing ONLY `a` (never `env`, `s_heap`, or `vs`) so returned/thrown slices can outlive `env` borrows.
export SyncDecodeStrCopied(s_heap: &string.StrHeap, vs: &stack.VmStack, a: &Arena, t: &runtime.Temps, temp_slot: u64): ?str from a {
    s_val := t.Load(vs, temp_slot)
    flat := word.RefIndex(s_val)
    cl := s_heap.Cells()
    span := cl.SpanOf(flat) else { return none }
    n := Cast[int](span.len)
    var tmp := a.Slice[u8](n) else { return none }
    cl.ReadBytes(span.idx, span.size, span.off, mut tmp[..])
    var i := 0
    for i + 2 < n {
        if tmp[i] == 0xED && tmp[i + 1] >= 0xA0 {
            tmp[i] = 0xEF
            tmp[i + 1] = 0xBF
            tmp[i + 2] = 0xBD
            i += 3
        } else {
            i += 1
        }
    }
    return some(str.From(tmp[..]) else { "" })
}

/// Disjoint-field variant of `SyncDecodeStrFromTemp`: borrows only `(c, bt, a)`, staying disjoint from
/// `env.s.agent_cx` so `gen octavian.Bind` can combine `&roots.Heap` with `str` without `E0501`.
export SyncDecodeStrFromTempDisjoint(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    vs: &stack.VmStack,
    a: &Arena,
    t: &runtime.Temps,
    temp_slot: u64,
    must_copy: bool,
): ?str from c, bt, a {
    s_val := t.Load(vs, temp_slot)
    flat := word.RefIndex(s_val)
    cl := string.Cells(c: c, bt: bt)
    span := cl.SpanOf(flat) else { return none }
    if !must_copy {
        if raw := cl.SpanBytes(span) {
            var ok := true
            s := str.From(raw) else {
                ok = false
                ""
            }
            if ok {
                return some(s)
            }
        }
    }
    n := Cast[int](span.len)
    var tmp := a.Slice[u8](n) else { return none }
    cl.ReadBytes(span.idx, span.size, span.off, mut tmp[..])
    var i := 0
    for i + 2 < n {
        if tmp[i] == 0xED && tmp[i + 1] >= 0xA0 {
            tmp[i] = 0xEF
            tmp[i + 1] = 0xBF
            tmp[i + 2] = 0xBD
            i += 3
        } else {
            i += 1
        }
    }
    return some(str.From(tmp[..]) else { "" })
}

/// Borrows a flattened JS string from `t[temp_slot]` as a zero-copy UTF-8 `str` when `!may_collect` and valid UTF-8,
/// or copies into `a` replacing lone surrogates with U+FFFD (`06 B7`).
export SyncDecodeStrFromTemp(env: &runtime.Env, a: &Arena, t: &runtime.Temps, temp_slot: u64, must_copy: bool): ?str from env, a {
    return SyncDecodeStrFromTempDisjoint(env.s.c, &*env.s.bt, &*env.vs, a, t, temp_slot, must_copy)
}

/// Plain resolved descriptor for an unshared JS byte buffer argument.
/// Holds zero borrows of `env`, allowing `SyncViewUnsharedBytes` to borrow only disjoint `(c, bt, jobs)`.
export struct SyncUnsharedBytesLoc {
    /// Resolution status: `0` = ok, `1` = `TypeError`, `2` = `RangeError`.
    export err: u32
    /// True when backed by `JobQueue.ext_bytes` rather than an object-cage `LayoutInt32Store`.
    export is_host_ext: bool
    /// Host external buffer id when `is_host_ext` is true.
    export ext_id: u32
    /// Object-cage `LayoutInt32Store` index when `!is_host_ext`.
    export store_idx: u32
    /// Total byte size of `store_idx` when `!is_host_ext`.
    export store_size: u64
    /// Byte offset inside the backing buffer.
    export byte_off: u64
    /// Byte length of the resolved view.
    export byte_len: u64
}

/// Validates and resolves unshared JS byte buffer argument `idx` into a plain `SyncUnsharedBytesLoc` without holding
/// any borrow of `env` across subsequent `&Heap` / slice construction.
export SyncResolveUnsharedBytes(env: &runtime.Env, fp: u64, idx: u32): SyncUnsharedBytesLoc {
    (err, buf_idx, store_idx, byte_off, byte_len) := ResolveUnsharedBytesArg(env, fp, idx)
    if err != 0 {
        return SyncUnsharedBytesLoc(err: err, is_host_ext: false, ext_id: 0, store_idx: 0, store_size: 0, byte_off: 0, byte_len: 0)
    }
    if byte_len == 0 {
        return SyncUnsharedBytesLoc(err: 0, is_host_ext: false, ext_id: 0, store_idx: 0, store_size: 0, byte_off: 0, byte_len: 0)
    }
    if buffer.IsHostExtBuffer(env, buf_idx) {
        return SyncUnsharedBytesLoc(
            err: 0,
            is_host_ext: true,
            ext_id: buffer.BufferExternalMemId(env, buf_idx),
            store_idx: 0,
            store_size: 0,
            byte_off: byte_off,
            byte_len: byte_len,
        )
    }
    if buffer.IsDataStoreBuffer(env, buf_idx) || buffer.IsExternalMemBuffer(env, buf_idx) || store_idx == 0 {
        return SyncUnsharedBytesLoc(err: 1, is_host_ext: false, ext_id: 0, store_idx: 0, store_size: 0, byte_off: 0, byte_len: 0)
    }
    store_size := buffer.BufferStoreSize(env, store_idx)
    return SyncUnsharedBytesLoc(
        err: 0,
        is_host_ext: false,
        ext_id: 0,
        store_idx: store_idx,
        store_size: store_size,
        byte_off: byte_off,
        byte_len: byte_len,
    )
}

/// Borrows a zero-copy `[]u8` slice from `loc` using only disjoint fields `(c, bt, jobs)`.
export SyncViewUnsharedBytes(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    jobs: &runtime.JobQueue,
    loc: SyncUnsharedBytesLoc,
): (err: u32, data: []u8) from c, bt, jobs {
    if loc.err != 0 {
        return (err: loc.err, data: b"")
    }
    if loc.byte_len == 0 {
        return (err: 0, data: b"")
    }
    if loc.is_host_ext {
        bytes := jobs.HostExtViewSlice(loc.ext_id, loc.byte_off, loc.byte_len) else {
            return (err: 1, data: b"")
        }
        return (err: 0, data: bytes)
    }
    bytes := bt.CellBytes(c, loc.store_idx, loc.store_size, elements.StoreHeaderBytes +% loc.byte_off, loc.byte_len) else {
        return (err: 1, data: b"")
    }
    return (err: 0, data: bytes)
}

/// Zero-copy view over an unshared, attached, in-bounds `ArrayBuffer`, `TypedArray`, or `DataView` argument (`B8`/`B9`/).
/// Returns `err = 0` on success (`data` borrows directly from the live cage via `BlockTable.CellBytes` or from
/// `ExternalBytesTable.ViewSlice` — zero copies!), `err = 1` for `TypeError` (non-buffer, detached, OOB, or
/// `SharedArrayBuffer`), or `err = 2` for `RangeError`.
export SyncBorrowUnsharedBytes(env: &runtime.Env, fp: u64, idx: u32): (err: u32, data: []u8) from env {
    loc := SyncResolveUnsharedBytes(env, fp, idx)
    return SyncViewUnsharedBytes(env.s.c, &*env.s.bt, &*env.jobs, loc)
}

/// Plain resolved data-cage span for a `SharedArrayBuffer` (or view over one) argument.
export struct SyncSharedBytesLoc {
    /// Byte offset inside the cluster data cage.
    export offset: u64
    /// Byte length of the shared view.
    export byte_len: u64
}

/// Validates and resolves `val` into a `SyncSharedBytesLoc` without holding any borrow of `env`.
export SyncResolveSharedBytesVal(env: &runtime.Env, val: word.Value): ?SyncSharedBytesLoc {
    if buffer.IsSharedArrayBufferObj(env, val) {
        sab_idx := word.RefIndex(val)
        sv := buffer.SharedBufferView(env, sab_idx)
        return some(SyncSharedBytesLoc(offset: sv.offset, byte_len: sv.byte_len))
    }
    if ta_kind := typedarray.TypedArrayKindOf(env, val) {
        w := typedarray.MakeTypedArrayWithBufferWitnessRecord(env, word.RefIndex(val), ta_kind)
        if !buffer.IsSharedArrayBufferCell(env, w.buf_idx) || typedarray.IsTypedArrayOutOfBounds(&w) {
            return none
        }
        sv := buffer.SharedBufferView(env, w.buf_idx)
        blen := typedarray.TypedArrayByteLength(&w)
        if w.byte_offset > sv.byte_len || blen > sv.byte_len -% w.byte_offset {
            return none
        }
        return some(SyncSharedBytesLoc(offset: sv.offset +% w.byte_offset, byte_len: blen))
    }
    if buffer.IsDataViewObj(env, val) {
        w := buffer.MakeDataViewWithBufferWitnessRecord(env, word.RefIndex(val))
        if !buffer.IsSharedArrayBufferCell(env, w.buf_idx) || buffer.IsDataViewOutOfBounds(&w) {
            return none
        }
        sv := buffer.SharedBufferView(env, w.buf_idx)
        blen := buffer.DataViewWitnessByteLength(&w)
        if w.view_offset > sv.byte_len || blen > sv.byte_len -% w.view_offset {
            return none
        }
        return some(SyncSharedBytesLoc(offset: sv.offset +% w.view_offset, byte_len: blen))
    }
    return none
}

/// Validates and resolves JS argument `idx` into a `SyncSharedBytesLoc` without holding any borrow of `env`.
export SyncResolveSharedBytes(env: &runtime.Env, fp: u64, idx: u32): ?SyncSharedBytesLoc {
    return SyncResolveSharedBytesVal(env, runtime.Arg(env, fp, idx))
}

/// Constructs a `SharedBytes` view from `loc` borrowing ONLY `c: &cage.Cage` (disjoint from `env.s.agent_cx`).
export SyncMakeSharedBytes(c: &cage.Cage, loc: SyncSharedBytesLoc): SharedBytes from c {
    return SharedBytes.New(c, loc.offset, loc.byte_len)
}

/// Resolves a `SharedArrayBuffer` (or `TypedArray` / `DataView` over one) into a tear-free `SharedBytes` view (`B9`).
export SyncBorrowSharedBytesVal(env: &runtime.Env, val: word.Value): ?SharedBytes from env {
    loc := SyncResolveSharedBytesVal(env, val) else { return none }
    return some(SyncMakeSharedBytes(env.s.c, loc))
}

/// Resolves JS argument `idx` into a `SharedBytes` view, returning `none` if it is not a `SharedArrayBuffer` or view over one.
export SyncBorrowSharedBytes(env: &runtime.Env, fp: u64, idx: u32): ?SharedBytes from env {
    return SyncBorrowSharedBytesVal(env, runtime.Arg(env, fp, idx))
}

/// Creates a sub-arena from `env.scratch` for temporary UTF-8 string decoding during a synchronous host call.
export SyncScratchSub(env: &runtime.Env): ?Arena from env {
    a := env.scratch.Sub() else { return none }
    return some(a)
}

/// Builds a `roots.Heap` witness borrowing ONLY `cx_ref: mut cx.Cx` (disjoint from `env.s.c`, `env.s.bt`, `env.jobs`,
/// and `env.scratch`), fixing `gen octavian.Bind` `E0501` when combining `&Heap` with `str`/`[]u8`/`SharedBytes`.
export SyncMakeHeapFromCx(cx_ref: mut cx.Cx, pk: trusted.AgentPoke): ?roots.Heap from cx_ref, pk {
    h := roots.Heap.New(cx_ref, pk) else { return none }
    return some(h)
}

/// Builds a `roots.Heap` witness for a synchronous host function taking `&roots.Heap`.
export SyncMakeHeap(env: mut runtime.Env): ?roots.Heap from env {
    return SyncMakeHeapFromCx(mut *env.s.agent_cx, env.pk)
}

/// Throws a `TypeError` for an invalid `SharedBytes` or `[]u8` buffer argument.
export SyncThrowBufferTypeError(env: mut runtime.Env, msg: str): word.Value {
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
}

/// Zero-`VmStack` `ToBoolean` conversion for `HeliosLeafHostFastIn`.
export SyncFastBool(env: mut runtime.Env, v: word.Value): bool {
    return runtime.ToBoolean(env, v) == word.True
}

/// Zero-`VmStack` `ToInt32` conversion for a Helios `CheckTag(Number)`-guarded JS word.
export SyncFastI32(v: word.Value): i32 {
    if word.IsInt32(v) {
        return word.UnboxInt32(v)
    }
    return bits.U32AsI32(JsF64ToU32(f64.FromBits(v)))
}

/// Zero-`VmStack` `ToUint32` conversion for a Helios `CheckTag(Number)`-guarded JS word.
export SyncFastU32(v: word.Value): u32 {
    if word.IsInt32(v) {
        return Trunc[u32](word.UnboxInt32(v))
    }
    return JsF64ToU32(f64.FromBits(v))
}

/// Zero-`VmStack` truncating `i64` conversion for a Helios `CheckTag(Number)`-guarded JS word.
export SyncFastI64(v: word.Value): i64 {
    if word.IsInt32(v) {
        return i64(word.UnboxInt32(v))
    }
    d := f64.FromBits(v)
    if stdmath.IsNan(d) || stdmath.IsInf(d) {
        return 0
    }
    return bits.ClampF64ToI64(TruncF64(d))
}

/// Zero-`VmStack` saturating `u64` conversion for a Helios `CheckTag(Number)`-guarded JS word.
export SyncFastU64(v: word.Value): u64 {
    if word.IsInt32(v) {
        iv := word.UnboxInt32(v)
        return if iv < 0 { 0 } else { Cast[u64](iv) }
    }
    d := f64.FromBits(v)
    if stdmath.IsNan(d) || stdmath.IsInf(d) || d <= 0.0 {
        return 0
    }
    return bits.ClampF64ToU64(TruncF64(d))
}

/// Zero-`VmStack` `f64` conversion for a Helios `CheckTag(Number)`-guarded JS word.
export SyncFastF64(v: word.Value): f64 {
    return JsNumberAsF64(v)
}

/// Zero-`VmStack` `JsValue` wrapper for `HeliosLeafHostFastIn`.
export SyncFastJsValue(v: word.Value): JsValue {
    return JsValue(raw: v)
}

/// Zero-`VmStack` string flattening for a Helios `CheckTag(String)`-guarded JS word.
/// Returns the flat string cell index without holding any borrow of `env`.
export SyncFastFlattenStr(env: mut runtime.Env, v: word.Value): ?u32 {
    if !word.IsString(v) {
        return none
    }
    idx := word.RefIndex(v)
    if env.s.Cells().SpanOf(idx).IsSome() {
        return some(idx)
    }
    flat := env.s.Flatten(idx) else { return none }
    return some(flat)
}

const SyncUtf8SurrogateLead: u8 = 0xED
const SyncUtf8SurrogateLow: u8 = 0xA0
const SyncUtf8Repl0: u8 = 0xEF
const SyncUtf8Repl1: u8 = 0xBF
const SyncUtf8Repl2: u8 = 0xBD

/// Constructs a synchronous `HostFnDesc` (`06 B6`).
export MakeSyncHostFnDesc(
    name: str,
    arity: u32,
    may_throw: bool,
    may_collect: bool,
    may_run_script: bool,
    fast_ok: bool,
): HostFnDesc {
    return HostFnDesc(
        name: name,
        arity: arity,
        may_throw: may_throw,
        may_collect: may_collect,
        may_run_script: may_run_script,
        fast_ok: fast_ok,
        blocking: false,
    )
}

/// Constructs a `SyncHostFnBinding` without a direct Helios fast-call trampoline.
export MakeSyncHostFnBinding(desc: HostFnDesc, slow: runtime.NativeFn, has_fast: bool): SyncHostFnBinding {
    return SyncHostFnBinding(desc: desc, slow: slow, has_fast: has_fast, arg_guards: 0, fast_call: none)
}

/// Constructs a `SyncHostFnBinding` carrying an optional zero-`VmStack` Helios fast-call trampoline.
export MakeSyncHostFnBindingFull(
    desc: HostFnDesc,
    slow: runtime.NativeFn,
    has_fast: bool,
    fast_call: ?HostFastFn,
    arg_guards: u64,
): SyncHostFnBinding {
    return SyncHostFnBinding(desc: desc, slow: slow, has_fast: has_fast, arg_guards: arg_guards, fast_call: fast_call)
}

/// Constructs a plain `HostFnBinding` for a synchronous host function carrying an optional direct Helios fast-call
/// trampoline and per-argument tag guard mask.
export MakeSyncHostFnBindingFast(
    desc: HostFnDesc,
    slow: runtime.NativeFn,
    fast_call: ?HostFastFn,
    arg_guards: u64,
): HostFnBinding {
    return agents.MakeSyncHostFnBindingFast(desc, slow, fast_call, arg_guards)
}

/// Constructs a plain `HostFnBinding` for a synchronous host function (`blocking: false`, `blocking_work: none`).
export MakeSyncHostFnBindingRaw(desc: HostFnDesc, slow: runtime.NativeFn): HostFnBinding {
    return MakeSyncHostFnBindingFast(desc, slow, none, 0)
}

/// Reserves GC-rooted temporary slots seeded with `args` for multi-string / `str+JsValue` `<Fn>FastCall` trampolines.
export SyncFastReserve(env: mut runtime.Env, args: []u64): ?runtime.Temps {
    return runtime.ReserveTopWith(env, args)
}

/// Releases GC-rooted temporary slots acquired by `SyncFastReserve`.
export SyncFastRelease(env: mut runtime.Env, t: runtime.Temps) {
    runtime.Release(env, t)
}

/// Flattens string at rooted temp slot `idx` in-place so moving GC updates all peer slots.
export SyncFastFlattenInto(env: mut runtime.Env, t: &runtime.Temps, idx: u64): bool {
    fl := SyncFastFlattenStr(env, t.Load(&*env.vs, idx)) else { return false }
    t.Store(mut *env.vs, idx, word.EncodeStringUnchecked(fl))
    return true
}

/// Loads a GC-rooted `JsValue` from temp slot `idx` after string flattening completes.
export SyncFastLoadJsValue(vs: &stack.VmStack, t: &runtime.Temps, idx: u64): JsValue {
    return JsValue(raw: t.Load(vs, idx))
}

/// Decodes a previously flattened string from rooted temp slot `idx`, borrowing only disjoint `(c, bt, vs, a)`.
export SyncFastDecodeTemp(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    vs: &stack.VmStack,
    a: &Arena,
    t: &runtime.Temps,
    idx: u64,
    must_copy: bool,
): ?str from c, bt, a {
    v := t.Load(vs, idx)
    if !word.IsString(v) {
        return none
    }
    return SyncFastDecodeFlatStr(c, bt, a, word.RefIndex(v), must_copy)
}

/// Zero-`VmStack` UTF-8 string decode from a flat string cell index, borrowing only disjoint `(c, bt, a)`.
export SyncFastDecodeFlatStr(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    a: &Arena,
    flat: u32,
    must_copy: bool,
): ?str from c, bt, a {
    cl := string.Cells(c: c, bt: bt)
    span := cl.SpanOf(flat) else { return none }
    if !must_copy {
        if raw := cl.SpanBytes(span) {
            var ok := true
            s := str.From(raw) else {
                ok = false
                ""
            }
            if ok {
                return some(s)
            }
        }
    }
    n := Cast[int](span.len)
    var tmp := a.Slice[u8](n) else { return none }
    cl.ReadBytes(span.idx, span.size, span.off, mut tmp[..])
    var i := 0
    for i + 2 < n {
        if tmp[i] == SyncUtf8SurrogateLead && tmp[i + 1] >= SyncUtf8SurrogateLow {
            tmp[i] = SyncUtf8Repl0
            tmp[i + 1] = SyncUtf8Repl1
            tmp[i + 2] = SyncUtf8Repl2
            i += 3
        } else {
            i += 1
        }
    }
    return some(str.From(tmp[..]) else { "" })
}
