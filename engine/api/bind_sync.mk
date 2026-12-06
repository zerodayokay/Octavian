// Why: generated synchronous host bindings need moving-GC-safe runtime marshaling and zero-copy buffer view helpers.
// What: JsValue, SyncUndefinedVal, SyncExcVal, SyncThrow, SyncEval*, SyncBox*, SyncDecodeStr*, SyncBorrowUnsharedBytes, SyncBorrowSharedBytes*, SyncScratchSub, and SyncMakeHeap.
// How: separates argument coercion from live cage borrows so GC during coercion cannot invalidate words or borrowed byte slices.

import oct_base.bits
import oct_exec.builtins.buffer
import oct_exec.builtins.typedarray
import oct_exec.runtime
import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import oct_object.elements
import oct_object.realm
import oct_object.string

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

/// Borrows a flattened JS string from `t[temp_slot]` as a zero-copy UTF-8 `str` when `!may_collect` and valid UTF-8,
/// or copies into `a` replacing lone surrogates with U+FFFD.
export SyncDecodeStrFromTemp(env: &runtime.Env, a: &Arena, t: &runtime.Temps, temp_slot: u64, must_copy: bool): ?str from env, a {
    s_val := t.Load(&*env.vs, temp_slot)
    flat := word.RefIndex(s_val)
    cl := env.s.Cells()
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

/// Zero-copy view over an unshared, attached, in-bounds `ArrayBuffer`, `TypedArray`, or `DataView` argument.
/// Returns `err = 0` on success (`data` borrows directly from the live cage via `BlockTable.CellBytes` — zero copies!),
/// `err = 1` for `TypeError` (non-buffer, detached, OOB, or `SharedArrayBuffer`), or `err = 2` for `RangeError`.
export SyncBorrowUnsharedBytes(env: &runtime.Env, fp: u64, idx: u32): (err: u32, data: []u8) from env {
    (err, store_idx, byte_off, byte_len) := ResolveUnsharedBytesArg(env, fp, idx)
    if err != 0 {
        return (err: err, data: b"")
    }
    if byte_len == 0 {
        return (err: 0, data: b"")
    }
    store_size := buffer.BufferStoreSize(env, store_idx)
    bytes := env.s.bt.CellBytes(env.s.c, store_idx, store_size, elements.StoreHeaderBytes +% byte_off, byte_len) else {
        return (err: 1, data: b"")
    }
    return (err: 0, data: bytes)
}

/// Resolves a `SharedArrayBuffer` (or `TypedArray`, `DataView` over one) into a tear-free `SharedBytes` view.
export SyncBorrowSharedBytesVal(env: &runtime.Env, val: word.Value): ?SharedBytes from env {
    if buffer.IsSharedArrayBufferObj(env, val) {
        sab_idx := word.RefIndex(val)
        sv := buffer.SharedBufferView(env, sab_idx)
        return some(SharedBytes.New(env.s.c, sv.offset, sv.byte_len))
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
        return some(SharedBytes.New(env.s.c, sv.offset +% w.byte_offset, blen))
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
        return some(SharedBytes.New(env.s.c, sv.offset +% w.view_offset, blen))
    }
    return none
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

/// Builds a `roots.Heap` witness for a synchronous host function taking `&roots.Heap`.
export SyncMakeHeap(env: mut runtime.Env): ?roots.Heap from env {
    h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else { return none }
    return some(h)
}

/// Throws a `TypeError` for an invalid `SharedBytes` or `[]u8` buffer argument.
export SyncThrowBufferTypeError(env: mut runtime.Env, msg: str): word.Value {
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
}
