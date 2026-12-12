// WebAssembly Web API streaming compilation & instantiation (`WebAssembly.compileStreaming`,
// `WebAssembly.instantiateStreaming`): full two-stage Promise reaction chaining
// using `runtime.PromiseResolve` and `runtime.PerformPromiseThen` with Response validation
// (`ok`/`status` 200..299, `headers.get("content-type")` exactly `application/wasm` after trimming HTTP tab/space,
// failing closed without headers, or `BufferSource` compat).
// 100% pure safe Mk (zero unsafe); strict CS38 moving-GC rooting throughout.

import builtins.buffer
import builtins.object
import builtins.typedarray
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.realm
import oct_object.shape
import runtime
import std.math

// Internal capture tags for two-stage streaming Promise reaction closures.
const StreamKindStage1Fulfill: i32 = 1
const StreamKindStage2Fulfill: i32 = 2
const StreamKindRejectOuter: i32 = 3

// Mode tags distinguishing `compileStreaming` vs `instantiateStreaming`.
const StreamModeCompile: i32 = 0
const StreamModeInstantiate: i32 = 1

// Capture counts and slot indices for streaming reaction closures.
const StreamFulfillCaptures: u32 = 4
const StreamRejectCaptures: u32 = 2
const StreamCapKind: u32 = 0
const StreamCapMode: u32 = 1
const StreamCapOuterPromise: u32 = 2
const StreamCapImportObj: u32 = 3
const StreamRejectCapOuterPromise: u32 = 1

// HTTP Response validation constants (WebAssembly Web API spec).
const HttpStatusOkMin: f64 = 200.0
const HttpStatusOkExclusiveMax: f64 = 300.0
const AsciiSpace: u8 = 0x20
const AsciiTab: u8 = 0x09
const AsciiUpperA: u8 = 0x41
const AsciiUpperZ: u8 = 0x5A
const AsciiLowerOffset: u8 = 0x20
// The only MIME type a streamed WebAssembly response may carry (lowercase; matched byte-case-insensitively).
const WasmMimeType: str = "application/wasm"

// Temps slot layouts for `StartStreamingBody`.
const StartCapSlot: u64 = 0
const StartImportSlot: u64 = 3
const StartResolveBase: u64 = 4
const StartResolveArgSlot: u64 = 7
const StartThenBase: u64 = 8
const StartThenFulfillSlot: u64 = 9
const StartThenRejectSlot: u64 = 10
const StartNoCapSlot: u64 = 11
const StreamStartTemps: u64 = 14

// Temps slot layouts for `StreamStage1FulfillBody`.
const S1CapSlot: u64 = 0
const S1ImportSlot: u64 = 3
const S1SrcSlot: u64 = 4
const S1Tmp0Slot: u64 = 5
const S1Tmp1Slot: u64 = 6
const S1Tmp2Slot: u64 = 7
const S1ResolveBase: u64 = 8
const S1ResolveArgSlot: u64 = 11
const S1ThenBase: u64 = 12
const S1ThenFulfillSlot: u64 = 13
const S1ThenRejectSlot: u64 = 14
const S1NoCapSlot: u64 = 15
const StreamStage1Temps: u64 = 18

// Temps slot layouts for `StreamStage2FulfillBody`.
const S2CapSlot: u64 = 0
const S2ImportSlot: u64 = 3
const S2BufSlot: u64 = 4
const S2ModSlot: u64 = 5
const S2InstSlot: u64 = 6
const S2TmpSlot: u64 = 7
const StreamStage2Temps: u64 = 8

// Temps slot layouts for `StreamRejectOuterBody`.
const RejCapSlot: u64 = 0
const RejReasonSlot: u64 = 3
const StreamRejectTemps: u64 = 4

// Returns `(fn_idx, kind)` for the native callee of `fp` (`kind == 0` for normal JS API invocation).
StreamCalleeInfo(env: &runtime.Env, fp: u64): (fn_idx: u32, kind: i32) {
    callee := runtime.CalleeArg(env, fp)
    if !word.IsObject(callee) {
        return (fn_idx: 0, kind: 0)
    }
    idx := word.RefIndex(callee)
    fn_idx := env.s.bt.CellLoadRef32(env.s.c, idx, closure.OffHomeObject, closure.OffFunctionIndex)
    k := env.s.bt.CellLoadRef32(env.s.c, idx, closure.OffHomeObject, closure.OffCaptureCount)
    if k != StreamFulfillCaptures && k != StreamRejectCaptures {
        return (fn_idx: fn_idx, kind: 0)
    }
    size := closure.FunctionCellSize(k, 0)
    kind_w := env.s.bt.CellLoadValue(env.s.c, idx, size, closure.CaptureOffset(StreamCapKind))
    if !word.IsInt32(kind_w) {
        return (fn_idx: fn_idx, kind: 0)
    }
    return (fn_idx: fn_idx, kind: word.UnboxInt32(kind_w))
}

// Loads capture `cap_i` from the current streaming reaction closure of `fp`.
LoadStreamCapture(env: &runtime.Env, fp: u64, cap_count: u32, cap_i: u32): word.Value {
    callee := runtime.CalleeArg(env, fp)
    if !word.IsObject(callee) {
        return word.Undefined
    }
    idx := word.RefIndex(callee)
    size := closure.FunctionCellSize(cap_count, 0)
    return env.s.bt.CellLoadValue(env.s.c, idx, size, closure.CaptureOffset(cap_i))
}

// Allocates an internal (never script-exposed) reaction closure sharing `fn_idx` with `cap_count` captures.
AllocStreamClosureCell(env: mut runtime.Env, fn_idx: u32, kind: i32, cap_count: u32): ?u32 {
    key := shape.MakeRootShapeKey(
        cell.InstanceMethodFunction,
        realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto),
        0,
        Trunc[u8](closure.FunctionInternalWords(cap_count)),
        env.realm.Subspace(),
        0,
    )
    sid := env.ss.GetOrCreateRootShape(none, key) else {
        _ = runtime.InternalIn(env)
        return none
    }
    rec := env.ss.GetShape(sid)
    var init_caps: [4]word.Value = [word.Undefined; 4]
    init_caps[0] = word.BoxInt32(kind)
    var h := runtime.HeapOf(mut *env.s)
    f := closure.NewFunction(mut h, sid, &rec, fn_idx, word.Undefined, init_caps[0..Cast[int](cap_count)]) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(f)
}

// Allocates a Stage-1 or Stage-2 fulfillment reaction closure rooting `(kind, mode, t[outer_slot], t[import_slot])`.
AllocStreamFulfillClosure(
    env: mut runtime.Env,
    t: &runtime.Temps,
    fn_idx: u32,
    kind: i32,
    mode: i32,
    outer_slot: u64,
    import_slot: u64,
): word.Value {
    f := AllocStreamClosureCell(env, fn_idx, kind, StreamFulfillCaptures) else {
        return word.Exc
    }
    size := closure.FunctionCellSize(StreamFulfillCaptures, 0)
    var h := runtime.HeapOf(mut *env.s)
    if !closure.InitCapture(mut h, f, size, StreamCapMode, word.BoxInt32(mode)) ||
        !closure.InitCapture(mut h, f, size, StreamCapOuterPromise, t.Load(&*env.vs, outer_slot)) ||
        !closure.InitCapture(mut h, f, size, StreamCapImportObj, t.Load(&*env.vs, import_slot)) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(f)
}

// Allocates a rejection reaction closure forwarding any rejection reason to `t[outer_slot]`.
AllocStreamRejectClosure(
    env: mut runtime.Env,
    t: &runtime.Temps,
    fn_idx: u32,
    outer_slot: u64,
): word.Value {
    f := AllocStreamClosureCell(env, fn_idx, StreamKindRejectOuter, StreamRejectCaptures) else {
        return word.Exc
    }
    size := closure.FunctionCellSize(StreamRejectCaptures, 0)
    var h := runtime.HeapOf(mut *env.s)
    if !closure.InitCapture(mut h, f, size, StreamRejectCapOuterPromise, t.Load(&*env.vs, outer_slot)) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(f)
}

// True iff `v` is directly a WebAssembly `BufferSource` (`ArrayBuffer`, `SharedArrayBuffer`, `DataView`, `TypedArray`).
IsBufferSourceObj(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    return buffer.IsAnyBufferObj(env, v) || buffer.IsDataViewObj(env, v) || typedarray.IsTypedArrayObj(env, v)
}

// True iff `b` is an HTTP tab or space byte (Fetch: 0x09 or 0x20).
IsHttpTabOrSpace(b: u8): bool {
    return b == AsciiTab || b == AsciiSpace
}

// True iff `bytes`, with leading and trailing HTTP tab or space bytes removed, is a byte-case-insensitive match for
// `application/wasm` (WebAssembly Web API "compile a potential WebAssembly response", steps 3-4). No MIME parameters,
// no other whitespace: `application/wasm; charset=utf-8`, `application/wasm\r` and `\napplication/wasm` are rejected.
IsWasmMimeTypeBytes(bytes: []u8): bool {
    var start := 0
    var end := bytes.Len()
    for start < end && IsHttpTabOrSpace(bytes[start]) {
        start += 1
    }
    for end > start && IsHttpTabOrSpace(bytes[end - 1]) {
        end -= 1
    }
    want := WasmMimeType.AsBytes()
    if end - start != want.Len() {
        return false
    }
    for i in 0..want.Len() {
        var b := bytes[start + i]
        if b >= AsciiUpperA && b <= AsciiUpperZ {
            b = b +% AsciiLowerOffset
        }
        if b != want[i] {
            return false
        }
    }
    return true
}

// Validates that `t[ct_slot]` is a JS string whose MIME type is exactly `application/wasm` (IsWasmMimeTypeBytes);
// anything else, including `null` from a missing header, throws `TypeError`.
ValidateWasmMimeType(env: mut runtime.Env, t: &runtime.Temps, ct_slot: u64): bool {
    ct_v := t.Load(&*env.vs, ct_slot)
    if !word.IsString(ct_v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly streaming response has incorrect MIME type")
        return false
    }
    var sc := env.scratch.Sub() else {
        _ = runtime.InternalIn(env)
        return false
    }
    defer sc.Free()
    alloc := sc.Alloc()
    var utf8 := CopyJsStringUtf8(env, t, ct_slot, alloc) else {
        return false
    }
    defer utf8.Free(alloc)
    if !IsWasmMimeTypeBytes(utf8.Items()) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly streaming response has incorrect MIME type")
        return false
    }
    return true
}

// Rejects the outer streaming capability in `t[0..2]` with pending exception (`word.Exc`), or propagates `word.Term`.
RejectOuterOnSentinel(env: mut runtime.Env, t: &runtime.Temps, v: word.Value): word.Value {
    if v == word.Term {
        return word.Term
    }
    err_v := runtime.TakePending(env)
    done := runtime.CapReject(env, t, 0, err_v)
    return if done == word.Term { word.Term } else { word.Undefined }
}

// Stage-2 finalizer: compiles `t[buf_slot]` (and instantiates with `t[import_slot]` if `mode == StreamModeInstantiate`)
// and settles the outer Promise capability in `t[0..2]`.
FinishStreamingFromBytes(
    env: mut runtime.Env,
    t: &runtime.Temps,
    mode: i32,
    buf_slot: u64,
    import_slot: u64,
    mod_slot: u64,
    inst_slot: u64,
    tmp_slot: u64,
): word.Value {
    t.Store(mut *env.vs, tmp_slot, word.Undefined)
    mod_w := CompileModuleFromSource(env, t, mod_slot, tmp_slot, buf_slot)
    if word.IsSentinel(mod_w) {
        return RejectOuterOnSentinel(env, t, mod_w)
    }
    if mode == StreamModeCompile {
        done := runtime.CapResolve(env, t, 0, t.Load(&*env.vs, mod_slot))
        return if done == word.Term { word.Term } else { word.Undefined }
    }
    t.Store(mut *env.vs, tmp_slot, word.Undefined)
    inst_w := InstantiateModuleObj(env, t, mod_slot, import_slot, tmp_slot, 0)
    if word.IsSentinel(inst_w) {
        return RejectOuterOnSentinel(env, t, inst_w)
    }
    t.Store(mut *env.vs, inst_slot, inst_w)
    res_obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(res_obj) {
        return RejectOuterOnSentinel(env, t, res_obj)
    }
    t.Store(mut *env.vs, tmp_slot, res_obj)
    if !DefineDataProp(env, t, tmp_slot, "module", mod_slot, shape.AttrDefaultData) ||
        !DefineDataProp(env, t, tmp_slot, "instance", inst_slot, shape.AttrDefaultData) {
        return RejectOuterOnSentinel(env, t, word.Exc)
    }
    done := runtime.CapResolve(env, t, 0, t.Load(&*env.vs, tmp_slot))
    return if done == word.Term { word.Term } else { word.Undefined }
}

// Rejection reaction body: forwards any rejection reason from Stage 1 or Stage 2 to the outer capability.
StreamRejectOuterBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    outer_p := LoadStreamCapture(&*env, fp, StreamRejectCaptures, StreamRejectCapOuterPromise)
    t.Store(mut *env.vs, RejCapSlot, outer_p)
    t.Store(mut *env.vs, RejCapSlot +% 1, word.Undefined)
    t.Store(mut *env.vs, RejCapSlot +% 2, word.Undefined)
    t.Store(mut *env.vs, RejReasonSlot, runtime.Arg(&*env, fp, 0))
    done := runtime.CapReject(env, t, RejCapSlot, t.Load(&*env.vs, RejReasonSlot))
    return if done == word.Term { word.Term } else { word.Undefined }
}

// Stage-1 fulfillment reaction body: validates Response (or BufferSource compat), calls `response.arrayBuffer()`,
// and chains `PromiseResolve(%Promise%, ab_res)` into Stage 2.
StreamStage1FulfillBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    info := StreamCalleeInfo(&*env, fp)
    mode_w := LoadStreamCapture(&*env, fp, StreamFulfillCaptures, StreamCapMode)
    mode := if word.IsInt32(mode_w) { word.UnboxInt32(mode_w) } else { StreamModeCompile }
    outer_p := LoadStreamCapture(&*env, fp, StreamFulfillCaptures, StreamCapOuterPromise)
    imp_obj := LoadStreamCapture(&*env, fp, StreamFulfillCaptures, StreamCapImportObj)

    t.Store(mut *env.vs, S1CapSlot, outer_p)
    t.Store(mut *env.vs, S1CapSlot +% 1, word.Undefined)
    t.Store(mut *env.vs, S1CapSlot +% 2, word.Undefined)
    t.Store(mut *env.vs, S1ImportSlot, imp_obj)
    t.Store(mut *env.vs, S1SrcSlot, runtime.Arg(&*env, fp, 0))

    src := t.Load(&*env.vs, S1SrcSlot)
    if IsBufferSourceObj(&*env, src) {
        return FinishStreamingFromBytes(env, t, mode, S1SrcSlot, S1ImportSlot, S1Tmp0Slot, S1Tmp1Slot, S1Tmp2Slot)
    }
    if !word.IsObject(src) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly streaming API requires a Response object with arrayBuffer()")
        return RejectOuterOnSentinel(env, t, word.Exc)
    }

    // Validate `response.ok` when present, else `response.status` in HTTP 200..299 when present.
    ok_v := GetNamedProp(env, t, S1SrcSlot, "ok")
    if word.IsSentinel(ok_v) {
        return RejectOuterOnSentinel(env, t, ok_v)
    }
    if ok_v != word.Undefined {
        if runtime.ToBoolean(env, ok_v) != word.True {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly streaming response is not ok")
            return RejectOuterOnSentinel(env, t, word.Exc)
        }
    } else {
        st_v := GetNamedProp(env, t, S1SrcSlot, "status")
        if word.IsSentinel(st_v) {
            return RejectOuterOnSentinel(env, t, st_v)
        }
        if st_v != word.Undefined {
            t.Store(mut *env.vs, S1Tmp0Slot, st_v)
            status_num := object.ToNumber(env, t.Load(&*env.vs, S1Tmp0Slot)) else {
                return RejectOuterOnSentinel(env, t, word.Exc)
            }
            if !math.IsFinite(status_num) || status_num < HttpStatusOkMin || status_num >= HttpStatusOkExclusiveMax {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly streaming response has non-OK HTTP status")
                return RejectOuterOnSentinel(env, t, word.Exc)
            }
        }
    }

    // Validate `response.headers.get("content-type")` is exactly `application/wasm`. Fails closed (review B-5): a
    // Response without a `headers` object, whose `headers.get` is not callable, or whose content type is missing
    // (`null`) or not a string rejects with `TypeError` (WebAssembly Web API: a null MIME type is a TypeError).
    hdrs := GetNamedProp(env, t, S1SrcSlot, "headers")
    if word.IsSentinel(hdrs) {
        return RejectOuterOnSentinel(env, t, hdrs)
    }
    if !word.IsObject(hdrs) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly streaming response has no headers")
        return RejectOuterOnSentinel(env, t, word.Exc)
    }
    t.Store(mut *env.vs, S1Tmp0Slot, hdrs)
    get_fn := GetNamedProp(env, t, S1Tmp0Slot, "get")
    if word.IsSentinel(get_fn) {
        return RejectOuterOnSentinel(env, t, get_fn)
    }
    t.Store(mut *env.vs, S1Tmp1Slot, get_fn)
    if !runtime.IsCallable(env, t.Load(&*env.vs, S1Tmp1Slot)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly streaming response headers have no get()")
        return RejectOuterOnSentinel(env, t, word.Exc)
    }
    ct_atom := env.s.InternBytes(env.atoms, "content-type".AsBytes()) else {
        _ = runtime.InternalIn(env)
        return RejectOuterOnSentinel(env, t, word.Exc)
    }
    t.Store(mut *env.vs, S1Tmp2Slot, word.EncodeStringUnchecked(ct_atom))
    ct_args: [1]word.Value = [t.Load(&*env.vs, S1Tmp2Slot)]
    ct_v := runtime.Call(env, t.Load(&*env.vs, S1Tmp1Slot), t.Load(&*env.vs, S1Tmp0Slot), &ct_args)
    if word.IsSentinel(ct_v) {
        return RejectOuterOnSentinel(env, t, ct_v)
    }
    t.Store(mut *env.vs, S1Tmp2Slot, ct_v)
    if !ValidateWasmMimeType(env, t, S1Tmp2Slot) {
        return RejectOuterOnSentinel(env, t, word.Exc)
    }

    // Invoke `response.arrayBuffer()` and chain Stage 2 over `PromiseResolve(%Promise%, ab_res)`.
    ab_fn := GetNamedProp(env, t, S1SrcSlot, "arrayBuffer")
    if word.IsSentinel(ab_fn) {
        return RejectOuterOnSentinel(env, t, ab_fn)
    }
    t.Store(mut *env.vs, S1Tmp0Slot, ab_fn)
    if !runtime.IsCallable(env, t.Load(&*env.vs, S1Tmp0Slot)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly streaming API requires a Response object with arrayBuffer()")
        return RejectOuterOnSentinel(env, t, word.Exc)
    }
    var no_args: [0]word.Value = []
    ab_res := runtime.Call(env, t.Load(&*env.vs, S1Tmp0Slot), t.Load(&*env.vs, S1SrcSlot), &no_args)
    if word.IsSentinel(ab_res) {
        return RejectOuterOnSentinel(env, t, ab_res)
    }

    t.Store(mut *env.vs, S1ResolveArgSlot, ab_res)
    t.Store(mut *env.vs, S1ResolveBase, env.realm.GetIntrinsic(realm.IntrinsicId.Promise))
    p2 := runtime.PromiseResolve(env, t, S1ResolveBase)
    if word.IsSentinel(p2) {
        return RejectOuterOnSentinel(env, t, p2)
    }
    t.Store(mut *env.vs, S1ThenBase, p2)
    on_ful2 := AllocStreamFulfillClosure(env, t, info.fn_idx, StreamKindStage2Fulfill, mode, S1CapSlot, S1ImportSlot)
    if word.IsSentinel(on_ful2) {
        return RejectOuterOnSentinel(env, t, on_ful2)
    }
    t.Store(mut *env.vs, S1ThenFulfillSlot, on_ful2)
    on_rej2 := AllocStreamRejectClosure(env, t, info.fn_idx, S1CapSlot)
    if word.IsSentinel(on_rej2) {
        return RejectOuterOnSentinel(env, t, on_rej2)
    }
    t.Store(mut *env.vs, S1ThenRejectSlot, on_rej2)
    t.Store(mut *env.vs, S1NoCapSlot, word.Undefined)
    t.Store(mut *env.vs, S1NoCapSlot +% 1, word.Undefined)
    t.Store(mut *env.vs, S1NoCapSlot +% 2, word.Undefined)
    then2 := runtime.PerformPromiseThen(env, t, S1ThenBase, S1NoCapSlot)
    if word.IsSentinel(then2) {
        return RejectOuterOnSentinel(env, t, then2)
    }
    return word.Undefined
}

// Stage-2 fulfillment reaction body: compiles (and optionally instantiates) resolved bytes and settles outer Promise.
StreamStage2FulfillBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    mode_w := LoadStreamCapture(&*env, fp, StreamFulfillCaptures, StreamCapMode)
    mode := if word.IsInt32(mode_w) { word.UnboxInt32(mode_w) } else { StreamModeCompile }
    outer_p := LoadStreamCapture(&*env, fp, StreamFulfillCaptures, StreamCapOuterPromise)
    imp_obj := LoadStreamCapture(&*env, fp, StreamFulfillCaptures, StreamCapImportObj)

    t.Store(mut *env.vs, S2CapSlot, outer_p)
    t.Store(mut *env.vs, S2CapSlot +% 1, word.Undefined)
    t.Store(mut *env.vs, S2CapSlot +% 2, word.Undefined)
    t.Store(mut *env.vs, S2ImportSlot, imp_obj)
    t.Store(mut *env.vs, S2BufSlot, runtime.Arg(&*env, fp, 0))
    return FinishStreamingFromBytes(env, t, mode, S2BufSlot, S2ImportSlot, S2ModSlot, S2InstSlot, S2TmpSlot)
}

// Shared Stage-1 entry for `WebAssembly.compileStreaming` and `WebAssembly.instantiateStreaming`.
StartStreamingBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps, mode: i32): word.Value {
    info := StreamCalleeInfo(&*env, fp)
    t.Store(mut *env.vs, StartCapSlot, env.realm.GetIntrinsic(realm.IntrinsicId.Promise))
    made := runtime.NewPromiseCapability(env, t, StartCapSlot, false)
    if word.IsSentinel(made) {
        return made
    }
    imp := if mode == StreamModeInstantiate { runtime.Arg(&*env, fp, 1) } else { word.Undefined }
    t.Store(mut *env.vs, StartImportSlot, imp)
    t.Store(mut *env.vs, StartResolveArgSlot, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, StartResolveBase, env.realm.GetIntrinsic(realm.IntrinsicId.Promise))
    p1 := runtime.PromiseResolve(env, t, StartResolveBase)
    if word.IsSentinel(p1) {
        return SettlePromiseResult(env, t, p1)
    }
    t.Store(mut *env.vs, StartThenBase, p1)
    on_ful1 := AllocStreamFulfillClosure(env, t, info.fn_idx, StreamKindStage1Fulfill, mode, StartCapSlot, StartImportSlot)
    if word.IsSentinel(on_ful1) {
        return SettlePromiseResult(env, t, on_ful1)
    }
    t.Store(mut *env.vs, StartThenFulfillSlot, on_ful1)
    on_rej1 := AllocStreamRejectClosure(env, t, info.fn_idx, StartCapSlot)
    if word.IsSentinel(on_rej1) {
        return SettlePromiseResult(env, t, on_rej1)
    }
    t.Store(mut *env.vs, StartThenRejectSlot, on_rej1)
    t.Store(mut *env.vs, StartNoCapSlot, word.Undefined)
    t.Store(mut *env.vs, StartNoCapSlot +% 1, word.Undefined)
    t.Store(mut *env.vs, StartNoCapSlot +% 2, word.Undefined)
    then1 := runtime.PerformPromiseThen(env, t, StartThenBase, StartNoCapSlot)
    if word.IsSentinel(then1) {
        return SettlePromiseResult(env, t, then1)
    }
    return t.Load(&*env.vs, StartCapSlot)
}

StartCompileStreamingBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return StartStreamingBody(env, fp, t, StreamModeCompile)
}

StartInstantiateStreamingBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return StartStreamingBody(env, fp, t, StreamModeInstantiate)
}

DispatchStreamingNative(env: mut runtime.Env, fp: u64, mode: i32): word.Value {
    info := StreamCalleeInfo(&*env, fp)
    if info.kind == StreamKindStage1Fulfill {
        return runtime.WithTemps(env, fp, 1, StreamStage1Temps, StreamStage1FulfillBody)
    }
    if info.kind == StreamKindStage2Fulfill {
        return runtime.WithTemps(env, fp, 1, StreamStage2Temps, StreamStage2FulfillBody)
    }
    if info.kind == StreamKindRejectOuter {
        return runtime.WithTemps(env, fp, 1, StreamRejectTemps, StreamRejectOuterBody)
    }
    if mode == StreamModeInstantiate {
        return runtime.WithTemps(env, fp, 2, StreamStartTemps, StartInstantiateStreamingBody)
    }
    return runtime.WithTemps(env, fp, 1, StreamStartTemps, StartCompileStreamingBody)
}

/// The native of `WebAssembly.compileStreaming(source)` (and its internal streaming Promise reactions).
export WebAssemblyCompileStreaming(env: mut runtime.Env, fp: u64): word.Value {
    return DispatchStreamingNative(env, fp, StreamModeCompile)
}

/// The native of `WebAssembly.instantiateStreaming(source[, importObject])` (and its internal streaming Promise reactions).
export WebAssemblyInstantiateStreaming(env: mut runtime.Env, fp: u64): word.Value {
    return DispatchStreamingNative(env, fp, StreamModeInstantiate)
}
