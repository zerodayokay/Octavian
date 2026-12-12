// Why: blocking host functions must marshal arguments off the JS heap, park the agent cleanly, and service GC while blocked.
// What: HostParamKind, HostResultKind, HostFnDesc, HostFnBinding, BlockingWorkBuf, and blocking arg evaluation, packing, parking, and unpacking helpers.
// How: serializes JS arguments into a linear heap buffer before entering AgentState.Blocked, services InterruptGcBit while parked, and unboxes results back on resume.

import oct_base.bits
import oct_base.sync
import oct_exec.agents
import oct_exec.builtins.buffer
import oct_exec.builtins.typedarray
import oct_exec.runtime
import oct_heap.trusted
import oct_heap.word
import oct_object.elements
import oct_object.realm
import std.atomic
import stdmath = std.math
import stdrt = std.runtime

/// Re-exported `BlockingCallArgs` for `gen octavian.BindBlocking(...)` wrappers.
export type BlockingCallArgs = agents.BlockingCallArgs
/// Re-exported `BlockingCallResult` for `gen octavian.BindBlocking(...)` wrappers.
export type BlockingCallResult = agents.BlockingCallResult
/// Re-exported `BlockingWorkFn` for `gen octavian.BindBlocking(...)` bindings.
export type BlockingWorkFn = agents.BlockingWorkFn
/// Re-exported `runtime.Env` for generated `Slow` wrappers.
export type NativeEnv = runtime.Env
/// Re-exported `runtime.NativeFn` for host function tables.
export type NativeFn = runtime.NativeFn

/// Parameter kind in a bound host function descriptor.
export enum HostParamKind {
    Bool
    I32
    U32
    I64
    U64
    F64
    Str
    ByteSlice
}

/// Result kind in a bound host function descriptor.
export enum HostResultKind {
    Void
    Bool
    I32
    U32
    I64
    U64
    F64
    Str
    ByteSlice
}

/// Descriptor emitted for a bound Mk host function.
export type HostFnDesc = agents.HostFnDesc

/// Registered host function entry pairing its descriptor metadata, JS slow native wrapper, and optional blocking worker.
export type HostFnBinding = agents.HostFnBinding

/// Constructs a `HostFnDesc` for a `blocking` bound host function.
export MakeBlockingHostFnDesc(name: str, arity: u32): HostFnDesc {
    return agents.MakeBlockingHostFnDesc(name, arity)
}

/// Constructs a `HostFnBinding` pairing `desc`, `slow`, and `work`.
export MakeBlockingHostFnBinding(desc: HostFnDesc, slow: runtime.NativeFn, work: agents.BlockingWorkFn): HostFnBinding {
    return agents.MakeBlockingHostFnBinding(desc, slow, work)
}

/// Allocates an arena for packing arguments to a `blocking` host call without borrowing `env`.
export BlockingArgsArena(env: &runtime.Env): ?Arena {
    pipe := env.jobs.ServicePipe() else { return none }
    a := Arena.New(pipe.HeapPtr()) else { return none }
    return some(a)
}

ListPushU8(buf: mut List[u8], v: u8): bool {
    buf.Push(v) else { return false }
    return true
}

ListPushU32(buf: mut List[u8], v: u32): bool {
    if !ListPushU8(buf, Trunc[u8](v & 0xFF)) { return false }
    if !ListPushU8(buf, Trunc[u8]((v >> 8) & 0xFF)) { return false }
    if !ListPushU8(buf, Trunc[u8]((v >> 16) & 0xFF)) { return false }
    return ListPushU8(buf, Trunc[u8]((v >> 24) & 0xFF))
}

ListPushU64(buf: mut List[u8], v: u64): bool {
    if !ListPushU32(buf, Trunc[u32](v & 0xFFFF_FFFF)) { return false }
    return ListPushU32(buf, Trunc[u32](v >> 32))
}

ListPushBytes(buf: mut List[u8], data: []u8): bool {
    if Cast[u64](data.Len()) > 0xFFFF_FFFF {
        return false
    }
    if !ListPushU32(buf, Trunc[u32](data.Len())) { return false }
    for b in data {
        if !ListPushU8(buf, b) { return false }
    }
    return true
}

TruncF64(d: f64): f64 {
    return if d < 0.0 { stdmath.Ceil(d) } else { stdmath.Floor(d) }
}

// ECMA-262 7.1.6 ToUint32 on a finite or non-finite f64.
JsF64ToU32(d: f64): u32 {
    if stdmath.IsNan(d) || d == 0.0 || stdmath.IsInf(d) {
        return 0
    }
    tr := TruncF64(d)
    two32 := 4294967296.0
    var m := stdmath.Mod(tr, two32)
    if m < 0.0 {
        m = m + two32
    }
    return Cast[u32](m)
}

JsNumberAsF64(v: word.Value): f64 {
    if word.IsInt32(v) {
        return f64(word.UnboxInt32(v))
    }
    return f64.FromBits(v)
}

/// Coerces JS argument `idx` via `ToBoolean`, returning `(sent: word.Undefined, val: bool)` or a sentinel.
export BlockingEvalBool(env: mut runtime.Env, fp: u64, idx: u32): (sent: word.Value, val: bool) {
    arg := runtime.Arg(&*env, fp, idx)
    b := runtime.ToBoolean(env, arg)
    if word.IsSentinel(b) {
        return (sent: b, val: false)
    }
    return (sent: word.Undefined, val: b == word.True)
}

/// Coerces JS argument `idx` via `ToNumber` -> `ToInt32`, returning `(sent: word.Undefined, val: i32)` or a sentinel.
export BlockingEvalI32(env: mut runtime.Env, fp: u64, idx: u32): (sent: word.Value, val: i32) {
    arg := runtime.Arg(&*env, fp, idx)
    n := runtime.ToNumber(env, arg)
    if word.IsSentinel(n) {
        return (sent: n, val: 0)
    }
    u := if word.IsInt32(n) { Trunc[u32](word.UnboxInt32(n)) } else { JsF64ToU32(f64.FromBits(n)) }
    return (sent: word.Undefined, val: bits.U32AsI32(u))
}

/// Coerces JS argument `idx` via `ToNumber` -> `ToUint32`, returning `(sent: word.Undefined, val: u32)` or a sentinel.
export BlockingEvalU32(env: mut runtime.Env, fp: u64, idx: u32): (sent: word.Value, val: u32) {
    arg := runtime.Arg(&*env, fp, idx)
    n := runtime.ToNumber(env, arg)
    if word.IsSentinel(n) {
        return (sent: n, val: 0)
    }
    u := if word.IsInt32(n) { Trunc[u32](word.UnboxInt32(n)) } else { JsF64ToU32(f64.FromBits(n)) }
    return (sent: word.Undefined, val: u)
}

/// Coerces JS argument `idx` via `ToNumber`, truncating to `i64` (saturating finite extremes without panic).
export BlockingEvalI64(env: mut runtime.Env, fp: u64, idx: u32): (sent: word.Value, val: i64) {
    arg := runtime.Arg(&*env, fp, idx)
    n := runtime.ToNumber(env, arg)
    if word.IsSentinel(n) {
        return (sent: n, val: 0)
    }
    val: i64 = if word.IsInt32(n) {
        i64(word.UnboxInt32(n))
    } else {
        d := f64.FromBits(n)
        if stdmath.IsNan(d) || stdmath.IsInf(d) { 0 } else { bits.ClampF64ToI64(TruncF64(d)) }
    }
    return (sent: word.Undefined, val: val)
}

/// Coerces JS argument `idx` via `ToNumber`, truncating non-negative values to `u64` (saturating without panic).
export BlockingEvalU64(env: mut runtime.Env, fp: u64, idx: u32): (sent: word.Value, val: u64) {
    arg := runtime.Arg(&*env, fp, idx)
    n := runtime.ToNumber(env, arg)
    if word.IsSentinel(n) {
        return (sent: n, val: 0)
    }
    val: u64 = if word.IsInt32(n) {
        v := word.UnboxInt32(n)
        if v < 0 { 0 } else { Cast[u64](v) }
    } else {
        d := f64.FromBits(n)
        if stdmath.IsNan(d) || stdmath.IsInf(d) || d <= 0.0 { 0 } else { bits.ClampF64ToU64(TruncF64(d)) }
    }
    return (sent: word.Undefined, val: val)
}

/// Coerces JS argument `idx` via `ToNumber` as `f64`.
export BlockingEvalF64(env: mut runtime.Env, fp: u64, idx: u32): (sent: word.Value, val: f64) {
    arg := runtime.Arg(&*env, fp, idx)
    n := runtime.ToNumber(env, arg)
    if word.IsSentinel(n) {
        return (sent: n, val: 0.0)
    }
    return (sent: word.Undefined, val: JsNumberAsF64(n))
}

/// Coerces JS argument `idx` via `ToString`, flattens it, and stores the flat string word into `t[temp_slot]`.
export BlockingEvalStrToTemp(env: mut runtime.Env, fp: u64, idx: u32, t: &runtime.Temps, temp_slot: u64): word.Value {
    arg := runtime.Arg(&*env, fp, idx)
    s := runtime.ToString(env, arg)
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, temp_slot, s)
    flat := env.s.Flatten(word.RefIndex(t.Load(&*env.vs, temp_slot))) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "blocking host string flatten failed")
    }
    t.Store(mut *env.vs, temp_slot, word.EncodeStringUnchecked(flat))
    return word.Undefined
}

/// Packs a coerced `bool` into `buf`.
export BlockingPackBool(v: bool, buf: mut List[u8]): bool {
    return ListPushU8(buf, if v { 1 } else { 0 })
}

/// Packs a coerced `i32` into `buf`.
export BlockingPackI32(v: i32, buf: mut List[u8]): bool {
    return ListPushU32(buf, Trunc[u32](v))
}

/// Packs a coerced `u32` into `buf`.
export BlockingPackU32(v: u32, buf: mut List[u8]): bool {
    return ListPushU32(buf, v)
}

/// Packs a coerced `i64` into `buf`.
export BlockingPackI64(v: i64, buf: mut List[u8]): bool {
    return ListPushU64(buf, Trunc[u64](v))
}

/// Packs a coerced `u64` into `buf`.
export BlockingPackU64(v: u64, buf: mut List[u8]): bool {
    return ListPushU64(buf, v)
}

/// Packs a coerced `f64` into `buf`.
export BlockingPackF64(v: f64, buf: mut List[u8]): bool {
    return ListPushU64(buf, v.Bits())
}

/// Copies a flattened JS string from `t[temp_slot]` as UTF-8 (replacing lone surrogates with U+FFFD) into `buf`.
export BlockingPackFlatStrFromTemp(env: &runtime.Env, arena: &Arena, t: &runtime.Temps, temp_slot: u64, buf: mut List[u8]): bool {
    s_val := t.Load(&*env.vs, temp_slot)
    flat := word.RefIndex(s_val)
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else { return false }
    if span.len > 0xFFFF_FFFF {
        return false
    }
    n := Cast[int](span.len)
    var tmp := arena.Slice[u8](n) else { return false }
    cl.ReadBytes(span.idx, span.size, span.off, mut tmp[..])
    // Replace lone surrogates (ED A0..BF xx) with U+FFFD (EF BF BD).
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
    return ListPushBytes(buf, tmp[..])
}

ResolveUnsharedBytesVal(env: &runtime.Env, val: word.Value): (err: u32, buf_idx: u32, store_idx: u32, byte_off: u64, byte_len: u64) {
    if buffer.IsArrayBufferObj(env, val) {
        buf_idx := word.RefIndex(val)
        if buffer.IsSharedArrayBufferCell(env, buf_idx) || buffer.IsDetachedBuffer(env, buf_idx) {
            return (err: 1, buf_idx: 0, store_idx: 0, byte_off: 0, byte_len: 0)
        }
        sidx := buffer.BufferStoreIdx(env, buf_idx)
        blen := buffer.ArrayBufferByteLength(env, buf_idx)
        if blen > 0xFFFF_FFFF {
            return (err: 2, buf_idx: 0, store_idx: 0, byte_off: 0, byte_len: 0)
        }
        return (err: 0, buf_idx: buf_idx, store_idx: sidx, byte_off: 0, byte_len: blen)
    }
    if ta_kind := typedarray.TypedArrayKindOf(env, val) {
        w := typedarray.MakeTypedArrayWithBufferWitnessRecord(env, word.RefIndex(val), ta_kind)
        if buffer.IsSharedArrayBufferCell(env, w.buf_idx) || typedarray.IsTypedArrayOutOfBounds(&w) {
            return (err: 1, buf_idx: 0, store_idx: 0, byte_off: 0, byte_len: 0)
        }
        sidx := buffer.BufferStoreIdx(env, w.buf_idx)
        blen := typedarray.TypedArrayByteLength(&w)
        if blen > 0xFFFF_FFFF {
            return (err: 2, buf_idx: 0, store_idx: 0, byte_off: 0, byte_len: 0)
        }
        return (err: 0, buf_idx: w.buf_idx, store_idx: sidx, byte_off: w.byte_offset, byte_len: blen)
    }
    if buffer.IsDataViewObj(env, val) {
        w := buffer.MakeDataViewWithBufferWitnessRecord(env, word.RefIndex(val))
        if buffer.IsSharedArrayBufferCell(env, w.buf_idx) || buffer.IsDataViewOutOfBounds(&w) {
            return (err: 1, buf_idx: 0, store_idx: 0, byte_off: 0, byte_len: 0)
        }
        sidx := buffer.BufferStoreIdx(env, w.buf_idx)
        blen := buffer.DataViewWitnessByteLength(&w)
        if blen > 0xFFFF_FFFF {
            return (err: 2, buf_idx: 0, store_idx: 0, byte_off: 0, byte_len: 0)
        }
        return (err: 0, buf_idx: w.buf_idx, store_idx: sidx, byte_off: w.view_offset, byte_len: blen)
    }
    return (err: 1, buf_idx: 0, store_idx: 0, byte_off: 0, byte_len: 0)
}

ResolveUnsharedBytesArg(env: &runtime.Env, fp: u64, idx: u32): (err: u32, buf_idx: u32, store_idx: u32, byte_off: u64, byte_len: u64) {
    return ResolveUnsharedBytesVal(env, runtime.Arg(env, fp, idx))
}

/// Validates JS argument `idx` is an unshared, attached, in-bounds `ArrayBuffer`, `TypedArray`, or `DataView`.
/// Returns `0` on success, `1` for `TypeError`, or `2` for `RangeError`.
export BlockingCheckBytes(env: &runtime.Env, fp: u64, idx: u32): u32 {
    (err, buf_idx: _, store_idx: _, byte_off: _, byte_len: _) := ResolveUnsharedBytesArg(env, fp, idx)
    return err
}

/// Validates and copies JS argument `idx` (unshared `ArrayBuffer`/`TypedArray`/`DataView`) into `buf` using a single
/// HV4-checked `CellBytes` view, `HostExtViewSlice`, or chunked `ReadArrayBufferSlice` (`06 B6`, `B9`).
export BlockingPackBytes(env: &runtime.Env, fp: u64, idx: u32, buf: mut List[u8]): u32 {
    (err, buf_idx, store_idx, byte_off, byte_len) := ResolveUnsharedBytesArg(env, fp, idx)
    if err != 0 {
        return err
    }
    if byte_len == 0 {
        return if ListPushU32(buf, 0) { 0 } else { 2 }
    }
    if buffer.IsHostExtBuffer(env, buf_idx) {
        if bytes := env.HostExtViewSlice(buffer.BufferExternalMemId(env, buf_idx), byte_off, byte_len) {
            return if ListPushBytes(buf, bytes) { 0 } else { 2 }
        }
    }
    if buffer.IsDataStoreBuffer(env, buf_idx) || buffer.IsExternalMemBuffer(env, buf_idx) {
        if !ListPushU32(buf, Trunc[u32](byte_len)) {
            return 2
        }
        var tmp: [256]u8 = [0; 256]
        var done: u64 = 0
        for done < byte_len {
            rem := byte_len -% done
            step := if rem > 256 { u64(256) } else { rem }
            n := Cast[int](step)
            if !buffer.ReadArrayBufferSlice(env, buf_idx, byte_off +% done, mut tmp[0..n]) {
                return 1
            }
            for k in 0..n {
                if !ListPushU8(buf, tmp[k]) {
                    return 2
                }
            }
            done = done +% step
        }
        return 0
    }
    if store_idx == 0 {
        return 1
    }
    store_size := buffer.BufferStoreSize(env, store_idx)
    bytes := env.s.bt.CellBytes(env.s.c, store_idx, store_size, elements.StoreHeaderBytes +% byte_off, byte_len) else {
        return 1
    }
    if !ListPushBytes(buf, bytes) {
        return 2
    }
    return 0
}

/// Checks `[[CanBlock]]`, spawned agent pipe, active Io task, and pending `TERM` before packing blocking arguments.
/// Returns `0` when ready, `1` for `TypeError`, or `3` if already terminated (with sticky bit marked).
export BlockingPrecheck(env: mut runtime.Env): u32 {
    if !env.jobs.CanBlock() {
        return 1
    }
    if env.jobs.ServicePipe().IsNone() {
        return 1
    }
    if stdrt.TaskIo().IsNone() {
        return 1
    }
    if env.pk.Has(agents.InterruptTermBit) || runtime.TermPending(&*env) {
        MarkBlockingTerminated(env)
        return 3
    }
    return 0
}

/// Throws the appropriate error when `BlockingArgsArena` returns `none` (missing service pipe -> TypeError, OOM -> RangeError).
export BlockingThrowArenaError(env: mut runtime.Env): word.Value {
    if env.jobs.ServicePipe().IsNone() {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "blocking host function requires spawned cluster agent")
    }
    return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "blocking host arena out of memory")
}

/// Throws a `TypeError` with `msg` on `env`.
export BlockingThrowTypeError(env: mut runtime.Env, msg: str): word.Value {
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
}

/// Throws a `RangeError` with `msg` on `env`.
export BlockingThrowRangeError(env: mut runtime.Env, msg: str): word.Value {
    return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, msg)
}

/// Throws `TypeError` (code 1) or `RangeError` (other nonzero) from a blocking marshal error code.
export BlockingThrowCode(env: mut runtime.Env, code: u32): word.Value {
    if code == 1 {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "blocking host function invalid argument or [[CanBlock]] false")
    }
    return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "blocking host call out of memory")
}

/// Reserves `count` GC-rooted temporary slots on `env.vs` for argument coercion (`CS38`, `C9`).
export BlockingReserveTop(env: mut runtime.Env, count: u64): ?runtime.Temps {
    return runtime.ReserveTop(env, count)
}

/// Releases GC-rooted temporary slots `t` reserved by `BlockingReserveTop`.
export BlockingRelease(env: mut runtime.Env, t: runtime.Temps) {
    runtime.Release(env, t)
}

/// Enqueues `arg_bytes` onto `SvcPipe` for `fn_name` using only `&runtime.Env`. Returns 0 ok, 1 TypeError, 2 RangeError.
export BlockingEnqueueCall(env: &runtime.Env, fn_name: str, arg_bytes: []u8): u32 {
    if !env.jobs.CanBlock() {
        return 1
    }
    if env.jobs.ServicePipe().IsNone() {
        return 1
    }
    if !PushBlockingCallReq(env, fn_name, arg_bytes) {
        return 2
    }
    return 0
}

/// Parks in `AgentState.Blocked` until the `runtime.Blocking` request completes, handling `GC` and `TERM`.
export BlockingAwaitAndConvert(env: mut runtime.Env, conv: BlockingRetFn): word.Value {
    io := stdrt.TaskIo() else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "blocking host function requires active Io task")
    }
    for {
        (seq, closed, in_progress, done, val) := PopAndConvertBlockingReply(env, conv)
        if done {
            return val
        }
        if in_progress {
            atomic.Pause()
            continue
        }
        if closed || env.pk.Has(agents.InterruptTermBit) || runtime.TermPending(&*env) {
            PushBlockingCallEnd(&*env)
            MarkBlockingTerminated(env)
            return word.Term
        }
        if env.pk.Has(agents.InterruptGcBit) || env.cycle.Due(&*env.s.old, env.s.agent_cx.stress) {
            if !ServiceGcWhileBlocked(env) {
                PushBlockingCallEnd(&*env)
                return word.Term
            }
            continue
        }
        if !WaitBlockingCallReply(&*env, io, seq) {
            PushBlockingCallEnd(&*env)
            MarkBlockingTerminated(env)
            return word.Term
        }
    }
}

// Marks sticky terminate bit on agent poke record when `TERM` cancels a blocking park.
MarkBlockingTerminated(env: mut runtime.Env) {
    if ag := trusted.LendAgent(mut *env.s.agent_cx, env.pk) {
        var ag_v := ag
        ag_v.TailMut().MarkTerminated()
    }
}

// Answers `InterruptGcBit` and due collections while parked in `AgentState.Blocked`, keeping public GC moving.
ServiceGcWhileBlocked(env: mut runtime.Env): bool {
    if env.pk.Has(agents.InterruptTermBit) {
        MarkBlockingTerminated(env)
        return false
    }
    if env.pk.Has(agents.InterruptGcBit) {
        if ag := trusted.LendAgent(mut *env.s.agent_cx, env.pk) {
            var ag_v := ag
            var sy_gc := sync.EngineSync.New()
            d := agents.Dispose(ag_v.Take(mut sy_gc), agents.PollSite.Idle, false)
            if d.term || ag_v.Tail().Terminated() {
                ag_v.TailMut().MarkTerminated()
                return false
            }
            // Preserve all non-GC/non-Yield interrupt bits (HOST, DEBUG, MEMORY, SOFT, SAMPLE) per A42b.
            preserve := (d.act & ~(agents.InterruptGcBit | agents.InterruptYieldBit)) | d.deferred
            if preserve != 0 {
                _ = ag_v.Defer(mut sy_gc, preserve)
            }
        }
        env.s.agent_cx.collect_due = 1
    }
    runtime.Safepoint(mut *env)
    if env.pk.Has(agents.InterruptTermBit) {
        MarkBlockingTerminated(env)
        return false
    }
    return true
}

/// Callback converting a raw blocking result byte payload into a JS `word.Value` on the agent's task.
export type BlockingRetFn = fn(mut runtime.Env, []u8): word.Value

PushBlockingCallReq(env: &runtime.Env, fn_name: str, payload: []u8): bool {
    pipe := env.jobs.ServicePipe() else {
        return false
    }
    h := pipe.HeapPtr()
    alloc := h.Alloc()
    var arg_bytes := HeapList[u8].New(alloc)
    for b in payload {
        arg_bytes.Push(alloc, b) else {
            arg_bytes.Free(alloc)
            return false
        }
    }
    var extra := HeapList[u8].New(alloc)
    for b in fn_name.AsBytes() {
        extra.Push(alloc, b) else {
            extra.Free(alloc)
            arg_bytes.Free(alloc)
            return false
        }
    }
    req := runtime.SvcPacket(
        heap: h,
        op: agents.SvcOpRunBlocking,
        target_cluster: 0,
        target_slot: 0,
        target_sig: 0,
        u0: 0,
        u1: 0,
        u2: 0,
        flag: false,
        status: runtime.SvcStatusOk,
        bytes: arg_bytes,
        extra: extra,
        refs: HeapList[u64].New(alloc),
        blocks: HeapList[u64].New(alloc),
    )
    return pipe.PushReq(req)
}

PushBlockingCallEnd(env: &runtime.Env) {
    if pipe := env.jobs.ServicePipe() {
        end_pkt := runtime.SvcPacket.Empty(pipe.HeapPtr(), agents.SvcOpRunBlockingEnd)
        _ = pipe.PushReq(end_pkt)
    }
}

FinishBlockingReplyPacket(env: mut runtime.Env, rep: runtime.SvcPacket, conv: BlockingRetFn): word.Value {
    ok_flag := rep.flag
    st := rep.status
    runtime.SvcPacket(heap: rh, op: _, target_cluster: _, target_slot: _, target_sig: _, u0: _, u1: _, u2: _, flag: _, status: _, bytes: rep_bytes, extra: rep_extra, refs: rep_refs, blocks: rep_blocks) := rep
    ra := rh.Alloc()
    rep_extra.Free(ra)
    rep_refs.Free(ra)
    rep_blocks.Free(ra)
    if !ok_flag {
        rep_bytes.Free(ra)
        kind := if st == agents.BlockingStatusRangeError { runtime.ErrorKind.RangeError } else { runtime.ErrorKind.TypeError }
        msg := if st == agents.BlockingStatusUnsupported { "blocking host function is not registered on cluster" } else { "blocking host function failed" }
        return runtime.ThrowIn(env, kind, msg)
    }
    js_val := conv(env, rep_bytes.Items())
    rep_bytes.Free(ra)
    return js_val
}

PopAndConvertBlockingReply(env: mut runtime.Env, conv: BlockingRetFn): (seq: u32, closed: bool, in_progress: bool, done: bool, val: word.Value) {
    pipe := env.jobs.ServicePipe() else {
        return (seq: 0, closed: true, in_progress: false, done: false, val: word.Undefined)
    }
    // acquire; pairs with AcqRel FetchAdd in SvcPipe.PushRep / BlockingParkBridge
    seq := pipe.rep_seq.Load(atomic.Acquire)
    match pipe.rep_q.Pop() {
        .Item(val: rep) {
            if rep.op == agents.SvcOpRunBlocking {
                return (seq: seq, closed: false, in_progress: false, done: true, val: FinishBlockingReplyPacket(env, rep, conv))
            }
            rep.Free()
            return (seq: seq, closed: false, in_progress: true, done: false, val: word.Undefined)
        }
        .InProgress {
            return (seq: seq, closed: false, in_progress: true, done: false, val: word.Undefined)
        }
        .Empty {}
    }
    // acquire; pairs with Release store in SvcPipe.RequestClose
    cl := pipe.closed.Load(atomic.Acquire) != 0
    return (seq: seq, closed: cl, in_progress: false, done: false, val: word.Undefined)
}

WaitBlockingCallReply(env: &runtime.Env, io: Io, seq: u32): bool {
    pipe := env.jobs.ServicePipe() else { return false }
    if pw := pipe.ParkWaker() {
        pw.Wait(io) else { return false }
        return true
    }
    pipe.rep_seq.Wait(io, seq) else { return false }
    return true
}

/// Dispatches copied `arg_bytes` for `fn_name` over `SvcPipe`, parks in `AgentState.Blocked` while
/// `runtime.Blocking` runs off-carrier in `agent_scope` (steps 1-3, `15.3` step 4), answers `GC`
/// without blocking other agents, and converts the result payload via `conv` back on the agent task.
export BlockingExecConvert(env: mut runtime.Env, fn_name: str, arg_bytes: []u8, conv: BlockingRetFn): word.Value {
    if !env.jobs.CanBlock() {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "cannot call blocking host function on agent with [[CanBlock]] false")
    }
    if env.jobs.ServicePipe().IsNone() {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "blocking host function requires spawned cluster agent")
    }
    io := stdrt.TaskIo() else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "blocking host function requires active Io task")
    }
    if env.pk.Has(agents.InterruptTermBit) || runtime.TermPending(&*env) {
        MarkBlockingTerminated(env)
        return word.Term
    }
    if !PushBlockingCallReq(&*env, fn_name, arg_bytes) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "blocking host request queue failed")
    }

    for {
        (seq, closed, in_progress, done, val) := PopAndConvertBlockingReply(env, conv)
        if done {
            return val
        }
        if in_progress {
            atomic.Pause()
            continue
        }
        if closed || env.pk.Has(agents.InterruptTermBit) || runtime.TermPending(&*env) {
            PushBlockingCallEnd(&*env)
            MarkBlockingTerminated(env)
            return word.Term
        }
        if env.pk.Has(agents.InterruptGcBit) || env.cycle.Due(&*env.s.old, env.s.agent_cx.stress) {
            if !ServiceGcWhileBlocked(env) {
                PushBlockingCallEnd(&*env)
                return word.Term
            }
            continue
        }
        if !WaitBlockingCallReply(&*env, io, seq) {
            PushBlockingCallEnd(&*env)
            MarkBlockingTerminated(env)
            return word.Term
        }
    }
}

/// Converts a `void` blocking result payload to `word.Undefined`.
export BlockingRetVoidBytes(env: mut runtime.Env, data: []u8): word.Value {
    _ = env
    _ = data
    return word.Undefined
}

/// Converts a `bool` blocking result payload to a JS boolean.
export BlockingRetBoolBytes(env: mut runtime.Env, data: []u8): word.Value {
    _ = env
    var off := 0
    v := agents.UnpackU8(data, mut off) else { return word.False }
    return word.BoxBool(v != 0)
}

/// Converts an `i32` blocking result payload to a JS number.
export BlockingRetI32Bytes(env: mut runtime.Env, data: []u8): word.Value {
    _ = env
    var off := 0
    u := agents.UnpackU32(data, mut off) else { return word.BoxInt32(0) }
    return word.BoxInt32(bits.U32AsI32(u))
}

/// Converts a `u32` blocking result payload to a JS number.
export BlockingRetU32Bytes(env: mut runtime.Env, data: []u8): word.Value {
    _ = env
    var off := 0
    u := agents.UnpackU32(data, mut off) else { return word.BoxInt32(0) }
    if u <= 0x7FFF_FFFF {
        return word.BoxInt32(bits.U32AsI32(u))
    }
    return word.Box(f64(u))
}

/// Converts an `i64` blocking result payload to a JS number.
export BlockingRetI64Bytes(env: mut runtime.Env, data: []u8): word.Value {
    _ = env
    var off := 0
    u := agents.UnpackU64(data, mut off) else { return word.BoxInt32(0) }
    return word.Box(Cast[f64](Trunc[i64](u)))
}

/// Converts a `u64` blocking result payload to a JS number.
export BlockingRetU64Bytes(env: mut runtime.Env, data: []u8): word.Value {
    _ = env
    var off := 0
    u := agents.UnpackU64(data, mut off) else { return word.BoxInt32(0) }
    return word.Box(Cast[f64](u))
}

/// Converts an `f64` blocking result payload to a JS number.
export BlockingRetF64Bytes(env: mut runtime.Env, data: []u8): word.Value {
    _ = env
    var off := 0
    u := agents.UnpackU64(data, mut off) else { return word.Box(0.0) }
    return word.Box(f64.FromBits(u))
}

/// Converts UTF-8 bytes in `data` into a JS flat string.
export BlockingRetStrBytes(env: mut runtime.Env, data: []u8): word.Value {
    var off := 0
    slice := agents.UnpackBytes(data, mut off) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "blocking host string decode failed")
    }
    idx := env.s.NewFlat(slice) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "blocking host string allocation failed")
    }
    return word.EncodeStringUnchecked(idx)
}

/// Converts `[]u8` bytes in `data` into a fresh `ArrayBuffer` via a single bulk `CellWriteBytes` copy.
export BlockingRetBytesSlice(env: mut runtime.Env, data: []u8): word.Value {
    var off := 0
    slice := agents.UnpackBytes(data, mut off) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "blocking host byte slice decode failed")
    }
    n := Cast[u64](slice.Len())
    t := runtime.ReserveTop(env, 3) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "blocking host ArrayBuffer root failed")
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
        _ = env.s.bt.CellWriteBytes(env.s.c, store_idx, store_size, elements.StoreHeaderBytes, slice)
    }
    return t.Load(&*env.vs, 1)
}

/// Unpacks a `bool` argument from `args` at `*off`.
export BlockingUnpackBool(args: &agents.BlockingCallArgs, off: mut int): bool {
    v := agents.UnpackU8(args.payload.Items(), off) else { return false }
    return v != 0
}

/// Unpacks an `i32` argument from `args` at `*off`.
export BlockingUnpackI32(args: &agents.BlockingCallArgs, off: mut int): i32 {
    v := agents.UnpackU32(args.payload.Items(), off) else { return 0 }
    return bits.U32AsI32(v)
}

/// Unpacks a `u32` argument from `args` at `*off`.
export BlockingUnpackU32(args: &agents.BlockingCallArgs, off: mut int): u32 {
    return agents.UnpackU32(args.payload.Items(), off) else { 0 }
}

/// Unpacks an `i64` argument from `args` at `*off`.
export BlockingUnpackI64(args: &agents.BlockingCallArgs, off: mut int): i64 {
    v := agents.UnpackU64(args.payload.Items(), off) else { return 0 }
    return Trunc[i64](v)
}

/// Unpacks a `u64` argument from `args` at `*off`.
export BlockingUnpackU64(args: &agents.BlockingCallArgs, off: mut int): u64 {
    return agents.UnpackU64(args.payload.Items(), off) else { 0 }
}

/// Unpacks an `f64` argument from `args` at `*off`.
export BlockingUnpackF64(args: &agents.BlockingCallArgs, off: mut int): f64 {
    v := agents.UnpackU64(args.payload.Items(), off) else { return 0.0 }
    return f64.FromBits(v)
}

/// Unpacks a `str` argument borrowed from `args` at `*off`.
export BlockingUnpackStr(args: &agents.BlockingCallArgs, off: mut int): str from args {
    bytes := agents.UnpackBytes(args.payload.Items(), off) else { return "" }
    return str.From(bytes) else { "" }
}

/// Unpacks a `[]u8` byte slice borrowed from `args` at `*off`.
export BlockingUnpackBytes(args: &agents.BlockingCallArgs, off: mut int): []u8 from args {
    return agents.UnpackBytes(args.payload.Items(), off) else { b"" }
}

/// Frees `args` and produces an empty `BlockingCallResult` (`void` return).
export BlockingFinishVoid(args: agents.BlockingCallArgs): agents.BlockingCallResult {
    h := args.heap
    args.Free()
    return agents.BlockingCallResult.OkEmpty(h)
}

/// Frees `args` and packs a `bool` `BlockingCallResult`.
export BlockingFinishBool(args: agents.BlockingCallArgs, v: bool): agents.BlockingCallResult {
    h := args.heap
    args.Free()
    return BlockingPackBoolResult(h, v)
}

/// Frees `args` and packs an `i32` `BlockingCallResult`.
export BlockingFinishI32(args: agents.BlockingCallArgs, v: i32): agents.BlockingCallResult {
    h := args.heap
    args.Free()
    return BlockingPackI32Result(h, v)
}

/// Frees `args` and packs a `u32` `BlockingCallResult`.
export BlockingFinishU32(args: agents.BlockingCallArgs, v: u32): agents.BlockingCallResult {
    h := args.heap
    args.Free()
    return BlockingPackU32Result(h, v)
}

/// Frees `args` and packs an `i64` `BlockingCallResult`.
export BlockingFinishI64(args: agents.BlockingCallArgs, v: i64): agents.BlockingCallResult {
    h := args.heap
    args.Free()
    return BlockingPackI64Result(h, v)
}

/// Frees `args` and packs a `u64` `BlockingCallResult`.
export BlockingFinishU64(args: agents.BlockingCallArgs, v: u64): agents.BlockingCallResult {
    h := args.heap
    args.Free()
    return BlockingPackU64Result(h, v)
}

/// Frees `args` and packs an `f64` `BlockingCallResult`.
export BlockingFinishF64(args: agents.BlockingCallArgs, v: f64): agents.BlockingCallResult {
    h := args.heap
    args.Free()
    return BlockingPackF64Result(h, v)
}

/// Owned payload holder passed to generated `BlockingWork` wrappers without requiring `agents` or `HeapList` imports.
export linear view struct BlockingWorkBuf {
    export h: agents.BlockingHeapPtr
    export p: HeapList[u8]
}

/// Unwraps `args` into a `BlockingWorkBuf` for reading marshaled arguments in generated `BlockingWork` code.
export BlockingWorkUnwrap(args: BlockingCallArgs): BlockingWorkBuf from args {
    (heap: h, payload: p) := agents.UnwrapBlockingCallArgs(args)
    return BlockingWorkBuf(h: h, p: p)
}

/// Frees `wb`'s argument payload buffer once the generated worker has finished using any borrowed slices.
export BlockingWorkBufFree(wb: BlockingWorkBuf) {
    BlockingWorkBuf(h, p) := wb
    p.Free(h.Alloc())
}

/// Unpacks a `bool` from `p` advancing `off`.
export BlockingBufBool(p: &HeapList[u8], off: mut int): bool {
    v := agents.UnpackU8(p.Items(), off) else { return false }
    return v != 0
}

/// Unpacks an `i32` from `p` advancing `off`.
export BlockingBufI32(p: &HeapList[u8], off: mut int): i32 {
    u := agents.UnpackU32(p.Items(), off) else { return 0 }
    return bits.U32AsI32(u)
}

/// Unpacks a `u32` from `p` advancing `off`.
export BlockingBufU32(p: &HeapList[u8], off: mut int): u32 {
    return agents.UnpackU32(p.Items(), off) else { return 0 }
}

/// Unpacks an `i64` from `p` advancing `off`.
export BlockingBufI64(p: &HeapList[u8], off: mut int): i64 {
    u := agents.UnpackU64(p.Items(), off) else { return 0 }
    return Trunc[i64](u)
}

/// Unpacks a `u64` from `p` advancing `off`.
export BlockingBufU64(p: &HeapList[u8], off: mut int): u64 {
    return agents.UnpackU64(p.Items(), off) else { return 0 }
}

/// Unpacks an `f64` from `p` advancing `off`.
export BlockingBufF64(p: &HeapList[u8], off: mut int): f64 {
    u := agents.UnpackU64(p.Items(), off) else { return 0.0 }
    return f64.FromBits(u)
}

/// Unpacks a borrowed `str` from `p` advancing `off`.
export BlockingBufStr(p: &HeapList[u8], off: mut int): str from p {
    b := agents.UnpackBytes(p.Items(), off) else { b"" }
    return str.From(b) else { "" }
}

/// Unpacks a borrowed `[]u8` slice from `p` advancing `off`.
export BlockingBufBytes(p: &HeapList[u8], off: mut int): []u8 from p {
    return agents.UnpackBytes(p.Items(), off) else { b"" }
}

/// Packs an empty (`void`) `BlockingCallResult`.
export BlockingPackVoidResult(h: agents.BlockingHeapPtr): BlockingCallResult from h {
    return agents.BlockingCallResult.OkEmpty(h)
}

/// Packs a `bool` `BlockingCallResult`, returning `BlockingStatusRangeError` on OOM.
export BlockingPackBoolResult(h: agents.BlockingHeapPtr, v: bool): BlockingCallResult from h {
    var out := HeapList[u8].New(h.Alloc())
    if !agents.PackU8(mut out, h.Alloc(), if v { 1 } else { 0 }) {
        out.Free(h.Alloc())
        return agents.BlockingCallResult.Fail(h, agents.BlockingStatusRangeError, HeapList[u8].New(h.Alloc()))
    }
    return agents.BlockingCallResult.Ok(h, out)
}

/// Packs an `i32` `BlockingCallResult`, returning `BlockingStatusRangeError` on OOM.
export BlockingPackI32Result(h: agents.BlockingHeapPtr, v: i32): BlockingCallResult from h {
    var out := HeapList[u8].New(h.Alloc())
    if !agents.PackU32(mut out, h.Alloc(), Trunc[u32](v)) {
        out.Free(h.Alloc())
        return agents.BlockingCallResult.Fail(h, agents.BlockingStatusRangeError, HeapList[u8].New(h.Alloc()))
    }
    return agents.BlockingCallResult.Ok(h, out)
}

/// Packs a `u32` `BlockingCallResult`, returning `BlockingStatusRangeError` on OOM.
export BlockingPackU32Result(h: agents.BlockingHeapPtr, v: u32): BlockingCallResult from h {
    var out := HeapList[u8].New(h.Alloc())
    if !agents.PackU32(mut out, h.Alloc(), v) {
        out.Free(h.Alloc())
        return agents.BlockingCallResult.Fail(h, agents.BlockingStatusRangeError, HeapList[u8].New(h.Alloc()))
    }
    return agents.BlockingCallResult.Ok(h, out)
}

/// Packs an `i64` `BlockingCallResult`, returning `BlockingStatusRangeError` on OOM.
export BlockingPackI64Result(h: agents.BlockingHeapPtr, v: i64): BlockingCallResult from h {
    var out := HeapList[u8].New(h.Alloc())
    if !agents.PackU64(mut out, h.Alloc(), Trunc[u64](v)) {
        out.Free(h.Alloc())
        return agents.BlockingCallResult.Fail(h, agents.BlockingStatusRangeError, HeapList[u8].New(h.Alloc()))
    }
    return agents.BlockingCallResult.Ok(h, out)
}

/// Packs a `u64` `BlockingCallResult`, returning `BlockingStatusRangeError` on OOM.
export BlockingPackU64Result(h: agents.BlockingHeapPtr, v: u64): BlockingCallResult from h {
    var out := HeapList[u8].New(h.Alloc())
    if !agents.PackU64(mut out, h.Alloc(), v) {
        out.Free(h.Alloc())
        return agents.BlockingCallResult.Fail(h, agents.BlockingStatusRangeError, HeapList[u8].New(h.Alloc()))
    }
    return agents.BlockingCallResult.Ok(h, out)
}

/// Packs an `f64` `BlockingCallResult`, returning `BlockingStatusRangeError` on OOM.
export BlockingPackF64Result(h: agents.BlockingHeapPtr, v: f64): BlockingCallResult from h {
    var out := HeapList[u8].New(h.Alloc())
    if !agents.PackU64(mut out, h.Alloc(), v.Bits()) {
        out.Free(h.Alloc())
        return agents.BlockingCallResult.Fail(h, agents.BlockingStatusRangeError, HeapList[u8].New(h.Alloc()))
    }
    return agents.BlockingCallResult.Ok(h, out)
}

/// Packs a `str` `BlockingCallResult`, returning `BlockingStatusRangeError` on OOM.
export BlockingPackStrResult(h: agents.BlockingHeapPtr, v: str): BlockingCallResult from h {
    return agents.PackBlockingStrResult(h, v)
}

/// Packs a `[]u8` `BlockingCallResult`, returning `BlockingStatusRangeError` on OOM.
export BlockingPackBytesResult(h: agents.BlockingHeapPtr, v: []u8): BlockingCallResult from h {
    return agents.PackBlockingBytesResult(h, v)
}
