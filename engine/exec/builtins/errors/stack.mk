// Why: Captures VM call stacks into `[[ErrorData]]` and formats V8-style stack trace strings lazily.
// What: `OffErrorData`, `OffErrorValue`, `ErrorStateUncaptured`, `ErrorStateCaptured`, `ErrorStateFormatted`, `MaxStackFrames`, `NoOptArg`, `CaptureStackFrames`, `StoreCapturedFrames`, `CaptureFramesIntoPending`, `LoadThisErrorData`, `ReadCapturedFrames`, `CheckStackRoom`, and `AppendFormattedFrames`.
// How: Stores raw `(fn_index, pc)` pairs in a private packed Array on capture and formats source positions on first `stack` read in a scratch sub-arena before caching the result string.

import builtins.object
import oct_base.bits
import oct_front.lumen
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.shape
import oct_object.string
import runtime

/// The byte offsets of [[ErrorData]]'s words after the header (cell.mk's Error row: raw, then value).
export const OffErrorData: u64 = 16
/// The byte offset of [[ErrorData]]'s traced value word after the header (captured frames Array or formatted String).
export const OffErrorValue: u64 = 24

/// [[ErrorData]] state tags stored in OffErrorData: uncaptured (0), captured frames Array (1), formatted String (2).
export const ErrorStateUncaptured: u64 = 0
/// [[ErrorData]] state tag: OffErrorValue holds the private packed Array of captured (fn_index, pc) pairs.
export const ErrorStateCaptured: u64 = 1
/// [[ErrorData]] state tag: OffErrorValue holds the lazily formatted stack String.
export const ErrorStateFormatted: u64 = 2

/// Maximum frames captured per stack trace.
// OCT: mirrors the stack frame limit locally until `oct_exec.tuning` exports it.
export const MaxStackFrames: int = 64

/// Walk window so `constructorOpt` below shallow helpers still leaves up to MaxStackFrames frames.
const WalkCap: int = 256

/// Sentinel `opt_arg` meaning no `constructorOpt` argument was supplied.
export const NoOptArg: u32 = 0xFFFF_FFFF

/// Native stack reserve for recursion guard inside `Error.prototype.stack` getter.
const StackReserveBytes: u64 = 16 << 10

/// Lumen image directory index of the checkpointed source-position table (lumen/image.mk SecPositions).
const ImageSecPositions: int = 9

const WalkedBytes: u64 = stack.NativeMarkerCells * stack.VmStackCellBytes
const FixedFrameBytes: u64 = stack.LumenHeaderFixedCells * stack.VmStackCellBytes

/// Captures up to MaxStackFrames (fn_index, pc) pairs from `env`'s VM stack into `out` and returns the count.
/// When `opt_arg != NoOptArg` and that argument is callable, elides that frame and every frame above it (returning 0
/// when absent). Otherwise, when `skip_self` is true, skips the active frame at `fp`.
export CaptureStackFrames(
    env: mut runtime.Env,
    fp: u64,
    opt_arg: u32,
    skip_self: bool,
    out: mut [MaxStackFrames]runtime.FramePc,
): int {
    var is_opt_callable := false
    var opt_fn_index: ?u32 = none
    if opt_arg != NoOptArg && runtime.IsCallable(env, runtime.Arg(&*env, fp, opt_arg)) {
        is_opt_callable = true
        opt_w := runtime.Arg(&*env, fp, opt_arg)
        if word.IsObject(opt_w) && cell.IsFunctionType(object.InstanceTypeOf(env, word.RefIndex(opt_w))) {
            opt_fn_index = some(FnIndexAt(mut *env.s, &*env.vs, fp, opt_arg))
        }
    }
    opt := if is_opt_callable { runtime.Arg(&*env, fp, opt_arg) } else { word.Undefined }
    var raw: [WalkCap]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: 0); WalkCap]
    raw_n := runtime.WalkStack(&*env, mut raw[..])
    if raw_n == 0 {
        return 0
    }
    var start := 0
    if is_opt_callable {
        if hit := FindOptFrameIndex(&*env, opt, opt_fn_index) {
            start = hit + 1
        } else {
            return 0
        }
    } else if skip_self && fp < env.vs.CommittedBytes() {
        self_fn := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
        if raw[0].fn_index == self_fn {
            start = 1
        }
    }
    if start >= raw_n {
        return 0
    }
    avail := raw_n - start
    count := if avail > MaxStackFrames { MaxStackFrames } else { avail }
    for i in 0..count {
        out[i] = raw[start + i]
    }
    return count
}

/// Walks `env`'s VM stack with bounds matching `runtime.WalkFrames` and returns the walked frame index matching
/// callable `opt` (by `CellCallee` object identity when present, else `opt_fn_index` for synthetic callee-less frames).
FindOptFrameIndex(env: &runtime.Env, opt: word.Value, opt_fn_index: ?u32): ?int {
    c := &*env.s.agent_cx
    vs := &*env.vs
    if c.vm_sp == 0 {
        return none
    }
    skip := env.natives.ScopeIndex()
    var upper := if c.vm_sp < vs.CommittedBytes() { c.vm_sp } else { vs.CommittedBytes() }
    var fp := c.lumen_fp
    var frame_i := 0
    for frame_i < WalkCap {
        if fp >= upper || upper - fp < WalkedBytes {
            break
        }
        cell1 := vs.ReadFrameCell(fp, stack.CellCodeRecord)
        if !stack.IsNativeMarkerCell(cell1) {
            idx := stack.DecodeFrameFnIndex(cell1)
            if idx != skip {
                callee := if upper - fp >= FixedFrameBytes { vs.ReadFrameCell(fp, stack.CellCallee) } else { word.Undefined }
                if word.IsObject(callee) {
                    if callee == opt {
                        return some(frame_i)
                    }
                } else if want_idx := opt_fn_index {
                    if idx == want_idx {
                        return some(frame_i)
                    }
                }
                frame_i += 1
            }
        }
        if fp == 0 {
            break
        }
        prev := vs.ReadFrameCell(fp, stack.CellCallerVmSp)
        if prev >= fp {
            break
        }
        upper = fp
        fp = prev
    }
    return none
}

/// Stores `frames` into a private packed Array in `t[arr_cell]` and attaches it to the Error object in `t[err_cell]`.
/// Clears `t[arr_cell]` on success. Leaves `OffErrorData` at ErrorStateUncaptured when `frames` is empty.
export StoreCapturedFrames(
    env: mut runtime.Env,
    t: &runtime.Temps,
    err_cell: u64,
    arr_cell: u64,
    frames: []runtime.FramePc,
): bool {
    if frames.Len() == 0 {
        return true
    }
    if !runtime.NewListIn(env, t, arr_cell) {
        return false
    }
    for i in 0..frames.Len() {
        if !runtime.SetItemIn(env, t, arr_cell, Trunc[u32](Cast[u64](2 * i)), word.BoxInt32(bits.U32AsI32(frames[i].fn_index))) {
            return false
        }
        if !runtime.SetItemIn(env, t, arr_cell, Trunc[u32](Cast[u64](2 * i + 1)), word.BoxInt32(bits.U32AsI32(frames[i].pc))) {
            return false
        }
    }
    var h := runtime.HeapOf(mut *env.s)
    err_idx := word.RefIndex(t.Load(&*env.vs, err_cell))
    rec := env.ss.GetShape(h.ShapeId(err_idx))
    size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    if !h.StoreValue(err_idx, size, OffErrorValue, t.Load(&*env.vs, arr_cell)) || !h.StoreRaw64(err_idx, size, OffErrorData, ErrorStateCaptured) {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, arr_cell, word.Undefined)
    return true
}

/// Captures frames for a pending Error cell in `cx.pending` (used by ThrowNative, which has no frame of its own).
export CaptureFramesIntoPending(env: mut runtime.Env): bool {
    var frames: [MaxStackFrames]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: 0); MaxStackFrames]
    raw_n := runtime.WalkStack(&*env, mut frames[..])
    if raw_n == 0 {
        return true
    }
    t := runtime.ReserveTop(env, 2) else {
        return false
    }
    t.Store(mut *env.vs, 0, env.s.agent_cx.pending)
    defer runtime.Release(env, t)
    return StoreCapturedFrames(env, &t, 0, 1, frames[0..raw_n])
}

FnIndexAt(s: mut string.StrHeap, vs: &stack.VmStack, fp: u64, arg: u32): u32 {
    var h := runtime.HeapOf(s)
    argc := vs.ReadFrameCell(fp, stack.CellArgc)
    fn_w := if u64(arg) < argc { vs.ReadFrameCell(fp, stack.CellArgsBase +% u64(arg)) } else { word.Undefined }
    return closure.FunctionIndex(&h, word.RefIndex(fn_w))
}

/// Reads [[ErrorData]] (`OffErrorData`, `OffErrorValue`) of the `this` Error object in native frame `fp`.
export LoadThisErrorData(
    s: mut string.StrHeap,
    vs: &stack.VmStack,
    ss: &shape.ShapeSpace,
    fp: u64,
): (state: u64, val: word.Value) {
    var h := runtime.HeapOf(s)
    idx := word.RefIndex(vs.ReadFrameCell(fp, stack.CellThis))
    rec := ss.GetShape(h.ShapeId(idx))
    size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    return (state: h.LoadValue(idx, size, OffErrorData), val: h.LoadValue(idx, size, OffErrorValue))
}

/// Reads the (fn_index, pc) pairs from the private Array in `t[frames_cell]` into `out` and returns their count.
export ReadCapturedFrames(
    env: mut runtime.Env,
    t: &runtime.Temps,
    frames_cell: u64,
    out: mut [MaxStackFrames]runtime.FramePc,
): int {
    var h := runtime.HeapOf(mut *env.s)
    w := t.Load(&*env.vs, frames_cell)
    if !word.IsObject(w) {
        return 0
    }
    arr := word.RefIndex(w)
    pair_count := elements.ArrayLength(&h, arr) / 2
    n := if Cast[int](pair_count) > MaxStackFrames { MaxStackFrames } else { Cast[int](pair_count) }
    for i in 0..n {
        fn_w := elements.GetElement(&h, arr, Trunc[u32](Cast[u64](2 * i))) else { word.BoxInt32(0) }
        pc_w := elements.GetElement(&h, arr, Trunc[u32](Cast[u64](2 * i + 1))) else { word.BoxInt32(-1) }
        out[i] = runtime.FramePc(
            fn_index: bits.I32Bits(word.UnboxInt32(fn_w)),
            pc: bits.I32Bits(word.UnboxInt32(pc_w)),
        )
    }
    return n
}

/// Checks native stack room for recursive getter calls during `Error.prototype.stack` formatting.
export CheckStackRoom(env: mut runtime.Env): bool {
    var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        _ = runtime.InternalIn(env)
        return false
    }
    return !word.IsSentinel(runtime.CheckStack(mut h, StackReserveBytes))
}

/// Joins `t[header_cell]` with the formatted `\n    at ...` lines of `frames`: returns the full String, or a sentinel.
export AppendFormattedFrames(
    env: mut runtime.Env,
    t: &runtime.Temps,
    header_cell: u64,
    frames: []runtime.FramePc,
): word.Value {
    if frames.Len() == 0 {
        return t.Load(&*env.vs, header_cell)
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var buf := List[u8].New(&sc)
    for i in 0..frames.Len() {
        if !PushStr(mut buf, "\n") || !FormatFrame(&*env, frames[i], mut buf) {
            return runtime.InternalIn(env)
        }
    }
    tail := object.NewString(env, buf.Items())
    if word.IsSentinel(tail) {
        return tail
    }
    return object.Join(env, t.Load(&*env.vs, header_cell), tail)
}

/// Formats one frame into `out` in V8 shape (`    at name (loc)` or clean fallback). False only on OOM.
FormatFrame(env: &runtime.Env, frame: runtime.FramePc, out: mut List[u8]): bool {
    if !PushStr(out, "    at ") {
        return false
    }
    entry := env.code.GetFunction(frame.fn_index) else {
        return PushStr(out, "<unknown>")
    }
    if entry.Kind() == trusted.CodeKindNative {
        return PushStr(out, "<native>")
    }
    img := env.code.States().Verified(frame.fn_index) else {
        if !PushStr(out, "<anonymous>") {
            return false
        }
        return if frame.pc != runtime.NoPc { AppendPcLoc(out, frame.pc) } else { true }
    }
    bytes := img.Bytes()
    info := lumen.ImageFunction(bytes) else {
        return PushStr(out, "<unknown>")
    }
    if !AppendFrameName(env, &info, out) {
        return false
    }
    if frame.pc == runtime.NoPc {
        return true
    }
    if pos := LookupFrameSourcePos(bytes, frame.pc) {
        if !PushStr(out, " (<anonymous>@") || !PushU32(out, pos) || !PushStr(out, ")") {
            return false
        }
        return true
    }
    return AppendPcLoc(out, frame.pc)
}

AppendPcLoc(out: mut List[u8], pc: u32): bool {
    return PushStr(out, " (pc:") && PushU32(out, pc) && PushStr(out, ")")
}

AppendFrameName(env: &runtime.Env, info: &lumen.ImageFunctionInfo, out: mut List[u8]): bool {
    if info.name_atom != 0 && info.name_atom != lumen.ImageNoAtom {
        cl := env.s.Cells()
        if span := cl.SpanOf(info.name_atom) {
            if span.len > 0 {
                return PushAtomBytes(&cl, &span, out)
            }
        }
    }
    fallback := match info.kind {
        lumen.FunctionKind.Script { "<script>" }
        lumen.FunctionKind.Eval { "<eval>" }
        lumen.FunctionKind.Module { "<module>" }
        _ { "<anonymous>" }
    }
    return PushStr(out, fallback)
}

LookupFrameSourcePos(img_bytes: []u8, pc: u32): ?u32 {
    pos_off := bits.ReadU32LE(img_bytes, lumen.ImageDirOffset + 8 * ImageSecPositions) else {
        return none
    }
    pos_len := bits.ReadU32LE(img_bytes, lumen.ImageDirOffset + 8 * ImageSecPositions + 4) else {
        return none
    }
    end_u64 := u64(pos_off) +% u64(pos_len)
    if end_u64 > Cast[u64](img_bytes.Len()) || pos_len == 0 {
        return none
    }
    sec := img_bytes[Cast[int](pos_off)..Cast[int](end_u64)]
    hit := (lumen.LookupSourcePosEncoded(sec, pc) else { none }) else {
        return none
    }
    return some(hit.source_pos)
}

PushAtomBytes(cl: &string.Cells, span: &string.Span, out: mut List[u8]): bool {
    var chunk: [256]u8 = [0; 256]
    var done: u64 = 0
    for done < span.len {
        rem := span.len - done
        take := if rem > 256 { 256 } else { Cast[int](rem) }
        cl.ReadBytes(span.idx, span.size, span.off +% done, mut chunk[0..take])
        for i in 0..take {
            out.Push(chunk[i]) else {
                return false
            }
        }
        done = done +% Cast[u64](take)
    }
    return true
}

PushStr(out: mut List[u8], s: str): bool {
    for b in s.AsBytes() {
        out.Push(b) else {
            return false
        }
    }
    return true
}

PushU32(out: mut List[u8], v: u32): bool {
    var buf: [10]u8 = [0; 10]
    var n := 10
    var x := v
    for {
        n -= 1
        buf[n] = 0x30 + Trunc[u8](x % 10)
        x = x / 10
        if x == 0 {
            break
        }
    }
    for i in n..10 {
        out.Push(buf[i]) else {
            return false
        }
    }
    return true
}
