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

// Error stack capture and V8-shape formatting.

// An Error cell's [[ErrorData]] (cell.mk's Error row: OffErrorData raw word, OffErrorValue value word) tracks:
// - ErrorStateUncaptured (0): no frames recorded (e.g. runtime.NewError or an empty VM stack), OffErrorValue is undefined.
// - ErrorStateCaptured (1): OffErrorValue holds a private packed Array of 2 * count boxed i32s (fn_index, pc).
// - ErrorStateFormatted (2): OffErrorValue holds the lazily formatted stack String cached on first read.
// - ErrorStateInline (low 2 bits == 3): zero-allocation inline capture for 1 or 2 frames:
//   - Frame 0 packed in OffErrorData: bits 0..1 = 3, bit 2 = is_no_pc, bits 3..33 = pc (31b), bits 34..63 = fn_index (30b).
//   - Frame 1 (optional) in OffErrorValue: `undefined` for 1 frame, or `BoxInt32` (bit 0 = is_no_pc, bits 1..15 = fn_index,
//     bits 16..31 = pc) for 2 frames. Formatting decodes lazily on first `.stack` read and caches into ErrorStateFormatted.

// Rooting: every heap value kept across a call that may allocate or run script (Error objects,
// internal frame arrays, headers, atoms) lives in a VM-stack temporary (`runtime.Reserve` / `ReserveTop`) or in
// `cx.pending` and is reloaded after each collecting call. Frame formatting builds its bytes in a scratch sub-arena
// (`Env.scratch`) with a shared `&runtime.Env` so no GC occurs while reading atoms or code images.

/// The byte offsets of [[ErrorData]]'s words after the header (cell.mk's Error row: raw, then value).
export const OffErrorData: u64 = 16
/// The byte offset of [[ErrorData]]'s traced value word after the header (captured frames Array or formatted String).
export const OffErrorValue: u64 = 24

/// Low 2-bit tag mask in OffErrorData distinguishing ErrorData representations.
export const ErrorStateTagMask: u64 = 3
/// [[ErrorData]] state tags stored in OffErrorData: uncaptured (0), captured frames Array (1), formatted String (2).
export const ErrorStateUncaptured: u64 = 0
/// [[ErrorData]] state tag: OffErrorValue holds the private packed Array of captured (fn_index, pc) pairs.
export const ErrorStateCaptured: u64 = 1
/// [[ErrorData]] state tag: OffErrorValue holds the lazily formatted stack String.
export const ErrorStateFormatted: u64 = 2
/// [[ErrorData]] state tag (low 2 bits == 3): 1 or 2 frames packed inline without heap allocation.
export const ErrorStateInline: u64 = 3

const InlineF0FnMax: u32 = 0x3FFF_FFFF
const InlineF0PcMax: u32 = 0x7FFF_FFFF
const InlineF1FnMax: u32 = 0x7FFF
const InlineF1PcMax: u32 = 0xFFFF

/// True iff `state` (loaded from OffErrorData) encodes 1 or 2 inline-packed stack frames.
export IsInlineErrorState(state: u64): bool {
    return (state & ErrorStateTagMask) == ErrorStateInline
}

/// Inline-packed representation of 0..2 stack frames using only raw integer fields.
export struct InlinePackedFrames {
    export data: u64
    export has_f1: bool
    export f1_bits: u32
}

/// Converts an `InlinePackedFrames` second-frame field into its `word.Value` (`Undefined` or `BoxInt32`).
export InlinePackedFrames.Val(&self): word.Value {
    return if self.has_f1 { word.BoxInt32(bits.U32AsI32(self.f1_bits)) } else { word.Undefined }
}

/// Packs 0, 1, or 2 frames into raw inline fields without heap allocation; returns none if > 2 frames or a
/// frame index / pc exceeds the inline bit budget.
export TryPackInlineFrames(count: int, f0: runtime.FramePc, f1: runtime.FramePc): ?InlinePackedFrames {
    if count == 0 {
        return some(InlinePackedFrames(data: ErrorStateUncaptured, has_f1: false, f1_bits: 0))
    }
    if count > 2 {
        return none
    }
    if f0.fn_index > InlineF0FnMax || (f0.pc != runtime.NoPc && f0.pc > InlineF0PcMax) {
        return none
    }
    f0_no_pc: u64 = if f0.pc == runtime.NoPc { 1 } else { 0 }
    f0_pc: u64 = if f0.pc == runtime.NoPc { 0 } else { u64(f0.pc) }
    data := ErrorStateInline | (f0_no_pc << 2) | (f0_pc << 3) | (u64(f0.fn_index) << 34)
    if count == 1 {
        return some(InlinePackedFrames(data: data, has_f1: false, f1_bits: 0))
    }
    if f1.fn_index > InlineF1FnMax || (f1.pc != runtime.NoPc && f1.pc > InlineF1PcMax) {
        return none
    }
    f1_no_pc: u32 = if f1.pc == runtime.NoPc { 1 } else { 0 }
    f1_pc: u32 = if f1.pc == runtime.NoPc { 0 } else { f1.pc }
    p1: u32 = f1_no_pc | (f1.fn_index << 1) | (f1_pc << 16)
    return some(InlinePackedFrames(data: data, has_f1: true, f1_bits: p1))
}

/// Decodes 1 or 2 inline-packed frames from `(state, val)` into `out` and returns their count.
export DecodeInlineFrames(state: u64, val: word.Value, out: mut [MaxStackFrames]runtime.FramePc): int {
    if !IsInlineErrorState(state) {
        return 0
    }
    f0_no_pc := ((state >> 2) & 1) != 0
    f0_pc := if f0_no_pc { runtime.NoPc } else { Trunc[u32]((state >> 3) & u64(InlineF0PcMax)) }
    f0_fn := Trunc[u32]((state >> 34) & u64(InlineF0FnMax))
    out[0] = runtime.FramePc(fn_index: f0_fn, pc: f0_pc)
    if word.IsInt32(val) {
        p1 := bits.I32Bits(word.UnboxInt32(val))
        f1_no_pc := (p1 & 1) != 0
        f1_fn := (p1 >> 1) & InlineF1FnMax
        f1_pc := if f1_no_pc { runtime.NoPc } else { (p1 >> 16) & InlineF1PcMax }
        out[1] = runtime.FramePc(fn_index: f1_fn, pc: f1_pc)
        return 2
    }
    return 1
}

/// Zero-memset fast VM-stack walk collecting up to 2 frames (same K5 bounds and `skip_self` semantics as
/// `CaptureStackFrames` with `opt_arg == NoOptArg`). Returns `count == 3` if more than 2 frames exist.
export WalkInlineFrames(
    env: &runtime.Env,
    self_fp: u64,
    skip_self: bool,
): (count: int, f0: runtime.FramePc, f1: runtime.FramePc) {
    empty := runtime.FramePc(fn_index: 0, pc: 0)
    c := &*env.s.agent_cx
    vs := &*env.vs
    if c.vm_sp == 0 {
        return (count: 0, f0: empty, f1: empty)
    }
    skip := env.natives.ScopeIndex()
    committed := vs.CommittedBytes()
    has_self := skip_self && self_fp < committed
    self_fn := if has_self { stack.DecodeFrameFnIndex(vs.ReadFrameCell(self_fp, stack.CellCodeRecord)) } else { 0 }
    var upper := if c.vm_sp < committed { c.vm_sp } else { committed }
    var fp := c.lumen_fp
    var pc := c.lumen_pc
    var seen_raw := 0
    var kept := 0
    var f0 := empty
    var f1 := empty
    for {
        if fp >= upper || upper - fp < WalkedBytes {
            break
        }
        cell1 := vs.ReadFrameCell(fp, stack.CellCodeRecord)
        if !stack.IsNativeMarkerCell(cell1) {
            here := pc
            pc = Trunc[u32](vs.ReadFrameCell(fp, stack.CellReturnState))
            idx := stack.DecodeFrameFnIndex(cell1)
            if idx != skip {
                if seen_raw == 0 && has_self && idx == self_fn {
                    seen_raw += 1
                } else {
                    seen_raw += 1
                    frame := runtime.FramePc(fn_index: idx, pc: if stack.IsArgsOnlyCell(cell1) { runtime.NoPc } else { here })
                    if kept == 0 {
                        f0 = frame
                        kept = 1
                    } else if kept == 1 {
                        f1 = frame
                        kept = 2
                    } else {
                        return (count: 3, f0: f0, f1: f1)
                    }
                }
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
    return (count: kept, f0: f0, f1: f1)
}

/// Maximum frames captured per stack trace (the engine specification section 19; a target).
// OCT: mirrors 's frame limit locally until oct_exec.tuning exports it.
export const MaxStackFrames: int = 64

/// Walk window so `constructorOpt` below shallow helpers still leaves up to MaxStackFrames frames.
const WalkCap: int = 256

/// Sentinel `opt_arg` meaning no `constructorOpt` argument was supplied.
export const NoOptArg: u32 = 0xFFFF_FFFF

/// Native stack reserve for CT1.8 recursion guard inside `Error.prototype.stack` getter.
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

/// Walks `env`'s VM stack with K5 bounds matching `runtime.WalkFrames` and returns the walked frame index matching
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

/// Stores `frames` into the Error object in `t[err_cell]`, using zero-allocation inline packing for 1–2 frames and
/// falling back to a private packed Array in `t[arr_cell]` for deeper stacks. Clears `t[arr_cell]` on success.
/// Leaves `OffErrorData` at ErrorStateUncaptured when `frames` is empty.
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
    if frames.Len() <= 2 {
        f1 := if frames.Len() == 2 { frames[1] } else { runtime.FramePc(fn_index: 0, pc: 0) }
        if packed := TryPackInlineFrames(frames.Len(), frames[0], f1) {
            var h := runtime.HeapOf(mut *env.s)
            err_idx := word.RefIndex(t.Load(&*env.vs, err_cell))
            rec := env.ss.GetShape(h.ShapeId(err_idx))
            size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
            if !h.StoreValue(err_idx, size, OffErrorValue, packed.Val()) || !h.StoreRaw64(err_idx, size, OffErrorData, packed.data) {
                _ = runtime.InternalIn(env)
                return false
            }
            return true
        }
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
    walk := WalkInlineFrames(&*env, 0, false)
    if walk.count == 0 {
        return true
    }
    if walk.count <= 2 {
        if packed := TryPackInlineFrames(walk.count, walk.f0, walk.f1) {
            err_idx := word.RefIndex(env.s.agent_cx.pending)
            var h := runtime.HeapOf(mut *env.s)
            rec := env.ss.GetShape(h.ShapeId(err_idx))
            size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
            if !h.StoreValue(err_idx, size, OffErrorValue, packed.Val()) || !h.StoreRaw64(err_idx, size, OffErrorData, packed.data) {
                _ = runtime.InternalIn(env)
                return false
            }
            return true
        }
    }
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

/// Checks native stack room for recursive getter calls during `Error.prototype.stack` formatting (CT1.8).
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
