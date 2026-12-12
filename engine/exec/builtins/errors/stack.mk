// Why: Preserve the stack at creation without formatting on the hot path.
// What: Compact frame capture, decoding and Error stack formatting.
// How: Store the shortest captures inline and resolve named source text
// once per script only when a host or JS actually requests a stack.

import builtins.object
import oct_front.lumen
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.string
import runtime

/// Walk window so `constructorOpt` below shallow helpers still leaves up to runtime.MaxStackFrames frames.
const WalkCap: int = 256

/// Native stack reserve for CT1.8 recursion guard inside `Error.prototype.stack` getter.
const StackReserveBytes: u64 = 16 << 10

const WalkedBytes: u64 = stack.NativeMarkerCells * stack.VmStackCellBytes
const FixedFrameBytes: u64 = stack.LumenHeaderFixedCells * stack.VmStackCellBytes

/// Captures up to runtime.MaxStackFrames (fn_index, pc) pairs from `env`'s VM stack into `out` and returns the count.
/// When the optional argument is callable, elides that frame and every frame above it (returning 0
/// when absent). Otherwise, when `skip_self` is true, skips the active frame at `fp`.
export CaptureStackFrames(
    env: mut runtime.Env,
    fp: u64,
    opt_arg: u32,
    skip_self: bool,
    out: mut [runtime.MaxStackFrames]runtime.FramePc,
): int {
    var is_opt_callable := false
    var opt_fn_index: ?u32 = none
    if runtime.IsCallable(env, runtime.Arg(&*env, fp, opt_arg)) {
        is_opt_callable = true
        opt_w := runtime.Arg(&*env, fp, opt_arg)
        if word.IsObject(opt_w) && cell.IsFunctionType(object.InstanceTypeOf(env, word.RefIndex(opt_w))) {
            opt_fn_index = some(FnIndexAt(mut *env.s, &*env.vs, fp, opt_arg))
        }
    }
    opt := if is_opt_callable { runtime.Arg(&*env, fp, opt_arg) } else { word.Undefined }
    var raw: [WalkCap]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: 0); WalkCap]
    raw_n := runtime.WalkStack(&*env, mut raw)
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
    count := if avail > runtime.MaxStackFrames { runtime.MaxStackFrames } else { avail }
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


FnIndexAt(s: mut string.StrHeap, vs: &stack.VmStack, fp: u64, arg: u32): u32 {
    var h := runtime.HeapOf(s)
    argc := vs.ReadFrameCell(fp, stack.CellArgc)
    fn_w := if u64(arg) < argc { vs.ReadFrameCell(fp, stack.CellArgsBase +% u64(arg)) } else { word.Undefined }
    return closure.FunctionIndex(&h, word.RefIndex(fn_w))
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
    FormatFrames(&*env, &sc, frames, mut buf) else {
        return runtime.InternalIn(env)
    }
    tail := object.NewString(env, buf.Items())
    if word.IsSentinel(tail) {
        return tail
    }
    return object.Join(env, t.Load(&*env.vs, header_cell), tail)
}

/// Format frame lines from captured numbers without consulting JS
/// properties. The per-source line cache is local to this formatting run.
export FormatFrames(env: &runtime.Env, a: &Arena, frames: []runtime.FramePc, out: mut List[u8]): OutOfMemory!void {
    var lines := runtime.LineTableCache.New(a)
    for i in 0..frames.Len() {
        if !PushStr(out, "\n") || !FormatFrame(env, frames[i], mut lines, out) {
            fail OutOfMemory
        }
    }
}

/// Formats one frame into `out` in V8 shape (`    at name (loc)` or clean fallback). False only on OOM.
FormatFrame(env: &runtime.Env, frame: runtime.FramePc, lines: mut runtime.LineTableCache, out: mut List[u8]): bool {
    if !PushStr(out, "    at ") {
        return false
    }
    entry := env.code.GetFunction(frame.fn_index) else {
        return PushStr(out, "<unknown>")
    }
    if entry.Kind() == trusted.CodeKindNative {
        return PushStr(out, "<native>")
    }
    if entry.Kind() == trusted.CodeKindFnWasm {
        if !PushStr(out, "wasm-function[") || !PushU32(out, frame.fn_index) || !PushStr(out, "]") {
            return false
        }
        return if frame.pc != runtime.NoPc { AppendPcLoc(out, frame.pc) } else { true }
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
    if pos := lumen.ImageSourcePosition(bytes, frame.pc) {
        lc_opt := lines.Lookup(&*env.jobs, frame.fn_index, pos) else { return false }
        if lc := lc_opt {
            name := env.jobs.ScriptName(frame.fn_index) else { "<script>" }
            return PushStr(out, " (") && PushStr(out, name) && PushStr(out, ":") &&
                PushU32(out, lc.line) && PushStr(out, ":") && PushU32(out, lc.col) && PushStr(out, ")")
        }
        // A standalone LUMA image retains offsets but carries no source.
        return PushStr(out, " (source byte ") && PushU32(out, pos) && PushStr(out, ")")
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
