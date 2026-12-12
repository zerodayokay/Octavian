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

/// Native stack reserve for CT1.8 recursion guard inside `Error.prototype.stack` getter.
const StackReserveBytes: u64 = 16 << 10

// Extract the optional constructor once, before the unbounded part of
// the search. No property getter is involved in finding a matching frame.
CaptureStackFrames(env: mut runtime.Env, fp: u64, out: mut []runtime.FramePc): int {
    if !runtime.IsCallable(env, runtime.Arg(&*env, fp, 1)) {
        return runtime.WalkStackBelow(&*env, fp, word.Undefined, none, out)
    }
    var idx: ?u32 = none
    opt := runtime.Arg(&*env, fp, 1)
    if word.IsObject(opt) && cell.IsFunctionType(object.InstanceTypeOf(env, word.RefIndex(opt))) {
        idx = some(FnIndexAt(mut *env.s, &*env.vs, fp, 1))
    }
    return runtime.WalkStackBelow(&*env, fp, runtime.Arg(&*env, fp, 1), idx, out)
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
