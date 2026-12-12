// Why: paused debugger sessions need call-frame inspection, live eval, property enumeration, CPU profiling, and heap snapshots.
// What: CollectDebugCallFrames*, EvalExpressionInEnv, Inside.EvaluateOnCallFrame, GetPinnedObjectPropertiesInEnv, Inside.GetObjectProperties, FormatRemotePreview*, CPU profiler start/sample/stop, TakeHeapSnapshot*, RequestPause*, and PinDebugObject helpers.
// How: pins remote objects with generation-tagged handles in env.jobs and delegates sampling and snapshot streaming to octavian.profiler.

import oct_exec.runtime
import oct_front.lumen
import oct_front.prism
import oct_front.spectrum.ops
import oct_heap.word
import oct_object.cell
import oct_platform.native
import profiler

// Maximum call frames collected during a single debugger stack walk.
const MaxDebugCallFrames: int = 64

/// Resolves `(fn_index, pc)` to 1-based `(line, col)` using `meta`'s tracked script and `SecPositions`.
ResolveDebugLineCol(
    env: &runtime.Env,
    meta: &DebugSessionMeta,
    a: &Arena,
    fn_index: u32,
    pc: u32,
): (script_id: u32, url: str, fn_name: str, line: u32, col: u32) {
    var script_id: u32 = 0
    var url: str = ""
    var fn_name: str = "(anonymous)"
    var line: u32 = 1
    var col: u32 = 1

    if img := env.code.States().Verified(fn_index) {
        if fmeta := lumen.ImageFunction(img.Bytes()) {
            if fmeta.name_atom != lumen.ImageNoAtom {
                cl := env.s.Cells()
                if span := cl.SpanOf(fmeta.name_atom) {
                    if raw := cl.SpanBytes(span) {
                        var ok := true
                        s := str.From(raw) else {
                            ok = false
                            ""
                        }
                        if ok && s.Len() > 0 {
                            fn_name = a.Dup(s) else { "(anonymous)" }
                        }
                    }
                }
            }
        }
        if rec := meta.FindScriptForFn(fn_index) {
            script_id = rec.script_id
            s_url := meta.ScriptUrl(&rec)
            s_src := meta.ScriptSource(&rec)
            url = a.Dup(s_url) else { "" }
            if fn_index == rec.root_fn && fn_name == "(anonymous)" {
                fn_name = "(script)"
            }
            if pos_sec := runtime.PositionsSectionOf(img.Bytes()) {
                var sc := a.Sub() else {
                    return (script_id: script_id, url: url, fn_name: fn_name, line: line, col: col)
                }
                defer sc.Free()
                var ok_sm := true
                entries := lumen.DecodeSourceMap(&sc, pos_sec) else {
                    ok_sm = false
                    List[lumen.SourceMapEntry].New(&sc)
                }
                if ok_sm {
                    var best_pos: u32 = 0
                    var has_best := false
                    for e in entries.Items() {
                        if e.pc <= pc {
                            best_pos = e.source_pos
                            has_best = true
                        } else {
                            break
                        }
                    }
                    if has_best {
                        psrc := prism.Source.FromStr(&sc, s_url, s_src, prism.SourceKind.Script, prism.ParseGoal.ScriptGoal) else {
                            return (script_id: script_id, url: url, fn_name: fn_name, line: line, col: col)
                        }
                        lt := prism.LineTable.FromBytes(&sc, psrc.bytes) else {
                            return (script_id: script_id, url: url, fn_name: fn_name, line: line, col: col)
                        }
                        lc := lt.Lookup(psrc.bytes, best_pos)
                        line = lc.line
                        col = lc.col
                    }
                }
            }
        }
    }
    return (script_id: script_id, url: url, fn_name: fn_name, line: line, col: col)
}

/// Walks the live VM call stack of `env` (innermost first) and resolves each JS frame using `meta`.
export CollectDebugCallFramesMeta(
    env: &runtime.Env,
    meta: &DebugSessionMeta,
    a: &Arena,
): OutOfMemory!List[DebugCallFrame] from a {
    var out := List[DebugCallFrame].New(a)
    var raw_frames: [MaxDebugCallFrames]runtime.FrameEntry = [runtime.FrameEntry(fn_index: 0, pc: 0, fp: 0); MaxDebugCallFrames]
    n := runtime.WalkStackWithFp(env, mut raw_frames)
    for i in 0..n {
        fr := raw_frames[i]
        if fr.pc == runtime.NoPc {
            continue
        }
        loc := ResolveDebugLineCol(env, meta, a, fr.fn_index, fr.pc)
        try out.Push(DebugCallFrame(
            frame_id: Trunc[u32](out.Len()),
            fn_index: fr.fn_index,
            fp: fr.fp,
            pc: fr.pc,
            script_id: loc.script_id,
            url: loc.url,
            fn_name: loc.fn_name,
            line: loc.line,
            col: loc.col,
        ))
    }
    return out
}

/// Returns true iff pause `info` originated from an explicit `debugger;` statement (`Op.Debugger`).
export IsDebuggerStatementPause(info: &DebugPauseInfo): bool {
    return info.orig_opcode == ops.OpCode(ops.Op.Debugger)
}

/// Walks the live VM call stack of `env` (innermost first) and resolves each JS frame into a `DebugCallFrame`.
export CollectDebugCallFrames(
    env: &runtime.Env,
    dbg: &DebuggerSession,
    a: &Arena,
): OutOfMemory!List[DebugCallFrame] from a {
    return try CollectDebugCallFramesMeta(env, &dbg.meta, a)
}

/// Convenience wrapper on `Inside` returning live resolved `DebugCallFrame`s.
export Inside.DebugCallFrames(&self, dbg: &DebuggerSession, a: &Arena): OutOfMemory!List[DebugCallFrame] from a {
    return try CollectDebugCallFrames(&self.env, dbg, a)
}

/// Evaluates `expr` on `env` while paused (saving, restoring any pending exception and `lumen_fp`, `lumen_pc`),
/// matching `CDP Debugger.evaluateOnCallFrame` & `Runtime.evaluate`.
export EvalExpressionInEnv(env: mut runtime.Env, a: &Arena, expr: str): EvalError!word.Value {
    hs := env.script else {
        fail runtime.ScriptRefused(why: runtime.Refusal.Generator)
    }
    saved_fp := env.s.agent_cx.lumen_fp
    saved_pc := env.s.agent_cx.lumen_pc
    saved_code := env.s.agent_cx.code
    saved_pending := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    t := runtime.ReserveTopWith(env, &[saved_pending]) else { fail OutOfMemory }
    defer {
        env.s.agent_cx.pending = t.Load(&*env.vs, 0)
        // Release `t` BEFORE restoring `lumen_fp` so `Release` sees `lumen_fp == t.fp` and pops its scope frame.
        runtime.Release(env, t)
        env.s.agent_cx.lumen_fp = saved_fp
        env.s.agent_cx.lumen_pc = saved_pc
        env.s.agent_cx.code = saved_code
    }
    return try runtime.ScriptEvaluation(env, &hs.code, a, "<eval>", expr)
}

/// Evaluates `expr` on paused call frame `frame_id` (`CDP Debugger.evaluateOnCallFrame`, `O13`, D3`).
export Inside.EvaluateOnCallFrame(
    mut self,
    dbg: &DebuggerSession,
    frame_id: u32,
    expr: str,
): EvalError!word.Value {
    return try EvaluateOnCallFrameSplit(mut self.env, &dbg.meta, self.a, frame_id, expr)
}

struct PreDecodedPropKey {
    name: str
    atom: u32
}

/// Releases every generation-tagged property root pin in `props`.
export ReleasePinnedObjectProperties(env: mut runtime.Env, props: &List[PinnedDebugProperty]) {
    for pr in props.Items() {
        _ = runtime.UnpinJobRootGen(env, pr.pin)
    }
}

/// Enumerates own string/index property `(name, pin)` pairs of JS object `obj` (`CDP Runtime.getProperties`).
/// Saves/restores `env.s.agent_cx.pending`, decodes/interns every string key BEFORE invoking any JS getter,
/// and strongly pins every returned property value via generation-tagged `PinJobRootGen` so subsequent getters
/// or `FormatRemoteObjectJson` calls cannot move/invalidate earlier values under moving GC (`CS38`).
export GetPinnedObjectPropertiesInEnv(
    env: mut runtime.Env,
    a: &Arena,
    obj: word.Value,
): EvalError!List[PinnedDebugProperty] from a {
    var out := List[PinnedDebugProperty].New(a)
    if !word.IsObject(obj) {
        return out
    }
    saved_pending := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    t := runtime.ReserveTopWith(env, &[obj, saved_pending]) else { fail OutOfMemory }
    defer {
        env.s.agent_cx.pending = t.Load(&*env.vs, 1)
        runtime.Release(env, t)
    }
    onerr {
        ReleasePinnedObjectProperties(env, &out)
    }
    var sc := try a.Sub()
    defer sc.Free()
    var idxs := List[u32].New(&sc)
    var names := List[word.Value].New(&sc)
    try runtime.OwnPropertyKeys(env, word.RefIndex(t.Load(&*env.vs, 0)), mut idxs, mut names)

    // Pre-decode and intern ALL string keys BEFORE calling any getter (getters may allocate, collect and move `names`!).
    var key_names := List[str].New(a)
    var key_atoms := List[u32].New(&sc)
    for nm in names.Items() {
        if !word.IsString(nm) {
            continue
        }
        flat := env.s.Flatten(word.RefIndex(nm)) else { continue }
        cl := env.s.Cells()
        span := cl.SpanOf(flat) else { continue }
        var buf := try sc.Slice[u8](Cast[int](span.len))
        cl.ReadBytes(span.idx, span.size, span.off, mut buf[..])
        var ok_utf8 := true
        ktext := str.From(buf[..]) else {
            ok_utf8 = false
            ""
        }
        if !ok_utf8 {
            continue
        }
        kdup := try a.Dup(ktext)
        atom := env.s.InternBytes(env.atoms, kdup.AsBytes()) else { continue }
        try key_names.Push(kdup)
        try key_atoms.Push(atom)
    }

    for ix in idxs.Items() {
        kstr := try a.Fmt("{n}", (n: ix))
        v := runtime.GenericGetKeyed(env, t.Load(&*env.vs, 0), SyncBoxU32(ix))
        if word.IsSentinel(v) {
            env.s.agent_cx.pending = word.Undefined
            continue
        }
        pin := runtime.PinJobRootGen(env, v) else { fail OutOfMemory }
        out.Push(PinnedDebugProperty(name: kstr, pin: pin)) else {
            _ = runtime.UnpinJobRootGen(env, pin)
            fail OutOfMemory
        }
    }
    kn_items := key_names.Items()
    ka_items := key_atoms.Items()
    for ki in 0..kn_items.Len() {
        v := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), ka_items[ki])
        if word.IsSentinel(v) {
            env.s.agent_cx.pending = word.Undefined
            continue
        }
        pin := runtime.PinJobRootGen(env, v) else { fail OutOfMemory }
        out.Push(PinnedDebugProperty(name: kn_items[ki], pin: pin)) else {
            _ = runtime.UnpinJobRootGen(env, pin)
            fail OutOfMemory
        }
    }
    return out
}

/// Enumerates own string/index property name-value pairs of JS object `obj`,
/// internally pinning all getter results until enumeration completes so moving GC during getters is 100% sound.
export GetObjectPropertiesInEnv(
    env: mut runtime.Env,
    a: &Arena,
    obj: word.Value,
): EvalError!List[DebugProperty] from a {
    pinned := try GetPinnedObjectPropertiesInEnv(env, a, obj)
    defer ReleasePinnedObjectProperties(env, &pinned)
    var out := List[DebugProperty].New(a)
    for pr in pinned.Items() {
        try out.Push(DebugProperty(name: pr.name, value: runtime.GetPinnedJobRootGen(&*env, pr.pin)))
    }
    return out
}

/// Enumerates own property `(name, value)` pairs of JS object `obj`.
export Inside.GetObjectProperties(mut self, a: &Arena, obj: word.Value): EvalError!List[DebugProperty] from a {
    return try GetObjectPropertiesInEnv(mut self.env, a, obj)
}

/// Returns the CDP `unserializableValue` string (`"NaN"`, `"Infinity"`, `"-Infinity"`, or `"-0"`) for special
/// IEEE-754 doubles, or `""` for finite JSON-serializable numbers.
export ValueUnserializableDouble(v: word.Value): str {
    if !word.IsDouble(v) {
        return ""
    }
    d := word.UnboxDouble(v)
    if d != d {
        return "NaN"
    }
    if d > 0.0 && (d - d) != 0.0 {
        return "Infinity"
    }
    if d < 0.0 && (d - d) != 0.0 {
        return "-Infinity"
    }
    if d == 0.0 && (1.0 / d) < 0.0 {
        return "-0"
    }
    return ""
}

/// Formats `val` into CDP `RemoteObject` `(type_str, subtype, description)` preview strings.
export FormatRemotePreviewInEnv(
    env: mut runtime.Env,
    a: &Arena,
    val: word.Value,
): OutOfMemory!(type_str: str, subtype: str, desc: str) from a {
    if word.IsUndefined(val) {
        return (type_str: "undefined", subtype: "", desc: "undefined")
    }
    if word.IsNull(val) {
        return (type_str: "object", subtype: "null", desc: "null")
    }
    if word.IsBoolean(val) {
        return (type_str: "boolean", subtype: "", desc: if val == word.True { "true" } else { "false" })
    }
    if word.IsInt32(val) {
        s := try a.Fmt("{n}", (n: word.UnboxInt32(val)))
        return (type_str: "number", subtype: "", desc: s)
    }
    if word.IsDouble(val) {
        u := ValueUnserializableDouble(val)
        if u.Len() > 0 {
            return (type_str: "number", subtype: "", desc: u)
        }
        s := try a.Fmt("{n}", (n: word.UnboxDouble(val)))
        return (type_str: "number", subtype: "", desc: s)
    }
    if word.IsString(val) {
        flat := env.s.Flatten(word.RefIndex(val)) else {
            return (type_str: "string", subtype: "", desc: "")
        }
        cl := env.s.Cells()
        span := cl.SpanOf(flat) else {
            return (type_str: "string", subtype: "", desc: "")
        }
        var buf := try a.Slice[u8](Cast[int](span.len))
        cl.ReadBytes(span.idx, span.size, span.off, mut buf[..])
        s := str.From(buf[..]) else { "" }
        return (type_str: "string", subtype: "", desc: s)
    }
    if word.IsSymbol(val) {
        return (type_str: "symbol", subtype: "", desc: "Symbol()")
    }
    if word.IsBigInt(val) {
        return (type_str: "bigint", subtype: "", desc: "0n")
    }
    if word.IsObject(val) {
        sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(val), 8)
        rec := env.ss.GetShape(sid)
        if rec.instance_type == cell.InstanceFunction || rec.instance_type == cell.InstanceMethodFunction {
            return (type_str: "function", subtype: "", desc: "function () { [native/bytecode] }")
        }
        if rec.instance_type == cell.InstanceArray {
            return (type_str: "object", subtype: "array", desc: "Array")
        }
        return (type_str: "object", subtype: "", desc: "Object")
    }
    return (type_str: "undefined", subtype: "", desc: "undefined")
}

/// Convenience wrapper for `FormatRemotePreviewInEnv` on `Inside`.
export Inside.FormatRemotePreview(
    mut self,
    a: &Arena,
    val: word.Value,
): OutOfMemory!(type_str: str, subtype: str, desc: str) from a {
    return try FormatRemotePreviewInEnv(mut self.env, a, val)
}

/// Starts CPU profiling on `meta` backed by `profiler.SamplerCollector` (`CDP Profiler.start`).
export StartCpuProfilerMeta(env: &runtime.Env, meta: mut DebugSessionMeta) {
    meta.cpu_samples.Clear()
    meta.cpu_profiling = true
    RecordCpuSampleMeta(env, meta)
}

/// Starts CPU profiling on `dbg`.
export StartCpuProfilerInEnv(env: &runtime.Env, dbg: mut DebuggerSession) {
    StartCpuProfilerMeta(env, mut dbg.meta)
}

/// Convenience wrapper starting CPU profiling on `Inside`.
export Inside.StartCpuProfiler(mut self, dbg: mut DebuggerSession) {
    StartCpuProfilerInEnv(&self.env, dbg)
}

/// Captures one cooperative stack sample from `env`'s live VM stack into `meta.cpu_samples`.
export RecordCpuSampleMeta(env: &runtime.Env, meta: mut DebugSessionMeta) {
    var raw_frames: [48]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: 0); 48]
    n := runtime.WalkStack(env, mut raw_frames)
    var sample := profiler.RawSample(
        timestamp_ns: native.MonotonicNowNs(),
        is_preemptive: false,
        len: 0,
        frames: [profiler.RawFrame(kind: profiler.RawFrameKind.Native, id: 0, pc: 0); 48],
    )
    for i in 0..n {
        fr := raw_frames[i]
        if fr.pc == runtime.NoPc {
            sample.frames[sample.len] = profiler.RawFrame(kind: profiler.RawFrameKind.Native, id: fr.fn_index, pc: 0)
        } else {
            sample.frames[sample.len] = profiler.RawFrame(kind: profiler.RawFrameKind.Lumen, id: fr.fn_index, pc: fr.pc)
        }
        sample.len += 1
    }
    meta.cpu_samples.Push(sample) else {}
}

/// Captures one cooperative stack sample from `env`'s live VM stack into `dbg`.
export RecordCpuSampleInEnv(env: &runtime.Env, dbg: mut DebuggerSession) {
    RecordCpuSampleMeta(env, mut dbg.meta)
}

/// Convenience wrapper capturing one cooperative stack sample on `Inside`.
export Inside.RecordCpuSample(&self, dbg: mut DebuggerSession) {
    RecordCpuSampleInEnv(&self.env, dbg)
}

/// Stops CPU profiling on `meta` and serializes collected samples to Chrome DevTools `.cpuprofile` JSON.
export StopCpuProfilerJsonMeta(env: &runtime.Env, meta: mut DebugSessionMeta, a: &Arena): OutOfMemory!str from a {
    if meta.cpu_profiling {
        RecordCpuSampleMeta(env, meta)
        meta.cpu_profiling = false
    }
    var col := profiler.SamplerCollector.New()
    for s in meta.cpu_samples.Items() {
        col.Push(&s)
    }
    var syms := profiler.CodeSymbolTable.New(a)
    for rec in meta.scripts.Items() {
        u := meta.ScriptUrl(&rec)
        var fi: u32 = rec.fn_start
        end_fn := rec.fn_start +% rec.fn_count
        for fi < end_fn {
            syms.RegisterFnUrl(fi, u) else {}
            fi = fi +% 1
        }
    }
    cl := env.s.Cells()
    prof := try profiler.BuildProfileFromCollector(a, &col, some(&*env.code), some(&cl), some(&*env.jobs), some(&syms))
    return try prof.ToJsonStr(a)
}

/// Stops CPU profiling on `dbg` and serializes collected samples to `.cpuprofile` JSON (`CDP Profiler.stop`).
export StopCpuProfilerJsonInEnv(env: &runtime.Env, dbg: mut DebuggerSession, a: &Arena): OutOfMemory!str from a {
    return try StopCpuProfilerJsonMeta(env, mut dbg.meta, a)
}

/// Convenience wrapper stopping CPU profiling on `Inside` and returning `.cpuprofile` JSON.
export Inside.StopCpuProfilerJson(mut self, dbg: mut DebuggerSession, a: &Arena): OutOfMemory!str from a {
    return try StopCpuProfilerJsonInEnv(&self.env, dbg, a)
}

/// Transport-agnostic chunk sink for `TakeHeapSnapshotChunks*` (`oct_inspector` without importing `profiler`).
export interface HeapSnapshotSink {
    WriteChunk(mut self, chunk: []u8): bool
}

/// Re-exported heap snapshot error union (`WriteFailed | OutOfMemory`).
export type HeapSnapshotError = profiler.SnapshotError

view struct HeapSnapshotAdapter[S: HeapSnapshotSink] {
    inner: mut S
}

impl[S: HeapSnapshotSink] profiler.SnapshotWriter for HeapSnapshotAdapter[S] {
    WriteChunk(mut self, chunk: []u8): bool {
        return self.inner.WriteChunk(chunk)
    }
}

/// Streams a single-pass `.heapsnapshot` directly from `self.env` to `writer` via `profiler.StreamEnvHeapSnapshot`
/// (`CDP HeapProfiler.takeHeapSnapshot`).
export Inside.TakeHeapSnapshot[W: profiler.SnapshotWriter](
    mut self,
    a: &Arena,
    writer: mut W,
): profiler.SnapshotError!profiler.HeapSnapshotSummary {
    opts := profiler.SnapshotOptions.Default()
    return try profiler.StreamEnvHeapSnapshot(a, mut self.env, &opts, writer)
}

/// Streams a single-pass `.heapsnapshot` directly from `env` to `writer` (for paused `OnPauseEnv` callers).
export TakeHeapSnapshotInEnv[W: profiler.SnapshotWriter](
    env: mut runtime.Env,
    a: &Arena,
    writer: mut W,
): profiler.SnapshotError!profiler.HeapSnapshotSummary {
    opts := profiler.SnapshotOptions.Default()
    return try profiler.StreamEnvHeapSnapshot(a, env, &opts, writer)
}

/// Streams `.heapsnapshot` UTF-8 JSON chunks from `env` to any `HeapSnapshotSink` (`CDP HeapProfiler.takeHeapSnapshot`).
export TakeHeapSnapshotChunksInEnv[S: HeapSnapshotSink](
    env: mut runtime.Env,
    a: &Arena,
    sink: mut S,
): HeapSnapshotError!u64 {
    var ad := HeapSnapshotAdapter[S](inner: sink)
    opts := profiler.SnapshotOptions.Default()
    summary := try profiler.StreamEnvHeapSnapshot(a, env, &opts, mut ad)
    return summary.bytes_written
}

/// Streams `.heapsnapshot` UTF-8 JSON chunks from `Inside` to any `HeapSnapshotSink`.
export Inside.TakeHeapSnapshotChunks[S: HeapSnapshotSink](
    mut self,
    a: &Arena,
    sink: mut S,
): HeapSnapshotError!u64 {
    return try TakeHeapSnapshotChunksInEnv(mut self.env, a, sink)
}

/// Requests an explicit full GC sweep in `env` (`CDP HeapProfiler.collectGarbage`).
export TriggerGcInEnv(env: mut runtime.Env) {
    runtime.RequestFullCollection(&*env)
}

/// Requests an immediate debugger pause on the next statement using split `(agent, meta)` (`CDP Debugger.pause`).
export RequestPauseSplit(env: mut runtime.Env, agent: mut runtime.AgentDebugState, meta: mut DebugSessionMeta) {
    meta.pause_on_entry = true
    agent.StartStepState(runtime.StepMode.Into, 0, 0xFFFF_FFFF_FFFF_FFFF, false, false)
    _ = runtime.ArmDebugPause(env)
}

/// Requests an immediate debugger pause on the next statement (`CDP Debugger.pause`).
export RequestPauseInEnv(env: mut runtime.Env, dbg: mut DebuggerSession) {
    RequestPauseSplit(env, mut dbg.agent, mut dbg.meta)
}

/// Returns whether `v` is an object value (for `oct_inspector` layering).
export ValueIsObject(v: word.Value): bool { return word.IsObject(v) }
/// Returns whether `v` is `undefined`.
export ValueIsUndefined(v: word.Value): bool { return word.IsUndefined(v) }
/// Returns whether `v` is `null`.
export ValueIsNull(v: word.Value): bool { return word.IsNull(v) }
/// Returns whether `v` is a boolean value.
export ValueIsBoolean(v: word.Value): bool { return word.IsBoolean(v) }
/// Unboxes a boolean `word.Value` to `bool`.
export ValueUnboxBool(v: word.Value): bool { return v == word.True }
/// Returns whether `v` is a boxed `i32`.
export ValueIsInt32(v: word.Value): bool { return word.IsInt32(v) }
/// Unboxes an `i32` `word.Value`.
export ValueUnboxInt32(v: word.Value): i32 { return word.UnboxInt32(v) }
/// Returns whether `v` is a boxed `f64`.
export ValueIsDouble(v: word.Value): bool { return word.IsDouble(v) }
/// Unboxes an `f64` `word.Value`.
export ValueUnboxDouble(v: word.Value): f64 { return word.UnboxDouble(v) }
/// Returns whether `v` is a string value.
export ValueIsString(v: word.Value): bool { return word.IsString(v) }
/// Returns the `undefined` JS value.
export ValueUndefined(): word.Value { return word.Undefined }

/// Pins `val` strongly in `env.jobs` and returns its generation-tagged `u64` handle for CDP `RemoteObject.objectId`.
export PinDebugObject(env: mut runtime.Env, val: word.Value): ?u64 {
    return runtime.PinJobRootGen(env, val)
}

/// Reads a generation-tagged pinned CDP `RemoteObject` by handle.
export GetPinnedDebugObject(env: &runtime.Env, pin: u64): word.Value {
    return runtime.GetPinnedJobRootGen(env, pin)
}

/// Releases a generation-tagged pinned CDP `RemoteObject` handle.
export ReleaseDebugObject(env: mut runtime.Env, pin: u64) {
    _ = runtime.UnpinJobRootGen(env, pin)
}

/// Pins `val` strongly in `self.env.jobs` for CDP `RemoteObject.objectId`.
export Inside.PinDebugObject(mut self, val: word.Value): ?u64 {
    return runtime.PinJobRootGen(mut self.env, val)
}

/// Reads a generation-tagged pinned CDP `RemoteObject` by handle on `Inside`.
export Inside.GetPinnedDebugObject(&self, pin: u64): word.Value {
    return runtime.GetPinnedJobRootGen(&self.env, pin)
}

/// Releases a generation-tagged pinned CDP `RemoteObject` handle on `Inside`.
export Inside.ReleaseDebugObject(mut self, pin: u64) {
    _ = runtime.UnpinJobRootGen(mut self.env, pin)
}
