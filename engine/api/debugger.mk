// Why: embedders and CDP inspectors need full-environment script debugging, breakpoints, and JIT code invalidation.
// What: DebugAction, DebugPauseInfo, BreakLocation, DebugError, DebugEnvHandler, DebugScriptRecord, DebugBreakpoint, DebugCallFrame, DebugProperty, PinnedDebugProperty, DebugSessionMeta, DebuggerSession, and Inside/Env breakpoint and debug-eval entrypoints.
// How: splits DebugSessionMeta from cluster/agent state to avoid aliasing during pauses and invalidates Glint/Helios code back to Ray before patching DebugCopy.

import oct_exec.ray
import oct_exec.runtime
import oct_front.lumen
import oct_front.prism
import oct_heap.word
import profiler

/// Re-exported debugger resume/step action (`Continue`, `StepInto`, `StepOver`, `StepOut`, `Abort`).
export type DebugAction = ray.DebugAction

/// Re-exported pause event snapshot.
export type DebugPauseInfo = ray.DebugPauseInfo

/// Re-exported resolved breakpoint location.
export type BreakLocation = runtime.BreakLocation

/// Re-exported debugger error set.
export type DebugError = runtime.DebugError

/// Re-exported cluster/agent debug state types for downstream consumers (`oct_inspector`).
export type ClusterDebugState = runtime.ClusterDebugState

/// Re-exported per-agent debug state type for downstream consumers (`oct_inspector`).
export type AgentDebugState = runtime.AgentDebugState

/// Full-environment debugger pause handler for `octavian` consumers (`oct_inspector`, embedders).
/// Receives `mut NativeEnv` while the paused JS stack remains live on `env.vs`.
export interface DebugEnvHandler {
    OnPauseEnv(
        mut self,
        env: mut runtime.Env,
        cluster: mut runtime.ClusterDebugState,
        agent: mut runtime.AgentDebugState,
        info: &DebugPauseInfo,
    ): DebugAction
}

view struct DebugEnvAdapter[H: DebugEnvHandler] {
    inner: mut H
}

impl[H: DebugEnvHandler] ray.DebugEnvPauseHandler for DebugEnvAdapter[H] {
    OnPauseEnv(
        mut self,
        env: mut runtime.Env,
        cluster: mut runtime.ClusterDebugState,
        agent: mut runtime.AgentDebugState,
        info: &DebugPauseInfo,
    ): DebugAction {
        return self.inner.OnPauseEnv(env, cluster, agent, info)
    }
}

/// Loan-free metadata for one compiled script tracked by `DebuggerSession` (text stored in `DebuggerSession.text_pool`).
export struct DebugScriptRecord {
    export script_id: u32
    export url_off: int
    export url_len: int
    export src_off: int
    export src_len: int
    export root_fn: u32
    export is_module: bool
    functions_start: int
    functions_end: int
}

/// Loan-free registered breakpoint record managed by `DebuggerSession`.
export struct DebugBreakpoint {
    export id: u32
    export script_id: u32
    export url_off: int
    export url_len: int
    export fn_index: u32
    export pc: u32
    export line: u32
    export col: u32
    export active: bool
}

/// One resolved call frame on the paused VM stack (`CDP Debugger.CallFrame`).
export struct DebugCallFrame {
    export frame_id: u32
    export fn_index: u32
    export fp: u64
    export pc: u32
    export script_id: u32
    export url: str
    export fn_name: str
    export line: u32
    export col: u32
}

/// One own property name/value pair returned by `Inside.GetObjectProperties`.
export struct DebugProperty {
    export name: str
    export value: word.Value
}

/// One own property `(name, pin)` pair holding a moving-GC-safe generation-tagged root pin.
/// Release all pins via `ReleasePinnedObjectProperties`.
export struct PinnedDebugProperty {
    export name: str
    export pin: u64
}

/// Metadata & profiler state of a `DebuggerSession`, disjoint from `(cluster, agent)` so pause callbacks
/// can inspect/mutate scripts, breakpoints, and profiler state while `ray.RunInWithDebugEnv` borrows `(cluster, agent)`.
export view struct DebugSessionMeta {
    export a: &Arena
    text_pool: List[u8]
    functions: List[u32]
    export scripts: List[DebugScriptRecord]
    export breakpoints: List[DebugBreakpoint]
    export next_script_id: u32
    export next_bp_id: u32
    export enabled: bool
    export pause_on_entry: bool
    export cpu_profiling: bool
    export cpu_sampling_interval_us: u64
    export cpu_samples: List[profiler.RawSample]
}

/// Creates a new `DebugSessionMeta` in arena `a`.
export DebugSessionMeta.New(a: &Arena): DebugSessionMeta from a {
    return DebugSessionMeta(
        a: a,
        text_pool: List[u8].New(a),
        functions: List[u32].New(a),
        scripts: List[DebugScriptRecord].New(a),
        breakpoints: List[DebugBreakpoint].New(a),
        next_script_id: 1,
        next_bp_id: 1,
        enabled: false,
        pause_on_entry: false,
        cpu_profiling: false,
        cpu_sampling_interval_us: 1000,
        cpu_samples: List[profiler.RawSample].New(a),
    )
}

DebugSessionMeta.InternText(mut self, s: str): OutOfMemory!(off: int, len: int) {
    off := self.text_pool.Len()
    sb := s.AsBytes()
    for b in sb {
        try self.text_pool.Push(b)
    }
    return (off: off, len: sb.Len())
}

DebugSessionMeta.TextSpan(&self, off: int, len: int): str from self {
    all := self.text_pool.Items()
    if off < 0 || len < 0 || off + len > all.Len() {
        return ""
    }
    return str.From(all[off..(off + len)]) else { "" }
}

/// Returns the URL of script record `rec`.
export DebugSessionMeta.ScriptUrl(&self, rec: &DebugScriptRecord): str from self {
    return self.TextSpan(rec.url_off, rec.url_len)
}

/// Returns the source text of script record `rec`.
export DebugSessionMeta.ScriptSource(&self, rec: &DebugScriptRecord): str from self {
    return self.TextSpan(rec.src_off, rec.src_len)
}

/// Returns the URL of breakpoint `bp`.
export DebugSessionMeta.BreakpointUrl(&self, bp: &DebugBreakpoint): str from self {
    return self.TextSpan(bp.url_off, bp.url_len)
}

/// Looks up a tracked script by `script_id`.
export DebugSessionMeta.FindScriptById(&self, script_id: u32): ?DebugScriptRecord {
    for s in self.scripts.Items() {
        if s.script_id == script_id {
            return some(s)
        }
    }
    return none
}

/// Looks up the tracked script owning `fn_index`.
export DebugSessionMeta.FindScriptForFn(&self, fn_index: u32): ?DebugScriptRecord {
    for s in self.scripts.Items() {
        for fi in self.ScriptFunctions(&s) {
            if fn_index == fi {
                return some(s)
            }
        }
    }
    return none
}

/// Per-agent debugger & profiler session state.
export view struct DebuggerSession {
    export cluster: runtime.ClusterDebugState
    export agent: runtime.AgentDebugState
    export meta: DebugSessionMeta
}

/// Creates a new `DebuggerSession` in arena `a` for agent `agent_id` (typically `1`).
export DebuggerSession.New(a: &Arena, agent_id: u32): DebuggerSession from a {
    return DebuggerSession(
        cluster: runtime.ClusterDebugState.New(a),
        agent: runtime.AgentDebugState.New(a, agent_id),
        meta: DebugSessionMeta.New(a),
    )
}

/// Returns the URL of script record `rec`.
export DebuggerSession.ScriptUrl(&self, rec: &DebugScriptRecord): str from self {
    return self.meta.ScriptUrl(rec)
}

/// Returns the source text of script record `rec`.
export DebuggerSession.ScriptSource(&self, rec: &DebugScriptRecord): str from self {
    return self.meta.ScriptSource(rec)
}

/// Returns the URL of breakpoint `bp`.
export DebuggerSession.BreakpointUrl(&self, bp: &DebugBreakpoint): str from self {
    return self.meta.BreakpointUrl(bp)
}

/// Enables or disables this debugger session.
export DebuggerSession.SetEnabled(mut self, enabled: bool) {
    self.meta.enabled = enabled
}

/// Enables or disables `--inspect-brk` pause-on-first-statement behavior.
export DebuggerSession.SetPauseOnEntry(mut self, pause: bool) {
    self.meta.pause_on_entry = pause
}

/// Looks up a tracked script by `script_id`.
export DebuggerSession.FindScriptById(&self, script_id: u32): ?DebugScriptRecord {
    return self.meta.FindScriptById(script_id)
}

/// Looks up the tracked script owning `fn_index`.
export DebuggerSession.FindScriptForFn(&self, fn_index: u32): ?DebugScriptRecord {
    return self.meta.FindScriptForFn(fn_index)
}

DebugSessionMeta.ScriptFunctions(&self, rec: &DebugScriptRecord): []u32 from self {
    return self.functions.Items()[rec.functions_start..rec.functions_end]
}

DebugSessionMeta.Register(
    mut self, url: str, source: str, fn_index: u32, is_module: bool, start: int,
): OutOfMemory!DebugScriptRecord {
    u := try self.InternText(url)
    s := try self.InternText(source)
    rec := DebugScriptRecord(
        script_id: self.next_script_id,
        url_off: u.off,
        url_len: u.len,
        src_off: s.off,
        src_len: s.len,
        root_fn: fn_index,
        is_module: is_module,
        functions_start: start,
        functions_end: self.functions.Len(),
    )
    try self.scripts.Push(rec)
    self.next_script_id = self.next_script_id +% 1
    return rec
}

/// Register a single already-compiled function, e.g. a hot Glint function.
export DebuggerSession.RegisterExternalScript(
    mut self, url: str, source: str, fn_index: u32,
): OutOfMemory!DebugScriptRecord {
    start := self.meta.functions.Len()
    try self.meta.functions.Push(fn_index)
    return try self.meta.Register(url, source, fn_index, false, start)
}

/// Compile a script or module, inferring the parse goal from its filename.
export Inside.CompileScriptDebug(
    mut self, dbg: mut DebuggerSession, url: str, src: str,
): EvalError!DebugScriptRecord {
    return try self.PrepareDebugEntry(dbg, url, src, none)
}

/// Use the same parser, verifier, source map and module graph as Eval.
/// A module ID registers the host entry before resolving its dependencies.
export Inside.PrepareDebugEntry(
    mut self, dbg: mut DebuggerSession, url: str, src: str, module_id: ?u32,
): EvalError!DebugScriptRecord {
    first := self.env.code.AllocatedCount()
    entry := try runtime.PrepareEntry(mut self.env, &self.code, self.a, url, src, module_id)
    end := self.env.code.AllocatedCount()
    root := self.env.jobs.FnBodyEntryOf(entry.fn_index) else {
        fail runtime.ScriptRefused(why: runtime.Refusal.Verifier)
    }
    // Another agent or imported module can allocate interleaved code
    // indices. Never bind a breakpoint to a different source file.
    start := dbg.meta.functions.Len()
    for fi in first..end {
        body := self.env.jobs.FnBodyEntryOf(fi) else { continue }
        if body.span_idx == root.span_idx {
            try dbg.meta.functions.Push(fi)
        }
    }
    return try dbg.meta.Register(url, src, entry.fn_index, entry.is_module, start)
}

view struct DebugRunner[H: DebugEnvHandler] {
    cluster: mut runtime.ClusterDebugState
    agent: mut runtime.AgentDebugState
    handler: mut H
}

impl[H: DebugEnvHandler] runtime.ScriptRunner for DebugRunner[H] {
    Drive(mut self, entry: runtime.RayEntry, env: mut runtime.Env, fp: u64, pc: u32): word.Value {
        var adapter := DebugEnvAdapter[H](inner: mut *self.handler)
        return ray.RunInWithDebugEnv(entry.frame, env, mut *self.cluster, mut *self.agent, mut adapter, fp, pc)
    }
}

/// Low-level split runner borrowing `(cluster, agent)` separately from `DebugSessionMeta` so `DebugEnvHandler`
/// implementations (`oct_inspector.CdpPauseHandler`) can mutate metadata during pauses without aliasing.
export Inside.RunScriptDebugSplit[H: DebugEnvHandler](
    mut self,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    pause_on_entry: bool,
    rec: &DebugScriptRecord,
    handler: mut H,
): EvalError!word.Value {
    // Module instantiation has already run the prelude. The first
    // instruction of the body can be at a nonzero PC, so Ray's usual
    // function-entry check alone would miss debugger statements.
    if rec.is_module {
        if img := self.env.code.States().Verified(rec.root_fn) {
            _ = cluster.PatchDebuggerStatements(agent, rec.root_fn, img.Bytes())
        }
    }
    if pause_on_entry {
        _ = TierInvalidateForDebug(mut self.env, rec.root_fn)
        if img := self.env.code.States().Verified(rec.root_fn) {
            _ = cluster.FloodStatements(agent, rec.root_fn, img.Bytes(), 0) else {}
            agent.StartStepState(runtime.StepMode.Into, 0, 0xFFFF_FFFF_FFFF_FFFF, false, false)
        }
    }
    var runner := DebugRunner[H](cluster: cluster, agent: agent, handler: handler)
    return try runtime.RunEntryWith(mut self.env, rec.root_fn, rec.is_module, mut runner)
}

/// Runs a compiled `DebugScriptRecord` under `ray.RunInWithDebugEnv`,
/// pausing at breakpoints, `debugger;` statements, step targets, or script entry (`pause_on_entry`).
export Inside.RunScriptDebugEnv[H: DebugEnvHandler](
    mut self,
    dbg: mut DebuggerSession,
    rec: &DebugScriptRecord,
    handler: mut H,
): EvalError!word.Value {
    if dbg.meta.cpu_profiling {
        RecordCpuSampleMeta(&self.env, mut dbg.meta)
    }
    res := try self.RunScriptDebugSplit(mut dbg.cluster, mut dbg.agent, dbg.meta.pause_on_entry, rec, handler)
    if dbg.meta.cpu_profiling {
        RecordCpuSampleMeta(&self.env, mut dbg.meta)
    }
    return res
}

/// Compiles and executes `(url, src)` under `RunScriptDebugEnv`.
export Inside.EvalDebugEnv[H: DebugEnvHandler](
    mut self,
    dbg: mut DebuggerSession,
    url: str,
    src: str,
    handler: mut H,
): EvalError!word.Value {
    rec := try self.CompileScriptDebug(dbg, url, src)
    return try self.RunScriptDebugEnv(dbg, &rec, handler)
}

/// Sets a breakpoint on `fn_index` at 1-based `(line_1based, col_1based)` using split `(cluster, agent, meta)`,
/// triggering JIT debug-copy invalidation (`TierInvalidateForDebug`) BEFORE patching the `DebugCopy`.
export SetBreakpointOnFnSplit(
    env: mut runtime.Env,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    meta: mut DebugSessionMeta,
    script_id: u32,
    url: str,
    source: str,
    fn_index: u32,
    line_1based: u32,
    col_1based: u32,
): DebugError!DebugBreakpoint {
    // Invalidate any live Glint/Helios code object and reset CodeTable entry to Ray BEFORE patching DebugCopy.
    _ = TierInvalidateForDebug(env, fn_index)
    img := env.code.States().Verified(fn_index) else { fail runtime.BadDebugCopy }
    pos_sec := runtime.PositionsSectionOf(img.Bytes()) else { fail runtime.BadDebugCopy }
    var sc := try meta.a.Sub()
    defer sc.Free()
    entries := try lumen.DecodeSourceMap(&sc, pos_sec)
    psrc := prism.Source.FromStr(&sc, url, source, prism.SourceKind.Script, prism.ParseGoal.ScriptGoal) else {
        fail runtime.BadDebugLocation
    }
    lines := try prism.LineTable.FromBytes(&sc, psrc.bytes)
    base_code := runtime.CodeSectionOf(img.Bytes()) else { fail runtime.BadDebugCopy }
    loc := try cluster.SetBreakpointAtLocation(
        agent,
        fn_index,
        base_code,
        entries.Items(),
        &psrc,
        &lines,
        line_1based,
        col_1based,
    )
    bp_id := meta.next_bp_id
    meta.next_bp_id = bp_id +% 1
    u_span := try meta.InternText(url)
    bp := DebugBreakpoint(
        id: bp_id,
        script_id: script_id,
        url_off: u_span.off,
        url_len: u_span.len,
        fn_index: fn_index,
        pc: loc.pc,
        line: loc.line,
        col: loc.col,
        active: true,
    )
    try meta.breakpoints.Push(bp)
    return bp
}

/// Sets a breakpoint on `fn_index` at 1-based `(line_1based, col_1based)` in `env`.
export SetBreakpointOnFnInEnv(
    env: mut runtime.Env,
    dbg: mut DebuggerSession,
    script_id: u32,
    url: str,
    source: str,
    fn_index: u32,
    line_1based: u32,
    col_1based: u32,
): DebugError!DebugBreakpoint {
    return try SetBreakpointOnFnSplit(
        env,
        mut dbg.cluster,
        mut dbg.agent,
        mut dbg.meta,
        script_id,
        url,
        source,
        fn_index,
        line_1based,
        col_1based,
    )
}

/// Convenience wrapper on `Inside` calling `SetBreakpointOnFnInEnv`.
export Inside.SetBreakpointOnFn(
    mut self,
    dbg: mut DebuggerSession,
    script_id: u32,
    url: str,
    source: str,
    fn_index: u32,
    line_1based: u32,
    col_1based: u32,
): DebugError!DebugBreakpoint {
    return try SetBreakpointOnFnInEnv(mut self.env, dbg, script_id, url, source, fn_index, line_1based, col_1based)
}

struct BreakResolveHit {
    rec: DebugScriptRecord
    fn_index: u32
    loc: runtime.BreakLocation
}

FindBestBreakLocInEnv(
    env: &runtime.Env,
    meta: &DebugSessionMeta,
    url: str,
    line_1based: u32,
    col_1based: u32,
): OutOfMemory!?BreakResolveHit {
    var best_found := false
    var best := BreakResolveHit(
        rec: DebugScriptRecord(script_id: 0, url_off: 0, url_len: 0, src_off: 0, src_len: 0, root_fn: 0, is_module: false, functions_start: 0, functions_end: 0),
        fn_index: 0,
        loc: runtime.BreakLocation(pc: 0, source_pos: 0, line: 0, col: 0, opcode_off: 0),
    )
    var best_dist: u32 = 0xFFFF_FFFF

    var sc := try meta.a.Sub()
    defer sc.Free()

    for s in meta.scripts.Items() {
        s_url := meta.ScriptUrl(&s)
        if s_url != url {
            continue
        }
        s_src := meta.ScriptSource(&s)
        psrc := prism.Source.FromStr(&sc, s_url, s_src, prism.SourceKind.Script, prism.ParseGoal.ScriptGoal) else {
            continue
        }
        lines := prism.LineTable.FromBytes(&sc, psrc.bytes) else { continue }
        for fi in meta.ScriptFunctions(&s) {
            if img := env.code.States().Verified(fi) {
                if base_c := runtime.CodeSectionOf(img.Bytes()) {
                    if pos_s := runtime.PositionsSectionOf(img.Bytes()) {
                        var ok_sm := true
                        entries := lumen.DecodeSourceMap(&sc, pos_s) else {
                            ok_sm = false
                            List[lumen.SourceMapEntry].New(&sc)
                        }
                        if ok_sm {
                            var ok_loc := true
                            loc := runtime.ResolveBreakLocation(entries.Items(), base_c, &psrc, &lines, line_1based, col_1based) else {
                                ok_loc = false
                                runtime.BreakLocation(pc: 0, source_pos: 0, line: 0, col: 0, opcode_off: 0)
                            }
                            if ok_loc {
                                dist := if loc.line >= line_1based { loc.line -% line_1based } else { line_1based -% loc.line }
                                if !best_found || dist < best_dist {
                                    best_found = true
                                    best = BreakResolveHit(rec: s, fn_index: fi, loc: loc)
                                    best_dist = dist
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if !best_found {
        return none
    }
    return some(best)
}

/// Resolves 1-based `(line_1based, col_1based)` across all functions in scripts matching `url` and sets a
/// breakpoint using split `(cluster, agent, meta)` with JIT invalidation.
export SetBreakpointByUrlSplit(
    env: mut runtime.Env,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    meta: mut DebugSessionMeta,
    url: str,
    line_1based: u32,
    col_1based: u32,
): DebugError!DebugBreakpoint {
    hit := try FindBestBreakLocInEnv(&*env, &*meta, url, line_1based, col_1based) else {
        fail runtime.BadDebugLocation
    }
    // Invalidate any live Glint/Helios code object and reset CodeTable entry to Ray BEFORE patching DebugCopy.
    _ = TierInvalidateForDebug(env, hit.fn_index)
    img := env.code.States().Verified(hit.fn_index) else { fail runtime.BadDebugCopy }
    base_code := runtime.CodeSectionOf(img.Bytes()) else { fail runtime.BadDebugCopy }
    try cluster.SetBreakpoint(agent, hit.fn_index, base_code, hit.loc.pc)
    bp_id := meta.next_bp_id
    meta.next_bp_id = bp_id +% 1
    bp := DebugBreakpoint(
        id: bp_id,
        script_id: hit.rec.script_id,
        url_off: hit.rec.url_off,
        url_len: hit.rec.url_len,
        fn_index: hit.fn_index,
        pc: hit.loc.pc,
        line: hit.loc.line,
        col: hit.loc.col,
        active: true,
    )
    try meta.breakpoints.Push(bp)
    return bp
}

/// Resolves 1-based `(line_1based, col_1based)` across all functions in scripts matching `url` and sets a
/// breakpoint with JIT invalidation (`CDP Debugger.setBreakpointByUrl`).
export SetBreakpointByUrlInEnv(
    env: mut runtime.Env,
    dbg: mut DebuggerSession,
    url: str,
    line_1based: u32,
    col_1based: u32,
): DebugError!DebugBreakpoint {
    return try SetBreakpointByUrlSplit(env, mut dbg.cluster, mut dbg.agent, mut dbg.meta, url, line_1based, col_1based)
}

/// Convenience wrapper on `Inside` calling `SetBreakpointByUrlInEnv`.
export Inside.SetBreakpointByUrl(
    mut self,
    dbg: mut DebuggerSession,
    url: str,
    line_1based: u32,
    col_1based: u32,
): DebugError!DebugBreakpoint {
    return try SetBreakpointByUrlInEnv(mut self.env, dbg, url, line_1based, col_1based)
}

/// Removes breakpoint `bp_id` using split `(cluster, agent, meta)`, calling `TierRestoreNoDebug` when retired.
export RemoveBreakpointSplit(
    env: mut runtime.Env,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    meta: mut DebugSessionMeta,
    bp_id: u32,
): bool {
    bps := meta.breakpoints.ItemsMut()
    for i in 0..bps.Len() {
        if bps[i].id == bp_id && bps[i].active {
            bps[i].active = false
            fn_idx := bps[i].fn_index
            pc := bps[i].pc
            retired := cluster.RemoveBreakpoint(agent, fn_idx, pc)
            if retired {
                _ = TierRestoreNoDebug(env, fn_idx)
            }
            return true
        }
    }
    return false
}

/// Removes breakpoint `bp_id` in `env`.
export RemoveBreakpointInEnv(env: mut runtime.Env, dbg: mut DebuggerSession, bp_id: u32): bool {
    return RemoveBreakpointSplit(env, mut dbg.cluster, mut dbg.agent, mut dbg.meta, bp_id)
}

/// Removes every active breakpoint using split `(cluster, agent, meta)` and restores tiering eligibility.
export ClearAllBreakpointsSplit(
    env: mut runtime.Env,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    meta: mut DebugSessionMeta,
): u32 {
    var removed: u32 = 0
    bps := meta.breakpoints.ItemsMut()
    for i in 0..bps.Len() {
        if bps[i].active {
            bps[i].active = false
            fn_idx := bps[i].fn_index
            pc := bps[i].pc
            if cluster.RemoveBreakpoint(agent, fn_idx, pc) {
                _ = TierRestoreNoDebug(env, fn_idx)
            }
            removed = removed +% 1
        }
    }
    return removed
}

/// Convenience wrapper on `Inside` calling `RemoveBreakpointInEnv`.
export Inside.RemoveBreakpoint(mut self, dbg: mut DebuggerSession, bp_id: u32): bool {
    return RemoveBreakpointInEnv(mut self.env, dbg, bp_id)
}

/// Removes every active breakpoint in `dbg` and restores tiering eligibility for every retired function.
export Inside.ClearAllBreakpoints(mut self, dbg: mut DebuggerSession): u32 {
    return ClearAllBreakpointsSplit(mut self.env, mut dbg.cluster, mut dbg.agent, mut dbg.meta)
}

/// Requests an asynchronous pause on `fn_index` (floods its statements and invalidates JIT code).
export DebugPauseFunctionInEnv(env: mut runtime.Env, dbg: mut DebuggerSession, fn_index: u32): bool {
    _ = TierInvalidateForDebug(env, fn_index)
    img := env.code.States().Verified(fn_index) else { return false }
    _ = dbg.cluster.FloodStatements(mut dbg.agent, fn_index, img.Bytes(), 0) else { return false }
    dbg.agent.StartStepState(runtime.StepMode.Into, 0, 0xFFFF_FFFF_FFFF_FFFF, false, false)
    return true
}

/// Requests an asynchronous pause on `fn_index` from `Inside`.
export Inside.DebugPauseFunction(mut self, dbg: mut DebuggerSession, fn_index: u32): bool {
    return DebugPauseFunctionInEnv(mut self.env, dbg, fn_index)
}

/// Triggers a full GC cycle at safepoint on `env` (for `CDP HeapProfiler.collectGarbage`).
export RequestGcInEnv(env: mut runtime.Env) {
    runtime.RequestFullCollection(&*env)
    runtime.Safepoint(env)
}
