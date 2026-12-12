// Why: embedders and CDP inspectors need full-environment script debugging, breakpoints, and JIT code invalidation.
// What: DebugAction, DebugPauseInfo, BreakLocation, DebugError, DebugEnvHandler, DebugScriptRecord, DebugBreakpoint, DebugCallFrame, DebugProperty, PinnedDebugProperty, DebugSessionMeta, DebuggerSession, and Inside/Env breakpoint and debug-eval entrypoints.
// How: splits DebugSessionMeta from cluster/agent state to avoid aliasing during pauses and invalidates Glint/Helios code back to Ray before patching DebugCopy.

import oct_exec.ray
import oct_exec.runtime
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.prism
import oct_heap.roots
import oct_heap.word
import oct_object.realm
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
    export fn_start: u32
    export fn_count: u32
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
        if fn_index >= s.fn_start && fn_index < s.fn_start +% s.fn_count {
            return some(s)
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

/// Registers an already-compiled script/function range with `dbg` (e.g. a hot Glint function compiled by `Inside.Eval`).
export DebuggerSession.RegisterExternalScript(
    mut self,
    url: str,
    source: str,
    fn_index: u32,
): OutOfMemory!DebugScriptRecord {
    u := try self.meta.InternText(url)
    s := try self.meta.InternText(source)
    sid := self.meta.next_script_id
    self.meta.next_script_id = sid +% 1
    rec := DebugScriptRecord(
        script_id: sid,
        url_off: u.off,
        url_len: u.len,
        src_off: s.off,
        src_len: s.len,
        root_fn: fn_index,
        fn_start: fn_index,
        fn_count: 1,
    )
    try self.meta.scripts.Push(rec)
    return rec
}

const DebugScriptLimits: verify.Limits = verify.Limits(
    intrinsics: realm.IntrinsicCount,
    runtime_fns: 0,
    messages: lumen.MessageCount,
    module_vars: 0,
)

view struct DebugScriptSink {
    inner: lumen.TrustedSink
    made: List[u32]
    cap_end: List[u32]
    caps: List[lumen.CaptureDesc]
}

impl lumen.RecordSink for DebugScriptSink {
    Make(mut self, rec: &lumen.CodeRecord, body_id: u32): lumen.LumenError!u32 {
        idx := try self.inner.Make(rec, body_id)
        for c in rec.captures.Items() {
            try self.caps.Push(c)
        }
        try self.made.Push(idx)
        try self.cap_end.Push(Trunc[u32](self.caps.Len()))
        return idx
    }
}

DebugScriptSink.CapturesAt(&self, at: int): []lumen.CaptureDesc from self {
    end := self.cap_end.Items()
    start := if at == 0 { 0 } else { Cast[int](end[at - 1]) }
    return self.caps.Items()[start..Cast[int](end[at])]
}

impl verify.ChildCaptures for DebugScriptSink {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        made := self.made.Items()
        for i in 0..made.Len() {
            if made[i] == fn_index {
                return some(self.CapturesAt(i))
            }
        }
        return none
    }
}

DebugInternUnit(env: mut runtime.Env, a: &Arena, unit: &prism.ParseUnit): OutOfMemory!lumen.AtomMap from a {
    n := unit.atoms.Count()
    ids := try a.Slice[u32](n)
    if n > 0 {
        ids[0] = lumen.ImageNoAtom
    }
    for i in 1..n {
        ids[i] = env.s.InternBytes(env.atoms, unit.atoms.Name(Trunc[u32](Cast[u64](i))).AsBytes()) else {
            fail OutOfMemory
        }
    }
    lits := unit.lits.strings.Items()
    strings := try a.Slice[u32](lits.Len())
    for i in 0..lits.Len() {
        strings[i] = env.s.InternBytes(env.atoms, lits[i].cooked) else { fail OutOfMemory }
    }
    qs := unit.lits.quasis.Items()
    quasis := try a.Slice[u32](qs.Len())
    for i in 0..qs.Len() {
        quasis[i] = lumen.ImageNoAtom
        if c := qs[i].cooked {
            quasis[i] = env.s.InternBytes(env.atoms, c) else { fail OutOfMemory }
        }
    }
    done_a := env.s.InternBytes(env.atoms, "done".AsBytes()) else { fail OutOfMemory }
    val_a := env.s.InternBytes(env.atoms, "value".AsBytes()) else { fail OutOfMemory }
    thr_a := env.s.InternBytes(env.atoms, "throw".AsBytes()) else { fail OutOfMemory }
    ret_a := env.s.InternBytes(env.atoms, "return".AsBytes()) else { fail OutOfMemory }
    def_a := env.s.InternBytes(env.atoms, "default".AsBytes()) else { fail OutOfMemory }
    return lumen.AtomMap(
        ids: ids[..],
        strings: strings[..],
        quasis: quasis[..],
        length: env.names.length,
        prototype: env.names.prototype,
        done: done_a,
        value: val_a,
        throw_atom: thr_a,
        return_atom: ret_a,
        default_atom: def_a,
    )
}

/// Compiles classic JS/TS script `(url, src)` into `self.env.code` without running it yet,
/// registering its `DebugScriptRecord` (and every nested function index) inside `dbg`.
export Inside.CompileScriptDebug(
    mut self,
    dbg: mut DebuggerSession,
    url: str,
    src: str,
): EvalError!DebugScriptRecord {
    sk := runtime.SourceKindForName(url)
    var parse_opts := prism.ParseOptions.Default()
    parse_opts.hash_key = self.env.s.secret.AsHashKey()
    parse_opts.experimental_structs = self.env.jobs.ExperimentalStructs()
    var pa := try self.a.Sub()
    defer pa.Free()
    kept_url := try pa.Dup(url)
    kept_src := try pa.Dup(src)
    psrc := prism.Source.FromStr(&pa, kept_url, kept_src, sk.kind, prism.ParseGoal.ScriptGoal) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            _ {
                _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.RangeError, "Source text exceeds maximum length")
                fail runtime.ScriptThrow(phase: Phase.Parse)
            }
        }
    }
    unit := prism.ParseSource(&pa, psrc, parse_opts) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            prism.ParseError(kind: pk, pos: _, phase: _) {
                k := if pk.IsRangeError() { runtime.ErrorKind.RangeError } else { runtime.ErrorKind.SyntaxError }
                _ = runtime.ThrowIn(mut self.env, k, pk.Message())
            }
            _ { _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.SyntaxError, "Invalid or unexpected token") }
        }
        fail runtime.ScriptThrow(phase: Phase.Parse)
    }
    if d := unit.canonical_error {
        k := if d.kind.IsRangeError() { runtime.ErrorKind.RangeError } else { runtime.ErrorKind.SyntaxError }
        _ = runtime.ThrowIn(mut self.env, k, d.kind.Message())
        fail runtime.ScriptThrow(phase: Phase.Parse)
    }
    amap := try DebugInternUnit(mut self.env, &pa, &unit)
    var sink := DebugScriptSink(
        inner: lumen.TrustedSink(code_table: mut *self.env.code, store: self.code.store, a: &pa),
        made: List[u32].New(&pa),
        cap_end: List[u32].New(&pa),
        caps: List[lumen.CaptureDesc].New(&pa),
    )
    root_fn := lumen.GenerateScriptWith(&pa, &unit, mut sink, &amap) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail runtime.ScriptRefused(why: runtime.Refusal.Generator) }
        }
    }
    var v := verify.Verifier.New(&pa)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, &pa, self.code.cap, sink.inner.code_table.States(), idx, &DebugScriptLimits, &sink) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail runtime.ScriptRefused(why: runtime.Refusal.Verifier) }
            }
        }
    }
    made_items := sink.made.Items()
    var fn_start := root_fn
    var fn_max := root_fn
    for m in made_items {
        if m < fn_start {
            fn_start = m
        }
        if m > fn_max {
            fn_max = m
        }
    }
    fn_count := (fn_max -% fn_start) +% 1
    u_span := try dbg.meta.InternText(url)
    s_span := try dbg.meta.InternText(src)
    sid := dbg.meta.next_script_id
    dbg.meta.next_script_id = sid +% 1
    rec := DebugScriptRecord(
        script_id: sid,
        url_off: u_span.off,
        url_len: u_span.len,
        src_off: s_span.off,
        src_len: s_span.len,
        root_fn: root_fn,
        fn_start: fn_start,
        fn_count: fn_count,
    )
    try dbg.meta.scripts.Push(rec)
    return rec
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
    if pause_on_entry {
        _ = TierInvalidateForDebug(mut self.env, rec.root_fn)
        if img := self.env.code.States().Verified(rec.root_fn) {
            _ = cluster.FloodStatements(agent, rec.root_fn, img.Bytes(), 0) else {}
            agent.StartStepState(runtime.StepMode.Into, 0, 0xFFFF_FFFF_FFFF_FFFF, false, false)
        }
    }
    _ = runtime.EnsureGlobalObject(mut self.env)
    e := self.env.code.GetFunction(rec.root_fn) else {
        fail runtime.ScriptRefused(why: runtime.Refusal.Verifier)
    }
    ray_entry := self.env.ray else {
        _ = runtime.InternalIn(mut self.env)
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    var h := roots.Heap.New(mut *self.env.s.agent_cx, self.env.pk) else {
        _ = runtime.InternalIn(mut self.env)
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    fp := h.Cx().vm_sp
    f := runtime.CallFrame(
        fn_index: rec.root_fn,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: 0,
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: self.env.global_object,
        realm: h.Cx().realm,
    )
    if runtime.PushFrame(mut h, mut *self.env.vs, &f) != word.Undefined {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    runtime.Prologue(mut *self.env.vs, fp, e.Arity(), e.Regs(), 0)
    var adapter := DebugEnvAdapter[H](inner: handler)
    res := ray.RunInWithDebugEnv(ray_entry.frame, mut self.env, cluster, agent, mut adapter, fp, 0)
    if res == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if res == word.Term {
        fail runtime.ScriptTerminated
    }
    return res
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
        rec: DebugScriptRecord(script_id: 0, url_off: 0, url_len: 0, src_off: 0, src_len: 0, root_fn: 0, fn_start: 0, fn_count: 0),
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
        var fi: u32 = s.fn_start
        end_fn := s.fn_start +% s.fn_count
        for fi < end_fn {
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
            fi = fi +% 1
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
