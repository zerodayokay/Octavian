// Why: Implements the transport-agnostic Chrome DevTools Protocol (CDP) JSON-RPC 2.0 session and pause-loop engine without `unsafe` or `Io`.
// What: `Layer`, `CdpSink`, `CdpPauseDriver`, `BufferCdpSink`, `QueuePauseDriver`, `CdpProtocol`, `CdpSession`, and JSON/object-pin helpers (`HandleMessage*`, `CompileScript`, `RunCompiledScript`, `RunScript`).
// How: Decodes JSON-RPC requests via `std.json`, routes `Runtime.*`, `Debugger.*`, `Profiler.*`, and `HeapProfiler.*` to domain handlers, and drives interactive `Debugger.paused` loops via `CdpPauseDriver`.

import octavian
import std.json

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + octavian.Layer()
}

/// Transport sink receiving outbound CDP JSON-RPC responses and events.
export interface CdpSink {
    SendMessage(mut self, json_text: str): void
}

/// Interactive pause message source polled while execution is paused inside `Debugger.paused`.
/// Returning `none` indicates the client disconnected / no more messages remain (session resumes cleanly).
export interface CdpPauseDriver {
    NextPauseMessage(mut self, a: &Arena): ?str from a
}

/// In-memory `CdpSink` recording every emitted JSON-RPC response and event for tests and embedding.
export view struct BufferCdpSink {
    a: &Arena
    msgs: List[str]
}

/// Creates a new `BufferCdpSink` backed by `a`.
export BufferCdpSink.New(a: &Arena): BufferCdpSink from a {
    return BufferCdpSink(a: a, msgs: List[str].New(a))
}

/// Returns all JSON-RPC messages sent to this sink.
export BufferCdpSink.Messages(&self): []str from self {
    return self.msgs.Items()
}

/// Clears recorded messages.
export BufferCdpSink.Clear(mut self) {
    self.msgs.Clear()
}

impl CdpSink for BufferCdpSink {
    SendMessage(mut self, json_text: str) {
        dup := self.a.Dup(json_text) else { return }
        self.msgs.Push(dup) else {}
    }
}

/// Deterministic queue-backed `CdpPauseDriver` for tests and scripted debugging.
export view struct QueuePauseDriver {
    msgs: List[str]
    cursor: int
}

/// Creates a new empty `QueuePauseDriver` backed by `a`.
export QueuePauseDriver.New(a: &Arena): QueuePauseDriver from a {
    return QueuePauseDriver(msgs: List[str].New(a), cursor: 0)
}

/// Enqueues a raw CDP JSON-RPC request string to be delivered on pause.
export QueuePauseDriver.Push(mut self, msg: str into self): OutOfMemory!void {
    try self.msgs.Push(msg)
}

impl CdpPauseDriver for QueuePauseDriver {
    NextPauseMessage(mut self, a: &Arena): ?str from a {
        items := self.msgs.Items()
        if self.cursor >= items.Len() {
            return none
        }
        m := items[self.cursor]
        self.cursor += 1
        dup := a.Dup(m) else { return none }
        return some(dup)
    }
}

/// Entry mapping a CDP `RemoteObject.objectId` (`"oct-obj-<id>"`) to a generation-tagged pinned root handle in `env.jobs`.
struct RemoteObjEntry {
    id: u32
    pin: u64
    active: bool
}

/// Protocol domain enable flags, remote-object pin table, and pause control state, kept disjoint from
/// `octavian.ClusterDebugState`/`AgentDebugState` so `CdpPauseHandler` can dispatch live CDP commands on pause.
export view struct CdpProtocol {
    export a: &Arena
    export runtime_enabled: bool
    export debugger_enabled: bool
    export profiler_enabled: bool
    export heap_profiler_enabled: bool
    export breakpoints_active: bool
    export paused_active: bool
    export pending_action: ?octavian.DebugAction
    export next_remote_id: u32
    remote_objs: List[RemoteObjEntry]
}

/// Creates a new `CdpProtocol` backed by `a`.
export CdpProtocol.New(a: &Arena): CdpProtocol from a {
    return CdpProtocol(
        a: a,
        runtime_enabled: false,
        debugger_enabled: false,
        profiler_enabled: false,
        heap_profiler_enabled: false,
        breakpoints_active: true,
        paused_active: false,
        pending_action: none,
        next_remote_id: 1,
        remote_objs: List[RemoteObjEntry].New(a),
    )
}

/// Transport-agnostic CDP JSON-RPC 2.0 session driving `octavian.DebuggerSession`, `Runtime`, `Debugger`,
/// `Profiler`, and `HeapProfiler` domains.
export view struct CdpSession {
    export a: &Arena
    export dbg: octavian.DebuggerSession
    export proto: CdpProtocol
}

/// Creates a new `CdpSession` backed by arena `a` for agent `agent_id` (typically `1`).
export CdpSession.New(a: &Arena, agent_id: u32): CdpSession from a {
    return CdpSession(
        a: a,
        dbg: octavian.DebuggerSession.New(a, agent_id),
        proto: CdpProtocol.New(a),
    )
}

/// Sets the pending debugger stepping/resume action on this CDP session (`oct_debugger_step` / `oct_debugger_resume`).
export CdpSession.SetPendingAction(mut self, action: ?octavian.DebugAction) {
    self.proto.pending_action = action
}

/// Pins `val` in `env` and returns its CDP `RemoteObject.objectId` string (`"oct-obj-<N>"`).
CdpProtocol.RegisterRemoteObject(mut self, env: mut octavian.NativeEnv, a: &Arena, val: octavian.Value): OutOfMemory!?str from a {
    pin := octavian.PinDebugObject(env, val) else {
        return none
    }
    id := self.next_remote_id
    self.next_remote_id = id +% 1
    try self.remote_objs.Push(RemoteObjEntry(id: id, pin: pin, active: true))
    s := try a.Fmt("oct-obj-{n}", (n: id))
    return some(s)
}

/// Looks up a previously pinned `objectId` (`"oct-obj-<N>"`) in `env`.
CdpProtocol.LookupRemoteObject(&self, env: &octavian.NativeEnv, object_id: str): ?octavian.Value {
    id := ParseObjectId(object_id) else {
        return none
    }
    for e in self.remote_objs.Items() {
        if e.active && e.id == id {
            return some(octavian.GetPinnedDebugObject(env, e.pin))
        }
    }
    return none
}

/// Releases one pinned `objectId`.
CdpProtocol.ReleaseRemoteObject(mut self, env: mut octavian.NativeEnv, object_id: str): bool {
    id := ParseObjectId(object_id) else {
        return false
    }
    items := self.remote_objs.ItemsMut()
    for i in 0..items.Len() {
        if items[i].active && items[i].id == id {
            items[i].active = false
            octavian.ReleaseDebugObject(env, items[i].pin)
            return true
        }
    }
    return false
}

/// Releases all pinned remote objects owned by this protocol state.
export CdpProtocol.ReleaseAllRemoteObjects(mut self, env: mut octavian.NativeEnv) {
    items := self.remote_objs.ItemsMut()
    for i in 0..items.Len() {
        if items[i].active {
            items[i].active = false
            octavian.ReleaseDebugObject(env, items[i].pin)
        }
    }
}

/// Releases all pinned remote objects owned by this session.
export CdpSession.ReleaseAllRemoteObjects(mut self, env: mut octavian.NativeEnv) {
    self.proto.ReleaseAllRemoteObjects(env)
}

ParseObjectId(s: str): ?u32 {
    if !HasStrPrefix(s, "oct-obj-") {
        return none
    }
    rest := s[8..s.Len()]
    n := rest.ParseInt() else { return none }
    if n < 0 || n > 0xFFFF_FFFF {
        return none
    }
    return some(Trunc[u32](n))
}

HasStrPrefix(s: str, pre: str): bool {
    if s.Len() < pre.Len() {
        return false
    }
    return s[0..pre.Len()] == pre
}

/// Appends RFC 8259 JSON-escaped string literal (including surrounding quotes) to `buf`.
AppendJsonStr(buf: mut List[u8], s: str): OutOfMemory!void {
    try buf.Push(34)
    for b in s.AsBytes() {
        if b == 34 {
            try PushBytes(buf, "\\\"".AsBytes())
        } else if b == 92 {
            try PushBytes(buf, "\\\\".AsBytes())
        } else if b == 10 {
            try PushBytes(buf, "\\n".AsBytes())
        } else if b == 13 {
            try PushBytes(buf, "\\r".AsBytes())
        } else if b == 9 {
            try PushBytes(buf, "\\t".AsBytes())
        } else if b == 8 {
            try PushBytes(buf, "\\b".AsBytes())
        } else if b == 12 {
            try PushBytes(buf, "\\f".AsBytes())
        } else if b < 32 {
            try PushBytes(buf, "\\u00".AsBytes())
            try buf.Push(HexDigit(b >> 4))
            try buf.Push(HexDigit(b & 0x0F))
        } else {
            try buf.Push(b)
        }
    }
    try buf.Push(34)
}

HexDigit(v: u8): u8 {
    return if v < 10 { 48 +% v } else { 87 +% v }
}

PushBytes(buf: mut List[u8], bs: []u8): OutOfMemory!void {
    for b in bs {
        try buf.Push(b)
    }
}

PushStr(buf: mut List[u8], s: str): OutOfMemory!void {
    try PushBytes(buf, s.AsBytes())
}

SendCdpResult[S: CdpSink](a: &Arena, id: i64, result_json: str, sink: mut S) {
    var sc := a.Sub() else { return }
    defer sc.Free()
    msg := sc.Fmt("{{\"id\":{id},\"result\":{res}}}", (id: id, res: result_json)) else { return }
    sink.SendMessage(msg)
}

SendCdpError[S: CdpSink](a: &Arena, id: i64, code: i64, message: str, sink: mut S) {
    var sc := a.Sub() else { return }
    defer sc.Free()
    var buf := List[u8].New(&sc)
    PushStr(mut buf, "{\"id\":") else { return }
    id_s := sc.Fmt("{n}", (n: id)) else { return }
    PushStr(mut buf, id_s) else { return }
    PushStr(mut buf, ",\"error\":{\"code\":") else { return }
    c_s := sc.Fmt("{n}", (n: code)) else { return }
    PushStr(mut buf, c_s) else { return }
    PushStr(mut buf, ",\"message\":") else { return }
    AppendJsonStr(mut buf, message) else { return }
    PushStr(mut buf, "}}") else { return }
    text := str.From(buf.Items()) else { return }
    sink.SendMessage(text)
}

SendCdpEvent[S: CdpSink](a: &Arena, method: str, params_json: str, sink: mut S) {
    var sc := a.Sub() else { return }
    defer sc.Free()
    msg := sc.Fmt("{{\"method\":\"{m}\",\"params\":{p}}}", (m: method, p: params_json)) else { return }
    sink.SendMessage(msg)
}

/// Parses and dispatches one incoming CDP JSON-RPC 2.0 request against split `(env, cluster, agent, meta)`.
CdpProtocol.HandleMessageSplit[S: CdpSink](
    mut self,
    env: mut octavian.NativeEnv,
    cluster: mut octavian.ClusterDebugState,
    agent: mut octavian.AgentDebugState,
    meta: mut octavian.DebugSessionMeta,
    raw_json: str,
    sink: mut S,
) {
    var pa := self.a.Sub() else { return }
    defer pa.Free()
    root := json.ParseDom(&pa, raw_json) else {
        SendCdpError(&pa, 0, -32700, "Parse error", sink)
        return
    }
    id_val := root.Get("id") else {
        SendCdpError(&pa, 0, -32600, "Missing request id", sink)
        return
    }
    req_id := id_val.Int() else {
        SendCdpError(&pa, 0, -32600, "Invalid request id", sink)
        return
    }
    m_val := root.Get("method") else {
        SendCdpError(&pa, req_id, -32600, "Missing method", sink)
        return
    }
    method := m_val.Str() else {
        SendCdpError(&pa, req_id, -32600, "Invalid method", sink)
        return
    }
    params := root.Get("params")

    if HasStrPrefix(method, "Runtime.") {
        self.HandleRuntimeMethod(&pa, env, req_id, method, params, sink)
        return
    }
    if HasStrPrefix(method, "Debugger.") {
        self.HandleDebuggerMethod(&pa, env, cluster, agent, meta, req_id, method, params, sink)
        return
    }
    if HasStrPrefix(method, "Profiler.") {
        self.HandleProfilerMethod(&pa, env, meta, req_id, method, params, sink)
        return
    }
    if HasStrPrefix(method, "HeapProfiler.") {
        self.HandleHeapProfilerMethod(&pa, env, req_id, method, params, sink)
        return
    }
    SendCdpError(&pa, req_id, -32601, "Method not found", sink)
}

/// Parses and dispatches one incoming CDP JSON-RPC 2.0 request against live `env`.
export CdpSession.HandleMessageInEnv[S: CdpSink](
    mut self,
    env: mut octavian.NativeEnv,
    raw_json: str,
    sink: mut S,
) {
    self.proto.HandleMessageSplit(env, mut self.dbg.cluster, mut self.dbg.agent, mut self.dbg.meta, raw_json, sink)
}

/// Convenience wrapper dispatching one CDP JSON-RPC request on `octavian.Inside`.
export CdpSession.HandleMessage[S: CdpSink](
    mut self,
    w: mut octavian.Inside,
    raw_json: str,
    sink: mut S,
) {
    self.HandleMessageInEnv(w.EnvMut(), raw_json, sink)
}

/// Compiles `(url, src)` into `w` and emits `Debugger.scriptParsed` when the Debugger domain is enabled.
export CdpSession.CompileScript[S: CdpSink](
    mut self,
    w: mut octavian.Inside,
    url: str,
    src: str,
    module_id: ?u32,
    sink: mut S,
): octavian.EvalError!octavian.DebugScriptRecord {
    rec := try w.PrepareDebugEntry(mut self.dbg, url, src, module_id)
    if self.proto.debugger_enabled {
        var sc := self.a.Sub() else { return rec }
        defer sc.Free()
        EmitScriptParsedEvent(&sc, &self.dbg.meta, &rec, sink)
    }
    return rec
}

view struct CdpPauseHandler[S: CdpSink, D: CdpPauseDriver] {
    proto: mut CdpProtocol
    meta: mut octavian.DebugSessionMeta
    sink: mut S
    driver: mut D
}

impl[S: CdpSink, D: CdpPauseDriver] octavian.DebugEnvHandler for CdpPauseHandler[S, D] {
    OnPauseEnv(
        mut self,
        env: mut octavian.NativeEnv,
        cluster: mut octavian.ClusterDebugState,
        agent: mut octavian.AgentDebugState,
        info: &octavian.DebugPauseInfo,
    ): octavian.DebugAction {
        // Honor `Debugger.setBreakpointsActive({ active: false })`: skip user breakpoints while
        // still pausing on explicit `debugger;` statements and stepping targets.
        if !self.proto.breakpoints_active && info.is_breakpoint && !info.is_step && !octavian.IsDebuggerStatementPause(info) {
            return octavian.DebugAction.Continue
        }
        self.proto.paused_active = true
        self.proto.pending_action = none
        var sc := self.proto.a.Sub() else {
            self.proto.paused_active = false
            return octavian.DebugAction.Continue
        }
        defer sc.Free()
        EmitPausedEvent(&sc, &*env, &*self.meta, info, mut *self.sink)
        var action := octavian.DebugAction.Continue
        for {
            if act := self.proto.pending_action {
                action = act
                self.proto.pending_action = none
                break
            }
            var msg_a := sc.Sub() else { break }
            next_msg := self.driver.NextPauseMessage(&msg_a)
            if m := next_msg {
                self.proto.HandleMessageSplit(env, cluster, agent, mut *self.meta, m, mut *self.sink)
                msg_a.Free()
            } else {
                msg_a.Free()
                break
            }
        }
        self.proto.paused_active = false
        EmitResumedEvent(&sc, mut *self.sink)
        return action
    }
}

/// Executes compiled script `rec` under live CDP pause handling via `w.RunScriptDebugSplit`.
export CdpSession.RunCompiledScript[S: CdpSink, D: CdpPauseDriver](
    mut self,
    w: mut octavian.Inside,
    rec: &octavian.DebugScriptRecord,
    sink: mut S,
    driver: mut D,
): octavian.EvalError!octavian.Value {
    pause_on_entry := self.dbg.meta.pause_on_entry
    if self.dbg.meta.cpu_profiling {
        octavian.RecordCpuSampleMeta(&*w.EnvMut(), mut self.dbg.meta)
    }
    var h := CdpPauseHandler[S, D](proto: mut self.proto, meta: mut self.dbg.meta, sink: sink, driver: driver)
    res := try w.RunScriptDebugSplit(mut self.dbg.cluster, mut self.dbg.agent, pause_on_entry, rec, mut h)
    if self.dbg.meta.cpu_profiling {
        octavian.RecordCpuSampleMeta(&*w.EnvMut(), mut self.dbg.meta)
    }
    return res
}

/// Compiles and executes `(url, src)` under live CDP pause handling.
export CdpSession.RunScript[S: CdpSink, D: CdpPauseDriver](
    mut self,
    w: mut octavian.Inside,
    url: str,
    src: str,
    sink: mut S,
    driver: mut D,
): octavian.EvalError!octavian.Value {
    rec := try self.CompileScript(w, url, src, none, mut *sink)
    return try self.RunCompiledScript(w, &rec, sink, driver)
}
