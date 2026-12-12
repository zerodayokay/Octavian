// Why: Implements the CDP `Debugger` domain commands and lifecycle events over `octavian`'s debug session state.
// What: `EmitScriptParsedEvent`, `EmitPausedEvent`, `EmitResumedEvent`, `ParseBreakpointId`, and `CdpProtocol.HandleDebuggerMethod` (`enable`, `disable`, `setBreakpointByUrl`, `removeBreakpoint`, `resume`, `stepOver`, `stepInto`, `stepOut`, `pause`, `evaluateOnCallFrame`, `getScriptSource`, `setBreakpointsActive`).
// How: Translates between CDP's 0-based line/column coordinates and Octavian's 1-based frame/location coordinates, and stores pending step/resume actions for `CdpPauseHandler`.

import octavian
import std.json

EmitScriptParsedEvent[S: CdpSink](
    a: &Arena,
    meta: &octavian.DebugSessionMeta,
    rec: &octavian.DebugScriptRecord,
    sink: mut S,
) {
    url := meta.ScriptUrl(rec)
    var buf := List[u8].New(a)
    PushStr(mut buf, "{\"scriptId\":") else { return }
    sid_s := a.Fmt("\"{n}\"", (n: rec.script_id)) else { return }
    PushStr(mut buf, sid_s) else { return }
    PushStr(mut buf, ",\"url\":") else { return }
    AppendJsonStr(mut buf, url) else { return }
    PushStr(mut buf, ",\"startLine\":0,\"startColumn\":0,\"executionContextId\":1}") else { return }
    text := str.From(buf.Items()) else { return }
    SendCdpEvent(a, "Debugger.scriptParsed", text, sink)
}

EmitPausedEvent[S: CdpSink](
    a: &Arena,
    env: &octavian.NativeEnv,
    meta: &octavian.DebugSessionMeta,
    info: &octavian.DebugPauseInfo,
    sink: mut S,
) {
    frames := octavian.CollectDebugCallFramesMeta(env, meta, a) else {
        List[octavian.DebugCallFrame].New(a)
    }
    reason := if info.is_breakpoint {
        "breakpoint"
    } else if info.is_step {
        "step"
    } else {
        "debugCommand"
    }
    var buf := List[u8].New(a)
    PushStr(mut buf, "{\"callFrames\":[") else { return }
    items := frames.Items()
    for i in 0..items.Len() {
        if i > 0 {
            PushStr(mut buf, ",") else { return }
        }
        fr := items[i]
        // CDP lineNumber & columnNumber are 0-based (Octavian `DebugCallFrame` is 1-based).
        line0 := if fr.line > 0 { fr.line -% 1 } else { 0 }
        col0 := if fr.col > 0 { fr.col -% 1 } else { 0 }
        PushStr(mut buf, "{\"callFrameId\":") else { return }
        cfid := a.Fmt("\"{n}\"", (n: fr.frame_id)) else { return }
        PushStr(mut buf, cfid) else { return }
        PushStr(mut buf, ",\"functionName\":") else { return }
        AppendJsonStr(mut buf, fr.fn_name) else { return }
        PushStr(mut buf, ",\"url\":") else { return }
        AppendJsonStr(mut buf, fr.url) else { return }
        loc_s := a.Fmt(
            ",\"location\":{{\"scriptId\":\"{sid}\",\"lineNumber\":{ln},\"columnNumber\":{cn}}},\"scopeChain\":[],\"this\":{{\"type\":\"undefined\"}}}}",
            (sid: fr.script_id, ln: line0, cn: col0),
        ) else { return }
        PushStr(mut buf, loc_s) else { return }
    }
    PushStr(mut buf, "],\"reason\":") else { return }
    AppendJsonStr(mut buf, reason) else { return }
    PushStr(mut buf, "}") else { return }
    text := str.From(buf.Items()) else { return }
    SendCdpEvent(a, "Debugger.paused", text, sink)
}

EmitResumedEvent[S: CdpSink](a: &Arena, sink: mut S) {
    SendCdpEvent(a, "Debugger.resumed", "{}", sink)
}

CdpProtocol.HandleDebuggerMethod[S: CdpSink](
    mut self,
    a: &Arena,
    env: mut octavian.NativeEnv,
    cluster: mut octavian.ClusterDebugState,
    agent: mut octavian.AgentDebugState,
    meta: mut octavian.DebugSessionMeta,
    req_id: i64,
    method: str,
    params: ?&json.DomValue,
    sink: mut S,
) {
    if method == "Debugger.enable" {
        self.debugger_enabled = true
        meta.enabled = true
        SendCdpResult(a, req_id, "{\"debuggerId\":\"octavian-dbg-1\"}", sink)
        for rec in meta.scripts.Items() {
            EmitScriptParsedEvent(a, &*meta, &rec, sink)
        }
        return
    }
    if method == "Debugger.disable" {
        self.debugger_enabled = false
        meta.enabled = false
        meta.pause_on_entry = false
        _ = octavian.ClearAllBreakpointsSplit(env, cluster, agent, meta)
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Debugger.setBreakpointByUrl" {
        self.HandleSetBreakpointByUrl(a, env, cluster, agent, meta, req_id, params, sink)
        return
    }
    if method == "Debugger.removeBreakpoint" {
        self.HandleRemoveBreakpoint(a, env, cluster, agent, meta, req_id, params, sink)
        return
    }
    if method == "Debugger.resume" {
        self.pending_action = some(octavian.DebugAction.Continue)
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Debugger.stepOver" {
        self.pending_action = some(octavian.DebugAction.StepOver)
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Debugger.stepInto" {
        self.pending_action = some(octavian.DebugAction.StepInto)
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Debugger.stepOut" {
        self.pending_action = some(octavian.DebugAction.StepOut)
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Debugger.pause" {
        octavian.RequestPauseSplit(env, agent, meta)
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Debugger.evaluateOnCallFrame" {
        self.HandleEvaluateOnCallFrame(a, env, &*meta, req_id, params, sink)
        return
    }
    if method == "Debugger.getScriptSource" {
        self.HandleGetScriptSource(a, &*meta, req_id, params, sink)
        return
    }
    if method == "Debugger.setBreakpointsActive" {
        if p := params {
            if av := p.Get("active") {
                match av {
                    .Bool(b) {
                        self.breakpoints_active = *b
                        agent.SetBreakpointsActive(*b)
                    }
                    _ {}
                }
            }
        }
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    SendCdpError(a, req_id, -32601, "Unknown Debugger method", sink)
}

CdpProtocol.HandleSetBreakpointByUrl[S: CdpSink](
    mut self,
    a: &Arena,
    env: mut octavian.NativeEnv,
    cluster: mut octavian.ClusterDebugState,
    agent: mut octavian.AgentDebugState,
    meta: mut octavian.DebugSessionMeta,
    req_id: i64,
    params: ?&json.DomValue,
    sink: mut S,
) {
    _ = self
    p := params else {
        SendCdpError(a, req_id, -32602, "Missing params for Debugger.setBreakpointByUrl", sink)
        return
    }
    uv := p.Get("url") else {
        SendCdpError(a, req_id, -32602, "Missing url", sink)
        return
    }
    url := uv.Str() else {
        SendCdpError(a, req_id, -32602, "url must be a string", sink)
        return
    }
    lv := p.Get("lineNumber") else {
        SendCdpError(a, req_id, -32602, "Missing lineNumber", sink)
        return
    }
    line0 := lv.Int() else {
        SendCdpError(a, req_id, -32602, "lineNumber must be an integer", sink)
        return
    }
    var col0: i64 = 0
    if cv := p.Get("columnNumber") {
        if c := cv.Int() {
            col0 = c
        }
    }
    // CDP uses 0-based line/column; Octavian `ResolveBreakLocation` uses 1-based.
    line1 := if line0 < 0 { u32(1) } else { Trunc[u32](line0) +% 1 }
    col1 := if col0 < 0 { u32(1) } else { Trunc[u32](col0) +% 1 }
    bp := octavian.SetBreakpointByUrlSplit(env, cluster, agent, meta, url, line1, col1) else {
        SendCdpError(a, req_id, -32000, "Could not resolve breakpoint location", sink)
        return
    }
    res_line0 := if bp.line > 0 { bp.line -% 1 } else { 0 }
    res_col0 := if bp.col > 0 { bp.col -% 1 } else { 0 }
    res := a.Fmt(
        "{{\"breakpointId\":\"bp-{id}\",\"locations\":[{{\"scriptId\":\"{sid}\",\"lineNumber\":{ln},\"columnNumber\":{cn}}}]}}",
        (id: bp.id, sid: bp.script_id, ln: res_line0, cn: res_col0),
    ) else {
        SendCdpError(a, req_id, -32000, "Out of memory", sink)
        return
    }
    SendCdpResult(a, req_id, res, sink)
}

CdpProtocol.HandleRemoveBreakpoint[S: CdpSink](
    mut self,
    a: &Arena,
    env: mut octavian.NativeEnv,
    cluster: mut octavian.ClusterDebugState,
    agent: mut octavian.AgentDebugState,
    meta: mut octavian.DebugSessionMeta,
    req_id: i64,
    params: ?&json.DomValue,
    sink: mut S,
) {
    _ = self
    p := params else {
        SendCdpError(a, req_id, -32602, "Missing params for Debugger.removeBreakpoint", sink)
        return
    }
    bv := p.Get("breakpointId") else {
        SendCdpError(a, req_id, -32602, "Missing breakpointId", sink)
        return
    }
    bstr := bv.Str() else {
        SendCdpError(a, req_id, -32602, "breakpointId must be a string", sink)
        return
    }
    bp_id := ParseBreakpointId(bstr) else {
        SendCdpError(a, req_id, -32602, "Invalid breakpointId", sink)
        return
    }
    _ = octavian.RemoveBreakpointSplit(env, cluster, agent, meta, bp_id)
    SendCdpResult(a, req_id, "{}", sink)
}

ParseBreakpointId(s: str): ?u32 {
    rest := if HasStrPrefix(s, "bp-") { s[3..s.Len()] } else { s }
    n := rest.ParseInt() else { return none }
    if n < 0 || n > 0xFFFF_FFFF {
        return none
    }
    return some(Trunc[u32](n))
}

CdpProtocol.HandleEvaluateOnCallFrame[S: CdpSink](
    mut self,
    a: &Arena,
    env: mut octavian.NativeEnv,
    meta: &octavian.DebugSessionMeta,
    req_id: i64,
    params: ?&json.DomValue,
    sink: mut S,
) {
    p := params else {
        SendCdpError(a, req_id, -32602, "Missing params for Debugger.evaluateOnCallFrame", sink)
        return
    }
    cfv := p.Get("callFrameId") else {
        SendCdpError(a, req_id, -32602, "Missing callFrameId", sink)
        return
    }
    cfstr := cfv.Str() else {
        SendCdpError(a, req_id, -32602, "callFrameId must be a string", sink)
        return
    }
    fid_i := cfstr.ParseInt() else {
        SendCdpError(a, req_id, -32602, "Invalid callFrameId", sink)
        return
    }
    if fid_i < 0 || fid_i > 0xFFFF_FFFF {
        SendCdpError(a, req_id, -32602, "Invalid callFrameId", sink)
        return
    }
    ev := p.Get("expression") else {
        SendCdpError(a, req_id, -32602, "Missing expression", sink)
        return
    }
    expr := ev.Str() else {
        SendCdpError(a, req_id, -32602, "expression must be a string", sink)
        return
    }
    frame_id := Trunc[u32](fid_i)
    val := octavian.EvaluateOnCallFrameSplit(env, meta, a, frame_id, expr) else err {
        if octavian.IsEvalFrameRefused(err) {
            SendCdpError(a, req_id, -32000, "Call frame not found", sink)
        } else {
            SendCdpResult(
                a,
                req_id,
                "{\"result\":{\"type\":\"undefined\"},\"exceptionDetails\":{\"exceptionId\":1,\"text\":\"Uncaught\",\"lineNumber\":0,\"columnNumber\":0}}",
                sink,
            )
        }
        return
    }
    robj := self.FormatRemoteObjectJson(a, env, val) else {
        SendCdpError(a, req_id, -32000, "Out of memory", sink)
        return
    }
    res := a.Fmt("{{\"result\":{r}}}", (r: robj)) else {
        SendCdpError(a, req_id, -32000, "Out of memory", sink)
        return
    }
    SendCdpResult(a, req_id, res, sink)
}

CdpProtocol.HandleGetScriptSource[S: CdpSink](
    mut self,
    a: &Arena,
    meta: &octavian.DebugSessionMeta,
    req_id: i64,
    params: ?&json.DomValue,
    sink: mut S,
) {
    _ = self
    p := params else {
        SendCdpError(a, req_id, -32602, "Missing params for Debugger.getScriptSource", sink)
        return
    }
    sv := p.Get("scriptId") else {
        SendCdpError(a, req_id, -32602, "Missing scriptId", sink)
        return
    }
    sstr := sv.Str() else {
        SendCdpError(a, req_id, -32602, "scriptId must be a string", sink)
        return
    }
    sid_i := sstr.ParseInt() else {
        SendCdpError(a, req_id, -32602, "Invalid scriptId", sink)
        return
    }
    rec := meta.FindScriptById(Trunc[u32](sid_i)) else {
        SendCdpError(a, req_id, -32000, "No script for id", sink)
        return
    }
    src := meta.ScriptSource(&rec)
    var buf := List[u8].New(a)
    PushStr(mut buf, "{\"scriptSource\":") else { return }
    AppendJsonStr(mut buf, src) else { return }
    PushStr(mut buf, "}") else { return }
    text := str.From(buf.Items()) else { return }
    SendCdpResult(a, req_id, text, sink)
}
