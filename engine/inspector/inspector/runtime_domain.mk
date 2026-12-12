// Why: Implements the CDP `Runtime` domain and `RemoteObject` JSON serialization over pinned engine debug handles.
// What: `CdpProtocol.FormatRemoteObjectJson` and `CdpProtocol.HandleRuntimeMethod` (`enable`, `disable`, `evaluate`, `getProperties`, `releaseObject`, `releaseObjectGroup`, `runIfWaitingForDebugger`).
// How: Pins live JS values during preview and property inspection so moving GC cannot invalidate them, emits `unserializableValue` for `NaN`/`Infinity`/`-Infinity`/`-0`, and isolates throwing getters cleanly.

import octavian
import std.json

/// Serializes JS `val` into a CDP `RemoteObject` JSON object, registering a pinned `objectId` for objects.
CdpProtocol.FormatRemoteObjectJson(
    mut self,
    a: &Arena,
    env: mut octavian.NativeEnv,
    val: octavian.Value,
): OutOfMemory!str from a {
    pin := octavian.PinDebugObject(env, val) else { fail OutOfMemory }
    defer octavian.ReleaseDebugObject(env, pin)
    prev := try octavian.FormatRemotePreviewInEnv(env, a, octavian.GetPinnedDebugObject(&*env, pin))
    var buf := List[u8].New(a)
    try PushStr(mut buf, "{\"type\":")
    try AppendJsonStr(mut buf, prev.type_str)
    if prev.subtype.Len() > 0 {
        try PushStr(mut buf, ",\"subtype\":")
        try AppendJsonStr(mut buf, prev.subtype)
    }
    live_val := octavian.GetPinnedDebugObject(&*env, pin)
    if octavian.ValueIsUndefined(live_val) {
        // Undefined omits `value` in CDP RemoteObject.
    } else if octavian.ValueIsNull(live_val) {
        try PushStr(mut buf, ",\"value\":null")
    } else if octavian.ValueIsBoolean(live_val) {
        try PushStr(mut buf, if octavian.ValueUnboxBool(live_val) { ",\"value\":true" } else { ",\"value\":false" })
    } else if octavian.ValueIsInt32(live_val) {
        try PushStr(mut buf, ",\"value\":")
        try PushStr(mut buf, prev.desc)
    } else if octavian.ValueIsDouble(live_val) {
        unser := octavian.ValueUnserializableDouble(live_val)
        if unser.Len() > 0 {
            try PushStr(mut buf, ",\"unserializableValue\":")
            try AppendJsonStr(mut buf, unser)
        } else {
            try PushStr(mut buf, ",\"value\":")
            try PushStr(mut buf, prev.desc)
        }
    } else if octavian.ValueIsString(live_val) {
        try PushStr(mut buf, ",\"value\":")
        try AppendJsonStr(mut buf, prev.desc)
    } else if octavian.ValueIsObject(live_val) {
        if oid := try self.RegisterRemoteObject(env, a, live_val) {
            try PushStr(mut buf, ",\"objectId\":")
            try AppendJsonStr(mut buf, oid)
        }
    }
    try PushStr(mut buf, ",\"description\":")
    try AppendJsonStr(mut buf, prev.desc)
    try PushStr(mut buf, "}")
    res := str.From(buf.Items()) else { "{\"type\":\"undefined\"}" }
    return try a.Dup(res)
}

CdpProtocol.HandleRuntimeMethod[S: CdpSink](
    mut self,
    a: &Arena,
    env: mut octavian.NativeEnv,
    req_id: i64,
    method: str,
    params: ?&json.DomValue,
    sink: mut S,
) {
    if method == "Runtime.enable" {
        self.runtime_enabled = true
        SendCdpResult(a, req_id, "{}", sink)
        SendCdpEvent(
            a,
            "Runtime.executionContextCreated",
            "{\"context\":{\"id\":1,\"origin\":\"\",\"name\":\"default\"}}",
            sink,
        )
        return
    }
    if method == "Runtime.disable" {
        self.runtime_enabled = false
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Runtime.runIfWaitingForDebugger" {
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Runtime.releaseObject" {
        if p := params {
            if ov := p.Get("objectId") {
                if oid := ov.Str() {
                    _ = self.ReleaseRemoteObject(env, oid)
                }
            }
        }
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Runtime.releaseObjectGroup" {
        self.ReleaseAllRemoteObjects(env)
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Runtime.evaluate" {
        self.HandleRuntimeEvaluate(a, env, req_id, params, sink)
        return
    }
    if method == "Runtime.getProperties" {
        self.HandleRuntimeGetProperties(a, env, req_id, params, sink)
        return
    }
    SendCdpError(a, req_id, -32601, "Unknown Runtime method", sink)
}

CdpProtocol.HandleRuntimeEvaluate[S: CdpSink](
    mut self,
    a: &Arena,
    env: mut octavian.NativeEnv,
    req_id: i64,
    params: ?&json.DomValue,
    sink: mut S,
) {
    p := params else {
        SendCdpError(a, req_id, -32602, "Missing params for Runtime.evaluate", sink)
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
    val := octavian.EvalExpressionInEnv(env, a, expr) else {
        SendCdpResult(
            a,
            req_id,
            "{\"result\":{\"type\":\"undefined\"},\"exceptionDetails\":{\"exceptionId\":1,\"text\":\"Uncaught\",\"lineNumber\":0,\"columnNumber\":0}}",
            sink,
        )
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

CdpProtocol.HandleRuntimeGetProperties[S: CdpSink](
    mut self,
    a: &Arena,
    env: mut octavian.NativeEnv,
    req_id: i64,
    params: ?&json.DomValue,
    sink: mut S,
) {
    p := params else {
        SendCdpError(a, req_id, -32602, "Missing params for Runtime.getProperties", sink)
        return
    }
    ov := p.Get("objectId") else {
        SendCdpError(a, req_id, -32602, "Missing objectId", sink)
        return
    }
    oid := ov.Str() else {
        SendCdpError(a, req_id, -32602, "objectId must be a string", sink)
        return
    }
    obj := self.LookupRemoteObject(&*env, oid) else {
        SendCdpError(a, req_id, -32000, "Could not find object with given id", sink)
        return
    }
    props := octavian.GetPinnedObjectPropertiesInEnv(env, a, obj) else {
        SendCdpError(a, req_id, -32000, "Failed to enumerate properties", sink)
        return
    }
    defer octavian.ReleasePinnedObjectProperties(env, &props)
    var buf := List[u8].New(a)
    PushStr(mut buf, "{\"result\":[") else { return }
    items := props.Items()
    for i in 0..items.Len() {
        if i > 0 {
            PushStr(mut buf, ",") else { return }
        }
        pr := items[i]
        PushStr(mut buf, "{\"name\":") else { return }
        AppendJsonStr(mut buf, pr.name) else { return }
        PushStr(mut buf, ",\"value\":") else { return }
        vj := self.FormatRemoteObjectJson(a, env, octavian.GetPinnedDebugObject(&*env, pr.pin)) else { return }
        PushStr(mut buf, vj) else { return }
        PushStr(mut buf, ",\"writable\":true,\"configurable\":true,\"enumerable\":true,\"isOwn\":true}") else { return }
    }
    PushStr(mut buf, "]}") else { return }
    text := str.From(buf.Items()) else { "{\"result\":[]}" }
    SendCdpResult(a, req_id, text, sink)
}
