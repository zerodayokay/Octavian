// Why: Implements the `--inspect` and `--inspect-brk` HTTP discovery endpoints and WebSocket Chrome DevTools Protocol server for live script debugging.
// What: `RunInspectServer`, `InspectEntry`, and internal `ParseInspectEndpoint`, JSON discovery, and WebSocket CDP session helpers.
// How: Serves `/json` and `/json/list` over `std.http`, admits a single WebSocket client via atomic swap, processes initial `--inspect-brk` handshake messages, and drives `oct_inspector.inspector.CdpSession` with zero `unsafe`.

import octavian
import oct_inspector.inspector
import std.atomic
import std.http
import std.json
import std.net
import std.websocket

/// Parses `[host:]port` into `run.inspect_host` and `run.inspect_port` (`0..65535`).
ParseInspectEndpoint(val: str into run, run: mut RunArgs): bool {
    if val.Len() == 0 {
        return false
    }
    var last_colon := -1
    bs := val.AsBytes()
    for i in 0..bs.Len() {
        if bs[i] == b':' {
            last_colon = i
        }
    }
    if last_colon < 0 {
        p := ParseU32Decimal(val) else { return false }
        if p > 65535 {
            return false
        }
        run.inspect_host = "127.0.0.1"
        run.inspect_port = Trunc[u16](p)
        return true
    }
    host := val[0..last_colon]
    port_s := val[last_colon + 1..val.Len()]
    if host.Len() == 0 || port_s.Len() == 0 {
        return false
    }
    p := ParseU32Decimal(port_s) else { return false }
    if p > 65535 {
        return false
    }
    run.inspect_host = host
    run.inspect_port = Trunc[u16](p)
    return true
}

/// Share-safe state passed into the `std.http.Server` handler for `--inspect` / `--inspect-brk`.
view struct InspectApp {
    heap: &Heap
    host: str
    port: int
    script_name: str
    script_src: str
    run: &RunArgs
    cluster: octavian.ClusterOptions
    opts: octavian.Options
    gc_count: bool
    claimed: atomic.Atomic[u32]
    events: &Chan[OutputEvent]
}

const NoWsProtocols: []str = []

// Native clients omit Origin. A browser page must not be able to attach
// to a local debugger just because the listener uses a loopback address.
InspectOrigin(origin: str): bool {
    return origin == "" || origin == "devtools://devtools" || origin == "chrome-devtools://devtools"
}

/// WebSocket-backed `inspector.CdpSink` sending UTF-8 text frames over `std.websocket.Conn`.
view struct WsCdpSink {
    ws: &websocket.Conn
    io: Io
}

impl inspector.CdpSink for WsCdpSink {
    SendMessage(mut self, json_text: str) {
        self.ws.Send(self.io, websocket.Kind.Text, json_text.AsBytes()) else {}
    }
}

/// WebSocket-backed `inspector.CdpPauseDriver` reading the next UTF-8 text frame while paused.
view struct WsPauseDriver {
    ws: &websocket.Conn
    io: Io
}

impl inspector.CdpPauseDriver for WsPauseDriver {
    NextPauseMessage(mut self, a: &Arena): ?str from a {
        for {
            msg := self.ws.Recv(a, self.io) else {
                return none
            }
            if msg.kind == websocket.Kind.Text {
                text := str.From(msg.data) else { continue }
                return some(text)
            }
        }
    }
}

/// Checks whether a pre-run handshake CDP message signals readiness to start executing user code.
IsHandshakeStartMethod(a: &Arena, raw_json: str): (start: bool, clear_brk: bool) {
    var sc := a.Sub() else { return (start: false, clear_brk: false) }
    defer sc.Free()
    v := json.ParseDom(&sc, raw_json) else { return (start: false, clear_brk: false) }
    mv := v.Get("method") else { return (start: false, clear_brk: false) }
    m := mv.Str() else { return (start: false, clear_brk: false) }
    if m == "Runtime.runIfWaitingForDebugger" {
        return (start: true, clear_brk: false)
    }
    if m == "Debugger.resume" {
        return (start: true, clear_brk: true)
    }
    return (start: false, clear_brk: false)
}

InspectEntry(w: mut octavian.Inside, job: &RunJob, ws: &websocket.Conn, is_mod: bool): ExitStatus {
    a := job.out.arena
    io := job.out.io
    var sess := inspector.CdpSession.New(a, 1)
    defer sess.ReleaseAllRemoteObjects(w.EnvMut())
    sess.dbg.SetPauseOnEntry(job.run.inspect_brk)
    var sink := WsCdpSink(ws: ws, io: io)
    var driver := WsPauseDriver(ws: ws, io: io)
    id: ?u32 = if is_mod { some(octavian.FsEntryId) } else { none }
    rec := sess.CompileScript(w, job.name, job.src, id, mut sink) else err {
        FlushOutput(w, job.out)
        return ReportFailure(w, job.out, err)
    }

    // Closing the transport while waiting is not permission to run.
    if job.run.inspect_brk {
        for {
            var ma := a.Sub() else { return ExitStatus.Usage }
            defer ma.Free()
            text := driver.NextPauseMessage(&ma) else {
                job.out.Error("octavian: debugger disconnected before the script started\n")
                return ExitStatus.Usage
            }
            sess.HandleMessage(w, text, mut sink)
            hs := IsHandshakeStartMethod(&ma, text)
            if hs.start {
                if hs.clear_brk {
                    sess.dbg.SetPauseOnEntry(false)
                }
                break
            }
        }
    }
    _ = sess.RunCompiledScript(w, &rec, mut sink, mut driver) else err {
        FlushOutput(w, job.out)
        return ReportFailure(w, job.out, err)
    }
    return ExitStatus.Ok
}

WriteJsonReply(res: mut http.Response, body: str): http.Error!void {
    res.Status(200)
    try res.Header("Content-Type", "application/json; charset=UTF-8")
    try res.Header("Cache-Control", "no-cache")
    try res.Body(body.AsBytes())
}

// Appends an RFC 8259 JSON-escaped string (with enclosing quotes) into `buf`.
AppendJsonEscapedStr(buf: mut List[u8], s: str): OutOfMemory!void {
    try buf.Push(b'"')
    hex := b"0123456789abcdef"
    for b in s.AsBytes() {
        if b == b'"' {
            try buf.Push(b'\\')
            try buf.Push(b'"')
        } else if b == b'\\' {
            try buf.Push(b'\\')
            try buf.Push(b'\\')
        } else if b == 0x08 {
            try buf.Push(b'\\')
            try buf.Push(b'b')
        } else if b == 0x0C {
            try buf.Push(b'\\')
            try buf.Push(b'f')
        } else if b == b'\n' {
            try buf.Push(b'\\')
            try buf.Push(b'n')
        } else if b == b'\r' {
            try buf.Push(b'\\')
            try buf.Push(b'r')
        } else if b == b'\t' {
            try buf.Push(b'\\')
            try buf.Push(b't')
        } else if b < 0x20 {
            try buf.Push(b'\\')
            try buf.Push(b'u')
            try buf.Push(b'0')
            try buf.Push(b'0')
            try buf.Push(hex[Cast[int](b >> 4)])
            try buf.Push(hex[Cast[int](b & 0x0F)])
        } else {
            try buf.Push(b)
        }
    }
    try buf.Push(b'"')
}

AppendRawStr(buf: mut List[u8], s: str): OutOfMemory!void {
    for b in s.AsBytes() {
        try buf.Push(b)
    }
}

/// Builds the RFC 8259 JSON discovery payload for `/json` and `/json/list` with properly escaped paths.
BuildInspectListJson(a: &Arena, script_name: str, host: str, port: int): OutOfMemory!str from a {
    var buf := List[u8].New(a)
    try AppendRawStr(mut buf, "[{\"description\":\"Octavian JS/TS instance\",\"id\":\"octavian-1\",\"title\":")
    try AppendJsonEscapedStr(mut buf, script_name)
    try AppendRawStr(mut buf, ",\"type\":\"node\",\"url\":")
    try AppendJsonEscapedStr(mut buf, script_name)
    try AppendRawStr(mut buf, ",\"webSocketDebuggerUrl\":")
    ws_url := try a.Fmt("ws://{h}:{p}/octavian-1", (h: host, p: port))
    try AppendJsonEscapedStr(mut buf, ws_url)
    try AppendRawStr(mut buf, "}]")
    s := str.From(buf.Items()) else { "[]" }
    return try a.Dup(s)
}

HandleInspectHttp(
    c: &InspectApp,
    a: &Arena,
    io: Io,
    req: &http.Request,
    res: mut http.Response,
    link: &http.Link,
): http.Error!void {
    if req.path == "/json/version" {
        body := a.Fmt("{{\"Browser\":\"Octavian/{v}\",\"Protocol-Version\":\"1.3\"}}", (v: octavian.Version)) else {
            fail http.Status(code: 500)
        }
        try WriteJsonReply(res, body)
        return
    }
    if req.path == "/json" || req.path == "/json/list" {
        body := BuildInspectListJson(a, c.script_name, c.host, c.port) else {
            fail http.Status(code: 500)
        }
        try WriteJsonReply(res, body)
        return
    }
    if req.path == "/octavian-1" || req.path == "/" {
        // acq_rel; pairs with concurrent HandleInspectHttp upgrade attempts to admit one DevTools client
        if c.claimed.Swap(1, atomic.AcqRel) != 0 {
            res.Status(409)
            try res.Body("Inspector session already attached".AsBytes())
            return
        }
        taken := link.Takeover() else {
            // release; pairs with the acq_rel Swap above so a failed takeover never locks out DevTools
            c.claimed.Store(0, atomic.Release)
            fail http.Status(code: 400)
        }
        ws := websocket.Accept(c.heap, io, req, taken, NoWsProtocols, InspectOrigin) else {
            taken.Abandon()
            // release; pairs with the acq_rel Swap above so a non-WebSocket request never locks out DevTools
            c.claimed.Store(0, atomic.Release)
            fail http.Status(code: 400)
        }
        out := ScriptOutput(arena: a, io: io, sys: none, events: some(c.events))
        status := RunEntry(&out, c.heap, c.run, c.script_name, c.script_src, c.cluster, c.opts, c.gc_count, some(&ws))
        ws.Close(io, 1000, "done") else {
            ws.Abandon()
        }
        event := OutputEvent(bytes: [0; OutputChunkBytes], len: 0, error_stream: false, finished: true, status: status)
        _ = c.events.Send(io, event) else {}
        return
    }
    res.Status(404)
    try res.Body("Not found".AsBytes())
}

ServeInspectTask(io: Io, h: &Heap, l: &net.Listener, app: &InspectApp) {
    o := http.DefaultServerOptions
    _ = http.ServeOn(h, io, l, &o, app, HandleInspectHttp) else {}
}

/// Starts the HTTP + WebSocket CDP inspector server, sends the bound port on `bound_port` (if given),
/// runs one attached DevTools debugging session to completion, and returns the script's `ExitStatus`.
RunInspectServer(
    sys: &System, run: &RunArgs, script_name: str, script_src: str,
    cluster: octavian.ClusterOptions, opts: octavian.Options, gc_count: bool, bound_port: ?&Chan[int],
): ExitStatus {
    host := run.inspect_host
    port := run.inspect_port
    addr := sys.arena.Fmt("{h}:{p}", (h: host, p: port)) else {
        return ExitStatus.Usage
    }
    l := net.Listen(sys.io, addr) else {
        sys.PrintErr("octavian: inspector failed to listen on {a}\n", (a: addr)) else {}
        return ExitStatus.Usage
    }
    defer l.Close()
    actual_port := l.Port()
    if bp := bound_port {
        _ = bp.Send(sys.io, actual_port) else {}
    } else {
        sys.PrintErr(
            "Debugger listening on ws://{h}:{p}/octavian-1\n",
            (h: host, p: actual_port),
        ) else {}
    }
    var err := sys.Stderr()
    err.Flush() else {}
    var events := Chan[OutputEvent].New(sys.heap.Alloc(), 1) else {
        return ExitStatus.Usage
    }
    app := InspectApp(
        heap: sys.heap,
        host: host,
        port: actual_port,
        script_name: script_name,
        script_src: script_src,
        run: run,
        cluster: cluster,
        opts: opts,
        gc_count: gc_count,
        claimed: atomic.Atomic[u32].New(0),
        events: &events,
    )
    var status := ExitStatus.Usage
    scope sc := sys.io.Scope() {
        sc.go ServeInspectTask(sys.io, sys.heap, &l, &app)
        status = ReceiveOutput(sys, &events)
        sc.Cancel()
    }
    events.Close()
    events.FreeEmpty(sys.heap.Alloc())
    return status
}
