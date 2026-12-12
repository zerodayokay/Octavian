// Why: Implements the `--inspect` and `--inspect-brk` HTTP discovery endpoints and WebSocket Chrome DevTools Protocol server for live script debugging.
// What: `RunInspectServer`, `RunInspectMode`, and internal `ParseInspectEndpoint`, JSON discovery, and WebSocket CDP session helpers.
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
        if bs[i] == 58 {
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
    pause_on_entry: bool
    lockdown: bool
    proposals: u32
    experimental_structs: bool
    spectre_index_mask: bool
    nursery_blocks: u32
    has_seed: bool
    seed: u64
    claimed: atomic.Atomic[u32]
    done: &Chan[u32]
}

const NoWsProtocols: []str = []

AllowAnyInspectOrigin(origin: str): bool {
    _ = origin
    return true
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

/// Context passed into `octavian.Run` for one attached WebSocket inspector session.
view struct WsInspectCtx {
    app: &InspectApp
    a: &Arena
    io: Io
    ws: &websocket.Conn
    status: atomic.Atomic[u32]
}

InspectRunBody(e: mut octavian.Engine, sc: &Scope, ctx: &WsInspectCtx into sc) {
    _ = sc
    var cl_opts := octavian.ClusterOptions.Default()
    cl_opts.shared_memory = true
    cl_opts.lockdown = ctx.app.lockdown
    cl_opts.proposals = ctx.app.proposals
    cl_opts.experimental_structs = ctx.app.experimental_structs
    cl_opts.spectre_index_mask = ctx.app.spectre_index_mask
    var cl := e.NewCluster(ctx.a, cl_opts) else {
        // relaxed; pairs with single-threaded read after octavian.Run returns in HandleInspectHttp
        ctx.status.Store(StatusIndex(ExitStatus.Usage), atomic.Relaxed)
        return
    }
    seed: ?u64 = if ctx.app.has_seed { some(ctx.app.seed) } else { none }
    var c := ctx
    _ = cl.Enter(&*e, ctx.a, seed, mut c, InspectRunInside) else {
        // relaxed; pairs with single-threaded read after octavian.Run returns in HandleInspectHttp
        ctx.status.Store(StatusIndex(ExitStatus.Usage), atomic.Relaxed)
    }
    cl.Close(e)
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

InspectRunInside(w: mut octavian.Inside, ctx_ref: mut &WsInspectCtx) {
    ctx := *ctx_ref
    var sess := inspector.CdpSession.New(ctx.a, 1)
    sess.dbg.SetPauseOnEntry(ctx.app.pause_on_entry)
    var ws_sink := WsCdpSink(ws: ctx.ws, io: ctx.io)
    var ws_drv := WsPauseDriver(ws: ctx.ws, io: ctx.io)

    rec := sess.CompileScript(w, ctx.app.script_name, ctx.app.script_src, mut ws_sink) else err {
        f := octavian.FailureOf(err)
        st := if f == octavian.Failure.ThrewParse { ExitStatus.Syntax } else { ExitStatus.Uncaught }
        // relaxed; pairs with single-threaded read after octavian.Run returns in HandleInspectHttp
        ctx.status.Store(StatusIndex(st), atomic.Relaxed)
        return
    }

    // Under `--inspect-brk`, process initial DevTools handshake frames (`Debugger.enable`,
    // `Debugger.setBreakpointByUrl`, etc.) until `Runtime.runIfWaitingForDebugger` or `Debugger.resume`.
    if ctx.app.pause_on_entry {
        for {
            var ma := ctx.a.Sub() else { break }
            msg := ctx.ws.Recv(&ma, ctx.io) else {
                ma.Free()
                break
            }
            if msg.kind != websocket.Kind.Text {
                ma.Free()
                continue
            }
            text := str.From(msg.data) else {
                ma.Free()
                continue
            }
            sess.HandleMessage(w, text, mut ws_sink)
            hs := IsHandshakeStartMethod(&ma, text)
            ma.Free()
            if hs.start {
                if hs.clear_brk {
                    sess.dbg.SetPauseOnEntry(false)
                }
                break
            }
        }
    }

    var exit_st := ExitStatus.Ok
    _ = sess.RunCompiledScript(w, &rec, mut ws_sink, mut ws_drv) else err {
        f := octavian.FailureOf(err)
        exit_st = match f {
            .ThrewParse { ExitStatus.Syntax }
            .Terminated { ExitStatus.Timeout }
            _ { ExitStatus.Uncaught }
        }
    }
    if exit_st == ExitStatus.Ok {
        w.MicrotaskCheckpoint() else err {
            f := octavian.FailureOf(err)
            exit_st = match f {
                .Terminated { ExitStatus.Timeout }
                _ { ExitStatus.Uncaught }
            }
        }
    }
    sess.ReleaseAllRemoteObjects(w.EnvMut())
    // relaxed; pairs with single-threaded read after octavian.Run returns in HandleInspectHttp
    ctx.status.Store(StatusIndex(exit_st), atomic.Relaxed)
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
        try WriteJsonReply(
            res,
            "{\"Browser\":\"Octavian/0.9.0\",\"Protocol-Version\":\"1.3\"}",
        )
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
        ws := websocket.Accept(c.heap, io, req, taken, NoWsProtocols, AllowAnyInspectOrigin) else {
            taken.Abandon()
            // release; pairs with the acq_rel Swap above so a non-WebSocket request never locks out DevTools
            c.claimed.Store(0, atomic.Release)
            fail http.Status(code: 400)
        }
        var opts := octavian.Options.Default()
        opts.nursery_blocks = c.nursery_blocks
        ctx := WsInspectCtx(
            app: c,
            a: a,
            io: io,
            ws: &ws,
            status: atomic.Atomic[u32].New(StatusIndex(ExitStatus.Ok)),
        )
        octavian.Run[&WsInspectCtx](a, io, opts, &ctx, InspectRunBody) else {
            // relaxed; pairs with the load immediately below on the same goroutine
            ctx.status.Store(StatusIndex(ExitStatus.Usage), atomic.Relaxed)
        }
        // relaxed; pairs with the stores in InspectRunBody/InspectRunInside before octavian.Run returns
        code := ctx.status.Load(atomic.Relaxed)
        ws.Close(io, 1000, "done") else {
            ws.Abandon()
        }
        _ = c.done.Send(io, code) else {}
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
export RunInspectServer(
    sys: &System,
    host: str,
    port: u16,
    script_name: str,
    script_src: str,
    pause_on_entry: bool,
    cluster: octavian.ClusterOptions,
    opts: octavian.Options,
    seed: ?u64,
    bound_port: ?&Chan[int],
): ExitStatus {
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
    var done := Chan[u32].New(sys.heap.Alloc(), 1) else {
        return ExitStatus.Usage
    }
    has_seed := seed.IsSome()
    seed_val := seed else { u64(0) }
    app := InspectApp(
        heap: sys.heap,
        host: host,
        port: actual_port,
        script_name: script_name,
        script_src: script_src,
        pause_on_entry: pause_on_entry,
        lockdown: cluster.lockdown,
        proposals: cluster.proposals,
        experimental_structs: cluster.experimental_structs,
        spectre_index_mask: cluster.spectre_index_mask,
        nursery_blocks: opts.nursery_blocks,
        has_seed: has_seed,
        seed: seed_val,
        claimed: atomic.Atomic[u32].New(0),
        done: &done,
    )
    var code: u32 = StatusIndex(ExitStatus.Ok)
    scope sc := sys.io.Scope() {
        sc.go ServeInspectTask(sys.io, sys.heap, &l, &app)
        code = done.Recv(sys.io) else { StatusIndex(ExitStatus.Ok) }
        sc.Cancel()
    }
    done.Close()
    done.FreeEmpty(sys.heap.Alloc())
    return StatusOf(code)
}

/// Entry point invoked by `RunMode` when `--inspect` or `--inspect-brk` is passed on the CLI.
export RunInspectMode(
    sys: &System,
    run: &RunArgs,
    cluster: octavian.ClusterOptions,
    opts: octavian.Options,
    name: str,
    src: str,
): ExitStatus {
    return RunInspectServer(
        sys,
        run.inspect_host,
        run.inspect_port,
        name,
        src,
        run.inspect_brk,
        cluster,
        opts,
        run.seed,
        none,
    )
}
