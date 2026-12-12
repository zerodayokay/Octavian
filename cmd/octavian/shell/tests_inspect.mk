// Why: End-to-end tests for `--inspect` and `--inspect-brk` CLI parsing, HTTP `/json` discovery responses, and live WebSocket CDP breakpoint stepping.
// What: Two `test` blocks covering inspect flag parsing and a live loopback HTTP + `std.websocket` CDP debug session.
// How: Starts `RunInspectServer` on an ephemeral loopback port, queries `/json/version` and `/json/list`, verifies non-WebSocket HTTP requests return 400 without locking out DevTools, and steps over a breakpoint over WebSocket.

import octavian
import std.atomic
import std.http
import std.json
import std.url
import std.websocket

test "O13 shell CLI parses --inspect and --inspect-brk flags cleanly" (sys: &System) {
    _ = sys
    cfg := ShippingConfig()
    a1 := ["--inspect", "app.js"]
    p1 := ParseArgs(a1[..], &cfg) else {
        Assert(false)
        return
    }
    Assert(p1.run.inspect && !p1.run.inspect_brk)
    Assert(p1.run.inspect_host == "127.0.0.1" && p1.run.inspect_port == 9229)

    a2 := ["--inspect=0.0.0.0:9235", "app.js"]
    p2 := ParseArgs(a2[..], &cfg) else {
        Assert(false)
        return
    }
    Assert(p2.run.inspect && p2.run.inspect_host == "0.0.0.0" && p2.run.inspect_port == 9235)

    a3 := ["--inspect-brk=9240", "-e", "1+2"]
    p3 := ParseArgs(a3[..], &cfg) else {
        Assert(false)
        return
    }
    Assert(p3.run.inspect_brk && p3.run.inspect_host == "127.0.0.1" && p3.run.inspect_port == 9240)

    bad := ["--inspect=99999", "app.js"]
    var bad_failed := false
    _ = ParseArgs(bad[..], &cfg) else {
        bad_failed = true
        ParsedArgs(
            show_version: false,
            show_help: false,
            config_name: "",
            dispatch: DispatchShape.Default,
            ic_interpret: false,
            fallback_only: false,
            has_loop_guard_fail: false,
            loop_guard_fail: 0,
            crash_record: "",
            crash_test: CrashTestMode.None,
            stress: 0,
            gc_count: false,
            run: NoRunArgs,
        )
    }
    Assert(bad_failed)
}

StrContains(hay: str, needle: str): bool {
    hb := hay.AsBytes()
    nb := needle.AsBytes()
    if nb.Len() == 0 {
        return true
    }
    if nb.Len() > hb.Len() {
        return false
    }
    for i in 0..hb.Len() - nb.Len() + 1 {
        var ok := true
        for j in 0..nb.Len() {
            if hb[i + j] != nb[j] {
                ok = false
                break
            }
        }
        if ok {
            return true
        }
    }
    return false
}

WsReadUntilContains(ws: &websocket.Conn, a: &Arena, io: Io, needle: str): ?str from a {
    for _ in 0..16 {
        msg := ws.Recv(a, io) else { return none }
        if msg.kind == websocket.Kind.Text {
            text := str.From(msg.data) else { continue }
            if StrContains(text, needle) {
                return some(text)
            }
        }
    }
    return none
}

view struct LiveInspectClientResult {
    ok: atomic.Atomic[u32]
}

const NoHttpHeaders: []http.Header = []
const NoHttpBody: []u8 = []

RunLiveInspectClient(io: Io, h: &Heap, bound_port: &Chan[int], res: &LiveInspectClientResult) {
    port := bound_port.Recv(io) else { return }
    if port <= 0 {
        return
    }
    var a := Arena.New(h) else { return }
    defer a.Free()

    // 1. HTTP GET /json/version
    ver_url := a.Fmt("http://127.0.0.1:{p}/json/version", (p: port)) else { return }
    ver_rep := http.Fetch(&a, io, "GET", ver_url, NoHttpHeaders, NoHttpBody, 65536) else { return }
    if ver_rep.status != 200 {
        return
    }
    ver_body := str.From(ver_rep.body) else { return }
    expected := a.Fmt("Octavian/{v}", (v: octavian.Version)) else { return }
    if !StrContains(ver_body, expected) {
        return
    }

    // 2. HTTP GET /json/list (verify Windows backslash path is valid RFC 8259 JSON)
    list_url := a.Fmt("http://127.0.0.1:{p}/json/list", (p: port)) else { return }
    list_rep := http.Fetch(&a, io, "GET", list_url, NoHttpHeaders, NoHttpBody, 65536) else { return }
    if list_rep.status != 200 {
        return
    }
    list_body := str.From(list_rep.body) else { return }
    list_doc := json.ParseDom(&a, list_body) else { return }
    _ = list_doc
    if !StrContains(list_body, "/octavian-1") || !StrContains(list_body, "C:\\\\Users\\\\dev\\\\ws_app.js") {
        return
    }

    // 2.5. Plain non-WebSocket HTTP GET to `/` and `/octavian-1` must return 400 and not lock out WebSocket.
    bad_root := a.Fmt("http://127.0.0.1:{p}/", (p: port)) else { return }
    bad_r1 := http.Fetch(&a, io, "GET", bad_root, NoHttpHeaders, NoHttpBody, 65536) else { return }
    if bad_r1.status != 400 {
        return
    }
    bad_ws := a.Fmt("http://127.0.0.1:{p}/octavian-1", (p: port)) else { return }
    bad_r2 := http.Fetch(&a, io, "GET", bad_ws, NoHttpHeaders, NoHttpBody, 65536) else { return }
    if bad_r2.status != 400 {
        return
    }

    // 3. WebSocket connect -> CDP Debugger.enable -> setBreakpointByUrl -> Debugger.resume (to breakpoint)
    //    -> Debugger.paused -> evaluateOnCallFrame -> stepOver -> evaluateOnCallFrame -> resume!
    ws_url_s := a.Fmt("ws://127.0.0.1:{p}/octavian-1", (p: port)) else { return }
    ws_url := url.Parse(&a, ws_url_s, none) else { return }
    ws_opts := websocket.DefaultOptions
    ws := websocket.Dial(h, &a, io, &ws_url, &ws_opts) else { return }
    defer {
        ws.Close(io, 1000, "client done") else {
            ws.Abandon()
        }
    }

    ws.Send(io, websocket.Kind.Text, "{\"id\":1,\"method\":\"Debugger.enable\"}".AsBytes()) else { return }
    _ = WsReadUntilContains(&ws, &a, io, "\"Debugger.scriptParsed\"") else { return }

    // Set breakpoint on 0-based line 2 (= source line 3: `globalThis.wsVal = globalThis.wsVal + 10;`).
    ws.Send(
        io,
        websocket.Kind.Text,
        "{\"id\":2,\"method\":\"Debugger.setBreakpointByUrl\",\"params\":{\"url\":\"C:\\\\Users\\\\dev\\\\ws_app.js\",\"lineNumber\":2,\"columnNumber\":0}}".AsBytes(),
    ) else { return }
    _ = WsReadUntilContains(&ws, &a, io, "\"breakpointId\":\"bp-1\"") else { return }

    // Clear initial entry break and run straight to our breakpoint on line 3!
    ws.Send(io, websocket.Kind.Text, "{\"id\":3,\"method\":\"Debugger.resume\"}".AsBytes()) else { return }
    paused := WsReadUntilContains(&ws, &a, io, "\"Debugger.paused\"") else { return }
    if !StrContains(paused, "\"reason\":\"breakpoint\"") {
        return
    }

    // Evaluate `globalThis.wsVal` while paused BEFORE line 3 executes -> expect 5.
    ws.Send(
        io,
        websocket.Kind.Text,
        "{\"id\":4,\"method\":\"Debugger.evaluateOnCallFrame\",\"params\":{\"callFrameId\":\"0\",\"expression\":\"globalThis.wsVal\"}}".AsBytes(),
    ) else { return }
    ev1 := WsReadUntilContains(&ws, &a, io, "\"id\":4,") else { return }
    if !StrContains(ev1, "\"value\":5") {
        return
    }

    // StepOver line 3 (`wsVal = wsVal + 10`), wait for next pause, evaluate again -> expect 15!
    ws.Send(io, websocket.Kind.Text, "{\"id\":5,\"method\":\"Debugger.stepOver\"}".AsBytes()) else { return }
    _ = WsReadUntilContains(&ws, &a, io, "\"Debugger.paused\"") else { return }

    ws.Send(
        io,
        websocket.Kind.Text,
        "{\"id\":6,\"method\":\"Debugger.evaluateOnCallFrame\",\"params\":{\"callFrameId\":\"0\",\"expression\":\"globalThis.wsVal\"}}".AsBytes(),
    ) else { return }
    ev2 := WsReadUntilContains(&ws, &a, io, "\"id\":6,") else { return }
    if !StrContains(ev2, "\"value\":15") {
        return
    }

    // Verify response JSON parses cleanly via std.json.ParseDom.
    _ = json.ParseDom(&a, ev2) else { return }

    // Resume to completion.
    ws.Send(io, websocket.Kind.Text, "{\"id\":7,\"method\":\"Debugger.resume\"}".AsBytes()) else { return }
    _ = WsReadUntilContains(&ws, &a, io, "\"Debugger.resumed\"") else { return }

    res.ok.Store(1, atomic.Release)
}

test "O13 Pillar 4C: live loopback --inspect-brk HTTP discovery + std.websocket CDP breakpoint roundtrip" (sys: &System) {
    var bound_port := Chan[int].New(sys.heap.Alloc(), 1) else {
        Assert(false)
        return
    }
    client_res := LiveInspectClientResult(ok: atomic.Atomic[u32].New(0))

    script_src := "globalThis.wsVal = 5;\nfunction work() {\n  globalThis.wsVal = globalThis.wsVal + 10;\n  globalThis.wsVal = globalThis.wsVal * 2;\n}\nwork();\n"

    var run := NoRunArgs
    run.inspect_port = 0
    run.inspect_brk = true
    run.seed = some(42)
    var exit_st := ExitStatus.Usage
    scope sc := sys.io.Scope() {
        sc.go RunLiveInspectClient(sys.io, sys.heap, &bound_port, &client_res)
        exit_st = RunInspectServer(
            sys,
            &run,
            "C:\\Users\\dev\\ws_app.js",
            script_src,
            octavian.ClusterOptions.Default(),
            octavian.Options.Default(),
            false,
            some(&bound_port),
        )
    }
    bound_port.Close()
    bound_port.FreeEmpty(sys.heap.Alloc())
    Assert(exit_st == ExitStatus.Ok)
    Assert(client_res.ok.Load(atomic.Acquire) == 1)
}

test "inspector limits browser origins to DevTools and allows native clients" {
    Assert(InspectOrigin(""))
    Assert(InspectOrigin("devtools://devtools"))
    Assert(InspectOrigin("chrome-devtools://devtools"))
    Assert(!InspectOrigin("null"))
    Assert(!InspectOrigin("https://example.test"))
    Assert(!InspectOrigin("http://127.0.0.1"))
}
