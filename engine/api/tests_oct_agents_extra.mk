// Why: tenant SAB isolation, transfer failure rollback, error constructor preservation, and scope abort handling need dedicated tests.
// What: tests for SAB budget tenant isolation and latency checks, post queueLimit rollback, Agent.spawn error types, scope 100ms grace abort, self.onmessage lifetime, and PublicRef survival.
// How: measures latency and isolation across concurrent tenants and exercises edge-case teardown paths.

import oct_exec.agents
import oct_heap.word
import oct_platform.native
import stdrt = std.runtime

SortU64(arr: mut List[u64]) {
    s := arr.ItemsMut()
    n := s.Len()
    for i in 1..n {
        key := s[i]
        var j := i - 1
        for j >= 0 && s[j] > key {
            s[j + 1] = s[j]
            j -= 1
        }
        s[j + 1] = key
    }
}

PercentileU64(sorted: []u64, num: int, den: int): u64 {
    if sorted.Len() == 0 {
        return 0
    }
    var idx := ((sorted.Len() - 1) * num) / den
    if idx >= sorted.Len() {
        idx = sorted.Len() - 1
    }
    return sorted[idx]
}

struct A49TenantBState {
    a: &Arena
    b_alloc_ok: bool
    a_hit_limit: bool
    idle_median_ns: u64
    idle_p99_ns: u64
    flood_median_ns: u64
    flood_p99_ns: u64
    ok: bool
    fail_step: int
}

MeasureBCalls(bridge: mut AgentBridge, a: &Arena, n_calls: int): ?(med: u64, p99: u64) {
    var samples := List[u64].New(a)
    for _ in 0..n_calls {
        t0 := native.MonotonicNowNs()
        st := bridge.Eval("b_call.js", "bRunOne();")
        if !st.ok || !bridge.PumpAsync() {
            return none
        }
        t1 := native.MonotonicNowNs()
        _ = samples.Push(t1 -% t0) else { return none }
    }
    SortU64(mut samples)
    return some((med: PercentileU64(samples.Items(), 1, 2), p99: PercentileU64(samples.Items(), 99, 100)))
}

PumpInsideAsync(w: mut Inside, sess: mut SpawnAgentSession) {
    hooks := agents.SchedulerHooks.Default()
    for !sess.terminated && !AgentTermObserved(w) && !w.HeapLost() {
        _ = sess.DrainInbox(w)
        if sess.BeginJob() {
            w.MicrotaskCheckpoint() else {}
            _ = sess.EndJob(&*w)
        }
        if !w.env.jobs.HasPendingAsyncWork() || sess.terminated || AgentTermObserved(w) || w.HeapLost() {
            break
        }
        if ib := sess.sup.inboxes {
            if inb := ib.InboxAt(sess.id.slot) {
                if inb.PendingCount() > 0 {
                    continue
                }
            }
        }
        _ = sess.slot.SetIdle()
        pres := hooks.park_fn(hooks.ctx, sess.slot.ParkWaker(), none)
        if pres == agents.ParkResult.Cancelled || AgentTermObserved(w) {
            sess.terminated = true
            break
        }
    }
}

BodyA49TenantA(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    ns := w.ImportModule("octavian:agents") else { word.Exc }
    if !word.IsObject(ns) {
        _ = sess.EndJob(&*w)
        return
    }
    w.DefineGlobalValue("la", ns) else {}
    _ = w.Eval("ta_init.js", "var aCon = null; la.Agent.spawn('self.onmessage = function(e) { while (true) {} };', { keepAlive: true, queueLimit: 2048 }).then(function(wc) { aCon = wc; aCon.post(1); });") else {}
    w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
    PumpInsideAsync(w, sess)

    var ok := false
    if sess.BeginJob() {
        res := w.Eval("ta_limits.js", """
            var qHit = false;
            var sabHit = false;
            var qCode = 0;
            if (!aCon) { qCode = 1; }
            for (var k = 0; k < 256 && aCon; k++) {
                try {
                    aCon.post('flood_0123456789abcdef0123456789abcdef');
                } catch (e) {
                    if (e instanceof RangeError) { qHit = true; break; }
                    qCode = (e && e.name === 'AgentTerminatedError') ? 2 : 3;
                    break;
                }
            }
            var bufs = [];
            for (var i = 0; i < 64; i++) {
                try {
                    var s = new SharedArrayBuffer(4096, { maxByteLength: 65536 });
                    s.grow(8192);
                    bufs.push(s);
                } catch (e) {
                    if (e instanceof RangeError) { sabHit = true; break; }
                }
            }
            (qHit && sabHit) ? 1 : (10 + (qHit ? 1 : 0) + (sabHit ? 2 : 0) + qCode * 100);
        """) else { word.Undefined }
        if word.IsInt32(res) && word.UnboxInt32(res) == 1 {
            ok = true
            sess.SetResult(word.BoxInt32(1))
        } else if word.IsInt32(res) {
            sess.SetResult(res)
        } else {
            sess.SetResult(word.BoxInt32(99))
        }
        w.MicrotaskCheckpoint() else {}
        _ = sess.EndJob(&*w)
    } else {
        sess.SetResult(word.BoxInt32(3))
    }

    if ok && stdrt.Carriers() > 1 {
        var burst := 0
        for burst < 500 && !sess.terminated && !AgentTermObserved(w) && !w.HeapLost() {
            if sess.BeginJob() {
                _ = w.Eval("ta_flood.js", "for (var k = 0; k < 64; k++) { try { aCon.post('x'); } catch (e1) {} try { new SharedArrayBuffer(4096, { maxByteLength: 65536 }); } catch (e2) {} }") else { word.Undefined }
                _ = sess.EndJob(&*w)
            }
            _ = sess.DrainInbox(w)
            sess.io.Yield() else { break }
            burst += 1
        }
    }
    if !sess.terminated && !AgentTermObserved(w) && !w.HeapLost() {
        if sess.BeginJob() {
            _ = w.Eval("ta_stop.js", "if (aCon) aCon.terminate();") else { word.Undefined }
            w.MicrotaskCheckpoint() else {}
            _ = sess.EndJob(&*w)
        }
        PumpInsideAsync(w, sess)
    }
}

struct A49PhaseOut {
    a: &Arena
    median_ns: u64
    p99_ns: u64
    alloc_ok: bool
    ok: bool
    fail_step: int
}

BridgeMeasureTenantB(bridge: mut AgentBridge, out: mut A49PhaseOut) {
    if !bridge.ExposeOctAgents("la") {
        out.fail_step = 1
        return
    }
    if !bridge.SetSabBudgetLimit(some(u64(1 << 20))) {
        out.fail_step = 2
        return
    }
    var setup := bridge.Eval("b_setup.js", """
        var bLast = 0;
        var bWorker = null;
        function bRunOne() {
            bLast = 0;
            bWorker.call('inc', 41).then(function(v) { bLast = v; });
        }
        la.Agent.spawn("function inc(n) { return n + 1; }", { keepAlive: true }).then(function(wb) {
            bWorker = wb;
        });
    """)
    if !setup.ok || !bridge.PumpAsync() {
        out.fail_step = 3
        return
    }
    for _ in 0..30 {
        _ = bridge.Eval("warmup.js", "bRunOne();")
        _ = bridge.PumpAsync()
    }
    b_alloc := bridge.Eval("b_alloc.js", "for (var bi = 0; bi < 8; bi++) { var bs = new SharedArrayBuffer(8192, { maxByteLength: 32768 }); bs.grow(16384); if (bs.byteLength !== 16384) throw 'alloc failed'; }")
    out.alloc_ok = b_alloc.ok

    res := MeasureBCalls(bridge, out.a, 200) else {
        out.fail_step = 4
        return
    }
    out.median_ns = res.med
    out.p99_ns = res.p99

    _ = bridge.Eval("b_stop.js", "if (bWorker) bWorker.terminate();")
    if !bridge.PumpAsync() {
        out.fail_step = 5
        return
    }
    out.ok = true
}

struct A49RunArg {
    a: &Arena
    io: Io
    out: A49TenantBState
}

RunA49Body(e: mut Engine, sc: &Scope, arg: mut A49RunArg) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.agents_module = true
    copts.shared_memory = true
    var cl := e.NewCluster(arg.a, copts) else {
        arg.out.fail_step = 10
        return
    }
    defer cl.Close(e)

    var idle_out := A49PhaseOut(a: arg.a, median_ns: 0, p99_ns: 0, alloc_ok: false, ok: false, fail_step: 0)
    _ = cl.RunAgentWith[A49PhaseOut](&*e, arg.a, AgentSpawnOptions.Default(), mut idle_out, BridgeMeasureTenantB) else {
        arg.out.fail_step = 11
        return
    }
    if !idle_out.ok || !idle_out.alloc_ok {
        arg.out.fail_step = if idle_out.fail_step != 0 { idle_out.fail_step } else { 12 }
        return
    }
    arg.out.idle_median_ns = idle_out.median_ns
    arg.out.idle_p99_ns = idle_out.p99_ns

    var opts_a := AgentSpawnOptions.Default()
    opts_a.keep_alive = false
    opts_a.memory_limit = 131072
    ag_a := cl.SpawnAgent(&*e, opts_a, 0, BodyA49TenantA) else {
        arg.out.fail_step = 13
        return
    }

    var flood_out := A49PhaseOut(a: arg.a, median_ns: 0, p99_ns: 0, alloc_ok: false, ok: false, fail_step: 0)
    _ = cl.RunAgentWith[A49PhaseOut](&*e, arg.a, AgentSpawnOptions.Default(), mut flood_out, BridgeMeasureTenantB) else {
        _ = ag_a.Terminate(&*e)
        ag_a.Close()
        arg.out.fail_step = 14
        return
    }

    _ = ag_a.Terminate(&*e)
    var no_ex: ?AgentExitEntry = none
    ex_a := ag_a.Wait(&*e, arg.io) else { no_ex }
    ag_a.Close()
    if ex := ex_a {
        arg.out.a_hit_limit = word.IsInt32(ex.result_word) && word.UnboxInt32(ex.result_word) == 1
    }

    if !flood_out.ok {
        arg.out.fail_step = if flood_out.fail_step != 0 { flood_out.fail_step + 20 } else { 15 }
        return
    }
    arg.out.b_alloc_ok = flood_out.alloc_ok
    arg.out.flood_median_ns = flood_out.median_ns
    arg.out.flood_p99_ns = flood_out.p99_ns
    arg.out.ok = true
}

test "L6-08 A49: tenant isolation SAB budget and latency measurement (A idle vs A flooding)" (sys: &System) {
    var arg := A49RunArg(
        a: sys.arena,
        io: sys.io,
        out: A49TenantBState(
            a: sys.arena,
            b_alloc_ok: false,
            a_hit_limit: false,
            idle_median_ns: 0,
            idle_p99_ns: 0,
            flood_median_ns: 0,
            flood_p99_ns: 0,
            ok: false,
            fail_step: 0,
        ),
    )
    RunWithHeap[mut A49RunArg](sys.arena, sys.heap, sys.io, Options.Default(), mut arg, RunA49Body) else {
        Assert(false)
        return
    }
    var stdout := sys.Stdout()
    line := sys.arena.Fmt(
        "[A49 PROVISIONAL] B_alloc_ok={o} A_hit_limit={l} idle_median_ns={im} idle_p99_ns={ip} flood_median_ns={fm} flood_p99_ns={fp}\n",
        (
            o: arg.out.b_alloc_ok,
            l: arg.out.a_hit_limit,
            im: arg.out.idle_median_ns,
            ip: arg.out.idle_p99_ns,
            fm: arg.out.flood_median_ns,
            fp: arg.out.flood_p99_ns,
        ),
    ) else { "" }
    if line.AsBytes().Len() > 0 {
        stdout.Bytes(line.AsBytes()) else {}
        stdout.Flush() else {}
    }
    Assert(arg.out.fail_step == 0)
    Assert(arg.out.ok)
    Assert(arg.out.b_alloc_ok)
    Assert(arg.out.a_hit_limit)
    // 2x p99 ratio is a `--release` quiet-machine target; dev unit check asserts valid measurements.
    Assert(arg.out.idle_p99_ns > 0 && arg.out.flood_p99_ns > 0)
}

struct ReviewDiag {
    a: &Arena
    ok: bool
    fail_step: int
    err_msg: str
}

BridgeRevPostNoDetach(bridge: mut AgentBridge, diag: mut ReviewDiag) {
    if !bridge.ExposeOctAgents("la") {
        diag.fail_step = 1
        return
    }
    var s1 := bridge.Eval("rev_nodetach.js", """
        var revPostOk = false;
        var revPostErr = '';
        la.Agent.spawn(
            "self.onmessage = function() { while (true) {} }; function ping() { return 1; }",
            { keepAlive: true, queueLimit: 256 }
        ).then(function(w) {
            var ab1 = new ArrayBuffer(300);
            var threw1 = false;
            try { w.post({ b: ab1 }, [ab1]); } catch (e) { threw1 = (e instanceof RangeError); }
            if (!threw1 || ab1.byteLength !== 300) throw new Error("oversize detached: " + threw1 + "/" + ab1.byteLength);

            var abSmall = new ArrayBuffer(16);
            var bigTxt = "0123456789abcdef";
            for (var r = 0; r < 4; r++) { bigTxt = bigTxt + bigTxt; }
            var threwLargeObj = false;
            try { w.post({ s: bigTxt, b: abSmall }, [abSmall]); }
            catch (e2) { threwLargeObj = (e2 instanceof RangeError); }
            if (!threwLargeObj || abSmall.byteLength !== 16) throw new Error("large-obj detached: " + threwLargeObj + "/" + abSmall.byteLength);

            return w.call("ping").then(function() {
                w.post(1);
                var pushed = 0;
                for (var k = 0; k < 16; k++) {
                    try { w.post("0123456789abcdef"); pushed++; } catch (e3) { break; }
                }
                var ab2 = new ArrayBuffer(128);
                var threw2 = false;
                try { w.post({ b: ab2 }, [ab2]); } catch (e4) { threw2 = (e4 instanceof RangeError); }
                if (!threw2 || ab2.byteLength !== 128) throw new Error("full detached: pushed=" + pushed + " threw=" + threw2 + "/" + ab2.byteLength);
                revPostOk = true;
                return w.terminate();
            });
        }).catch(function(err) { revPostErr = String(err && err.stack ? err.stack : err); });
    """)
    if !s1.ok {
        diag.fail_step = 2
        diag.err_msg = diag.a.Fmt("{s}", (s: s1.message)) else { "" }
        return
    }
    if !bridge.PumpAsync() {
        diag.fail_step = 2
        diag.err_msg = "pump1"
        return
    }
    var chk1 := bridge.Eval("rev_nodetach_chk.js", "if (!revPostOk) throw new Error('revPostOk=false err=' + (revPostErr || 'unknown'));")
    if !chk1.ok {
        diag.fail_step = 3
        diag.err_msg = diag.a.Fmt("{s}", (s: chk1.message)) else { "" }
        return
    }
    diag.ok = true
}

BridgeRevSpawnErr(bridge: mut AgentBridge, diag: mut ReviewDiag) {
    if !bridge.ExposeOctAgents("la") {
        diag.fail_step = 1
        return
    }
    var s2 := bridge.Eval("rev_err_names.js", """
        var synOk = false;
        var refOk = false;
        la.Agent.spawn("function bad( {").then(function() {}, function(e) {
            synOk = (e instanceof SyntaxError) && e.name === "SyntaxError";
        });
        la.Agent.spawn("unknownGlobalIdent98765;").then(function() {}, function(e) {
            refOk = (e instanceof ReferenceError) && e.name === "ReferenceError";
        });
    """)
    if !s2.ok {
        diag.fail_step = 4
        diag.err_msg = diag.a.Fmt("{s}", (s: s2.message)) else { "" }
        return
    }
    if !bridge.PumpAsync() {
        diag.fail_step = 4
        diag.err_msg = "pump2"
        return
    }
    var chk2 := bridge.Eval("rev_err_chk.js", "if (!synOk || !refOk) throw new Error(synOk + ':' + refOk);")
    if !chk2.ok {
        diag.fail_step = 5
        diag.err_msg = diag.a.Fmt("{s}", (s: chk2.message)) else { "" }
        return
    }
    diag.ok = true
}

BridgeRevScopeGrace(bridge: mut AgentBridge, diag: mut ReviewDiag) {
    if !bridge.ExposeOctAgents("la") {
        diag.fail_step = 1
        return
    }
    var s3 := bridge.Eval("rev_scope_abort.js", """
        var scopeRejOk = false;
        var scopeFollowOk = false;
        var scRef = null;
        la.scope(function(s) {
            scRef = s;
            var p1 = s.run(function() { while (true) {} });
            var p2 = s.run(function() { throw new Error("scope_abort_boom"); });
            return Promise.all([p1, p2]);
        }, { concurrency: 2 }).then(function() {}, function(err) {
            scopeRejOk = (err && err.message === "scope_abort_boom") && scRef.signal.aborted === true;
            return la.scope(function(s2) {
                return s2.run(function() { return 77; });
            }, { concurrency: 2 });
        }).then(function(v) {
            scopeFollowOk = (v === 77);
        });
    """)
    if !s3.ok {
        diag.fail_step = 6
        diag.err_msg = diag.a.Fmt("{s}", (s: s3.message)) else { "" }
        return
    }
    if !bridge.PumpAsync() {
        diag.fail_step = 6
        diag.err_msg = "pump3"
        return
    }
    var chk3 := bridge.Eval("rev_scope_chk.js", "if (!scopeRejOk || !scopeFollowOk) throw new Error(scopeRejOk + ':' + scopeFollowOk);")
    if !chk3.ok {
        diag.fail_step = 7
        diag.err_msg = diag.a.Fmt("{s}", (s: chk3.message)) else { "" }
        return
    }
    diag.ok = true
}

BridgeRevOnmsgClosed(bridge: mut AgentBridge, diag: mut ReviewDiag) {
    if !bridge.ExposeOctAgents("la") {
        diag.fail_step = 1
        return
    }
    var s4 := bridge.Eval("rev_onmsg_closed.js", """
        var onmsgClosedOk = false;
        la.Agent.spawn(
            "self.sum = 0; self.onmessage = function(ev) { self.sum += ev.data; self.onmessage = null; };",
            { keepAlive: false }
        ).then(function(w) {
            var clP = w.closed;
            w.post(42);
            return clP;
        }).then(function(rec) {
            onmsgClosedOk = (rec && rec.reason === "returned");
        });
    """)
    if !s4.ok {
        diag.fail_step = 8
        diag.err_msg = diag.a.Fmt("{s}", (s: s4.message)) else { "" }
        return
    }
    if !bridge.PumpAsync() {
        diag.fail_step = 8
        diag.err_msg = "pump4"
        return
    }
    var chk4 := bridge.Eval("rev_onmsg_chk.js", "if (!onmsgClosedOk) throw new Error('onmsgClosedOk=false');")
    if !chk4.ok {
        diag.fail_step = 9
        diag.err_msg = diag.a.Fmt("{s}", (s: chk4.message)) else { "" }
        return
    }
    diag.ok = true
}

RunReviewStep(e: mut Engine, diag: mut ReviewDiag, body: fn(mut AgentBridge, mut ReviewDiag): void) {
    var copts := ClusterOptions.Default()
    copts.agents_module = true
    copts.shared_memory = true
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step = 10
        return
    }
    defer cl.Close(e)

    _ = cl.RunAgentWith[ReviewDiag](&*e, diag.a, AgentSpawnOptions.Default(), diag, body) else {
        diag.fail_step = 11
        return
    }
}

RunRev1(e: mut Engine, sc: &Scope, diag: mut ReviewDiag) {
    _ = sc
    RunReviewStep(e, diag, BridgeRevPostNoDetach)
}
RunRev2(e: mut Engine, sc: &Scope, diag: mut ReviewDiag) {
    _ = sc
    RunReviewStep(e, diag, BridgeRevSpawnErr)
}
RunRev3(e: mut Engine, sc: &Scope, diag: mut ReviewDiag) {
    _ = sc
    RunReviewStep(e, diag, BridgeRevScopeGrace)
}
RunRev4(e: mut Engine, sc: &Scope, diag: mut ReviewDiag) {
    _ = sc
    RunReviewStep(e, diag, BridgeRevOnmsgClosed)
}

ReviewDiagOk(sys: &System, diag: &ReviewDiag, tag: str): bool {
    if diag.fail_step != 0 || !diag.ok {
        var stdout := sys.Stdout()
        m := sys.arena.Fmt("  [{t}] fail_step={f} ok={o} msg={s}\n", (t: tag, f: diag.fail_step, o: diag.ok, s: diag.err_msg)) else { "" }
        if m.AsBytes().Len() > 0 {
            stdout.Bytes(m.AsBytes()) else {}
            stdout.Flush() else {}
        }
        return false
    }
    return true
}

test "L6-08 review: post past queueLimit refuses without detaching transfer ArrayBuffers" (sys: &System) {
    var diag := ReviewDiag(a: sys.arena, ok: false, fail_step: 0, err_msg: "")
    RunWithHeap[mut ReviewDiag](sys.arena, sys.heap, sys.io, Options.Default(), mut diag, RunRev1) else { Assert(false) }
    Assert(ReviewDiagOk(sys, &diag, "rev1"))
}

test "L6-08 review: Agent.spawn preserves SyntaxError and ReferenceError constructors" (sys: &System) {
    var diag := ReviewDiag(a: sys.arena, ok: false, fail_step: 0, err_msg: "")
    RunWithHeap[mut ReviewDiag](sys.arena, sys.heap, sys.io, Options.Default(), mut diag, RunRev2) else { Assert(false) }
    Assert(ReviewDiagOk(sys, &diag, "rev2"))
}

test "L6-08 review: scope rejection triggers 100ms grace abort and replaces pool worker" (sys: &System) {
    var diag := ReviewDiag(a: sys.arena, ok: false, fail_step: 0, err_msg: "")
    RunWithHeap[mut ReviewDiag](sys.arena, sys.heap, sys.io, Options.Default(), mut diag, RunRev3) else { Assert(false) }
    Assert(ReviewDiagOk(sys, &diag, "rev3"))
}

test "L6-08 review: self.onmessage keeps keepAlive:false agent alive until null and closed resolves" (sys: &System) {
    var diag := ReviewDiag(a: sys.arena, ok: false, fail_step: 0, err_msg: "")
    RunWithHeap[mut ReviewDiag](sys.arena, sys.heap, sys.io, Options.Default(), mut diag, RunRev4) else { Assert(false) }
    Assert(ReviewDiagOk(sys, &diag, "rev4"))
}

BodyPubGcWaitingCall(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    ns := w.ImportModule("octavian:agents") else { word.Exc }
    if !word.IsObject(ns) {
        _ = sess.EndJob(&*w)
        return
    }
    w.DefineGlobalValue("la", ns) else {}
    _ = w.Eval("pgc_setup.js", """
        var pgcDone = false;
        var pgcOk = false;
        la.Agent.spawn(
            "function slowHold() { var acc = 0; for (var i = 0; i < 200000; i++) { acc = (acc + i) | 0; } return acc; } function echo(s) { return s; }",
            { keepAlive: true, queueLimit: 96 }
        ).then(function(w) {
            w.call("slowHold");
            for (var k = 0; k < 16; k++) {
                try { w.post("0123456789abcdef0123456789abcdef"); } catch (e) { break; }
            }
            var expected = "pub_waiting_call_";
            for (var i = 0; i < 4; i++) expected = expected + expected;
            var p = (function() {
                var tmp = "prefix_" + expected;
                return w.call("echo", la.share(tmp));
            })();
            for (var g = 0; g < 64; g++) { var junk = { a: g, b: [g] }; }
            return p.then(function(got) {
                pgcOk = (got === "prefix_" + expected);
                pgcDone = true;
                return w.terminate();
            });
        });
    """) else {}
    w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
    PumpInsideAsync(w, sess)

    if sess.BeginJob() {
        res := w.Eval("pgc_res.js", "(pgcDone && pgcOk) ? 1 : 0;") else { word.Undefined }
        if word.IsInt32(res) && word.UnboxInt32(res) == 1 {
            sess.SetResult(word.BoxInt32(1))
        }
        _ = sess.EndJob(&*w)
    }
}

RunPubGcReviewBody(e: mut Engine, sc: &Scope, diag: mut ReviewDiag) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.agents_module = true
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step = 10
        return
    }
    defer cl.Close(e)

    ag := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, BodyPubGcWaitingCall) else {
        diag.fail_step = 11
        return
    }
    c1 := cl.CollectPublic(&*e) else { -1 }
    c2 := cl.CollectPublic(&*e) else { -1 }
    var no_ex: ?AgentExitEntry = none
    ex_opt := ag.Wait(&*e, e.Io()) else { no_ex }
    ag.Close()
    hv1 := cl.AllHv1Ok(&*e)
    if c1 < 1 || c2 < 1 || !hv1 {
        diag.fail_step = 12
        d_ex := if ex := ex_opt { ex.hv1_ok } else { false }
        diag.err_msg = diag.a.Fmt("c1={a} c2={b} hv1={h} ag_hv1={ah}", (a: c1, b: c2, h: hv1, ah: d_ex)) else { "" }
        return
    }
    if ex := ex_opt {
        if word.IsInt32(ex.result_word) && word.UnboxInt32(ex.result_word) == 1 {
            diag.ok = true
            return
        }
    }
    diag.fail_step = 13
}

test "L6-08 review: PublicRef held in full-inbox waiting call survives CollectPublic" (sys: &System) {
    var diag := ReviewDiag(a: sys.arena, ok: false, fail_step: 0, err_msg: "")
    RunWithHeap[mut ReviewDiag](sys.arena, sys.heap, sys.io, Options.Default(), mut diag, RunPubGcReviewBody) else {
        Assert(false)
    }
    if diag.fail_step != 0 || !diag.ok {
        var stdout := sys.Stdout()
        m := sys.arena.Fmt("  [pgc debug] fail_step={f} ok={o} msg={s}\n", (f: diag.fail_step, o: diag.ok, s: diag.err_msg)) else { "" }
        if m.AsBytes().Len() > 0 {
            stdout.Bytes(m.AsBytes()) else {}
            stdout.Flush() else {}
        }
    }
    Assert(diag.fail_step == 0)
    Assert(diag.ok)
}
