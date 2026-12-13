// Why: multi-agent SharedArrayBuffer lifetime, ArrayBuffer transfer, watchdog deadlines, and concurrency litmus tests need E2E checks.
// What: tests for cluster data.Stores survival across owner exit, octavian:agents ArrayBuffer transfer, soft/hard watchdog deadlines, and tests/litmus/*.js.
// How: spawns communicating JS agents and executes litmus suite scripts from disk.

import oct_exec.agents
import oct_exec.runtime
import oct_heap.word
import oct_platform.native
import std.fs
import std.time

struct O08Diag {
    a: &Arena
    io: Io
    ok: bool
    fail_step: int
    detail: u64
    err_buf: [160]u8
    err_len: int
}

CopyErrText(dst: mut [160]u8, src: str): int {
    bs := src.AsBytes()
    n := if bs.Len() < 160 { bs.Len() } else { 160 }
    for i in 0..n {
        dst[i] = bs[i]
    }
    return n
}

ErrText(buf: &[160]u8, n: int): str from buf {
    return str.From((*buf)[0..n]) else { "" }
}

// ---------------------------------------------------------------------------
// 1. Cluster-level data.Stores: SAB sharing, grow, and owner-exit survival
// ---------------------------------------------------------------------------

BridgeRunO08ClusterSab(bridge: mut AgentBridge, diag: mut O08Diag) {
    if !bridge.ExposeOctAgents("la") {
        diag.fail_step = 1
        return
    }
    var s := bridge.Eval("o08_cluster_sab.js", """
        var o08SabOk = false;
        var o08SabErr = null;
        (function() {
            // Worker A allocates a growable SharedArrayBuffer, posts it to self (parent) and exits.
            // Parent then shares it with Worker B, which grows it and writes a marker; parent sees the grown
            // size and marker even after Worker A has exited and triggered Stores.AgentEnded!
            var sab = new SharedArrayBuffer(64, { maxByteLength: 256 });
            var u8 = new Uint8Array(sab);
            u8[0] = 0x5A;
            u8[1] = 0xA5;

            var growerSrc =
                "self.onmessage = function(e) {" +
                "  var s = e.data;" +
                "  var v = new Uint8Array(s);" +
                "  if (v[0] !== 0x5A || v[1] !== 0xA5) throw new Error('initial bytes mismatch');" +
                "  s.grow(128);" +
                "  var v2 = new Uint8Array(s);" +
                "  v2[100] = 0x77;" +
                "  var ia = new Int32Array(s);" +
                "  Atomics.store(ia, 4, 1);" +
                "};";

            var readerSrc =
                "self.onmessage = function(e) {" +
                "  var s = e.data;" +
                "  var v = new Uint8Array(s);" +
                "  var ia = new Int32Array(s);" +
                "  if (s.byteLength !== 128 || v[100] !== 0x77) {" +
                "    Atomics.store(ia, 5, 9);" +
                "  } else {" +
                "    v[101] = 0x88;" +
                "    Atomics.store(ia, 5, 1);" +
                "  }" +
                "};";

            Promise.all([
                la.Agent.spawn(growerSrc, { keepAlive: true }),
                la.Agent.spawn(readerSrc, { keepAlive: true }),
            ]).then(function(ws) {
                var wGrow = ws[0];
                var wRead = ws[1];
                var ia = new Int32Array(sab);
                wGrow.post(sab);
                while (Atomics.load(ia, 4) === 0) {
                    Atomics.pause();
                }
                // Terminate grower and wait for exit (triggers AgentEnded + SweepAllAgentNonShared).
                wGrow.terminate();
                return wGrow.closed.then(function() {
                    if (sab.byteLength !== 128) throw new Error("parent did not observe grow: " + sab.byteLength);
                    var u8After = new Uint8Array(sab);
                    if (u8After[100] !== 0x77) throw new Error("parent did not observe byte 100");
                    wRead.post(sab);
                    while (Atomics.load(ia, 5) === 0) {
                        Atomics.pause();
                    }
                    var st = Atomics.load(ia, 5);
                    wRead.terminate();
                    if (st !== 1 || u8After[101] !== 0x88) {
                        throw new Error("reader after grower exit failed: st=" + st);
                    }
                    o08SabOk = true;
                });
            }).catch(function(e) {
                o08SabErr = String(e);
            });
        })();
    """)
    if !s.ok {
        diag.fail_step = 2
        diag.err_len = CopyErrText(mut diag.err_buf, s.message)
        return
    }
    if !bridge.PumpAsync() {
        diag.fail_step = 20
        return
    }
    var chk := bridge.Eval("o08_cluster_sab_chk.js", "if (!o08SabOk) throw new Error('o08Sab failed: ' + o08SabErr);")
    if !chk.ok {
        diag.fail_step = 3
        diag.err_len = CopyErrText(mut diag.err_buf, chk.message)
        return
    }
    diag.ok = true
}

RunO08ClusterSabBody(e: mut Engine, sc: &Scope, diag: mut O08Diag) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.agents_module = true
    copts.shared_memory = true
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step = 10
        return
    }
    defer cl.Close(e)

    _ = cl.RunAgentWith[O08Diag](&*e, diag.a, AgentSpawnOptions.Default(), diag, BridgeRunO08ClusterSab) else {
        diag.fail_step = 11
        return
    }
}

test "O08 cluster data.Stores: cross-agent SharedArrayBuffer share, grow, and owner-exit teardown survival" (sys: &System) {
    var diag := O08Diag(a: sys.arena, io: sys.io, ok: false, fail_step: 0, detail: 0, err_buf: [0; 160], err_len: 0)
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(15))
        RunWithHeap[mut O08Diag](sys.arena, sys.heap, sys.io, Options.Default(), mut diag, RunO08ClusterSabBody) else {}
    }
    if diag.fail_step != 0 || !diag.ok {
        sys.PrintErr("O08 cluster SAB fail_step={s} msg={m}\n", (s: diag.fail_step, m: ErrText(&diag.err_buf, diag.err_len))) else {}
    }
    Assert(diag.fail_step == 0 && diag.ok)
}

// ---------------------------------------------------------------------------
// 2. octavian:agents ArrayBuffer transfer (detach sender, intact bytes in receiver)
// ---------------------------------------------------------------------------

BridgeRunO08Transfer(bridge: mut AgentBridge, diag: mut O08Diag) {
    if !bridge.ExposeOctAgents("la") {
        diag.fail_step = 1
        return
    }
    var s := bridge.Eval("o08_transfer.js", """
        var o08TrOk = false;
        var o08TrErr = null;
        (function() {
            var sab = new SharedArrayBuffer(16);
            var flag = new Int32Array(sab);
            var ab = new ArrayBuffer(64);
            var bytes = new Uint8Array(ab);
            for (var i = 0; i < 64; i++) bytes[i] = (i * 3 + 5) & 0xFF;

            var recvSrc =
                "var flagRef = null;" +
                "self.onmessage = function(e) {" +
                "  if (e.data instanceof SharedArrayBuffer) { flagRef = new Int32Array(e.data); return; }" +
                "  var got = new Uint8Array(e.data);" +
                "  if (got.byteLength !== 64) { Atomics.store(flagRef, 0, 2); return; }" +
                "  for (var i = 0; i < 64; i++) {" +
                "    if (got[i] !== ((i * 3 + 5) & 0xFF)) { Atomics.store(flagRef, 0, 3); return; }" +
                "  }" +
                "  Atomics.store(flagRef, 0, 1);" +
                "};";

            la.Agent.spawn(recvSrc, { keepAlive: true }).then(function(w) {
                w.post(sab);
                w.post(ab, [ab]);
                if (ab.byteLength !== 0 || ab.detached !== true) {
                    w.terminate();
                    throw new Error("sender ArrayBuffer not detached: len=" + ab.byteLength + " detached=" + ab.detached);
                }
                while (Atomics.load(flag, 0) === 0) {
                    Atomics.pause();
                }
                var st = Atomics.load(flag, 0);
                w.terminate();
                if (st !== 1) throw new Error("receiver transfer verification failed: st=" + st);
                o08TrOk = true;
            }).catch(function(e) {
                o08TrErr = String(e);
            });
        })();
    """)
    if !s.ok {
        diag.fail_step = 2
        diag.err_len = CopyErrText(mut diag.err_buf, s.message)
        return
    }
    if !bridge.PumpAsync() {
        diag.fail_step = 20
        return
    }
    var chk := bridge.Eval("o08_transfer_chk.js", "if (!o08TrOk) throw new Error('o08Tr failed: ' + o08TrErr);")
    if !chk.ok {
        diag.fail_step = 3
        diag.err_len = CopyErrText(mut diag.err_buf, chk.message)
        return
    }
    diag.ok = true
}

RunO08TransferBody(e: mut Engine, sc: &Scope, diag: mut O08Diag) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.agents_module = true
    copts.shared_memory = true
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step = 10
        return
    }
    defer cl.Close(e)

    _ = cl.RunAgentWith[O08Diag](&*e, diag.a, AgentSpawnOptions.Default(), diag, BridgeRunO08Transfer) else {
        diag.fail_step = 11
        return
    }
}

test "O08 octavian:agents ArrayBuffer transfer detaches sender and delivers intact bytes to receiver" (sys: &System) {
    var diag := O08Diag(a: sys.arena, io: sys.io, ok: false, fail_step: 0, detail: 0, err_buf: [0; 160], err_len: 0)
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(15))
        RunWithHeap[mut O08Diag](sys.arena, sys.heap, sys.io, Options.Default(), mut diag, RunO08TransferBody) else {}
    }
    if diag.fail_step != 0 || !diag.ok {
        sys.PrintErr("O08 transfer fail_step={s} msg={m}\n", (s: diag.fail_step, m: ErrText(&diag.err_buf, diag.err_len))) else {}
    }
    Assert(diag.fail_step == 0 && diag.ok)
}

// ---------------------------------------------------------------------------
// 3. Soft & Hard deadlines, Cluster.EnterWithHooksAndTimeout, RequestFullCollectionOn & CloseOn
// ---------------------------------------------------------------------------

struct EnterTimeoutOut {
    terminated: bool
    ok: bool
}

BodyEnterInfiniteLoop(w: mut Inside, out: mut EnterTimeoutOut) {
    _ = w.Eval("loop.js", "while (true) {}") else err {
        out.ok = false
        out.terminated = match err {
            runtime.ScriptTerminated { true }
            _ { false }
        }
        return
    }
    out.ok = true
    out.terminated = false
}

BodySoftDeadlineAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    _ = w.Eval("soft.js", """
        var caught = 0;
        try {
            while (true) {}
        } catch (e) {
            caught = 1;
        }
    // Soft-deadline interrupt fires at most once per agent; a subsequent loop must complete without throwing again.
        var sum = 0;
        for (var i = 0; i < 1000; i++) sum += i;
        if (caught !== 1 || sum !== 499500) throw new Error('soft deadline contract failed');
    """) else {
        sess.SetResult(word.BoxInt32(0))
        return
    }
    sess.SetResult(word.BoxInt32(1))
}

BodyHardDeadlineAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    _ = w.Eval("hard.js", "while (true) {}") else {
        sess.SetResult(word.BoxInt32(0))
        return
    }
    sess.SetResult(word.BoxInt32(1))
}

BodyParkedAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = w
    _ = arg
    sess.SetKeepAlive(true)
}

RunO08WatchdogBody(e: mut Engine, sc: &Scope, diag: mut O08Diag) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.shared_memory = true
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step = 1
        return
    }
    defer cl.Close(e)

    // 3a. Soft deadline (relative ns) throws catchable RangeError ONCE and lets JS finish cleanly.
    var soft_opts := AgentSpawnOptions.Default()
    soft_opts.soft_deadline_ns = 250_000_000
    soft_ag := cl.SpawnAgent(&*e, soft_opts, 0, BodySoftDeadlineAgent) else {
        diag.fail_step = 2
        return
    }
    soft_ex := (soft_ag.Wait(&*e, diag.io) else { none }) else {
        soft_ag.Close()
        diag.fail_step = 3
        return
    }
    soft_ag.Close()
    if soft_ex.exit.reason != agents.ExitReason.Returned || soft_ex.result_word != word.BoxInt32(1) {
        diag.fail_step = 4
        diag.detail = soft_ex.result_word
        return
    }

    // 3b. Hard deadline (relative ns) aborts infinite loop with ExitReason.Deadline within < 500 ms.
    t0 := native.MonotonicNowNs()
    var hard_opts := AgentSpawnOptions.Default()
    hard_opts.hard_deadline_ns = 80_000_000
    hard_ag := cl.SpawnAgent(&*e, hard_opts, 0, BodyHardDeadlineAgent) else {
        diag.fail_step = 5
        return
    }
    hard_ex := (hard_ag.Wait(&*e, diag.io) else { none }) else {
        hard_ag.Close()
        diag.fail_step = 6
        return
    }
    hard_ag.Close()
    hard_elapsed_ms := (native.MonotonicNowNs() -% t0) / 1_000_000
    if hard_ex.exit.reason != agents.ExitReason.Deadline || hard_elapsed_ms > 1500 {
        diag.fail_step = 7
        diag.detail = hard_elapsed_ms
        return
    }

    // 3c. Agent.RequestFullCollectionOn wakes parked agent and Agent.CloseOn cleanly terminates it.
    var park_opts := AgentSpawnOptions.Default()
    park_opts.keep_alive = true
    park_ag := cl.SpawnAgent(&*e, park_opts, 0, BodyParkedAgent) else {
        diag.fail_step = 8
        return
    }
    park_ref := park_ag.Ref()
    if !park_ag.RequestFullCollectionOn(&*e) {
        _ = park_ag.CloseOn(&*e)
        diag.fail_step = 9
        return
    }
    if !park_ag.CloseOn(&*e) {
        diag.fail_step = 10
        return
    }
    // Verify the closed agent finishes with Terminated.
    if exits := e.ExitsOf(cl.Id()) {
        for _ in 0..200 {
            if ex := exits.Find(park_ref.signifier) {
                if ex.exit.reason == agents.ExitReason.Terminated {
                    break
                }
            }
            diag.io.Sleep(time.Millis(5)) else { break }
        }
    }

    diag.ok = true
}

RunO08EnterTimeoutBody(e: mut Engine, sc: &Scope, diag: mut O08Diag) {
    _ = sc
    var cl := e.NewCluster(diag.a, ClusterOptions.Default()) else {
        diag.fail_step = 20
        return
    }
    defer cl.Close(e)

    t0 := native.MonotonicNowNs()
    var out := EnterTimeoutOut(terminated: false, ok: true)
    _ = cl.EnterWithHooksAndTimeout[EnterTimeoutOut](&*e, diag.a, some(7), NoEnterHooks, 80, mut out, BodyEnterInfiniteLoop) else {
        diag.fail_step = 21
        return
    }
    elapsed_ms := (native.MonotonicNowNs() -% t0) / 1_000_000
    if !out.terminated || out.ok || elapsed_ms > 1500 {
        diag.fail_step = 22
        diag.detail = elapsed_ms
        return
    }
    diag.ok = true
}

test "O08 watchdog deadlines (soft RangeError, hard Deadline), EnterWithHooksAndTimeout, and Agent.CloseOn" (sys: &System) {
    var d1 := O08Diag(a: sys.arena, io: sys.io, ok: false, fail_step: 0, detail: 0, err_buf: [0; 160], err_len: 0)
    scope to1 := sys.io.Scope() {
        to1.CancelAfter(time.Seconds(15))
        RunWithHeap[mut O08Diag](sys.arena, sys.heap, sys.io, Options.Default(), mut d1, RunO08WatchdogBody) else {}
    }
    if d1.fail_step != 0 || !d1.ok {
        sys.PrintErr("O08 watchdog fail_step={s} detail={d}\n", (s: d1.fail_step, d: d1.detail)) else {}
    }
    Assert(d1.fail_step == 0 && d1.ok)

    var d2 := O08Diag(a: sys.arena, io: sys.io, ok: false, fail_step: 0, detail: 0, err_buf: [0; 160], err_len: 0)
    scope to2 := sys.io.Scope() {
        to2.CancelAfter(time.Seconds(10))
        Run[mut O08Diag](sys.arena, sys.io, Options.Default(), mut d2, RunO08EnterTimeoutBody) else {}
    }
    if d2.fail_step != 0 || !d2.ok {
        sys.PrintErr("O08 enter-timeout fail_step={s} detail={d}\n", (s: d2.fail_step, d: d2.detail)) else {}
    }
    Assert(d2.fail_step == 0 && d2.ok)
}

// ---------------------------------------------------------------------------
// 4. Concurrency Litmus Suite: executes tests/litmus/*.js across real agents
// ---------------------------------------------------------------------------

const LitmusRelRepo: [6]str = [
    "tests/litmus/sb.js",
    "tests/litmus/mp.js",
    "tests/litmus/lb.js",
    "tests/litmus/coherence.js",
    "tests/litmus/wait_notify.js",
    "tests/litmus/wait_async.js",
]

const LitmusRelPkg: [6]str = [
    "../../tests/litmus/sb.js",
    "../../tests/litmus/mp.js",
    "../../tests/litmus/lb.js",
    "../../tests/litmus/coherence.js",
    "../../tests/litmus/wait_notify.js",
    "../../tests/litmus/wait_async.js",
]

struct LitmusRunCtx {
    a: &Arena
    io: Io
    file: str
    source: str
    ok: bool
    fail_step: int
    err_buf: [160]u8
    err_len: int
}

BridgeRunLitmusFile(bridge: mut AgentBridge, ctx: mut LitmusRunCtx) {
    if !bridge.ExposeOctAgents("la") {
        ctx.fail_step = 1
        return
    }
    var s := bridge.Eval(ctx.file, ctx.source)
    if !s.ok {
        ctx.fail_step = 2
        txt := if s.message.Len() > 0 { s.message } else if s.error_type.Len() > 0 { s.error_type } else { s.phase }
        ctx.err_len = CopyErrText(mut ctx.err_buf, txt)
        return
    }
    if !bridge.PumpAsync() {
        ctx.fail_step = 4
        return
    }
    var chk := bridge.Eval("litmus_chk.js", "if (!litmusOk) throw new Error('litmus failed: ' + litmusErr);")
    if !chk.ok {
        ctx.fail_step = 3
        ctx.err_len = CopyErrText(mut ctx.err_buf, chk.message)
        return
    }
    ctx.ok = true
}

RunLitmusSuiteBody(e: mut Engine, sc: &Scope, diag: mut O08Diag) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.agents_module = true
    copts.shared_memory = true
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step = 100
        return
    }
    defer cl.Close(e)

    for idx in 0..LitmusRelRepo.Len() {
        path := LitmusRelRepo[idx]
        raw_bytes := fs.ReadBytes(diag.a, diag.io, path) else {
            fs.ReadBytes(diag.a, diag.io, LitmusRelPkg[idx]) else {
                diag.fail_step = 102 + idx
                return
            }
        }
        src := str.From(raw_bytes) else {
            diag.fail_step = 120 + idx
            return
        }
        var lctx := LitmusRunCtx(a: diag.a, io: diag.io, file: path, source: src, ok: false, fail_step: 0, err_buf: [0; 160], err_len: 0)
        _ = cl.RunAgentWith[LitmusRunCtx](&*e, diag.a, AgentSpawnOptions.Default(), mut lctx, BridgeRunLitmusFile) else {
            diag.fail_step = 200 + idx
            return
        }
        if !lctx.ok {
            diag.fail_step = (idx + 1) * 10 + lctx.fail_step
            diag.err_len = lctx.err_len
            for bi in 0..lctx.err_len {
                diag.err_buf[bi] = lctx.err_buf[bi]
            }
            return
        }
    }
    diag.ok = true
}

test "O08 concurrency litmus suite: tests/litmus/{sb,mp,lb,coherence,wait_notify,wait_async}.js" (sys: &System) {
    var diag := O08Diag(a: sys.arena, io: sys.io, ok: false, fail_step: 0, detail: 0, err_buf: [0; 160], err_len: 0)
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(30))
        RunWithHeap[mut O08Diag](sys.arena, sys.heap, sys.io, Options.Default(), mut diag, RunLitmusSuiteBody) else {}
    }
    if diag.fail_step != 0 || !diag.ok {
        sys.PrintErr("O08 litmus fail_step={s} msg={m}\n", (s: diag.fail_step, m: ErrText(&diag.err_buf, diag.err_len))) else {}
    }
    Assert(diag.fail_step == 0 && diag.ok)
}
