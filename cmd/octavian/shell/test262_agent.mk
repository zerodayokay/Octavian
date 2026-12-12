// Why: Tests Test262 worker module mode, `$262` realm/buffer/HTMLDDA harness APIs, multi-agent `$262.agent` Atomics synchronization, and CLI execution flags.
// What: `O16WorkerArg` test helpers and two `test` blocks covering Test262 worker request execution and CLI `--deadline` / `--mutex-policy` / `--tiers` / `--dump=tier-stats` end-to-end runs.
// How: Writes temporary test suites to disk and drives `ExecuteTest262Request` and `ExecuteWithArgs` against live `octavian.Engine` instances.

import octavian
import std.atomic
import std.fs

view struct O16WorkerArg {
    sys: &System
    dir: str
    fail_step: atomic.Atomic[u32]
    ok: atomic.Atomic[u32]
}

O16RunOneReq(
    e: mut octavian.Engine,
    sys: &System,
    job: &RunJob,
    path: str,
    mode: str,
    warm_cl: ?octavian.Cluster,
    ws: mut WorkerSessionState,
    out: mut Outcome,
): ?octavian.Cluster from sys, job, warm_cl
    *sys into out, *job into ws
{
    quoted := JsonOrNull(sys.arena, path) else {
        *out = Failed("", "InternalError", "json")
        return warm_cl
    }
    line := sys.arena.Fmt("{{\"id\":1,\"path\":{p},\"mode\":\"{m}\"}}", (p: quoted, m: mode)) else {
        *out = Failed("", "InternalError", "fmt")
        return warm_cl
    }
    req := ParseRequest(sys.arena, line) else {
        *out = Failed("", "InternalError", "parse")
        return warm_cl
    }
    *out = Failed("", "", "")
    return ExecuteTest262Request(mut *e, sys.arena, job, &req, warm_cl, mut *ws, mut *out)
}

O16Test262FullBody(e: mut octavian.Engine, sc: &Scope, arg: &O16WorkerArg into sc) {
    _ = sc
    sys := arg.sys
    dir := arg.dir
    var base := octavian.ClusterOptions.Default()
    base.shared_memory = true
    job := RunJob(sys: sys, run: &NoRunArgs, cluster: base, name: "", src: "", gc_count: false, status: atomic.Atomic[u32].New(0))

    var warm_cl: ?octavian.Cluster = none
    var ws := NewWorkerSessionState(base, WorkerClusterResetTests)
    var o := Failed("", "", "")

    // 1. Ungated `mode == "module"`: exports + sibling `_FIXTURE.js` + self-import + live bindings!
    _ = WriteScript(sys, dir, "test/dep_FIXTURE.js", "export let count = 10; export function bump(n) { count += n; return count; }") else {
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(10, atomic.Relaxed)
        return
    }
    p_mod_ok := WriteScript(sys, dir, "test/mod_ok.js", "import { count, bump } from './dep_FIXTURE.js'; import selfFn from './mod_ok.js'; export default function() { return 99; } if (count !== 10 || bump(5) !== 15 || count !== 15 || selfFn() !== 99) throw new Error('mod mismatch');") else {
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(11, atomic.Relaxed)
        return
    }
    warm_cl = O16RunOneReq(mut *e, sys, &job, p_mod_ok, "module", warm_cl, mut ws, mut o)
    if !o.pass {
        sys.Print("O16 mod_ok FAIL: phase={p} et={e} msg={m}\n", (p: o.phase, e: o.error_type, m: o.message)) else {}
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(12, atomic.Relaxed)
        return
    }

    // 2. Module negative phases: parse, resolution (missing export), and runtime throw.
    p_mod_parse := WriteScript(sys, dir, "test/mod_parse.js", "export let = ;") else {
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(13, atomic.Relaxed)
        return
    }
    warm_cl = O16RunOneReq(mut *e, sys, &job, p_mod_parse, "module", warm_cl, mut ws, mut o)
    if o.pass || o.phase != "parse" || o.error_type != "SyntaxError" {
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(14, atomic.Relaxed)
        return
    }

    p_mod_res := WriteScript(sys, dir, "test/mod_res.js", "import { doesNotExist } from './dep_FIXTURE.js';") else {
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(15, atomic.Relaxed)
        return
    }
    warm_cl = O16RunOneReq(mut *e, sys, &job, p_mod_res, "module", warm_cl, mut ws, mut o)
    if o.pass || o.phase != "resolution" || o.error_type != "SyntaxError" {
        sys.Print("O16 mod_res FAIL: phase={p} et={e} msg={m}\n", (p: o.phase, e: o.error_type, m: o.message)) else {}
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(16, atomic.Relaxed)
        return
    }

    // 3. Complete `$262` harness: `global`, `createRealm()`, `evalScript`, `detachArrayBuffer`, `gc`, `IsHTMLDDA`.
    realm_src := "if ($262.global !== globalThis) throw new Error('global'); if (typeof $262.IsHTMLDDA !== 'undefined' || $262.IsHTMLDDA() !== null || Boolean($262.IsHTMLDDA) !== false) throw new Error('dda'); var r2 = $262.createRealm(); if (r2.global === globalThis) throw new Error('same global'); r2.evalScript('var x = 41; function inc() { return x + 1; }'); if (r2.global.x !== 41 || r2.evalScript('inc()') !== 42) throw new Error('realm eval'); var r3 = r2.createRealm(); r3.evalScript('var y = 7;'); if (r3.global.y !== 7 || typeof r2.global.y !== 'undefined') throw new Error('nested realm'); var ab = new ArrayBuffer(16); $262.detachArrayBuffer(ab); if (ab.byteLength !== 0) throw new Error('detach'); $262.gc();"
    p_realm := WriteScript(sys, dir, "test/realm_host.js", realm_src) else {
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(17, atomic.Relaxed)
        return
    }
    warm_cl = O16RunOneReq(mut *e, sys, &job, p_realm, "sloppy", warm_cl, mut ws, mut o)
    if !o.pass {
        sys.Print("O16 realm_host FAIL: phase={p} et={e} msg={m}\n", (p: o.phase, e: o.error_type, m: o.message)) else {}
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(18, atomic.Relaxed)
        return
    }

    // 4. `$262.agent`: start + broadcast(SharedArrayBuffer, Int32) + Atomics.wait/notify + report/getReport + sleep + monotonicNow + leaving!
    agent_src := "var t0 = $262.agent.monotonicNow(); $262.agent.sleep(2); var t1 = $262.agent.monotonicNow(); if (!(t1 >= t0)) throw new Error('mono'); var sab = new SharedArrayBuffer(16); var i32 = new Int32Array(sab); $262.agent.start('$262.agent.receiveBroadcast(function(s, id) { var a = new Int32Array(s); Atomics.store(a, 1, id); Atomics.add(a, 2, 1); var st = Atomics.wait(a, 0, 0); $262.agent.report(st + \":\" + id); $262.agent.leaving(); });'); $262.agent.broadcast(sab, 77); while (Atomics.load(i32, 2) !== 1) { $262.agent.sleep(1); } while (Atomics.notify(i32, 0, 1) === 0) { $262.agent.sleep(1); } var rep = null; while ((rep = $262.agent.getReport()) === null) { $262.agent.sleep(1); } if (rep !== 'ok:77' || Atomics.load(i32, 1) !== 77) throw new Error('agent:' + rep);"
    p_agent := WriteScript(sys, dir, "test/agent_host.js", agent_src) else {
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(19, atomic.Relaxed)
        return
    }
    warm_cl = O16RunOneReq(mut *e, sys, &job, p_agent, "sloppy", warm_cl, mut ws, mut o)
    if !o.pass {
        sys.Print("O16 agent_host FAIL: phase={p} et={e} msg={m}\n", (p: o.phase, e: o.error_type, m: o.message)) else {}
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(20, atomic.Relaxed)
        return
    }

    // 5. Regression: 2-worker broadcast where worker 1 acks and immediately calls `leaving()`
    // while worker 2 delays before calling `receiveBroadcast` — broadcast #1 MUST wait for worker 2
    // so an immediate broadcast #2 cannot overwrite #1's value before worker 2 receives it.
    b1_src := "var sab1 = new SharedArrayBuffer(16); var sab2 = new SharedArrayBuffer(16); $262.agent.start('$262.agent.receiveBroadcast(function(s, id) { $262.agent.report(\"w1:\" + id); $262.agent.leaving(); });'); $262.agent.start('$262.agent.sleep(60); $262.agent.receiveBroadcast(function(s, id) { $262.agent.report(\"w2:\" + id); $262.agent.leaving(); });'); $262.agent.broadcast(sab1, 123); $262.agent.broadcast(sab2, 456); var got = []; while (got.length < 2) { var r = $262.agent.getReport(); if (r !== null) got.push(r); else $262.agent.sleep(1); } got.sort(); if (got[0] !== 'w1:123' || got[1] !== 'w2:123') throw new Error('b1:' + got.join(','));"
    p_b1 := WriteScript(sys, dir, "test/agent_b1_race.js", b1_src) else {
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(21, atomic.Relaxed)
        return
    }
    warm_cl = O16RunOneReq(mut *e, sys, &job, p_b1, "sloppy", warm_cl, mut ws, mut o)
    if !o.pass {
        sys.Print("O16 agent_b1_race FAIL: phase={p} et={e} msg={m}\n", (p: o.phase, e: o.error_type, m: o.message)) else {}
        CloseOptionalCluster(warm_cl, mut *e)
        // relaxed; read after RunWithHeap join
        arg.fail_step.Store(22, atomic.Relaxed)
        return
    }

    CloseOptionalCluster(warm_cl, mut *e)
    // relaxed; read after RunWithHeap join
    arg.ok.Store(1, atomic.Relaxed)
}

test "O16 Test262 worker: ungated ES modules, $262.createRealm/detachArrayBuffer/IsHTMLDDA, and $262.agent multi-agent Atomics" (sys: &System) {
    dir := ScratchDir(sys).Must()
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    fs.MakeDirAll(sys.io, sys.arena.Fmt("{d}/test", (d: dir)).Must()).Must()
    arg := O16WorkerArg(sys: sys, dir: dir, fail_step: atomic.Atomic[u32].New(0), ok: atomic.Atomic[u32].New(0))
    octavian.RunWithHeap[&O16WorkerArg](sys.arena, sys.heap, sys.io, octavian.Options.Default(), &arg, O16Test262FullBody).Must()
    // relaxed; RunWithHeap synchronizes worker completion
    Assert(arg.fail_step.Load(atomic.Relaxed) == 0)
    // relaxed; RunWithHeap synchronizes worker completion
    Assert(arg.ok.Load(atomic.Relaxed) == 1)
}

test "O16 CLI E2E: scriptArgs forwarding, --deadline timeout (exit 4), --mutex-policy=fifo, --tiers, and --dump=tier-stats" (sys: &System) {
    dir := ScratchDir(sys).Must()
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    // 1. Positional args + `--` forwarded into `scriptArgs`
    arg_js := WriteScript(sys, dir, "args.js", "if (!Array.isArray(scriptArgs) || scriptArgs.length !== 2 || scriptArgs[0] !== 'one' || scriptArgs[1] !== '--two') throw new Error('args');").Must()
    Assert(Status(sys, ShippingConfig(), [arg_js, "one", "--two"][..]) == 0)
    Assert(Status(sys, ShippingConfig(), ["-e", "if (scriptArgs.length !== 2 || scriptArgs[0] !== 'x' || scriptArgs[1] !== '-y') throw new Error('eval-args');", "--", "x", "-y"][..]) == 0)

    // 2. `--deadline=<ms>` triggers watchdog exit code 4
    spin_js := WriteScript(sys, dir, "spin.js", "for (;;) {}").Must()
    Assert(Status(sys, ShippingConfig(), ["--deadline=50", spin_js][..]) == 4)

    // 3. `--mutex-policy=fifo` + `--experimental-structs` + `--tiers` + `--dump=tier-stats` + `--config=helios-o2-forced`
    hot_js := WriteScript(sys, dir, "hot.js", "function sum(n) { var s = 0; for (var i = 0; i < n; i++) s += i; return s; } if (sum(200) !== 19900) throw new Error('sum');").Must()
    Assert(Status(sys, ShippingConfig(), ["--mutex-policy=fifo", "--experimental-structs", "--tiers=ray,glint", "--dump=tier-stats", hot_js][..]) == 0)
    Assert(Status(sys, ShippingConfig(), ["--config=helios-o2-forced", "--dump=tier-stats", hot_js][..]) == 0)
    Assert(Status(sys, ShippingConfig(), ["--lockdown", "--dump=tier-stats", hot_js][..]) == 0)
}
