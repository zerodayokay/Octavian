// Why: Tests shell run mode, exit codes, dispatch-shape selection, security/proposal flags, `--test262` worker isolation/reset behavior, and JIT tiering regressions.
// What: Scratch file helpers and 17 `test` blocks covering CLI run flags, exit codes `0`-`3`, `--lockdown`, `--proposals`, `--experimental-structs`, `--spectre-index-mask`, Test262 worker lifecycle, and JIT regression scripts.
// How: Writes temporary JS/harness files into scratch directories and executes `ExecuteWithArgs`, `RunTest262`, and `ExecuteTest262Request` against real clusters.

import octavian
import oct_checking.dispatch
import std.atomic
import std.fs

// A fresh directory under the system's temporary directory, made beside a unique temporary file.
ScratchDir(sys: &System): ?str from sys {
    made := fs.CreateTemp(sys.arena, sys.io, "", "octsh") else {
        return none
    }
    (file: f, path: p) := made
    f.Abandon()
    fs.Remove(sys.io, p) else {}
    dir := sys.arena.Fmt("{p}.d", (p: p)) else {
        return none
    }
    fs.MakeDirAll(sys.io, dir) else {
        return none
    }
    return some(dir)
}

// Writes `src` to `dir/name` and returns the path.
WriteScript(sys: &System, dir: str, name: str, src: str): ?str from sys {
    path := sys.arena.Fmt("{d}/{n}", (d: dir, n: name)) else {
        return none
    }
    fs.WriteAll(sys.io, path, src.AsBytes()) else {
        return none
    }
    return some(path)
}

// Whether ParseArgs refuses `args` (status 2).
Refused(args: []str, cfg: &BinConfig): bool {
    _ = ParseArgs(args, cfg) else {
        return true
    }
    return false
}

// The status `octavian` (or `cfg`'s bin) exits with on `args`.
Status(sys: &System, cfg: BinConfig, args: []str): int {
    return ExecuteWithArgs(sys, cfg, args).Code()
}

test "run mode flags: --seed, --timeout, --tiers, --dump, --test262 and the script with its arguments (18 1.1, 1.2)" (sys: &System) {
    ship := ShippingConfig()
    args := ["--seed=5", "--timeout=100", "--tiers=ray,glint", "--dump=bytecode", "a.js", "x", "--y"]
    p := ParseArgs(args[..], &ship) else {
        Assert(false)
        return
    }
    Assert((p.run.seed else { 0 }) == 5 && p.run.timeout_ms == 100 && p.run.dump_bytecode && !p.run.test262)
    Assert(p.run.script == "a.js" && p.run.script_args.Len() == 2 && p.run.script_args[1] == "--y")
    only := ["--test262"]
    t := ParseArgs(only[..], &ship) else {
        Assert(false)
        return
    }
    Assert(t.run.test262 && t.run.script.Len() == 0 && t.run.nursery_blocks == 0)
    // `--nursery=<blocks>`: nursery bounds 8 and 512 and a size between are accepted.
    sizes: [3]str = ["--nursery=8", "--nursery=64", "--nursery=512"]
    want: [3]u32 = [8, 64, 512]
    for i in 0..3 {
        argv := [sizes[i], "a.js"]
        n := ParseArgs(argv[..], &ship) else {
            Assert(false)
            return
        }
        Assert(n.run.nursery_blocks == want[i] && n.run.script == "a.js")
    }
    for bad in ["--seed=x", "--seed=", "--timeout=-1", "--tiers=fast", "--tiers=", "--dump=ir", "--nursery=", "--nursery=7", "--nursery=513", "--nursery=x"] {
        Assert(Refused([bad, "a.js"][..], &ship))
    }
    Assert(Refused(["--test262", "a.js"][..], &ship))
    Assert(Status(sys, ShippingConfig(), ["--tiers=nope", "a.js"][..]) == 2)
}

test "TL2 at L1: a script runs to its end (0), throws (1), has an early error (3); a missing file and a usage error are 2" (sys: &System) {
    dir := ScratchDir(sys) else {
        Assert(false)
        return
    }
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    ok := WriteScript(sys, dir, "ok.js", "1; 2; 3;").Must()
    thrown := WriteScript(sys, dir, "throw.js", "throw 7;").Must()
    early := WriteScript(sys, dir, "early.js", "throw 1; let = ;").Must()
    Assert(Status(sys, ShippingConfig(), [ok][..]) == 0)
    Assert(Status(sys, ShippingConfig(), ["--seed=42", "--dump=bytecode", ok][..]) == 0)
    Assert(Status(sys, ShippingConfig(), [thrown][..]) == 1)
    Assert(Status(sys, ShippingConfig(), [early][..]) == 3)
    Assert(Status(sys, ShippingConfig(), ["--dump=bytecode", early][..]) == 3)
    missing := sys.arena.Fmt("{d}/missing.js", (d: dir)).Must()
    Assert(Status(sys, ShippingConfig(), [missing][..]) == 2)
    Assert(Status(sys, ShippingConfig(), ["--fallback-only", ok][..]) == 2)
    // Every reachable shell exit status has its code (status 4 requires the watchdog interrupt).
    Assert(ExitStatus.Uncaught.Code() == 1 && ExitStatus.Syntax.Code() == 3 && ExitStatus.Timeout.Code() == 4)
}

// octavian_check's configuration: its flags and the fallback-only arms its root links.
CheckBin(): BinConfig {
    var cfg := NewCheckingConfig(BinKind.Check, 0, 0, "TEST_SENTINEL")
    _ = cfg.RegisterCheckingFlag("--dispatch")
    _ = cfg.RegisterCheckingFlag("--fallback-only")
    _ = cfg.RegisterCheckingFlag("--loop-guard-fail")
    _ = cfg.RegisterCheckingFlag("--ic")
    cfg.fallback_loop = some(dispatch.RunFrameFallbackOnly)
    return cfg
}

test "a test program runs in ray and ray-fallback; a dispatch shape the bin does not link is a usage error" (sys: &System) {
    dir := ScratchDir(sys) else {
        Assert(false)
        return
    }
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    ok := WriteScript(sys, dir, "ok.js", "1; 2;").Must()
    thrown := WriteScript(sys, dir, "throw.js", "throw 7;").Must()
    for config in ["--config=default", "--config=ray", "--config=ray-fallback", "--fallback-only"] {
        Assert(Status(sys, CheckBin(), [config, ok][..]) == 0)
        Assert(Status(sys, CheckBin(), [config, thrown][..]) == 1)
    }
    // `ray` is a shipping configuration: octavian runs a script that calls, reads globals and adds in it.
    calls := WriteScript(sys, dir, "calls.js", "function f(x) { return x + 1; } if (f(2) !== 3) throw 0;").Must()
    Assert(Status(sys, ShippingConfig(), ["--config=ray", calls][..]) == 0)
    Assert(Status(sys, ShippingConfig(), ["--config=ray", thrown][..]) == 1)
    // The fallback-only arms are the ones installed: the cluster options carry them, not ray_gen's.
    chk := CheckBin()
    fb_args := ["--fallback-only", ok]
    parsed := ParseArgs(fb_args[..], &chk).Must()
    Assert(RunClusterOptions(&chk, &parsed).IsSome())
    t4_args := ["--dispatch=t4", ok]
    shaped := ParseArgs(t4_args[..], &chk).Must()
    Assert(RunClusterOptions(&chk, &shaped).IsNone())
    Assert(Status(sys, CheckBin(), ["--dispatch=t4", ok][..]) == 2)
    // Every configuration the bin does not link is refused, never run with the default arms.
    for unlinked in ["--config=ray-match", "--config=ray-t4", "--config=ray-t4p", "--config=ray-t6", "--config=ic-interpret", "--config=loop-guard-fail-3", "--loop-guard-fail=2", "--ic=interpret"] {
        Assert(Status(sys, CheckBin(), [unlinked, ok][..]) == 2)
    }
}

// octavian_check's configuration with the dispatch shapes its root links.
ShapedCheckBin(): BinConfig {
    var cfg := CheckBin()
    cfg.shape_loop = some(dispatch.ShapeLoop)
    return cfg
}

test "--dispatch=match|t4|t4p|t6 and ray-<shape> run a script in that shape's loop; two loops at once are refused" (sys: &System) {
    dir := ScratchDir(sys) else {
        Assert(false)
        return
    }
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    ok := WriteScript(sys, dir, "ok.js", "1 + 2;").Must()
    thrown := WriteScript(sys, dir, "throw.js", "throw 1 + 2;").Must()
    // Every shape's id names a loop of oct_checking.dispatch, and the default names none of its own.
    for shape in [DispatchShape.Match, DispatchShape.T4, DispatchShape.T4p, DispatchShape.T6] {
        Assert(dispatch.ShapeLoop(shape.TuningId()).IsSome())
    }
    Assert(DispatchShape.Default.TuningId() == -1 && dispatch.ShapeLoop(-1).IsNone())
    for flag in ["--dispatch=match", "--dispatch=t4", "--dispatch=t4p", "--dispatch=t6", "--config=ray-match", "--config=ray-t4", "--config=ray-t4p", "--config=ray-t6"] {
        Assert(Status(sys, ShapedCheckBin(), [flag, ok][..]) == 0)
        Assert(Status(sys, ShapedCheckBin(), [flag, thrown][..]) == 1)
        chk := ShapedCheckBin()
        args := [flag, ok]
        parsed := ParseArgs(args[..], &chk).Must()
        Assert(RunClusterOptions(&chk, &parsed).IsSome())
    }
    // A shape with the fallback-only arms, or two different shapes, would run one loop and name another.
    for clash in [["--dispatch=t4", "--fallback-only"], ["--dispatch=t4", "--config=ray-fallback"], ["--dispatch=t4", "--config=ray-t6"]] {
        Assert(Status(sys, ShapedCheckBin(), [clash[0], clash[1], ok][..]) == 2)
    }
    Assert(Status(sys, ShapedCheckBin(), ["--dispatch=t6", "--config=ray-t6", ok][..]) == 0)
    // The shipping bin refuses the flag, and a checking bin that links no shapes refuses the run.
    Assert(Status(sys, ShippingConfig(), ["--dispatch=t4", ok][..]) == 2)
    Assert(Status(sys, CheckBin(), ["--dispatch=t4", ok][..]) == 2)
}

test "test262 worker: requests parse, the harness sits beside test/, results are one JSON line with the step's phase" (sys: &System) {
    req := ParseRequest(sys.arena, "{\"id\": 7, \"path\": \"/t262/test/language/x.js\", \"mode\": \"strict\", \"includes\": [\"assert.js\", \"sta.js\"], \"async\": false}") else {
        Assert(false)
        return
    }
    Assert(req.id == "7" && req.path == "/t262/test/language/x.js" && req.mode == "strict" && req.includes.Len() == 2 && !req.is_async)
    Assert(ParseRequest(sys.arena, "not json").IsNone() && ParseRequest(sys.arena, "{\"path\": \"a\"}").IsNone())
    Assert(ParseRequest(sys.arena, "{\"id\":7,\"path\":\"a\",\"async\":\"true\"}").IsNone())
    Assert(HarnessDir(sys.arena, req.path).Must() == "/t262/harness/")
    Assert(HarnessDir(sys.arena, "test/built-ins/a.js").Must() == "harness/")
    Assert(HarnessDir(sys.arena, "C:\\t\\test\\a.js").Must() == "C:\\t\\harness/" && HarnessDir(sys.arena, "a.js").Must() == "harness/")
    for odd in ["", "t", "test", "/test", "é/test/ü.js", "x/atest/b.js"] {
        Assert(HarnessDir(sys.arena, odd).Must().EndsWith("harness/"))
    }
    Assert(HarnessDir(sys.arena, "é/test/ü.js").Must() == "é/harness/" && HarnessDir(sys.arena, "x/atest/b.js").Must() == "harness/")
    pass := FormatResult(sys.arena, &req, &Outcome(pass: true, phase: "", error_type: "", message: "", async_done: false), 3).Must()
    Assert(pass == "{\"id\":7,\"status\":\"pass\",\"phase\":null,\"error_type\":null,\"message\":null,\"async_done\":false,\"ms\":3}")
    done := FormatResult(sys.arena, &req, &Outcome(pass: true, phase: "", error_type: "", message: "", async_done: true), 3).Must()
    Assert(done == "{\"id\":7,\"status\":\"pass\",\"phase\":null,\"error_type\":null,\"message\":null,\"async_done\":true,\"ms\":3}")
    failed := FormatResult(sys.arena, &req, &Outcome(pass: false, phase: "parse", error_type: "SyntaxError", message: "a \"q\"\n", async_done: false), 0).Must()
    Assert(failed == "{\"id\":7,\"status\":\"fail\",\"phase\":\"parse\",\"error_type\":\"SyntaxError\",\"message\":\"a \\\"q\\\"\\u000a\",\"async_done\":false,\"ms\":0}")
}

// 0: pass; 1: a throw in phase runtime; 2: a SyntaxError in phase parse; 3: anything else.
OutcomeCode(o: &Outcome): u32 {
    if o.pass {
        return 0
    }
    if o.phase == "runtime" {
        return 1
    }
    return if o.phase == "parse" && o.error_type == "SyntaxError" { 2 } else { 3 }
}

WorkerEngine(e: mut octavian.Engine, sc: &Scope, p: &WorkerCase into sc) {
    _ = sc
    base := octavian.ClusterOptions.Default()
    job := WorkerJob(sys: p.sys, run: &NoRunArgs, cluster: base, status: atomic.Atomic[u32].New(0))
    var warm_cl: ?octavian.Cluster = none
    var ws := NewWorkerSessionState(base, WorkerClusterResetTests)
    var codes: [3]u32 = [9, 9, 9]
    var idx := 0
    for src in ["3;", "throw 1;", "let = ;"] {
        path := WriteScript(p.sys, p.dir, "test.js", src) else { break }
        quoted := JsonOrNull(p.sys.arena, path) else { break }
        line := p.sys.arena.Fmt("{{\"id\": 1, \"path\": {p}, \"mode\": \"raw\"}}", (p: quoted)) else { break }
        req := ParseRequest(p.sys.arena, line) else { break }
        var o := Failed("", "", "")
        warm_cl = ExecuteTest262Request(mut *e, p.sys.arena, &job, &req, warm_cl, mut ws, mut o)
        codes[idx] = OutcomeCode(&o)
        idx += 1
    }
    CloseOptionalCluster(warm_cl, mut *e)
    p.count.Store(Trunc[u32](Cast[u64](idx)), atomic.Relaxed)
    if idx == 3 && codes[0] == 0 && codes[1] == 1 && codes[2] == 2 {
        p.good.Store(1, atomic.Relaxed)
    }
}

view struct WorkerCase {
    sys: &System
    dir: str
    count: atomic.Atomic[u32]
    good: atomic.Atomic[u32]
}

test "test262 worker steps: a pass, a runtime throw and an early error give pass, phase runtime and phase parse (VT4)" (sys: &System) {
    dir := ScratchDir(sys) else {
        Assert(false)
        return
    }
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    c := WorkerCase(sys: sys, dir: dir, count: atomic.Atomic[u32].New(0), good: atomic.Atomic[u32].New(0))
    octavian.RunWithHeap[&WorkerCase](sys.arena, sys.heap, sys.io, octavian.Options.Default(), &c, WorkerEngine) else {
        Assert(false)
        return
    }
    // relaxed; octavian.RunWithHeap joined the body
    Assert(c.count.Load(atomic.Relaxed) == 3 && c.good.Load(atomic.Relaxed) == 1)
}

AsyncWorkerEngine(e: mut octavian.Engine, sc: &Scope, c: &WorkerCase into sc) {
    _ = sc
    base := octavian.ClusterOptions.Default()
    job := WorkerJob(sys: c.sys, run: &NoRunArgs, cluster: base, status: atomic.Atomic[u32].New(0))
    fs.MakeDirAll(c.sys.io, c.sys.arena.Fmt("{d}/test", (d: c.dir)) else { return }) else { return }
    path := c.sys.arena.Fmt("{d}/test/body.js", (d: c.dir)) else { return }
    line := c.sys.arena.Fmt("{{\"id\":1,\"path\":{p},\"includes\":[\"doneprintHandle.js\"],\"async\":true}}", (p: JsonOrNull(c.sys.arena, path) else { return })) else { return }
    var req := ParseRequest(c.sys.arena, line) else { return }
    missing := Failed("", "", "async test completed without $DONE")
    cases := [
        (src: "Promise.resolve().then(function () { $DONE(); });", want: Outcome(pass: true, phase: "", error_type: "", message: "", async_done: true)),
        (src: "var order=''; setTimeout(function(){order+='a'; Promise.resolve().then(function(){order+='b'});},0); setTimeout(function(){if(order==='pab')$DONE();},0); Promise.resolve().then(function(){order+='p'});", want: Outcome(pass: true, phase: "", error_type: "", message: "", async_done: true)),
        (src: "var id=setTimeout(function(){$DONE('cancelled')},0);clearTimeout(id);setTimeout(function(a,b){if(a.x+b===42)$DONE();},1,{x:40},2);$262.gc();", want: Outcome(pass: true, phase: "", error_type: "", message: "", async_done: true)),
        (src: "setTimeout(function(){throw new TypeError('timer broke')},0);", want: Failed("runtime", "TypeError", "timer broke")),
        (src: "var id=setTimeout($DONE,0);clearTimeout(id);", want: missing),
        (src: "setTimeout(function(){$DONE('watchdog')},1000);$DONE();", want: Outcome(pass: true, phase: "", error_type: "", message: "", async_done: true)),
        (src: "$DONE(); Promise.resolve().then(function () { $DONE('failed\\nlate'); $DONE('ignored'); $DONE(); });", want: Outcome(pass: false, phase: "", error_type: "", message: "Test262Error: failed\nlate", async_done: true)),
        (src: "$DONE('before\\ud800after');", want: Outcome(pass: false, phase: "", error_type: "", message: "Test262Error: before�after", async_done: true)),
        (src: "Promise.resolve().then(function () { print('unrelated'); });", want: missing),
        (src: "print(); print('unrelated\\nTest262:AsyncTestComplete'); print('Test262:AsyncTestComplete\\n'); print('Test262:AsyncTestComplete', '');", want: missing),
        (src: "var converted = false; print({toString: function () { converted = true; return 'Test262:AsyncTestComplete'; }}); if (!converted) throw new Error('missing coercion');", want: missing),
        (src: "print('prefix Test262:AsyncTestFailure: not a failure'); print('\\ud800'); $DONE();", want: Outcome(pass: true, phase: "", error_type: "", message: "", async_done: true)),
        (src: "$DONE(); throw new TypeError('eval broke');", want: Failed("runtime", "TypeError", "eval broke")),
        (src: "function Test262Error(){this.message='custom'} throw new Test262Error();", want: Failed("runtime", "Test262Error", "custom")),
        (src: "var e=new TypeError('original'); e.name='RangeError'; throw e;", want: Failed("runtime", "TypeError", "original")),
        (src: "throw {get constructor(){$262.gc();return URIError},message:'collected'};", want: Failed("runtime", "URIError", "collected")),
        (src: "throw {get constructor(){throw new SyntaxError()},name:'TypeError',message:'original'};", want: Failed("runtime", "", "original")),
        (src: "$DONE(); print({toString: function () { throw new TypeError('conversion broke'); }});", want: Failed("runtime", "TypeError", "conversion broke")),
    ]
    var warm_cl: ?octavian.Cluster = none
    var ws := NewWorkerSessionState(base, WorkerClusterResetTests)
    var matched: u32 = 0
    for x in cases {
        _ = WriteScript(c.sys, c.dir, "test/body.js", x.src) else { break }
        var o := Failed("", "", "")
        warm_cl = ExecuteTest262Request(mut *e, c.sys.arena, &job, &req, warm_cl, mut ws, mut o)
        got := FormatResult(c.sys.arena, &req, &o, 0) else { break }
        want := FormatResult(c.sys.arena, &req, &x.want, 0) else { break }
        if got == want {
            matched += 1
        } else {
            c.sys.Print("test262 async worker for `{src}`: expected {want}\nreceived {got}\n", (src: x.src, want: want, got: got)) else {}
        }
    }
    req.includes.Push("broken.js") else {
        CloseOptionalCluster(warm_cl, mut *e)
        return
    }
    _ = WriteScript(c.sys, c.dir, "test/body.js", "throw new TypeError('body');") else {
        CloseOptionalCluster(warm_cl, mut *e)
        return
    }
    var setup_o := Failed("", "", "")
    warm_cl = ExecuteTest262Request(mut *e, c.sys.arena, &job, &req, warm_cl, mut ws, mut setup_o)
    CloseOptionalCluster(warm_cl, mut *e)
    want_setup := Failed("", "TypeError", "harness broken.js: setup")
    got_setup := FormatResult(c.sys.arena, &req, &setup_o, 0) else { return }
    exp_setup := FormatResult(c.sys.arena, &req, &want_setup, 0) else { return }
    setup_failed := got_setup == exp_setup
    c.count.Store(matched, atomic.Relaxed)
    c.good.Store(if matched == Cast[u32](cases.Len()) && setup_failed { 1 } else { 0 }, atomic.Relaxed)
}

test "test262 async worker: jobs report real print calls without leaking output, spoofing markers or hiding throws" (sys: &System) {
    dir := ScratchDir(sys).Must()
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    harness := sys.arena.Fmt("{d}/harness", (d: dir)).Must()
    fs.MakeDirAll(sys.io, harness).Must()
    // A setup print must not complete the test. The fixture then installs the harness's print protocol.
    _ = WriteScript(sys, harness, "doneprintHandle.js", "print('Test262:AsyncTestComplete'); function $DONE(error) { if (error) print('Test262:AsyncTestFailure:Test262Error: ' + error); else print('Test262:AsyncTestComplete'); }").Must()
    _ = WriteScript(sys, harness, "broken.js", "throw new TypeError('setup');").Must()
    c := WorkerCase(sys: sys, dir: dir, count: atomic.Atomic[u32].New(0), good: atomic.Atomic[u32].New(0))
    octavian.RunWithHeap[&WorkerCase](sys.arena, sys.heap, sys.io, octavian.Options.Default(), &c, AsyncWorkerEngine).Must()
    // relaxed; octavian.RunWithHeap joined the body
    Assert(c.good.Load(atomic.Relaxed) == 1)
}

// A root that links only T4's loop, at oct_front.tuning's id 1 (DispatchT4).
OnlyT4(id: int): ?octavian.FrameLoop {
    return if id == 1 { dispatch.ShapeLoop(1) } else { none }
}

test "each --dispatch spelling asks the root for its own oct_front.tuning id" (sys: &System) {
    dir := ScratchDir(sys) else {
        Assert(false)
        return
    }
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    ok := WriteScript(sys, dir, "ok.js", "1 + 2;").Must()
    var cfg := CheckBin()
    cfg.shape_loop = some(OnlyT4)
    // Only T4's id is linked: t4 and ray-t4 run, every other shape is refused (status 2).
    Assert(Status(sys, cfg, ["--dispatch=t4", ok][..]) == 0 && Status(sys, cfg, ["--config=ray-t4", ok][..]) == 0)
    for other in ["--dispatch=match", "--dispatch=t4p", "--dispatch=t6", "--config=ray-match", "--config=ray-t4p", "--config=ray-t6"] {
        Assert(Status(sys, cfg, [other, ok][..]) == 2)
    }
}

test "L6-04 shell enables shared_memory and runs SharedArrayBuffer + Atomics scripts" (sys: &System) {
    dir := ScratchDir(sys).Must()
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    cfg := ShippingConfig()
    ok_script := WriteScript(sys, dir, "sab.js", "var s = new SharedArrayBuffer(16); var a = new Int32Array(s); Atomics.store(a, 0, 41); if (Atomics.add(a, 0, 1) !== 41 || Atomics.load(a, 0) !== 42) throw new Error('bad'); Atomics.pause();").Must()
    args := [ok_script]
    p := ParseArgs(args[..], &cfg).Must()
    copts := RunClusterOptions(&cfg, &p).Must()
    Assert(copts.shared_memory)
    Assert(Status(sys, cfg, args[..]) == 0)
}

view struct LockdownShellProbe {
    sys: &System
    copts: octavian.ClusterOptions
    ok: atomic.Atomic[u32]
}

LockdownInsideProbe(w: mut octavian.Inside, ok: mut bool) {
    // Evaluate hot functions, loops, closures, and RegExp in lockdown (Ray-only, 0 code regions).
    src := "function hot(n) { var s = 0; for (var i = 0; i < n; i++) s += i; return s; } var re = new RegExp('^(a+)+b$'); if (hot(500) !== 124750 || !re.test('aaaab')) throw new Error('bad'); 42;"
    v := w.Eval("lockdown-probe.js", src) else {
        *ok = false
        return
    }
    w.MicrotaskCheckpoint() else {
        *ok = false
        return
    }
    _ = v
    *ok = !w.HeapLost()
}

LockdownEngineProbe(e: mut octavian.Engine, sc: &Scope, st: &LockdownShellProbe into sc) {
    _ = sc
    var cl := e.NewCluster(st.sys.arena, st.copts) else { return }
    if !cl.Lockdown() || e.CodeRegionCount() != 0 {
        cl.Close(e)
        return
    }
    var inside_ok := false
    _ = cl.Enter(&*e, st.sys.arena, some(13), mut inside_ok, LockdownInsideProbe) else {
        cl.Close(e)
        return
    }
    if inside_ok && cl.Lockdown() && e.CodeRegionCount() == 0 {
        st.ok.Store(1, atomic.Relaxed)
    }
    cl.Close(e)
}

test "L8-29 SX17: --lockdown and --config=lockdown set ClusterOptions.lockdown, keep 0 code regions, and run scripts + test262" (sys: &System) {
    dir := ScratchDir(sys).Must()
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    ship := ShippingConfig()
    chk := CheckBin()

    // 1. Default and --config=ray leave ClusterOptions.lockdown false; --lockdown and --config=lockdown set it true.
    a_def := ["a.js"]
    p_def := ParseArgs(a_def[..], &ship).Must()
    Assert(!RunClusterOptions(&ship, &p_def).Must().lockdown)

    a_ray := ["--config=ray", "a.js"]
    p_ray := ParseArgs(a_ray[..], &ship).Must()
    Assert(!RunClusterOptions(&ship, &p_ray).Must().lockdown)

    for argv in [["--lockdown", "a.js"], ["--config=lockdown", "a.js"], ["--lockdown", "--test262"], ["--config=lockdown", "--test262"]] {
        ps := ParseArgs(argv[..], &ship).Must()
        cs := RunClusterOptions(&ship, &ps).Must()
        Assert(cs.lockdown)

        pc := ParseArgs(argv[..], &chk).Must()
        cc := RunClusterOptions(&chk, &pc).Must()
        Assert(cc.lockdown)
    }

    // Also allow combining --lockdown with checking-only ray-fallback / ray-t4 in octavian_check.
    a_fb_ld := ["--lockdown", "--config=ray-fallback", "a.js"]
    p_fb_ld := ParseArgs(a_fb_ld[..], &chk).Must()
    Assert(RunClusterOptions(&chk, &p_fb_ld).Must().lockdown)

    // 2. Entering a cluster created with RunClusterOptions(--lockdown) and RunClusterOptions(--config=lockdown)
    // enforces Cluster.Lockdown() == true and Engine.CodeRegionCount() == 0 throughout hot execution.
    for argv in [["--lockdown", "a.js"], ["--config=lockdown", "a.js"]] {
        p := ParseArgs(argv[..], &ship).Must()
        copts := RunClusterOptions(&ship, &p).Must()
        st := LockdownShellProbe(sys: sys, copts: copts, ok: atomic.Atomic[u32].New(0))
        octavian.Run[&LockdownShellProbe](sys.arena, sys.io, octavian.Options.Default(), &st, LockdownEngineProbe).Must()
        Assert(st.ok.Load(atomic.Relaxed) == 1)
    }

    // 3. CLI end-to-end exit statuses under --lockdown and --config=lockdown in shipping and checking bins.
    hot_js := WriteScript(sys, dir, "hot.js", "function f(n) { var s = 0; for (var i = 0; i < n; i++) s += i; return s; } if (f(500) !== 124750) throw new Error('bad');").Must()
    throw_js := WriteScript(sys, dir, "throw.js", "throw new TypeError('boom');").Must()
    early_js := WriteScript(sys, dir, "early.js", "let = ;").Must()
    for flag in ["--lockdown", "--config=lockdown"] {
        Assert(Status(sys, ShippingConfig(), [flag, hot_js][..]) == 0)
        Assert(Status(sys, ShippingConfig(), [flag, throw_js][..]) == 1)
        Assert(Status(sys, ShippingConfig(), [flag, early_js][..]) == 3)
        Assert(Status(sys, CheckBin(), [flag, hot_js][..]) == 0)
        Assert(Status(sys, CheckBin(), [flag, throw_js][..]) == 1)
        Assert(Status(sys, CheckBin(), [flag, early_js][..]) == 3)
    }
}

test "L8-30 --proposals and --config=flags-on validation, RunArgs, RunClusterOptions, and --test262 requests" (sys: &System) {
    dir := ScratchDir(sys).Must()
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    ship := ShippingConfig()
    chk := CheckBin()

    ok_js := WriteScript(sys, dir, "ok.js", "1 + 2;").Must()
    throw_js := WriteScript(sys, dir, "throw.js", "throw new TypeError('boom');").Must()
    early_js := WriteScript(sys, dir, "early.js", "let = ;").Must()

    // 1. Every `flag`-status feature from tests/test262/scope.txt is accepted individually and in lists.
    Assert(FlagProposalNames.Len() == 8)
    for feat in FlagProposalNames {
        arg := sys.arena.Fmt("--proposals={f}", (f: feat)).Must()
        args := [arg, ok_js]
        ps := ParseArgs(args[..], &ship).Must()
        Assert(ps.run.proposals == feat && EffectiveProposals(&ps) == feat)
        Assert(RunClusterOptions(&ship, &ps).IsSome())
        Assert(Status(sys, ship, args[..]) == 0)
        Assert(Status(sys, chk, args[..]) == 0)
    }
    full_flag := sys.arena.Fmt("--proposals={p}", (p: AllFlagProposals)).Must()
    Assert(Status(sys, ship, [full_flag, ok_js][..]) == 0)
    Assert(Status(sys, chk, [full_flag, ok_js][..]) == 0)

    // 2. Unknown, non-flag, or malformed --proposals values exit with usage status 2.
    for bad in [
        "--proposals",
        "--proposals=",
        "--proposals=no-such-feature",
        "--proposals=ShadowRealm,no-such-feature",
        "--proposals=ShadowRealm,",
        "--proposals=,ShadowRealm",
        "--proposals=ShadowRealm,,decorators",
        "--proposals=Symbol",
        "--proposals=export-defer",
    ] {
        Assert(Status(sys, ship, [bad, ok_js][..]) == 2)
        Assert(Status(sys, chk, [bad, ok_js][..]) == 2)
    }

    // 3. --config=flags-on sets EffectiveProposals to AllFlagProposals and runs scripts cleanly in shipping and checking bins.
    for cfg in [ship, chk] {
        fo_args := ["--config=flags-on", ok_js]
        p_fo := ParseArgs(fo_args[..], &cfg).Must()
        Assert(EffectiveProposals(&p_fo) == AllFlagProposals)
        Assert(RunClusterOptions(&cfg, &p_fo).IsSome())
        Assert(Status(sys, cfg, ["--config=flags-on", ok_js][..]) == 0)
        Assert(Status(sys, cfg, ["--config=flags-on", throw_js][..]) == 1)
        Assert(Status(sys, cfg, ["--config=flags-on", early_js][..]) == 3)
    }
    Assert(Status(sys, ship, ["--config=unknown-flags-on", ok_js][..]) == 2)
    Assert(Status(sys, chk, ["--config=unknown-flags-on", ok_js][..]) == 2)

    // 4. --test262 JSON requests carry configuration / proposals and reject unknown proposals.
    r_str := ParseRequest(sys.arena, "{\"id\": 10, \"path\": \"a.js\", \"mode\": \"strict\", \"configuration\": \"flags-on\", \"proposals\": \"ShadowRealm,decorators\"}").Must()
    Assert(r_str.configuration == "flags-on" && r_str.proposals == "ShadowRealm,decorators")
    r_arr := ParseRequest(sys.arena, "{\"id\": 11, \"path\": \"a.js\", \"proposals\": [\"ShadowRealm\", \"import-text\"]}").Must()
    Assert(r_arr.proposals == "ShadowRealm,import-text")
    r_cfg_only := ParseRequest(sys.arena, "{\"id\": 12, \"path\": \"a.js\", \"configuration\": \"flags-on\"}").Must()
    Assert(EffectiveRequestProposals(&NoRunArgs, &r_cfg_only) == AllFlagProposals)
    Assert(ParseRequest(sys.arena, "{\"id\": 13, \"path\": \"a.js\", \"proposals\": \"no-such-feature\"}").IsNone())
    Assert(ParseRequest(sys.arena, "{\"id\": 14, \"path\": \"a.js\", \"proposals\": [\"ShadowRealm\", \"no-such-feature\"]}").IsNone())
}

test "L6-27 VT3: --experimental-structs accepted in shipping and checking bins and rejects invalid values with status 2" (sys: &System) {
    dir := ScratchDir(sys).Must()
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    ship := ShippingConfig()
    chk := CheckBin()
    ok_js := WriteScript(sys, dir, "ok.js", "1 + 2;").Must()

    args := ["--experimental-structs", ok_js]
    ps := ParseArgs(args[..], &ship).Must()
    Assert(ps.run.experimental_structs)
    Assert(RunClusterOptions(&ship, &ps).IsSome())
    Assert(Status(sys, ship, args[..]) == 0)
    Assert(Status(sys, chk, args[..]) == 0)

    for bad in ["--experimental-structs=true", "--experimental-structs=1", "--experimental-structs="] {
        Assert(Status(sys, ship, [bad, ok_js][..]) == 2)
        Assert(Status(sys, chk, [bad, ok_js][..]) == 2)
    }
}

test "L8-06 VT3: --spectre-index-mask accepted in shipping and checking bins and rejects invalid values with status 2" (sys: &System) {
    dir := ScratchDir(sys).Must()
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    ship := ShippingConfig()
    chk := CheckBin()
    ok_js := WriteScript(sys, dir, "ok.js", "var a = [1, 2, 3]; if (a[1] !== 2) throw new Error('bad');").Must()

    args := ["--spectre-index-mask", ok_js]
    ps := ParseArgs(args[..], &ship).Must()
    Assert(ps.run.spectre_index_mask)
    Assert(Status(sys, ship, args[..]) == 0)
    Assert(Status(sys, chk, args[..]) == 0)
    Assert(Status(sys, ship, ["--help"][..]) == 0)

    for bad in ["--spectre-index-mask=true", "--spectre-index-mask=1", "--spectre-index-mask="] {
        Assert(Status(sys, ship, [bad, ok_js][..]) == 2)
        Assert(Status(sys, chk, [bad, ok_js][..]) == 2)
    }
}

test "L6-22 ParseRequest parses canBlock and CanBlockIsFalse/CanBlockIsTrue flags" (sys: &System) {
    r_def := ParseRequest(sys.arena, "{\"id\": 1, \"path\": \"a.js\"}").Must()
    Assert(r_def.can_block)

    r_false := ParseRequest(sys.arena, "{\"id\": 2, \"path\": \"a.js\", \"canBlock\": false}").Must()
    Assert(!r_false.can_block)

    r_true := ParseRequest(sys.arena, "{\"id\": 3, \"path\": \"a.js\", \"canBlock\": true}").Must()
    Assert(r_true.can_block)

    r_flag_f := ParseRequest(sys.arena, "{\"id\": 4, \"path\": \"a.js\", \"flags\": [\"onlyStrict\", \"CanBlockIsFalse\"]}").Must()
    Assert(!r_flag_f.can_block)

    r_flag_t := ParseRequest(sys.arena, "{\"id\": 5, \"path\": \"a.js\", \"flags\": [\"CanBlockIsTrue\"]}").Must()
    Assert(r_flag_t.can_block)

    Assert(ParseRequest(sys.arena, "{\"id\": 6, \"path\": \"a.js\", \"canBlock\": \"false\"}").IsNone())
    Assert(ParseRequest(sys.arena, "{\"id\": 7, \"path\": \"a.js\", \"flags\": [\"CanBlockIsFalse\", \"CanBlockIsTrue\"]}").IsNone())
    Assert(ParseRequest(sys.arena, "{\"id\": 8, \"path\": \"a.js\", \"canBlock\": true, \"flags\": [\"CanBlockIsFalse\"]}").IsNone())
}

view struct L622TestArg {
    sys: &System
    dir: str
    ok: atomic.Atomic[u32]
    fail_step: atomic.Atomic[u32]
}

L622WorkerBody(e: mut octavian.Engine, sc: &Scope, arg: &L622TestArg into sc) {
    _ = sc
    sys := arg.sys
    dir := arg.dir
    base_cluster := octavian.ClusterOptions.Default()
    job := WorkerJob(sys: sys, run: &NoRunArgs, cluster: base_cluster, status: atomic.Atomic[u32].New(0))

    // (a) Global isolation across consecutive requests in one warm cluster, plus (b) CanBlock propagation.
    p1 := WriteScript(sys, dir, "test/req1.js", "var __leaked = 42; __leaked_sloppy = 99; Array.prototype.__leaked_proto = 7; if (__leaked !== 42 || __leaked_sloppy !== 99 || Array.prototype.__leaked_proto !== 7) throw new Error('set failed');") else {
        arg.fail_step.Store(101, atomic.Relaxed)
        return
    }
    p2 := WriteScript(sys, dir, "test/req2.js", "if (typeof __leaked !== 'undefined' || typeof __leaked_sloppy !== 'undefined' || Array.prototype.__leaked_proto !== undefined) throw new Error('leaked');") else {
        arg.fail_step.Store(102, atomic.Relaxed)
        return
    }
    p3 := WriteScript(sys, dir, "test/req3.js", "if (incVal !== 7) throw new Error('missing include');") else {
        arg.fail_step.Store(103, atomic.Relaxed)
        return
    }
    p4 := WriteScript(sys, dir, "test/req4.js", "$DONE();") else {
        arg.fail_step.Store(104, atomic.Relaxed)
        return
    }

    q1 := JsonOrNull(sys.arena, p1) else {
        arg.fail_step.Store(105, atomic.Relaxed)
        return
    }
    q2 := JsonOrNull(sys.arena, p2) else {
        arg.fail_step.Store(106, atomic.Relaxed)
        return
    }
    q3 := JsonOrNull(sys.arena, p3) else {
        arg.fail_step.Store(107, atomic.Relaxed)
        return
    }
    q4 := JsonOrNull(sys.arena, p4) else {
        arg.fail_step.Store(108, atomic.Relaxed)
        return
    }

    s1 := sys.arena.Fmt("{{\"id\":1,\"path\":{p},\"mode\":\"sloppy\",\"canBlock\":false}}", (p: q1)) else {
        arg.fail_step.Store(109, atomic.Relaxed)
        return
    }
    s2 := sys.arena.Fmt("{{\"id\":2,\"path\":{p},\"mode\":\"sloppy\",\"canBlock\":true}}", (p: q2)) else {
        arg.fail_step.Store(110, atomic.Relaxed)
        return
    }
    s3 := sys.arena.Fmt("{{\"id\":3,\"path\":{p},\"mode\":\"strict\",\"includes\":[\"inc.js\"],\"flags\":[\"CanBlockIsFalse\"]}}", (p: q3)) else {
        arg.fail_step.Store(111, atomic.Relaxed)
        return
    }
    s4 := sys.arena.Fmt("{{\"id\":4,\"path\":{p},\"mode\":\"sloppy\",\"includes\":[\"doneprintHandle.js\"],\"async\":true,\"flags\":[\"CanBlockIsTrue\"]}}", (p: q4)) else {
        arg.fail_step.Store(112, atomic.Relaxed)
        return
    }

    req1 := ParseRequest(sys.arena, s1) else {
        arg.fail_step.Store(113, atomic.Relaxed)
        return
    }
    req2 := ParseRequest(sys.arena, s2) else {
        arg.fail_step.Store(114, atomic.Relaxed)
        return
    }
    req3 := ParseRequest(sys.arena, s3) else {
        arg.fail_step.Store(115, atomic.Relaxed)
        return
    }
    req4 := ParseRequest(sys.arena, s4) else {
        arg.fail_step.Store(116, atomic.Relaxed)
        return
    }

    var warm_cl: ?octavian.Cluster = none
    var ws := NewWorkerSessionState(base_cluster, WorkerClusterResetTests)
    var o1 := Failed("", "", "")
    warm_cl = ExecuteTest262Request(mut *e, sys.arena, &job, &req1, warm_cl, mut ws, mut o1)
    if !o1.pass || ws.last_can_block {
        sys.Print("L6-22 step 1 fail: pass={p} cb={cb} et={et} msg={m}\n", (p: o1.pass, cb: ws.last_can_block, et: o1.error_type, m: o1.message)) else {}
        CloseOptionalCluster(warm_cl, mut *e)
        arg.fail_step.Store(1, atomic.Relaxed)
        return
    }
    cid1 := ws.last_cluster_id

    var o2 := Failed("", "", "")
    warm_cl = ExecuteTest262Request(mut *e, sys.arena, &job, &req2, warm_cl, mut ws, mut o2)
    if !o2.pass || !ws.last_can_block || ws.last_cluster_id != cid1 {
        sys.Print("L6-22 step 2 fail: pass={p} cb={cb} et={et} msg={m}\n", (p: o2.pass, cb: ws.last_can_block, et: o2.error_type, m: o2.message)) else {}
        CloseOptionalCluster(warm_cl, mut *e)
        arg.fail_step.Store(2, atomic.Relaxed)
        return
    }

    var o3 := Failed("", "", "")
    warm_cl = ExecuteTest262Request(mut *e, sys.arena, &job, &req3, warm_cl, mut ws, mut o3)
    if !o3.pass || ws.last_can_block || ws.last_cluster_id != cid1 {
        sys.Print("L6-22 step 3 fail: pass={p} cb={cb} et={et} msg={m}\n", (p: o3.pass, cb: ws.last_can_block, et: o3.error_type, m: o3.message)) else {}
        CloseOptionalCluster(warm_cl, mut *e)
        arg.fail_step.Store(3, atomic.Relaxed)
        return
    }

    var o4 := Failed("", "", "")
    warm_cl = ExecuteTest262Request(mut *e, sys.arena, &job, &req4, warm_cl, mut ws, mut o4)
    if !o4.pass || !o4.async_done || !ws.last_can_block || ws.last_cluster_id != cid1 || ws.resets != 0 || ws.tests_in_cluster != 4 {
        sys.Print("L6-22 step 4 fail: pass={p} done={d} cb={cb} et={et} msg={m}\n", (p: o4.pass, d: o4.async_done, cb: ws.last_can_block, et: o4.error_type, m: o4.message)) else {}
        CloseOptionalCluster(warm_cl, mut *e)
        arg.fail_step.Store(4, atomic.Relaxed)
        return
    }
    CloseOptionalCluster(warm_cl, mut *e)

    // (c) Multi-request cluster reset cycle (threshold = 2 across 5 requests).
    var reset_cl: ?octavian.Cluster = none
    var rws := NewWorkerSessionState(base_cluster, 2)
    var prev_cid: u32 = 0
    for step in 0..5 {
        var r_out := Failed("", "", "")
        cur_req := if step == 0 { &req1 } else { &req2 }
        reset_cl = ExecuteTest262Request(mut *e, sys.arena, &job, cur_req, reset_cl, mut rws, mut r_out)
        if !r_out.pass {
            CloseOptionalCluster(reset_cl, mut *e)
            arg.fail_step.Store(10 + Trunc[u32](Cast[u64](step)), atomic.Relaxed)
            return
        }
        if step == 0 {
            prev_cid = rws.last_cluster_id
        } else if step == 1 {
            if rws.last_cluster_id != prev_cid || rws.resets != 0 || rws.tests_in_cluster != 2 {
                CloseOptionalCluster(reset_cl, mut *e)
                arg.fail_step.Store(21, atomic.Relaxed)
                return
            }
        } else if step == 2 {
            if rws.last_cluster_id == prev_cid || rws.resets != 1 || rws.tests_in_cluster != 1 {
                CloseOptionalCluster(reset_cl, mut *e)
                arg.fail_step.Store(22, atomic.Relaxed)
                return
            }
            prev_cid = rws.last_cluster_id
        } else if step == 3 {
            if rws.last_cluster_id != prev_cid || rws.resets != 1 || rws.tests_in_cluster != 2 {
                CloseOptionalCluster(reset_cl, mut *e)
                arg.fail_step.Store(23, atomic.Relaxed)
                return
            }
        } else if step == 4 {
            if rws.last_cluster_id == prev_cid || rws.resets != 2 || rws.tests_in_cluster != 1 {
                CloseOptionalCluster(reset_cl, mut *e)
                arg.fail_step.Store(24, atomic.Relaxed)
                return
            }
        }
    }
    CloseOptionalCluster(reset_cl, mut *e)
    if e.LiveReservations() != 0 {
        arg.fail_step.Store(30, atomic.Relaxed)
        return
    }
    arg.ok.Store(1, atomic.Relaxed)
}

test "L6-22 fresh spawned agent per test262 request: global isolation, CanBlockIsFalse/True, and 1,000-test cluster reset" (sys: &System) {
    // Deterministic 1,000-test reset boundary check.
    Assert(WorkerClusterResetTests == 1000)
    Assert(!ShouldResetWorkerCluster(0, WorkerClusterResetTests))
    Assert(!ShouldResetWorkerCluster(999, WorkerClusterResetTests))
    Assert(ShouldResetWorkerCluster(1000, WorkerClusterResetTests))
    Assert(ShouldResetWorkerCluster(1001, WorkerClusterResetTests))

    dir := ScratchDir(sys).Must()
    defer {
        fs.RemoveAll(sys.io, dir) else {}
    }
    fs.MakeDirAll(sys.io, sys.arena.Fmt("{d}/test", (d: dir)).Must()).Must()
    fs.MakeDirAll(sys.io, sys.arena.Fmt("{d}/harness", (d: dir)).Must()).Must()
    _ = WriteScript(sys, dir, "harness/inc.js", "var incVal = 7;").Must()
    _ = WriteScript(sys, dir, "harness/doneprintHandle.js", "function $DONE(error) { if (error) print('Test262:AsyncTestFailure:Test262Error: ' + error); else print('Test262:AsyncTestComplete'); }").Must()

    arg := L622TestArg(sys: sys, dir: dir, ok: atomic.Atomic[u32].New(0), fail_step: atomic.Atomic[u32].New(0))
    octavian.RunWithHeap[&L622TestArg](sys.arena, sys.heap, sys.io, octavian.Options.Default(), &arg, L622WorkerBody).Must()
    Assert(arg.fail_step.Load(atomic.Relaxed) == 0)
    Assert(arg.ok.Load(atomic.Relaxed) == 1)
}

test "O16 JIT regressions: constant push argument survives OSR and a fixed register transfer" (sys: &System) {
    // On SysV the call reads the constant through a move into the argument register.
    // Check each element so a bad value cannot be hidden by a later computation.
    src := "var arr=[];for(var j=0;j<128;j++)arr.push(200);for(var i=0;i<128;i++)if(arr[i]!==200)throw new Error('push at '+i+': '+arr[i]);"
    Assert(Status(sys, ShippingConfig(), ["--config=helios-o1-forced", "-e", src][..]) == 0)
}

test "O16 JIT regressions: EnterNative js_depth, CallJs Bound/Proxy, CallRuntime String/BigInt, demotion EnterRay, overflow slot offset, CreateClosure captures" (sys: &System) {
    // Exercises 6 critical JIT/RegExp regressions under both
    // `default` (live tier-up + OSR) and `helios-o1-forced`:
    //   1. >10,000 native calls from Helios (EnterNative must decrement js_depth, zero RangeError leak).
    //   2. Helios CallJs on BoundFunction, Proxy, and non-callable.
    //   3. Helios CallRuntime for StringConcat / StringEq / StringNe / BigIntAdd.
    //   4. Helios demotion after 3 deopts preserves EnterRay (no null CodeTable jump from JIT caller).
    //   5. Helios PropKindOwnOverflow reads/writes cell.OverflowSlotOffset (16+8*i, never 8+8*i).
    //   6. Functions with CreateClosure ParentReg/ParentCell captures stay sound on Glint.
    src_native := "function callNative(n){var s=0;for(var i=0;i<n;i++)s+=Math.abs(-1);return s;} if(callNative(12000)!==12000)throw new Error('native_depth');"
    src_call := "function add(a,b){return a+b;} var bnd=add.bind(null,10); var prx=new Proxy(function(x){return x*2;},{}); function cs(fn,x){return fn(x);} for(var i=0;i<20;i++){if(cs(bnd,i)!==10+i)throw new Error('bnd');if(cs(prx,i)!==i*2)throw new Error('prx');} var ok=false; try{cs(42,1);}catch(e){ok=e instanceof TypeError;} if(!ok)throw new Error('nc');"
    src_rt := "function catEq(a,b){var c=a+b;return (c==='%80')&&(c!=='%81');} for(var i=0;i<20;i++){if(!catEq('%','80'))throw new Error('str');} function biAdd(a,b){return a+b;} for(var i=0;i<20;i++){if(biAdd(10n,20n)!==30n)throw new Error('bi');}"
    src_demote := "function same(a,b){if(a===b)return a!==0||1/a===1/b;return a!==a&&b!==b;} function cmp(x,y){return same(x,y);} for(var k=0;k<20;k++){if(!cmp(0,0))throw new Error('demote');}"
    src_ov := "function sumOv(TA,arr){var obj={a:111,b:222,foo:arr.length};var s=0;for(var i=0;i<obj.foo;i++)s+=arr[i];return s;} var arr=[]; for(var j=0;j<128;j++)arr.push(1); var bsum=sumOv.bind(null,Uint16Array); for(var r=0;r<25;r++){if(bsum(arr)!==128)throw new Error('ov');}"
    src_cap := "function makeNested(){let pos=0;const inc=()=>{pos+=1;};const run=()=>{inc();};run();return pos;} for(var i=0;i<15;i++){if(makeNested()!==1)throw new Error('cap');}"
    srcs := [src_native, src_call, src_rt, src_demote, src_ov, src_cap]
    for cfg in ["--config=default", "--config=helios-o1-forced"] {
        for s in srcs {
            Assert(Status(sys, ShippingConfig(), [cfg, "-e", s][..]) == 0)
        }
    }
}

test "O16 review [B-2]/[B-3]: Helios SpreadInto, outer-loop OSR, >128-arg CallJs, and SharedStruct without new" (sys: &System) {
    // Hot Helios function executing `[...arr]` (`Op.SpreadInto`).
    src_spread := "function spreadCopy(a){return [0,...a,4];} for(var i=0;i<30;i++){var r=spreadCopy([1,2,3]);if(r.length!==5||r[0]!==0||r[1]!==1||r[3]!==3||r[4]!==4)throw new Error('spread:'+r.join(','));}"
    // Inner hot loop OSR nested inside an outer `for..of` and a closure-capturing outer loop.
    src_osr := "function outerForOf(items){var sum=0;for(var x of items){var acc=0;for(var i=0;i<2500;i++)acc+=x;sum+=acc;}return sum;} if(outerForOf([1,2,3])!==15000)throw new Error('forof'); function outerClosure(n){var fns=[];for(var k=0;k<n;k++){let c=k;let s=0;for(var i=0;i<2500;i++)s+=c;fns.push(()=>c+s);}return fns[0]()+fns[1]()+fns[2]();} if(outerClosure(3)!==7503)throw new Error('closure');"
    // Calling a Bound/Proxy function with 140 args (>128) from hot Helios code.
    src_140 := "function sumArgs(){var s=0;for(var i=0;i<arguments.length;i++)s+=arguments[i];return s;} var bnd=sumArgs.bind(null,1000); var prx=new Proxy(sumArgs,{}); var args=[]; for(var a=0;a<140;a++)args.push('1'); var call140=new Function('fn','return fn('+args.join(',')+');'); for(var i=0;i<25;i++){if(call140(bnd)!==1140)throw new Error('bnd140');if(call140(prx)!==140)throw new Error('prx140');}"
    // Calling a SharedStruct constructor without `new` from hot Helios code throws TypeError (not InternalError).
    src_ss := "shared struct S { x; } function callNoNew(c){try{c();return 'none';}catch(e){return e.name;}} for(var i=0;i<30;i++){var nm=callNoNew(S);if(nm!=='TypeError')throw new Error('ss:'+nm);}"
    for cfg in ["--config=default", "--config=helios-o1-forced"] {
        Assert(Status(sys, ShippingConfig(), [cfg, "-e", src_spread][..]) == 0)
        Assert(Status(sys, ShippingConfig(), [cfg, "-e", src_osr][..]) == 0)
        Assert(Status(sys, ShippingConfig(), [cfg, "-e", src_140][..]) == 0)
        Assert(Status(sys, ShippingConfig(), ["--experimental-structs", cfg, "-e", src_ss][..]) == 0)
    }
}

test "shell rejects multiple inline sources or flags without an entry" (sys: &System) {
    Assert(Status(sys, ShippingConfig(), ["-e", "1", "--eval=2"][..]) == 2)
    Assert(Status(sys, ShippingConfig(), ["--eval=1", "-e", "2"][..]) == 2)
    Assert(Status(sys, ShippingConfig(), ["--module"][..]) == 2)
    Assert(Status(sys, ShippingConfig(), ["--inspect"][..]) == 2)
}
