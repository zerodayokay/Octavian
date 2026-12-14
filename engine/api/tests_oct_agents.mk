// Why: octavian:agents spawn/post/call/scope/isolated/share semantics and proposal flags need end-to-end API coverage.
// What: tests for ClusterOptions defaults, ParseClusterProposals, CanBlock, SpawnEvalFull, RunAgentWith, octavian:agents module gating, queueLimit backpressure, scope pools, isolated(f), and post serialization.
// How: runs multi-agent clusters checking non-blocking calls, zero-copy large-string sharing, and AgentTerminatedError on shutdown.

import oct_exec.runtime
import oct_heap.word
import std.dyn

struct NonSendCtx {
    cell: Cell[int]
    ran: bool
    can_block: bool
    eval_ok: bool
}

struct EnterFlagsCheck {
    mask: u32
    can_block: bool
    ok: bool
}

BodyCheckCanBlock(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    var bits: u64 = 0
    if w.CanBlock() {
        bits = bits | 1
    }
    if sess.CanBlock() {
        bits = bits | 2
    }
    sess.SetResult(bits)
}

BodyEnterCheckFlags(w: mut Inside, out: mut EnterFlagsCheck) {
    out.can_block = w.CanBlock()
    out.ok = w.AgentsModule() && w.ExperimentalStructs() && (w.Proposals() == out.mask)
}

BridgeCheckNonSend(bridge: mut AgentBridge, c: mut NonSendCtx) {
    c.ran = true
    c.can_block = bridge.CanBlock()
    st := bridge.Eval("c.js", "print('ok');")
    c.eval_ok = st.ok
    c.cell.Store(c.cell.Load() + 32)
}

struct OptsBodyArg {
    a: &Arena
    io: Io
    mask: u32
    ok: bool
    fail_step: int
}

// CanBlock reads a live registry slot. The tiny worker can finish and release
// that slot before SpawnAgent returns to the parent. Hold it in Starting until
// the parent has read the flag, then check both worker-side getters on exit.
CheckCanBlockWhileLive(e: mut Engine, cl: mut Cluster, io: Io, enabled: bool): int {
    gate := e.AllocStartGate() else { return 1 }
    defer e.FreeStartGate(gate)
    var opts := AgentSpawnOptions.Default()
    opts.can_block = enabled
    opts.start_gate_id = some(gate)
    agent := cl.SpawnAgent(&*e, opts, 0, BodyCheckCanBlock) else { return 2 }
    defer agent.Close()
    entered := e.WaitStartGateEntered(gate)
    observed := agent.CanBlock(&*e)
    e.ReleaseStartGate(gate)
    exit := agent.Wait(&*e, io) else { none }
    if !entered { return 3 }
    flag := observed else { return 4 }
    if flag != enabled { return 5 }
    record := exit else { return 6 }
    expected := if enabled { u64(3) } else { u64(0) }
    if record.result_word != expected { return 7 }
    return 0
}

RunOptionsAndCanBlockBody(e: mut Engine, sc: &Scope, arg: mut OptsBodyArg) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.agents_module = true
    copts.experimental_structs = true
    copts.proposals = arg.mask
    var cl := e.NewCluster(arg.a, copts) else {
        arg.fail_step = 1
        return
    }
    defer cl.Close(e)

    if !cl.AgentsModule() || !cl.ExperimentalStructs() || cl.Proposals() != arg.mask {
        arg.fail_step = 2
        return
    }

    // Inside.CanBlock in Enter is true.
    var ef := EnterFlagsCheck(mask: arg.mask, can_block: false, ok: false)
    _ = cl.Enter(&*e, arg.a, some(11), mut ef, BodyEnterCheckFlags) else {
        arg.fail_step = 3
        return
    }
    if !ef.can_block || !ef.ok {
        arg.fail_step = 4
        return
    }

    for enabled in [true, false] {
        step := CheckCanBlockWhileLive(e, mut cl, arg.io, enabled)
        if step != 0 {
            arg.fail_step = (if enabled { 20 } else { 30 }) + step
            return
        }
    }

    var sopts_true := AgentSpawnOptions.Default()
    sopts_true.can_block = true
    // Cluster.SpawnEvalFull with >4 KiB source + harness include + async $DONE.
    var big_src := List[u8].New(arg.a)
    pad := "// padding line for >4KiB SpawnEvalFull check\n"
    for _ in 0..110 {
        for b in pad.AsBytes() {
            _ = big_src.Push(b) else {}
        }
    }
    tail := "if (incAdd(20, 22) === 42) { print('Test262:AsyncTestComplete'); }\n"
    for b in tail.AsBytes() {
        _ = big_src.Push(b) else {}
    }
    src_str := str.From(big_src.Items()) else { "" }
    if src_str.AsBytes().Len() <= 4096 {
        arg.fail_step = 15
        return
    }

    var incs: [1]SpawnEvalInclude = [
        SpawnEvalInclude(name: "harness.js", source: "function incAdd(a, b) { return a + b; }"),
    ]
    req := SpawnEvalRequest(
        source_name: "big_async.js",
        source: src_str,
        includes: &incs,
        is_async: true,
        is_module: false,
        capture_output: false,
    )
    var sopts_false := AgentSpawnOptions.Default()
    sopts_false.can_block = false
    ev_out := cl.SpawnEvalFull(&*e, arg.a, sopts_false, req) else {
        arg.fail_step = 16
        return
    }
    if !ev_out.pass || !ev_out.async_done || ev_out.can_block {
        arg.fail_step = 17
        return
    }

    // Cluster.RunAgentWith[C] using non-Send local context C.
    var ctx := NonSendCtx(cell: Cell.New(10), ran: false, can_block: false, eval_ok: false)
    _ = cl.RunAgentWith[NonSendCtx](&*e, arg.a, sopts_true, mut ctx, BridgeCheckNonSend) else {
        arg.fail_step = 18
        return
    }
    if !ctx.ran || !ctx.can_block || !ctx.eval_ok || ctx.cell.Load() != 42 {
        arg.fail_step = 19
        return
    }
    arg.ok = true
}

test "L6-08: ClusterOptions seams, ParseClusterProposals, CanBlock getters, SpawnEvalFull & RunAgentWith" (sys: &System) {
    def := ClusterOptions.Default()
    Assert(!def.agents_module)
    Assert(!def.experimental_structs)
    Assert(def.proposals == 0)
    mask := ParseClusterProposals("shadow-realm, decorators ,import-defer,await-dictionary")
    Assert((mask & ProposalShadowRealm) != 0)
    Assert((mask & ProposalDecorators) != 0)
    Assert((mask & ProposalImportDefer) != 0)
    Assert((mask & ProposalAwaitDictionary) != 0)
    Assert((mask & ProposalImportText) == 0)

    var arg := OptsBodyArg(a: sys.arena, io: sys.io, mask: mask, ok: false, fail_step: 0)
    RunWithHeap[mut OptsBodyArg](sys.arena, sys.heap, sys.io, Options.Default(), mut arg, RunOptionsAndCanBlockBody) else {
        Assert(false)
    }
    if arg.fail_step != 0 {
        sys.PrintErr("cluster options failure at step {step}\n", (step: arg.fail_step)) else {}
    }
    Assert(arg.fail_step == 0)
    Assert(arg.ok)
}

// Throw the actual specifier so a missing resolver cannot pass this test.
RejectAgentSpecifier(
    host: ?dyn.SharedRef, ctx: u64, env: mut runtime.Env, referrer: u32,
    spec: word.Value, attrs: word.Value, id: mut u32,
): runtime.HostModuleStatus {
    _ = host
    _ = ctx
    _ = referrer
    _ = attrs
    _ = id
    env.s.agent_cx.pending = spec
    return runtime.HostModuleStatus.Throw
}

InstallRejectingResolver(w: mut Inside) {
    w.SetHostModuleHooks(some(runtime.HostModuleHooks(
        host: none, ctx: 0, resolve_module: some(RejectAgentSpecifier), load_module: none,
        init_import_meta: none, import_dynamic: none, ensure_can_compile_strings: none,
    )))
}

struct ImportTestState {
    a: &Arena
    setup_ok: bool
    ok: bool
    forwarded: bool
    fail_step: int
}

EnterImportOnBody(w: mut Inside, out: mut ImportTestState) {
    InstallRejectingResolver(w)
    ns := w.ImportModule("octavian:agents") else { return }
    if word.IsObject(ns) {
        w.DefineGlobalValue("ns", ns) else {}
        _ = w.Eval("check.js", """
            if (typeof ns.Agent.spawn !== 'function') throw 'no Agent.spawn';
            if (typeof ns.share !== 'function') throw 'no share';
            if (typeof ns.isShared !== 'function') throw 'no isShared';
            if (typeof ns.isolated !== 'function') throw 'no isolated';
            if (typeof ns.scope !== 'function') throw 'no scope';
            if (typeof ns.hardwareConcurrency !== 'function') throw 'no hwConcurrency';
            if (typeof ns.self !== 'object') throw 'no self';
            if ('Mutex' in ns || 'Condition' in ns || 'shared' in ns) throw 'L-273 violation';
            print('ok');
        """) else { return }
        out.ok = (str.From(w.Output()) else { "" }) == "ok\n"
    }
}

EnterImportOffBody(w: mut Inside, out: mut ImportTestState) {
    InstallRejectingResolver(w)
    _ = w.ImportModule("octavian:agents") else {
        thrown := w.TakeException()
        text := w.ReadJsString(w.a, thrown) else { return }
        out.forwarded = (text else { "" }) == "octavian:agents"
        return
    }
}

RunImportHookBody(e: mut Engine, sc: &Scope, st: mut ImportTestState) {
    _ = sc
    var opts_on := ClusterOptions.Default()
    opts_on.agents_module = true
    var cl_on := e.NewCluster(st.a, opts_on) else {
        st.fail_step = 1
        return
    }
    _ = cl_on.Enter(&*e, st.a, some(21), st, EnterImportOnBody) else {
        cl_on.Close(e)
        st.fail_step = 2
        return
    }
    cl_on.Close(e)

    var opts_off := ClusterOptions.Default()
    opts_off.agents_module = false
    var cl_off := e.NewCluster(st.a, opts_off) else {
        st.fail_step = 3
        return
    }
    _ = cl_off.Enter(&*e, st.a, some(22), st, EnterImportOffBody) else {
        cl_off.Close(e)
        st.fail_step = 4
        return
    }
    cl_off.Close(e)
    st.setup_ok = true
}

test "L6-08: import octavian:agents resolves synthetically when agents_module is on and forwards when off" (sys: &System) {
    var st := ImportTestState(a: sys.arena, setup_ok: false, ok: false, forwarded: false, fail_step: 0)
    RunWithHeap[mut ImportTestState](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunImportHookBody) else {
        Assert(false)
    }
    Assert(st.fail_step == 0)
    Assert(st.setup_ok)
    Assert(st.ok)
    Assert(st.forwarded)
}

struct BridgeDiag {
    a: &Arena
    ok: bool
    fail_step: int
}

BridgeRunA16(bridge: mut AgentBridge, diag: mut BridgeDiag) {
    if !bridge.ExposeOctAgents("la") {
        diag.fail_step = 1
        return
    }

    // A16 Test 1: spinning target + call returns Promise immediately without blocking caller.
    var s1 := bridge.Eval("a16_1.js", """
        var nextRan = false;
        var callErrName = '';
        la.Agent.spawn("self.onmessage = function() { while (true) {} };", { keepAlive: true }).then(function(w) {
            w.post(1);
            var p = w.call(function() { return 1; });
            nextRan = true;
            w.terminate();
            p.then(function() {}, function(err) {
                callErrName = err && err.name ? err.name : String(err);
            });
        });
    """)
    if !s1.ok || !bridge.PumpAsync() {
        diag.fail_step = 2
        return
    }
    var chk1 := bridge.Eval("a16_1_chk.js", "if (!nextRan || callErrName !== 'AgentTerminatedError') throw new Error(nextRan + ':' + callErrName);")
    if !chk1.ok {
        diag.fail_step = 3
        return
    }

    // A16 Test 2: fill queueLimit -> post throws RangeError, call waits until target drains -> resolves.
    var s2 := bridge.Eval("a16_2.js", """
        var postThrewRange = false;
        var callResolved = false;
        var callResult = 0;
        var w2 = null;
        la.Agent.spawn(
            "self.onmessage = function(e) { " +
            "  if (typeof e.data === 'number' && e.data > 0) { " +
            "    var s = 0; for (var k = 0; k < e.data; k++) { s += k; } " +
            "  } " +
            "}; function ping() { return 1; }",
            { keepAlive: true, queueLimit: 96 }
        ).then(function(w) {
            w2 = w;
            return w.call("ping");
        }).then(function() {
            w2.post(200000);
            for (var i = 0; i < 64; i++) {
                try {
                    w2.post("0123456789abcdef0123456789abcdef");
                } catch (err) {
                    if (err instanceof RangeError) {
                        postThrewRange = true;
                        break;
                    }
                    throw err;
                }
            }
            if (!postThrewRange) throw new Error("post never threw RangeError");
            var pCall = w2.call(function(n) { return n + 1; }, 41);
            pCall.then(function(v) {
                callResolved = true;
                callResult = v;
                w2.terminate();
            });
            if (callResolved) throw new Error("call resolved before drain");
        });
    """)
    if !s2.ok || !bridge.PumpAsync() {
        diag.fail_step = 4
        return
    }
    var chk2 := bridge.Eval("a16_2_chk.js", "if (!postThrewRange || !callResolved || callResult !== 42) throw new Error('failed');")
    if !chk2.ok {
        diag.fail_step = 5
        return
    }
    diag.ok = true
}

RunA16Body(e: mut Engine, sc: &Scope, diag: mut BridgeDiag) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.agents_module = true
    copts.shared_memory = true
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step = 10
        return
    }
    defer cl.Close(e)

    _ = cl.RunAgentWith[BridgeDiag](&*e, diag.a, AgentSpawnOptions.Default(), diag, BridgeRunA16) else {
        diag.fail_step = 11
        return
    }
}

test "L6-08 A16: agent.call into spinning target never blocks caller and post/call obey queueLimit" (sys: &System) {
    var diag := BridgeDiag(a: sys.arena, ok: false, fail_step: 0)
    RunWithHeap[mut BridgeDiag](sys.arena, sys.heap, sys.io, Options.Default(), mut diag, RunA16Body) else {
        Assert(false)
    }
    Assert(diag.fail_step == 0)
    Assert(diag.ok)
}

BridgeRunA17AndA11(bridge: mut AgentBridge, diag: mut BridgeDiag) {
    if !bridge.ExposeOctAgents("la") {
        diag.fail_step = 1
        return
    }

    // A11: isolated(f) debug counter.
    var s_iso := bridge.Eval("a11.js", """
        function twice(x) { return x * 2; }
        var f1 = la.isolated(twice);
        var f2 = la.isolated(twice);
        if (f1 !== f2) throw new Error("isolated identity mismatch");
    """)
    if !s_iso.ok {
        diag.fail_step = 2
        return
    }
    iso_st := bridge.IsolatedCacheStats()
    if iso_st.misses != 1 || iso_st.hits < 1 {
        diag.fail_step = 3
        return
    }

    // A17: scope pool concurrent tasks see same published argument on different pool workers,
    // and sequential task reuses an existing pool worker.
    var s_sc := bridge.Eval("a17.js", """
        var a17Out = null;
        var sharedArg = la.share({ kind: "a17", base: 10 });
        la.scope(function(s) {
            var t1 = s.run(function(arg) {
                poolUses = (typeof poolUses === "undefined" ? 0 : poolUses) + 1;
                return { uses: poolUses, kind: arg.kind, sum: arg.base + 1 };
            }, sharedArg);
            var t2 = s.run(function(arg) {
                poolUses = (typeof poolUses === "undefined" ? 0 : poolUses) + 1;
                return { uses: poolUses, kind: arg.kind, sum: arg.base + 2 };
            }, sharedArg);
            return Promise.all([t1, t2]).then(function(pair) {
                var t3 = s.run(function(arg) {
                    poolUses = (typeof poolUses === "undefined" ? 0 : poolUses) + 1;
                    return { uses: poolUses, kind: arg.kind, sum: arg.base + 3 };
                }, sharedArg);
                return t3.then(function(third) {
                    return { a: pair[0], b: pair[1], c: third };
                });
            });
        }, { concurrency: 2 }).then(function(res) {
            a17Out = res;
        }, function(err) {
            a17Out = { err: (err && err.message ? err.name + ':' + err.message : String(err)) };
        });
    """)
    if !s_sc.ok || !bridge.PumpAsync() {
        diag.fail_step = 4
        return
    }
    var chk := bridge.Eval("a17_chk.js", """
        var r = a17Out;
        if (!r) throw new Error("missing a17Out");
        if (r.err) throw new Error("scope err: " + r.err);
        if (r.a.kind !== "a17" || r.b.kind !== "a17" || r.c.kind !== "a17") throw new Error("bad kind");
        if (r.a.sum !== 11 || r.b.sum !== 12 || r.c.sum !== 13) throw new Error("bad sums");
        if (r.a.uses !== 1 || r.b.uses !== 1) throw new Error("concurrent tasks did not use distinct workers");
        if (r.c.uses !== 2) throw new Error("sequential task did not reuse worker");
    """)
    if !chk.ok {
        diag.fail_step = 5
        return
    }
    diag.ok = true
}

RunA17Body(e: mut Engine, sc: &Scope, diag: mut BridgeDiag) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.agents_module = true
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step = 10
        return
    }
    defer cl.Close(e)

    _ = cl.RunAgentWith[BridgeDiag](&*e, diag.a, AgentSpawnOptions.Default(), diag, BridgeRunA17AndA11) else {
        diag.fail_step = 11
        return
    }
}

test "L6-08 A17 and A11: scope pool worker reuse/concurrency and isolated cache debug counter" (sys: &System) {
    var diag := BridgeDiag(a: sys.arena, ok: false, fail_step: 0)
    RunWithHeap[mut BridgeDiag](sys.arena, sys.heap, sys.io, Options.Default(), mut diag, RunA17Body) else {
        Assert(false)
    }
    Assert(diag.fail_step == 0)
    Assert(diag.ok)
}

BridgeRunSz8AndTd(bridge: mut AgentBridge, diag: mut BridgeDiag) {
    if !bridge.ExposeOctAgents("la") {
        diag.fail_step = 1
        return
    }

    // SZ8 Tests 1 & 2: share(obj) sent by post arrives as copy; 1 MiB string sent by post copies zero string bytes.
    var s1 := bridge.Eval("sz8.js", """
        var sz8CopyOk = false;
        var sz8StrLen = 0;
        var sz8Obj = la.share({ key: "sz8", n: 99 });
        var big = "a";
        for (var i = 0; i < 20; i++) big = big + big;
        var bigStr = big;

        la.Agent.spawn(
            "var gotObj = null; " +
            "var gotStrLen = 0; " +
            "self.onmessage = function(ev) { " +
            "  if (typeof ev.data === 'string') { gotStrLen = ev.data.length; } " +
            "  else { gotObj = ev.data; } " +
            "}; " +
            "function verifyCopy(orig) { " +
            "  return gotObj !== orig && gotObj !== null && gotObj.key === 'sz8' && gotObj.n === 99; " +
            "} " +
            "function readLen() { return gotStrLen; }",
            { keepAlive: true }
        ).then(function(w) {
            w.post(sz8Obj);
            w.post(bigStr);
            return Promise.all([
                w.call("verifyCopy", sz8Obj),
                w.call("readLen")
            ]).then(function(res) {
                sz8CopyOk = res[0];
                sz8StrLen = res[1];
                return w.terminate();
            });
        });
    """)
    if !s1.ok || !bridge.PumpAsync() {
        diag.fail_step = 2
        return
    }
    pstats := bridge.PostSerializeStats()
    if pstats.copied_string_bytes != 0 || pstats.public_refs < 1 {
        diag.fail_step = 3
        return
    }
    var chk1 := bridge.Eval("sz8_chk.js", """
        if (!sz8CopyOk) throw new Error("share(obj) sent by post did not arrive as distinct copy");
        if (sz8StrLen !== 1048576) throw new Error("bad 1 MiB string length: " + sz8StrLen);
    """)
    if !chk1.ok {
        diag.fail_step = 4
        return
    }

    // Teardown steps 6 & 7: pending async call rejects with AgentTerminatedError on callee terminate.
    var s2 := bridge.Eval("td67.js", """
        var tdErrName = '';
        la.Agent.spawn(
            "function hang() { return new Promise(function() {}); }",
            { keepAlive: true }
        ).then(function(w) {
            var p = w.call("hang");
            p.then(function() {}, function(err) { tdErrName = err.name; });
            w.terminate();
        });
    """)
    if !s2.ok || !bridge.PumpAsync() {
        diag.fail_step = 5
        return
    }
    var chk2 := bridge.Eval("td67_chk.js", "if (tdErrName !== 'AgentTerminatedError') throw new Error(tdErrName);")
    if !chk2.ok {
        diag.fail_step = 6
        return
    }
    diag.ok = true
}

RunSz8Body(e: mut Engine, sc: &Scope, diag: mut BridgeDiag) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.agents_module = true
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step = 10
        return
    }
    defer cl.Close(e)

    _ = cl.RunAgentWith[BridgeDiag](&*e, diag.a, AgentSpawnOptions.Default(), diag, BridgeRunSz8AndTd) else {
        diag.fail_step = 11
        return
    }
}

test "L6-08 SZ8 and teardown steps 6 and 7: post share copy, zero-copy 1 MiB string, and AgentTerminatedError" (sys: &System) {
    var diag := BridgeDiag(a: sys.arena, ok: false, fail_step: 0)
    RunWithHeap[mut BridgeDiag](sys.arena, sys.heap, sys.io, Options.Default(), mut diag, RunSz8Body) else {
        Assert(false)
    }
    Assert(diag.fail_step == 0)
    Assert(diag.ok)
}
