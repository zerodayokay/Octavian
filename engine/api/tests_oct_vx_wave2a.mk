// Why: Embedder limits and replay hooks must work across clusters and spawned agents.
// What: End-to-end memory, lockdown, RegExp and replay checks.
// How: Exercise the host entry points with real agent state and observe each result.
// Verifies hard Halo `memory_limit` OOM isolation, `ClusterPreset.Micro` multi-tenant scale,
// `SpawnAgent`/`SpawnAgentFromSnapshot` `nursery_blocks` plumbing, immutable `%Object.prototype%`
// (`ECMA-262 10.4.7`) & `FreezeIntrinsics()`, wired `regex_step_limit` + per-agent `ProgramCache`,
// and deterministic replay event-log / delivery-barrier hooks across `AgentInbox`, timers, and `PromiseHandle`.

import oct_exec.agents
import oct_exec.runtime
import oct_heap.cage
import oct_heap.word
import oct_platform.native
import std.atomic
import std.build
import std.dyn

const Wave2aMemLimit8MiB: u64 = 8 * 1024 * 1024
const Wave2aNursery64: u32 = 64
const Wave2aNursery32: u32 = 32
const Wave2aMicroConcurrentCount: int = 16
const Wave2aMicroTotal64: int = 64
const Wave2aRegexStepLimit: u64 = 50_000
const Wave2aRedosMaxNs: u64 = 5_000_000
const Wave2aExpectedSiblingSum: i32 = 499_500
const Wave2aExpectedChurnResult: i32 = 777
const Wave2aExpectedPostOomResult: i32 = 42
const Wave2aReplayMaxLog: int = 16
const Wave2aTimerLogicalId: u64 = 201
const Wave2aTimerPayloadHash: u64 = 0x714E_0000_0001
const Wave2aPromiseId1: u64 = 101
const Wave2aPromiseId2: u64 = 102
const Wave2aInboxIdFirst: u64 = 10
const Wave2aInboxIdSecond: u64 = 20
const Wave2aInboxAcctBytes: u64 = 64
const Wave2aInboxWaitNs: u64 = 5_000_000_000

// ---------------------------------------------------------------------------
// Test 1: Hard Halo memory_limit isolation + GC-before-OOM
// ---------------------------------------------------------------------------

struct Vx07OomState {
    a: &Arena
    io: Io
    runaway_reason: agents.ExitReason
    uncatchable_reason: agents.ExitReason
    sibling_ok: bool
    post_oom_ok: bool
    churn_ok: bool
    all_hv1_ok: bool
    live_res_after: int
    ok: bool
}

RunAg07OomBody(e: mut Engine, sc: &Scope, st: mut Vx07OomState) {
    _ = sc
    var cl := e.NewCluster(st.a, ClusterOptions.Default()) else { return }

    // 1. Runaway allocating Uint8Array(65536) in a loop under 8 MiB hard limit alongside a healthy sibling.
    var run_opts := AgentSpawnOptions.Default()
    run_opts.memory_limit = Wave2aMemLimit8MiB
    run_opts.verify_hv1 = true
    runaway := cl.SpawnEval(
        &*e,
        run_opts,
        "const a = []; while (true) a.push(new Uint8Array(65536));",
    ) else {
        cl.Close(e)
        return
    }

    var sib_opts := AgentSpawnOptions.Default()
    sib_opts.verify_hv1 = true
    sibling := cl.SpawnEval(
        &*e,
        sib_opts,
        "let s = 0; for (let i = 0; i < 1000; i++) s += i; s;",
    ) else {
        _ = runaway.Terminate(&*e)
        runaway.Close()
        cl.Close(e)
        return
    }

    var no_ex: ?AgentExitEntry = none
    ex_run := runaway.Wait(&*e, st.io) else { no_ex }
    runaway.Close()
    ex_sib := sibling.Wait(&*e, st.io) else { no_ex }
    sibling.Close()

    if er := ex_run {
        st.runaway_reason = er.exit.reason
    }
    if es := ex_sib {
        st.sibling_ok = es.exit.reason == agents.ExitReason.Returned &&
            word.IsInt32(es.result_word) &&
            word.UnboxInt32(es.result_word) == Wave2aExpectedSiblingSum
    }

    // 2. Try-catch loop cannot swallow hard OOM termination (`word.Term`).
    uncatch := cl.SpawnEval(
        &*e,
        run_opts,
        "const a = []; while (true) { try { a.push(new Uint8Array(65536)); } catch (e) {} }",
    ) else {
        cl.Close(e)
        return
    }
    ex_unc := uncatch.Wait(&*e, st.io) else { no_ex }
    uncatch.Close()
    if eu := ex_unc {
        st.uncatchable_reason = eu.exit.reason
    }

    // 3. Short-lived garbage churn (> 20 MiB cumulative under 8 MiB limit) succeeds via GC-before-OOM!
    churn := cl.SpawnEval(
        &*e,
        run_opts,
        "for (let i = 0; i < 300; i++) { new Uint8Array(65536); } 777;",
    ) else {
        cl.Close(e)
        return
    }
    ex_ch := churn.Wait(&*e, st.io) else { no_ex }
    churn.Close()
    if ec := ex_ch {
        st.churn_ok = ec.exit.reason == agents.ExitReason.Returned &&
            word.IsInt32(ec.result_word) &&
            word.UnboxInt32(ec.result_word) == Wave2aExpectedChurnResult
    }

    // 4. Fresh sibling spawned AFTER two hard OOMs runs cleanly on the same cluster.
    post := cl.SpawnEval(&*e, sib_opts, "40 + 2;") else {
        cl.Close(e)
        return
    }
    ex_post := post.Wait(&*e, st.io) else { no_ex }
    post.Close()
    if ep := ex_post {
        st.post_oom_ok = ep.exit.reason == agents.ExitReason.Returned &&
            word.IsInt32(ep.result_word) &&
            word.UnboxInt32(ep.result_word) == Wave2aExpectedPostOomResult
    }

    st.all_hv1_ok = cl.AllHv1Ok(&*e)
    cl.Close(e)
    st.live_res_after = e.LiveReservations()
    st.ok = true
}

test "hard Halo memory_limit terminates runaway agent with ExitReason.Memory while siblings stay healthy" (sys: &System) {
    var st := Vx07OomState(
        a: sys.arena,
        io: sys.io,
        runaway_reason: agents.ExitReason.Returned,
        uncatchable_reason: agents.ExitReason.Returned,
        sibling_ok: false,
        post_oom_ok: false,
        churn_ok: false,
        all_hv1_ok: false,
        live_res_after: -1,
        ok: false,
    )
    RunWithHeap[mut Vx07OomState](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunAg07OomBody) else {
        Assert(false)
        return
    }
    Assert(st.ok)
    Assert(st.runaway_reason == agents.ExitReason.Memory)
    Assert(st.uncatchable_reason == agents.ExitReason.Memory)
    Assert(st.sibling_ok)
    Assert(st.churn_ok)
    Assert(st.post_oom_ok)
    Assert(st.all_hv1_ok)
    Assert(st.live_res_after == 0)
}

// ---------------------------------------------------------------------------
// Test 2: ClusterPreset.Micro scale (64 cages + 16 concurrent mixed
// lockdown/JIT tenants) & SpawnAgent / SpawnAgentFromSnapshot nursery_blocks
// ---------------------------------------------------------------------------

struct Vx07Micro64State {
    a: &Arena
    created_all_64: bool
    live_res_after: int
}

RunAg07Micro64Body(e: mut Engine, sc: &Scope, st: mut Vx07Micro64State) {
    _ = sc
    var clusters := HeapList[Cluster].New(st.a.Alloc())
    var opts := ClusterOptions.Default()
    opts.preset = ClusterPreset.Micro
    opts.image_region_size = cage.ChunkSize
    var ok := true
    for _ in 0..Wave2aMicroTotal64 {
        var c := e.NewCluster(st.a, opts) else {
            ok = false
            break
        }
        clusters.Push(st.a.Alloc(), c) else {
            c.Close(e)
            ok = false
            break
        }
    }
    st.created_all_64 = ok && clusters.Items().Len() == Wave2aMicroTotal64
    for c := clusters.Pop() {
        c.Close(e)
    }
    clusters.FreeEmpty(st.a.Alloc())
    st.live_res_after = e.LiveReservations()
}

struct Vx07MixedState {
    a: &Arena
    io: Io
    tenants_ok: int
    nursery_spawn_ok: bool
    nursery_override_ok: bool
    nursery_snap_ok: bool
    nursery_enter_ok: bool
    live_res_after: int
}

CheckNursery64Worker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    ok := w.NurseryFixed() && w.NurseryCapacityBlocks() == Wave2aNursery64
    sess.SetResult(word.BoxInt32(if ok { 1 } else { 0 }))
    _ = sess.EndJob(&*w)
}

CheckNursery32Worker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    ok := w.NurseryFixed() && w.NurseryCapacityBlocks() == Wave2aNursery32
    sess.SetResult(word.BoxInt32(if ok { 1 } else { 0 }))
    _ = sess.EndJob(&*w)
}

CheckNursery64EnterBody(w: mut Inside, out: mut bool) {
    *out = w.NurseryFixed() && w.NurseryCapacityBlocks() == Wave2aNursery64
}

RunAg07MixedBody(e: mut Engine, sc: &Scope, st: mut Vx07MixedState) {
    _ = sc
    // 1. 16 simultaneous active Micro tenant Clusters: half lockdown (jit Off), half live JIT.
    var tenants := HeapList[Cluster].New(st.a.Alloc())
    var agents_list := HeapList[Agent].New(st.a.Alloc())
    for i in 0..Wave2aMicroConcurrentCount {
        var opts := ClusterOptions.Default()
        opts.preset = ClusterPreset.Micro
        opts.image_region_size = cage.ChunkSize
        opts.lockdown = (i & 1) == 0
        opts.nursery_blocks = Wave2aNursery64
        var cl := e.NewCluster(st.a, opts) else { break }
        src := st.a.Fmt("let acc = 0; for (let k = 0; k < 200; k++) acc += k; acc + {n};", (n: i)) else {
            cl.Close(e)
            break
        }
        ag := cl.SpawnEval(&*e, AgentSpawnOptions.Default(), src) else {
            cl.Close(e)
            break
        }
        tenants.Push(st.a.Alloc(), cl) else {
            ag.Close()
            cl.Close(e)
            break
        }
        agents_list.Push(st.a.Alloc(), ag) else {
            ag.Close()
            break
        }
    }
    var idx := agents_list.Items().Len()
    for ag := agents_list.Pop() {
        idx -= 1
        var no_ex: ?AgentExitEntry = none
        ex := ag.Wait(&*e, st.io) else { no_ex }
        ag.Close()
        expected := 19_900 + idx
        if ex_v := ex {
            if ex_v.exit.reason == agents.ExitReason.Returned &&
                word.IsInt32(ex_v.result_word) &&
                word.UnboxInt32(ex_v.result_word) == Trunc[i32](expected) {
                st.tenants_ok += 1
            }
        }
    }
    agents_list.FreeEmpty(st.a.Alloc())
    for cl := tenants.Pop() {
        cl.Close(e)
    }
    tenants.FreeEmpty(st.a.Alloc())

    // 2. Verify nursery_blocks plumbing on Enter, SpawnAgent (inherited + overridden), and SpawnAgentFromSnapshot.
    var n_opts := ClusterOptions.Default()
    n_opts.preset = ClusterPreset.Micro
    n_opts.image_region_size = cage.ChunkSize
    n_opts.nursery_blocks = Wave2aNursery64
    var ncl := e.NewCluster(st.a, n_opts) else { return }

    var enter_ok := false
    _ = ncl.Enter(&*e, st.a, none, mut enter_ok, CheckNursery64EnterBody) else {
        ncl.Close(e)
        return
    }
    st.nursery_enter_ok = enter_ok

    snap_bytes := ncl.CaptureBootSnapshot(&*e, st.a, n_opts) else {
        ncl.Close(e)
        return
    }
    var no_ex: ?AgentExitEntry = none

    // SpawnAgent inherits ClusterOptions.nursery_blocks = 64.
    {
        ag64 := ncl.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, CheckNursery64Worker) else {
            ncl.Close(e)
            return
        }
        defer ag64.Close()
        if ex := (ag64.Wait(&*e, st.io) else { no_ex }) {
            st.nursery_spawn_ok = word.IsInt32(ex.result_word) && word.UnboxInt32(ex.result_word) == 1
        }
    }

    // AgentSpawnOptions.nursery_blocks = 32 overrides ClusterOptions.nursery_blocks = 64.
    var ov_opts := AgentSpawnOptions.Default()
    ov_opts.nursery_blocks = Cast[int](Wave2aNursery32)
    {
        ag32 := ncl.SpawnAgent(&*e, ov_opts, 0, CheckNursery32Worker) else {
            ncl.Close(e)
            return
        }
        defer ag32.Close()
        if ex := (ag32.Wait(&*e, st.io) else { no_ex }) {
            st.nursery_override_ok = word.IsInt32(ex.result_word) && word.UnboxInt32(ex.result_word) == 1
        }
    }

    // SpawnAgentFromSnapshot honors ClusterOptions.nursery_blocks = 64.
    {
        ag_snap := ncl.SpawnAgentFromSnapshot(&*e, AgentSpawnOptions.Default(), snap_bytes, 0, CheckNursery64Worker) else {
            ncl.Close(e)
            return
        }
        defer ag_snap.Close()
        if ex := (ag_snap.Wait(&*e, st.io) else { no_ex }) {
            st.nursery_snap_ok = word.IsInt32(ex.result_word) && word.UnboxInt32(ex.result_word) == 1
        }
    }

    ncl.Close(e)
    st.live_res_after = e.LiveReservations()
}

test "ClusterPreset.Micro creates 64 simultaneous clusters cleanly without VA exhaustion" (sys: &System) {
    var st := Vx07Micro64State(a: sys.arena, created_all_64: false, live_res_after: -1)
    Run[mut Vx07Micro64State](sys.arena, sys.io, Options.Default(), mut st, RunAg07Micro64Body) else {
        Assert(false)
        return
    }
    Assert(st.created_all_64)
    Assert(st.live_res_after == 0)
}

test "16 simultaneous Micro tenants (mixed lockdown/JIT) and SpawnAgent nursery_blocks plumbing" (sys: &System) {
    var st := Vx07MixedState(
        a: sys.arena,
        io: sys.io,
        tenants_ok: 0,
        nursery_spawn_ok: false,
        nursery_override_ok: false,
        nursery_snap_ok: false,
        nursery_enter_ok: false,
        live_res_after: -1,
    )
    RunWithHeap[mut Vx07MixedState](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunAg07MixedBody) else {
        Assert(false)
        return
    }
    Assert(st.tenants_ok == Wave2aMicroConcurrentCount)
    Assert(st.nursery_enter_ok)
    Assert(st.nursery_spawn_ok)
    Assert(st.nursery_override_ok)
    Assert(st.nursery_snap_ok)
    Assert(st.live_res_after == 0)
}

// ---------------------------------------------------------------------------
// Test 3: Immutable %Object.prototype% & Fast FreezeIntrinsics()
// ---------------------------------------------------------------------------

struct Vx08State {
    a: &Arena
    io: Io
    immutable_proto_ok: bool
    frozen_enter_ok: bool
    frozen_spawn_ok: bool
    manual_freeze_ok: bool
}

const Vx08ImmutableProtoJs: str = """
    const r1 = Reflect.setPrototypeOf(Object.prototype, {}) === false;
    const r2 = Reflect.setPrototypeOf(Object.prototype, null) === true;
    const r3 = Object.setPrototypeOf(Object.prototype, null) === Object.prototype;
    let r4 = false;
    try { Object.setPrototypeOf(Object.prototype, {}); } catch (e) { r4 = e instanceof TypeError; }
    let r5 = false;
    try { Object.prototype.__proto__ = {}; } catch (e) { r5 = e instanceof TypeError; }
    (r1 && r2 && r3 && r4 && r5) ? 1 : 0;
"""

const Vx08FrozenJs: str = """
    const f1 = Object.isFrozen(Object.prototype) && Object.isFrozen(Array.prototype) &&
        Object.isFrozen(Function.prototype) && Object.isFrozen(Promise.prototype) &&
        Object.isFrozen(Error.prototype) && Object.isFrozen(TypeError.prototype) &&
        Object.isFrozen(Map.prototype) && Object.isFrozen(Set.prototype) &&
        Object.isFrozen(RegExp.prototype) && Object.isFrozen(JSON) &&
        Object.isFrozen(Math) && Object.isFrozen(Reflect);
    Object.prototype.isAdmin = true;
    const f2 = ({}).isAdmin === undefined;
    let f3 = false;
    try { (function() { 'use strict'; Object.prototype.isAdmin = true; })(); } catch (e) { f3 = e instanceof TypeError; }
    Array.prototype.push = function() { return 999; };
    const arr = [1, 2];
    const f4 = arr.push(3) === 3 && arr.length === 3;
    const parsed = JSON.parse('{"__proto__":{"isAdmin":true}}');
    const comp = { ["__proto__"]: { isAdmin: true } };
    const f5 = ({}).isAdmin === undefined && parsed !== null && comp !== null;
    const err = new TypeError("boom");
    const m = new Map([["a", 7]]);
    const f6 = err.message === "boom" && m.get("a") === 7;
    (f1 && f2 && f3 && f4 && f5 && f6) ? 1 : 0;
"""

EvalInt1Body(w: mut Inside, ctx: mut (src: str, ok: bool)) {
    v := w.Eval("vx08.js", ctx.src) else {
        ctx.ok = false
        return
    }
    ctx.ok = word.IsInt32(v) && word.UnboxInt32(v) == 1
}

ManualFreezeBody(w: mut Inside, ok: mut bool) {
    if !w.FreezeIntrinsics() {
        *ok = false
        return
    }
    v := w.Eval("vx08_manual.js", Vx08FrozenJs) else {
        *ok = false
        return
    }
    *ok = word.IsInt32(v) && word.UnboxInt32(v) == 1
}

RunAg08Body(e: mut Engine, sc: &Scope, st: mut Vx08State) {
    _ = sc
    // 1. Default cluster (`freeze_intrinsics: false`): immutable %Object.prototype% always holds.
    var c_def := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    var c1 := (src: Vx08ImmutableProtoJs, ok: false)
    _ = c_def.Enter(&*e, st.a, none, mut c1, EvalInt1Body) else {
        c_def.Close(e)
        return
    }
    st.immutable_proto_ok = c1.ok

    // 2. Explicit Inside.FreezeIntrinsics() on default cluster.
    var m_ok := false
    _ = c_def.Enter(&*e, st.a, none, mut m_ok, ManualFreezeBody) else {
        c_def.Close(e)
        return
    }
    st.manual_freeze_ok = m_ok
    c_def.Close(e)

    // 3. Opt-in ClusterOptions.freeze_intrinsics = true on BOTH Enter and SpawnAgent.
    var f_opts := ClusterOptions.Default()
    f_opts.freeze_intrinsics = true
    var c_frz := e.NewCluster(st.a, f_opts) else { return }
    var c2 := (src: Vx08FrozenJs, ok: false)
    _ = c_frz.Enter(&*e, st.a, none, mut c2, EvalInt1Body) else {
        c_frz.Close(e)
        return
    }
    st.frozen_enter_ok = c2.ok

    {
        ag := c_frz.SpawnEval(&*e, AgentSpawnOptions.Default(), Vx08FrozenJs) else {
            c_frz.Close(e)
            return
        }
        defer ag.Close()
        var no_ex: ?AgentExitEntry = none
        if ex := (ag.Wait(&*e, st.io) else { no_ex }) {
            st.frozen_spawn_ok = ex.exit.reason == agents.ExitReason.Returned &&
                word.IsInt32(ex.result_word) &&
                word.UnboxInt32(ex.result_word) == 1
        }
    }
    c_frz.Close(e)
}

test "immutable Object.prototype (ECMA-262 10.4.7) and fast FreezeIntrinsics()" (sys: &System) {
    var st := Vx08State(
        a: sys.arena,
        io: sys.io,
        immutable_proto_ok: false,
        frozen_enter_ok: false,
        frozen_spawn_ok: false,
        manual_freeze_ok: false,
    )
    RunWithHeap[mut Vx08State](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunAg08Body) else {
        Assert(false)
        return
    }
    Assert(st.immutable_proto_ok)
    Assert(st.manual_freeze_ok)
    Assert(st.frozen_enter_ok)
    Assert(st.frozen_spawn_ok)
}

// ---------------------------------------------------------------------------
// Test 4: Wired regex_step_limit (< 5 ms RangeError) & ProgramCache
// ---------------------------------------------------------------------------

struct Vx09State {
    a: &Arena
    io: Io
    jit_redos_threw: bool
    jit_elapsed_ns: u64
    jit_post_healthy: bool
    jit_cache_hits: u64
    lockdown_redos_threw: bool
    lockdown_elapsed_ns: u64
    lockdown_cache_hits: u64
    spawn_redos_ok: bool
}

const Vx09JitRedosJs: str = """
    let threw = false;
    try {
        /(a+)+$/.test("a".repeat(30) + "!");
    } catch (e) {
        threw = (e instanceof RangeError) && String(e.message).indexOf("50000") >= 0;
    }
    threw ? 1 : 0;
"""

const Vx09LockdownRedosJs: str = """
    let threw = false;
    try {
        /(a+)+\\1$/.test("a".repeat(30) + "!");
    } catch (e) {
        threw = (e instanceof RangeError) && String(e.message).indexOf("50000") >= 0;
    }
    threw ? 1 : 0;
"""

Vx09JitBody(w: mut Inside, st: mut Vx09State) {
    // On targets with Regex JIT, /(a+)+$/ compiles to the backtracking JIT and hits regex_step_limit.
    // On interpreter-only targets (e.g., ARM64), /(a+)+$/ runs on linear-time PikeVM (no ReDoS, returns false),
    // while /(a+)+\1$/ exercises the backtracking regex_step_limit abort.
    warmup_src := if Target.arch == Arch.X64 { "/(a+)+$/.test('aa');" } else { "/(a+)+\\1$/.test('aa');" }
    redos_src := if Target.arch == Arch.X64 { Vx09JitRedosJs } else { Vx09LockdownRedosJs }
    _ = w.Eval("warmup.js", warmup_src) else { return }
    t0 := native.MonotonicNowNs()
    v := w.Eval("redos_jit.js", redos_src) else { return }
    t1 := native.MonotonicNowNs()
    st.jit_elapsed_ns = if t1 >= t0 { t1 -% t0 } else { 0 }
    st.jit_redos_threw = word.IsInt32(v) && word.UnboxInt32(v) == 1

    // Same Agent stays alive & healthy for subsequent normal regexes and hits per-agent ProgramCache!
    post := w.Eval(
        "post_rx.js",
        """
            const m = /hello (\\w+)/.exec("hello velox");
            let ok = m !== null && m[1] === "velox";
            for (let i = 0; i < 8; i++) {
                const r = /(a+)\\1/i.exec("aAaA");
                if (!r || r[0] !== "aAaA") ok = false;
            }
            ok ? 1 : 0;
        """,
    ) else { return }
    st.jit_post_healthy = word.IsInt32(post) && word.UnboxInt32(post) == 1
    st.jit_cache_hits = w.RegexCacheHits()
}

Vx09LockdownBody(w: mut Inside, st: mut Vx09State) {
    _ = w.Eval("warmup_ld.js", "/(a+)+\\1$/.test('aa');") else { return }
    t0 := native.MonotonicNowNs()
    v := w.Eval("redos_ld.js", Vx09LockdownRedosJs) else { return }
    t1 := native.MonotonicNowNs()
    st.lockdown_elapsed_ns = if t1 >= t0 { t1 -% t0 } else { 0 }
    st.lockdown_redos_threw = word.IsInt32(v) && word.UnboxInt32(v) == 1

    _ = w.Eval(
        "cache_ld.js",
        "for (let i = 0; i < 10; i++) { if (!/(\\w+)-(\\d+)/.test('ok-42')) throw new Error('bad'); }",
    ) else { return }
    st.lockdown_cache_hits = w.RegexCacheHits()
}

RunAg09Body(e: mut Engine, sc: &Scope, st: mut Vx09State) {
    _ = sc
    var j_opts := ClusterOptions.Default()
    j_opts.regex_step_limit = Wave2aRegexStepLimit
    var c_jit := e.NewCluster(st.a, j_opts) else { return }
    _ = c_jit.Enter(&*e, st.a, none, st, Vx09JitBody) else {
        c_jit.Close(e)
        return
    }
    c_jit.Close(e)

    var l_opts := ClusterOptions.Default()
    l_opts.lockdown = true
    l_opts.regex_step_limit = Wave2aRegexStepLimit
    var c_ld := e.NewCluster(st.a, l_opts) else { return }
    _ = c_ld.Enter(&*e, st.a, none, st, Vx09LockdownBody) else {
        c_ld.Close(e)
        return
    }
    c_ld.Close(e)

    // SpawnAgent inherits or overrides AgentSpawnOptions.regex_step_limit cleanly.
    var c_sp := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    var sp_opts := AgentSpawnOptions.Default()
    sp_opts.regex_step_limit = Wave2aRegexStepLimit
    spawn_src := if Target.arch == Arch.X64 { Vx09JitRedosJs } else { Vx09LockdownRedosJs }
    {
        ag := c_sp.SpawnEval(&*e, sp_opts, spawn_src) else {
            c_sp.Close(e)
            return
        }
        defer ag.Close()
        var no_ex: ?AgentExitEntry = none
        if ex := (ag.Wait(&*e, st.io) else { no_ex }) {
            st.spawn_redos_ok = ex.exit.reason == agents.ExitReason.Returned &&
                word.IsInt32(ex.result_word) &&
                word.UnboxInt32(ex.result_word) == 1
        }
    }
    c_sp.Close(e)
}

test "regex_step_limit aborts ReDoS with RangeError in < 5 ms and reuses per-agent ProgramCache" (sys: &System) {
    var st := Vx09State(
        a: sys.arena,
        io: sys.io,
        jit_redos_threw: false,
        jit_elapsed_ns: 0,
        jit_post_healthy: false,
        jit_cache_hits: 0,
        lockdown_redos_threw: false,
        lockdown_elapsed_ns: 0,
        lockdown_cache_hits: 0,
        spawn_redos_ok: false,
    )
    RunWithHeap[mut Vx09State](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunAg09Body) else {
        Assert(false)
        return
    }
    Assert(st.jit_redos_threw)
    Assert(st.jit_post_healthy)
    Assert(st.jit_cache_hits >= 7)
    Assert(st.lockdown_redos_threw)
    Assert(st.lockdown_cache_hits >= 9)
    Assert(st.spawn_redos_ok)
    // CI runs this case again with --release on both platforms. The wall-time target applies
    // to the shipping engine. Development builds also perform per-operation invariant checks.
    if build.Profile == build.ProfileKind.Release {
        Assert(st.jit_elapsed_ns < Wave2aRedosMaxNs)
        Assert(st.lockdown_elapsed_ns < Wave2aRedosMaxNs)
    }
}

// ---------------------------------------------------------------------------
// Test 5: Deterministic Replay Event-Log & Reordering Barrier Hooks
// ---------------------------------------------------------------------------

const EmptyReplayEvent: ReplayEvent = ReplayEvent(
    seq: 0,
    agent_id: 0,
    kind: ReplayEventKind.InboxDeliver,
    logical_id: 0,
    payload_hash: 0,
)

struct ReplayLogBuf {
    events: [16]ReplayEvent
    len: int
    enforce_order: bool
    expected_ids: [16]u64
    expected_len: int
    cursor: int
}

mut view struct ReplayHostState {
    // lock ReplayHostState test recorder lock
    buf: atomic.Spin[ReplayLogBuf]
}

ReplayHostState.New(enforce: bool, expected: []u64): ReplayHostState {
    var exp: [16]u64 = [0; 16]
    n := if expected.Len() > Wave2aReplayMaxLog { Wave2aReplayMaxLog } else { expected.Len() }
    for i in 0..n {
        exp[i] = expected[i]
    }
    return ReplayHostState(
        buf: atomic.Spin[ReplayLogBuf].New(ReplayLogBuf(
            events: [EmptyReplayEvent; 16],
            len: 0,
            enforce_order: enforce,
            expected_ids: exp,
            expected_len: n,
            cursor: 0,
        )),
    )
}

ReplayHostBefore(host: ?dyn.SharedRef, ctx: u64, ev: ReplayEvent): ReplayDecision {
    _ = ctx
    h := host else { return ReplayDecision.Proceed }
    if !h.Is[ReplayHostState]() {
        return ReplayDecision.Proceed
    }
    st := h.Get[ReplayHostState]()
    var g := st.buf.Lock()
    defer g.Unlock()
    if !g.Ref().enforce_order {
        return ReplayDecision.Proceed
    }
    cur := g.Ref().cursor
    if cur < g.Ref().expected_len && g.Ref().expected_ids[cur] == ev.logical_id {
        return ReplayDecision.Proceed
    }
    return ReplayDecision.Defer
}

ReplayHostOnEvent(host: ?dyn.SharedRef, ctx: u64, ev: ReplayEvent) {
    _ = ctx
    h := host else { return }
    if !h.Is[ReplayHostState]() {
        return
    }
    st := h.Get[ReplayHostState]()
    var g := st.buf.Lock()
    defer g.Unlock()
    idx := g.Ref().len
    if idx < Wave2aReplayMaxLog {
        g.Mut().events[idx] = ev
        g.Mut().len = idx + 1
    }
    if g.Ref().enforce_order && g.Ref().cursor < g.Ref().expected_len {
        cur := g.Ref().cursor
        if g.Ref().expected_ids[cur] == ev.logical_id {
            g.Mut().cursor = cur + 1
        }
    }
}

struct Vx12PromiseCtx {
    reverse_settle: bool
    deferred_after_first: int
    deferred_after_second: int
    js_order_code: i32
    ok: bool
}

Vx12PromiseBody(w: mut Inside, ctx: mut Vx12PromiseCtx) {
    p1 := w.NewPromiseWithId(Wave2aPromiseId1) else { return }
    defer w.ReleasePromise(p1)
    p2 := w.NewPromiseWithId(Wave2aPromiseId2) else { return }
    defer w.ReleasePromise(p2)

    _ = w.Eval("setup.js", "var out = []; function attach(p) { p.then(function(v) { out.push(v); }); }") else { return }
    attach_fn := w.Eval("get_attach.js", "attach") else { return }
    t_fn := runtime.ReserveTopWith(mut *w.EnvMut(), &[attach_fn]) else { return }
    defer runtime.Release(mut *w.EnvMut(), t_fn)
    var a1: [1]word.Value = [w.PromiseValue(&p1)]
    _ = runtime.CallFunction(mut *w.EnvMut(), t_fn.Load(&*w.EnvMut().vs, 0), word.Undefined, &a1)
    var a2: [1]word.Value = [w.PromiseValue(&p2)]
    _ = runtime.CallFunction(mut *w.EnvMut(), t_fn.Load(&*w.EnvMut().vs, 0), word.Undefined, &a2)

    if !ctx.reverse_settle {
        dec_t := w.NotifyTimerFire(Wave2aTimerLogicalId, Wave2aTimerPayloadHash)
        if dec_t != ReplayDecision.Proceed {
            return
        }
        w.ResolvePromise(&p1, word.BoxInt32(1)) else { return }
        w.ResolvePromise(&p2, word.BoxInt32(2)) else { return }
    } else {
        // Settle p2 BEFORE p1: barrier defers p2 until p1 arrives, then auto-flushes p2!
        w.ResolvePromise(&p2, word.BoxInt32(2)) else { return }
        ctx.deferred_after_first = w.DeferredPromiseCount()
        w.ResolvePromise(&p1, word.BoxInt32(1)) else { return }
        ctx.deferred_after_second = w.DeferredPromiseCount()
    }
    w.MicrotaskCheckpoint() else { return }
    v := w.Eval("read_out.js", "out.length === 2 ? (out[0] * 10 + out[1]) : -1;") else { return }
    if word.IsInt32(v) {
        ctx.js_order_code = word.UnboxInt32(v)
        ctx.ok = true
    }
}

Vx12InboxOnRecord(sess: mut SpawnAgentSession, w: mut Inside, rec: &agents.InboxRecord, ctx: u64) {
    _ = sess
    _ = ctx
    val := if rec.call_id == Wave2aInboxIdFirst { 1 } else if rec.call_id == Wave2aInboxIdSecond { 2 } else { 9 }
    src := w.a.Fmt("inboxOrder.push({v});", (v: val)) else { return }
    _ = w.Eval("inbox_rec.js", src) else { word.Undefined }
}

Vx12InboxReceiverWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    _ = w.Eval("inbox_init.js", "var inboxOrder = [];") else { word.Undefined }

    // Use per-agent replay barrier enforcing exact order [InboxDeliver 10, InboxDeliver 20] via DrainInboxWith.
    var expected: [2]u64 = [Wave2aInboxIdFirst, Wave2aInboxIdSecond]
    var rstate := ReplayHostState.New(true, &expected)
    rhooks := some(ReplayHooks(
        host: some(dyn.SharedRef.Of(&rstate)),
        ctx: 0,
        on_event: some(ReplayHostOnEvent),
        before_deliver: some(ReplayHostBefore),
    ))
    sess.SetRecordHandler(some(Vx12InboxOnRecord), 0)

    // Park via scheduler hook until both messages (20 then 10) arrive and deliver in reordered order [10, 20].
    shooks := agents.SchedulerHooks.Default()
    deadline := native.MonotonicNowNs() +% Wave2aInboxWaitNs
    for sess.ReceivedCount() < 2 {
        _ = sess.DrainInboxWith(mut *w, rhooks)
        if sess.ReceivedCount() >= 2 || native.MonotonicNowNs() >= deadline {
            break
        }
        _ = shooks.park_fn(shooks.ctx, sess.slot.ParkWaker(), some(deadline))
    }

    l_ok: bool
    {
        var g := rstate.buf.Lock()
        defer g.Unlock()
        l_ok = g.Ref().len == 2 &&
            g.Ref().events[0].seq == 1 &&
            g.Ref().events[0].kind == ReplayEventKind.InboxDeliver &&
            g.Ref().events[0].logical_id == Wave2aInboxIdFirst &&
            g.Ref().events[1].seq == 2 &&
            g.Ref().events[1].kind == ReplayEventKind.InboxDeliver &&
            g.Ref().events[1].logical_id == Wave2aInboxIdSecond &&
            sess.DeferredInboxCount() == 0
    }

    v := w.Eval("inbox_check.js", "inboxOrder.length === 2 ? (inboxOrder[0] * 10 + inboxOrder[1]) : -1;") else { word.BoxInt32(-1) }
    code := if word.IsInt32(v) { word.UnboxInt32(v) } else { -1 }
    sess.SetResult(word.BoxInt32(if l_ok && code == 12 { 12 } else { -1 }))
    _ = sess.EndJob(&*w)
}

Vx12InboxSenderWorker(w: mut Inside, sess: mut SpawnAgentSession, target_sig: u64) {
    if !sess.BeginJob() {
        return
    }
    target := agents.NewAgentId(sess.Id().cluster, agents.SignifierSlot(target_sig), target_sig)
    // Deliberately send 20 BEFORE 10 so receiver's `before_deliver` barrier must defer 20 and deliver [10, 20]!
    p20 := "second".AsBytes()
    p10 := "first".AsBytes()
    _ = sess.PostBytesWithIdTo(target, Wave2aInboxIdSecond, p20, Wave2aInboxAcctBytes, false)
    _ = sess.PostBytesWithIdTo(target, Wave2aInboxIdFirst, p10, Wave2aInboxAcctBytes, false)
    sess.SetResult(word.BoxInt32(1))
    _ = sess.EndJob(&*w)
}

struct Vx12RunState {
    a: &Arena
    io: Io
    rec_ok: bool
    rep_ok: bool
    inbox_ok: bool
    rec_len: int
    rec0: ReplayEvent
    rec1: ReplayEvent
    rec2: ReplayEvent
    rep_len: int
    rep0: ReplayEvent
    rep1: ReplayEvent
    rep_def1: int
    rep_def2: int
    rec_order: i32
    rep_order: i32
}

RunAg12Body(e: mut Engine, sc: &Scope, st: mut Vx12RunState) {
    _ = sc
    var cl := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    defer cl.Close(e)

    // 1. Record mode: TimerFire(201) -> PromiseSettle(101) -> PromiseSettle(102).
    var empty_exp: [0]u64 = []
    var rec_host := ReplayHostState.New(false, &empty_exp)
    rec_replay := some(ReplayHooks(
        host: some(dyn.SharedRef.Of(&rec_host)),
        ctx: 0,
        on_event: some(ReplayHostOnEvent),
        before_deliver: some(ReplayHostBefore),
    ))
    var rec_ctx := Vx12PromiseCtx(
        reverse_settle: false,
        deferred_after_first: 0,
        deferred_after_second: 0,
        js_order_code: 0,
        ok: false,
    )
    _ = cl.EnterWithReplay(&*e, st.a, none, NoEnterHooks, rec_replay, mut rec_ctx, Vx12PromiseBody) else { return }
    st.rec_ok = rec_ctx.ok
    st.rec_order = rec_ctx.js_order_code
    {
        var g1 := rec_host.buf.Lock()
        defer g1.Unlock()
        st.rec_len = g1.Ref().len
        st.rec0 = g1.Ref().events[0]
        st.rec1 = g1.Ref().events[1]
        st.rec2 = g1.Ref().events[2]
    }

    // 2. Replay barrier mode: settle p2 (102) BEFORE p1 (101); barrier enforces [101, 102] -> JS observes [1, 2]!
    var exp_ids: [2]u64 = [Wave2aPromiseId1, Wave2aPromiseId2]
    var rep_host := ReplayHostState.New(true, &exp_ids)
    rep_replay := some(ReplayHooks(
        host: some(dyn.SharedRef.Of(&rep_host)),
        ctx: 0,
        on_event: some(ReplayHostOnEvent),
        before_deliver: some(ReplayHostBefore),
    ))
    var rep_ctx := Vx12PromiseCtx(
        reverse_settle: true,
        deferred_after_first: 0,
        deferred_after_second: 0,
        js_order_code: 0,
        ok: false,
    )
    _ = cl.EnterWithReplay(&*e, st.a, none, NoEnterHooks, rep_replay, mut rep_ctx, Vx12PromiseBody) else { return }
    st.rep_ok = rep_ctx.ok
    st.rep_order = rep_ctx.js_order_code
    st.rep_def1 = rep_ctx.deferred_after_first
    st.rep_def2 = rep_ctx.deferred_after_second
    {
        var g2 := rep_host.buf.Lock()
        defer g2.Unlock()
        st.rep_len = g2.Ref().len
        st.rep0 = g2.Ref().events[0]
        st.rep1 = g2.Ref().events[1]
    }

    // 3. Spawned-agent AgentInbox record & deterministic reordering barrier ([20, 10] -> [10, 20]).
    recv_ag := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, Vx12InboxReceiverWorker) else { return }
    recv_sig := recv_ag.Ref().signifier
    send_ag := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), recv_sig, Vx12InboxSenderWorker) else {
        _ = recv_ag.Terminate(&*e)
        recv_ag.Close()
        return
    }
    var no_ex: ?AgentExitEntry = none
    _ = send_ag.Wait(&*e, st.io) else { no_ex }
    send_ag.Close()
    if ex_r := (recv_ag.Wait(&*e, st.io) else { no_ex }) {
        st.inbox_ok = ex_r.exit.reason == agents.ExitReason.Returned &&
            word.IsInt32(ex_r.result_word) &&
            word.UnboxInt32(ex_r.result_word) == 12
    }
    recv_ag.Close()
}

test "deterministic replay hooks record and enforce exact delivery order across PromiseHandle, TimerFire, and AgentInbox" (sys: &System) {
    var st := Vx12RunState(
        a: sys.arena,
        io: sys.io,
        rec_ok: false,
        rep_ok: false,
        inbox_ok: false,
        rec_len: 0,
        rec0: EmptyReplayEvent,
        rec1: EmptyReplayEvent,
        rec2: EmptyReplayEvent,
        rep_len: 0,
        rep0: EmptyReplayEvent,
        rep1: EmptyReplayEvent,
        rep_def1: -1,
        rep_def2: -1,
        rec_order: 0,
        rep_order: 0,
    )
    RunWithHeap[mut Vx12RunState](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunAg12Body) else {
        Assert(false)
        return
    }
    // Record mode assertions.
    Assert(st.rec_ok && st.rec_order == 12 && st.rec_len == 3)
    Assert(st.rec0.seq == 1 && st.rec0.kind == ReplayEventKind.TimerFire && st.rec0.logical_id == Wave2aTimerLogicalId && st.rec0.payload_hash == Wave2aTimerPayloadHash)
    Assert(st.rec1.seq == 2 && st.rec1.kind == ReplayEventKind.PromiseSettle && st.rec1.logical_id == Wave2aPromiseId1)
    Assert(st.rec2.seq == 3 && st.rec2.kind == ReplayEventKind.PromiseSettle && st.rec2.logical_id == Wave2aPromiseId2)
    // Replay barrier mode assertions (reverse settlement p2->p1 reordered bit-identically to [1, 2]).
    Assert(st.rep_ok && st.rep_def1 == 1 && st.rep_def2 == 0 && st.rep_order == 12 && st.rep_len == 2)
    Assert(st.rep0.seq == 1 && st.rep0.kind == ReplayEventKind.PromiseSettle && st.rep0.logical_id == Wave2aPromiseId1)
    Assert(st.rep1.seq == 2 && st.rep1.kind == ReplayEventKind.PromiseSettle && st.rep1.logical_id == Wave2aPromiseId2)
    Assert(st.rep0.payload_hash == st.rec1.payload_hash && st.rep1.payload_hash == st.rec2.payload_hash)
    // Spawned AgentInbox deterministic reordering barrier assertions.
    Assert(st.inbox_ok)
}
