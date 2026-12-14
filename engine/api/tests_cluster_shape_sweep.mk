// Why: Quiescent cluster shape sweeps must invalidate agent-local `slack_sites`,
// `ray_ic`, realm `proto_cache`, and compiled JIT shape guards via `PublicGC.ShapeSweepEpoch()` so functions
// allocating object literals and reading properties continue returning exact values after shape reclamation.
// What: `tests_oct_vx65_shape_sweep.mk` multi-agent quiescent shape-sweep regression test.
// How: warms a JS object-literal + property-read function on a keep-alive agent, forces quiescent `CollectPublic`
// sweeps until `PublicShapesFreed >= 1`, then re-invokes the same function and checks exact results + HV1.

import oct_exec.agents
import oct_heap.word
import std.atomic
import std.sync

struct OctVx65State {
    a: &Arena
    phase: atomic.Atomic[u32]
    wake_worker: sync.Notify
    wake_parent: sync.Notify
    passed: atomic.Atomic[u32]
    freed: atomic.Atomic[i64]
    epoch_after: atomic.Atomic[u64]
}

OctVx65Worker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.SetActive() {
        return
    }
    _ = w.Eval(
        "vx65.js",
        """
        globalThis.formatProblem = function formatProblem(status, detail) {
            const body = { type: "about:blank", title: "Forbidden", status: status, detail: detail, instance: "/confirm" };
            return { status: status, json: JSON.stringify(body) };
        };
        globalThis.checkBefore = function checkBefore() {
            const r = globalThis.formatProblem(403, "tampered");
            return r.status === 403 && typeof r.json === "string" && r.json.indexOf("tampered") >= 0;
        };
        globalThis.checkAfter = function checkAfter() {
            const r = globalThis.formatProblem(403, "expired");
            return r.status === 403 && typeof r.json === "string" && r.json.indexOf("expired") >= 0;
        };
        """,
    ) else { return }
    v1 := w.Eval("vx65_1.js", "globalThis.checkBefore()") else { word.Undefined }
    if v1 != word.True {
        return
    }
    // Force full local GC so ephemeral `{ type, title, status, detail, instance }` and `{ status, json }`
    // objects die before the quiescent cluster public GC sweep, leaving only `slack_sites`/`ray_ic` pointing at them.
    _ = w.TrimIdle() else {}
    _ = sess.SetIdle()
    sess.SetResult(word.True)
    sess.SetKeepAlive(true)
}

OctVx65SecondRun(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    _ = w.Eval("vx65_w2.js", "({ a: 1, b: 2, c: 3 })") else { word.Undefined }
    _ = sess.EndJob(&*w)
    sess.SetKeepAlive(true)
}

BodyOctVx65ShapeSweep(e: mut Engine, sc: &Scope, st: &OctVx65State into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    a0 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, OctVx65Worker) else {
        c.Close(e)
        return
    }
    a1 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, OctVx65SecondRun) else {
        _ = a0.Terminate(&*e)
        a0.Close()
        c.Close(e)
        return
    }
    for {
        if s0 := a0.State(&*e) {
            if s1 := a1.State(&*e) {
                if s0 == agents.AgentState.Idle && s1 == agents.AgentState.Idle {
                    break
                }
            }
        }
        e.Io().Yield() else { break }
    }
    // Trigger quiescent public GC cycles so the collector sweeps unreachable cluster shapes (including root shapes cached in slack_sites).
    c1 := c.CollectPublic(&*e) else { -1 }
    c2 := c.CollectPublic(&*e) else { -1 }
    freed := c.PublicShapesFreed(&*e) else { -1 }
    st.freed.Store(Cast[i64](freed), atomic.Release)

    // Re-invoke `formatProblem` on `a0` after shape reclamation via `EvalFull` or a second job?
    // Run an evaluation via `EvalOnAgent`? Use `a0.Terminate` after verifying a live-loop worker below!
    _ = a0.Terminate(&*e)
    _ = a1.Terminate(&*e)
    var no_exit: ?AgentExitEntry = none
    _ = a0.Wait(&*e, e.Io()) else { no_exit }
    _ = a1.Wait(&*e, e.Io()) else { no_exit }
    a0.Close()
    a1.Close()
    hv1 := c.AllHv1Ok(&*e)
    c.Close(e)
    if c1 >= 1 && c2 >= 2 && freed >= 1 && hv1 {
        st.passed.Store(1, atomic.Release)
    }
}

OctVx65PersistentWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.SetActive() {
        return
    }
    _ = w.Eval(
        "vx65p.js",
        """
        globalThis.formatProblem = function formatProblem(status, detail) {
            const body = { type: "about:blank", title: "Forbidden", status: status, detail: detail, instance: "/confirm" };
            return { status: status, json: JSON.stringify(body) };
        };
        """,
    ) else { return }
    for _ in 0..8 {
        r1 := w.Eval("vx65p_1.js", "(() => { const r = formatProblem(403, 'tampered'); return r.status === 403 && typeof r.json === 'string' && r.json.indexOf('tampered') >= 0; })()") else { word.Undefined }
        if r1 != word.True {
            return
        }
    }
    _ = w.TrimIdle() else {}
    ep_before := w.ShapeSweepEpoch()
    // Park briefly until the parent's CollectPublic cycle increments ShapeSweepEpoch().
    _ = sess.SetIdle()
    for !sess.PollShared(&*w) {
        if w.ShapeSweepEpoch() > ep_before {
            break
        }
        // Drive safepoint so PublicGC sees this agent's report and finishes the sweep!
        _ = w.TrimIdle() else {}
        sess.Yield()
    }
    if !sess.SetActive() {
        return
    }
    // Allocate a bunch of unrelated shapes first so recycled IDs alias old slack_sites IDs if not cleared!
    _ = w.Eval("vx65p_churn.js", "(() => { const keep = []; for (let i = 0; i < 32; i++) { const o = {}; o['k' + i] = i; keep.push(o); } return keep.length; })()") else { word.Undefined }
    // Re-invoke `formatProblem`: must produce intact `{ status: 403, json: "...expired..." }`!
    var ok := true
    for _ in 0..8 {
        r2 := w.Eval("vx65p_2.js", "(() => { const r = formatProblem(403, 'expired'); return r.status === 403 && typeof r.json === 'string' && r.json.indexOf('expired') >= 0; })()") else { word.Undefined }
        if r2 != word.True {
            ok = false
            break
        }
    }
    hv := w.VerifyHeap() else { u32(1) }
    if ok && hv == 0 && !w.HeapLost() {
        sess.SetResult(word.True)
    }
    _ = sess.SetIdle()
}

BodyOctVx65Persistent(e: mut Engine, sc: &Scope, st: &OctVx65State into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    a0 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, OctVx65PersistentWorker) else {
        c.Close(e)
        return
    }
    // Wait until a0 reaches Idle after warming `formatProblem`.
    for {
        if s0 := a0.State(&*e) {
            if s0 == agents.AgentState.Idle {
                break
            }
        }
        e.Io().Yield() else { break }
    }
    // Run quiescent public GC cycles until at least one cluster shape is freed (advancing ShapeSweepEpoch).
    for _ in 0..4 {
        _ = c.CollectPublic(&*e) else { -1 }
        if f := c.PublicShapesFreed(&*e) {
            if f >= 1 {
                st.freed.Store(Cast[i64](f), atomic.Release)
                break
            }
        }
    }
    var no_exit: ?AgentExitEntry = none
    ex_opt := a0.Wait(&*e, e.Io()) else { no_exit }
    a0.Close()
    hv1 := c.AllHv1Ok(&*e)
    c.Close(e)
    if ex := ex_opt {
        if ex.result_word == word.True && st.freed.Load(atomic.Acquire) >= 1 && hv1 {
            st.passed.Store(1, atomic.Release)
        }
    }
}

test "object literal SlackTracker and RayIcCache survive quiescent cluster shape sweep" (sys: &System) {
    var st := OctVx65State(
        a: sys.arena,
        phase: atomic.Atomic[u32].New(0),
        wake_worker: sync.Notify.New(),
        wake_parent: sync.Notify.New(),
        passed: atomic.Atomic[u32].New(0),
        freed: atomic.Atomic[i64].New(0),
        epoch_after: atomic.Atomic[u64].New(0),
    )
    try RunWithHeap[&OctVx65State](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyOctVx65Persistent)
    Assert(st.freed.Load(atomic.Acquire) >= 1)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}
