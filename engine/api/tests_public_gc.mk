// Why: cluster-wide public GC must coordinate concurrent agents, ephemerons, shape sweeping, and visibility backstops without races.
// What: tests for multi-agent public GC cycles, long-loop back-edge sync, WK7 WeakMap/WeakRef ephemerons, OS1 triggers, S20 shape sweep, private-into-public backstop, >64 agent slots, orphan_large, and mixed sweep synchronization.
// How: runs publish-all and stress modes across concurrent JS agents and asserts AllHv1Ok after every cycle.

import oct_base.sync
import oct_exec.agents
import oct_exec.runtime
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.roots
import oct_heap.trusted
import oct_heap.word
import oct_object.shape
import oct_platform.vm
import std.atomic
import std.time

PgDecodeInt(w: word.Value): ?i32 {
    if word.IsInt32(w) {
        return some(word.UnboxInt32(w))
    }
    if word.IsDouble(w) {
        d := f64.FromBits(w)
        if d >= -2147483648.0 && d <= 2147483647.0 {
            n := Cast[i32](d)
            if f64(n) == d {
                return some(n)
            }
        }
    }
    return none
}

PgOptI32Eq(a: ?i32, b: i32): bool {
    if v := a {
        return v == b
    }
    return false
}

struct PgMultiState {
    a: &Arena
    passed: atomic.Atomic[u32]
    code: atomic.Atomic[u32]
    ready: atomic.Atomic[u32]
    done: atomic.Atomic[u32]
    aux: atomic.Atomic[u32]
    aux2: atomic.Atomic[u32]
    cycles: atomic.Atomic[i64]
    shapes_freed: atomic.Atomic[i64]
}

NewPgMultiState(a: &Arena): PgMultiState {
    return PgMultiState(
        a: a,
        passed: atomic.Atomic[u32].New(0),
        code: atomic.Atomic[u32].New(0),
        ready: atomic.Atomic[u32].New(0),
        done: atomic.Atomic[u32].New(0),
        aux: atomic.Atomic[u32].New(0),
        aux2: atomic.Atomic[u32].New(0),
        cycles: atomic.Atomic[i64].New(0),
        shapes_freed: atomic.Atomic[i64].New(0),
    )
}

// ---------------------------------------------------------------------------
// 1. PC3/PC5/PC6/PC7 under publish-all on 4 agents with HV1 after every cycle
// ---------------------------------------------------------------------------

PgIdleWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    // Allocate a temporary JS object then keep alive across multiple public GC cycles.
    _ = w.Eval("pg_idle.js", "var tmp = { x: 1, y: 2 }; var __keep = { id: 7 }; tmp = null; 7") else { word.Undefined }
    _ = arg
    sess.SetKeepAlive(true)
}

PgPublishWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    // Allocate & publish a temporary public cell and drop one while keeping another rooted.
    if !sess.BeginJob() {
        return
    }
    rk := shape.RootShapeKey(
        instance_type: 1,
        inline_cap: 0,
        internal_words: 0,
        realm_subspace: 0,
        owner: 0,
        prototype: 0,
        target_constructs: false,
        target_callable: false,
        html_dda: false,
        immutable_proto: false,
    )
    root_id := w.env.ss.GetOrCreateRootShape(none, rk) else { trusted.InvalidShapeId }
    if root_id != trusted.InvalidShapeId {
        pub_drop := w.env.s.public.AllocPublic(
            w.env.s.c, w.env.s.tbl, w.env.s.pool, mut *w.env.s.bt, mut *w.env.s.chunks, &*w.env.s.agent_cx,
            32, root_id, 0, false, none,
        ) else { u32(0) }
        _ = pub_drop
    }
    res := w.Eval("pg_pub.js", "let sum = 0; for (let i = 0; i < 64; i++) { sum += i; } sum") else { word.Undefined }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
    if arg == 1 {
        sess.SetKeepAlive(true)
    }
}

BodyPgFourAgentsPublishAll(e: mut Engine, sc: &Scope, st: &PgMultiState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(10, atomic.Release)
        return
    }
    a0 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, PgIdleWorker) else {
        st.code.Store(11, atomic.Release)
        c.Close(e)
        return
    }
    a1 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, PgIdleWorker) else {
        st.code.Store(12, atomic.Release)
        _ = a0.Terminate(&*e)
        a0.Close()
        c.Close(e)
        return
    }
    a2 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 1, PgPublishWorker) else {
        st.code.Store(13, atomic.Release)
        _ = a0.Terminate(&*e)
        _ = a1.Terminate(&*e)
        a0.Close()
        a1.Close()
        c.Close(e)
        return
    }
    a3 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, PgPublishWorker) else {
        st.code.Store(14, atomic.Release)
        _ = a0.Terminate(&*e)
        _ = a1.Terminate(&*e)
        _ = a2.Terminate(&*e)
        a0.Close()
        a1.Close()
        a2.Close()
        c.Close(e)
        return
    }

    // Run two cluster public GC cycles while 3 keep-alive agents participate and a4 joins/leaves.
    c1 := c.CollectPublic(&*e) else {
        st.code.Store(101, atomic.Release)
        a0.Close()
        a1.Close()
        a2.Close()
        a3.Close()
        c.Close(e)
        return
    }
    a4 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, PgPublishWorker) else {
        st.code.Store(15, atomic.Release)
        _ = a0.Terminate(&*e)
        _ = a1.Terminate(&*e)
        _ = a2.Terminate(&*e)
        a0.Close()
        a1.Close()
        a2.Close()
        a3.Close()
        c.Close(e)
        return
    }
    c2 := c.CollectPublic(&*e) else {
        st.code.Store(102, atomic.Release)
        a0.Close()
        a1.Close()
        a2.Close()
        a3.Close()
        a4.Close()
        c.Close(e)
        return
    }

    _ = a0.Terminate(&*e)
    _ = a1.Terminate(&*e)
    _ = a2.Terminate(&*e)

    var no_exit: ?AgentExitEntry = none
    e0 := a0.Wait(&*e, e.Io()) else { no_exit }
    e1 := a1.Wait(&*e, e.Io()) else { no_exit }
    e2 := a2.Wait(&*e, e.Io()) else { no_exit }
    e3 := a3.Wait(&*e, e.Io()) else { no_exit }
    e4 := a4.Wait(&*e, e.Io()) else { no_exit }

    a0.Close()
    a1.Close()
    a2.Close()
    a3.Close()
    a4.Close()

    hv1 := c.AllHv1Ok(&*e)
    tot := c.PublicCycles(&*e) else { -1 }
    st.cycles.Store(Cast[i64](tot), atomic.Release)
    c.Close(e)

    if c1 < 1 || c2 < 2 || tot < 2 || !hv1 {
        st.code.Store(16, atomic.Release)
        return
    }
    ok3 := if ex := e3 { ex.exit.reason == agents.ExitReason.Returned && PgOptI32Eq(PgDecodeInt(ex.result_word), 2016) } else { false }
    ok4 := if ex := e4 { ex.exit.reason == agents.ExitReason.Returned && PgOptI32Eq(PgDecodeInt(ex.result_word), 2016) } else { false }
    if e0.IsSome() && e1.IsSome() && e2.IsSome() && ok3 && ok4 {
        st.passed.Store(1, atomic.Release)
    } else {
        st.code.Store(17, atomic.Release)
    }
}

test "L6-01: PC3/PC5/PC6/PC7 under publish-all on 4 spawned agents passes HV1 after every cycle" (sys: &System) {
    var st := NewPgMultiState(sys.arena)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressPublishAll),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    try RunWithHeap[&PgMultiState](sys.arena, sys.heap, sys.io, opts, &st, BodyPgFourAgentsPublishAll)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 2. PC4: long-loop agent ends public cycle after its next loop back-edge
// ---------------------------------------------------------------------------

Pc4LongLoopWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    // Eval a JS loop long enough to span multiple rt.Poll / HandleAtPoll safepoints during CollectPublic.
    src := "let acc = 0; for (let i = 0; i < 40000; i++) { acc = (acc + i) | 0; } acc"
    res := w.Eval("pc4_loop.js", src) else { word.Undefined }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
}

BodyPc4LongLoop(e: mut Engine, sc: &Scope, st: &PgMultiState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(20, atomic.Release)
        return
    }
    ag := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, Pc4LongLoopWorker) else {
        st.code.Store(21, atomic.Release)
        c.Close(e)
        return
    }
    // Trigger public GC while the agent runs its JS loop; PC1 + PC4 must finish via back-edge polls cleanly.
    c1 := c.CollectPublic(&*e) else { -1 }
    var no_exit: ?AgentExitEntry = none
    ex_opt := ag.Wait(&*e, e.Io()) else { no_exit }
    ag.Close()
    hv1 := c.AllHv1Ok(&*e)
    c.Close(e)
    if c1 >= 1 && hv1 {
        if ex := ex_opt {
            // sum(0..39999) = 799980000
            if ex.exit.reason == agents.ExitReason.Returned && PgOptI32Eq(PgDecodeInt(ex.result_word), 799980000) {
                st.passed.Store(1, atomic.Release)
                return
            }
        }
    }
    if ex := ex_opt {
        st.aux.Store(agents.ExitReasonCode(ex.exit.reason), atomic.Release)
        st.aux2.Store(if ex.hv1_ok { 1 } else { 0 }, atomic.Release)
        if !ex.hv1_ok {
            st.cycles.Store(Cast[i64](ex.result_word & 0x00FF_FFFF_FFFF_FFFF), atomic.Release)
        }
    }
    st.code.Store(22, atomic.Release)
}

test "L6-01: PC4 long-loop JS agent finishes public cycle after next back-edge" (sys: &System) {
    var st := NewPgMultiState(sys.arena)
    try RunWithHeap[&PgMultiState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyPc4LongLoop)
    if st.passed.Load(atomic.Acquire) != 1 {
        w := Cast[u64](st.cycles.Load(atomic.Acquire))
        sys.Print("FAIL T2 code={c} rsn={r} hv1={h} fc={f} at={at} dt={dt}\n", (c: st.code.Load(atomic.Acquire), r: st.aux.Load(atomic.Acquire), h: st.aux2.Load(atomic.Acquire), f: w >> 48, at: (w >> 16) & 0xFFFFFFFF, dt: w & 0xFFFF)) else {}
    }
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 3. WK7: public-key -> private-value cycle + private WeakMap under publish-all
// ---------------------------------------------------------------------------

Wk7JsWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    // JS WeakMap + public/private cells under StressPublishAll.
    src := "var wm = new WeakMap(); (function() { var k_dead = { tag: 1 }; var v_dead = { back: k_dead }; wm.set(k_dead, v_dead); })(); var keep = { tag: 2 }; wm.set(keep, { live: 42 }); var __wm = wm; var __wm_keep = keep; wm.get(keep).live"
    res := w.Eval("wk7.js", src) else {
        _ = w.TakeException()
        word.BoxInt32(-1)
    }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
    if !w.HeapLost() {
        sess.SetKeepAlive(true)
    }
}

BodyWk7PublishAll(e: mut Engine, sc: &Scope, st: &PgMultiState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(30, atomic.Release)
        return
    }
    ag := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, Wk7JsWorker) else {
        st.code.Store(31, atomic.Release)
        c.Close(e)
        return
    }
    for {
        if s0 := ag.State(&*e) {
            if s0 == agents.AgentState.Idle {
                break
            }
        }
        e.Io().Yield() else { break }
    }
    c1 := c.CollectPublic(&*e) else { -1 }
    sf1 := c.PublicShapesFreed(&*e) else { -1 }
    c2 := c.CollectPublic(&*e) else { -1 }
    sf2 := c.PublicShapesFreed(&*e) else { -1 }
    pc := c.PublicCycles(&*e) else { -1 }
    st.shapes_freed.Store((Cast[i64](sf1) << 32) | Cast[i64](sf2), atomic.Release)
    _ = ag.Terminate(&*e)
    var no_exit: ?AgentExitEntry = none
    ex_opt := ag.Wait(&*e, e.Io()) else { no_exit }
    ag.Close()
    hv1 := c.AllHv1Ok(&*e)
    c.Close(e)
    if c1 >= 1 && c2 >= 2 && hv1 {
        if ex := ex_opt {
            if PgOptI32Eq(PgDecodeInt(ex.result_word), 42) {
                st.passed.Store(1, atomic.Release)
                return
            }
        }
    }
    if ex := ex_opt {
        st.aux.Store(if ex.hv1_ok { 1 } else { 0 }, atomic.Release)
        st.aux2.Store((Cast[u32](pc) << 8) | agents.ExitReasonCode(ex.exit.reason), atomic.Release)
        st.cycles.Store(Cast[i64](ex.result_word & 0x00FF_FFFF_FFFF_FFFF), atomic.Release)
    }
    st.code.Store(32, atomic.Release)
}

test "L6-01: WK7 WeakMap with public-key/private-value cycle under publish-all passes HV1" (sys: &System) {
    var st := NewPgMultiState(sys.arena)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressPublishAll),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    try RunWithHeap[&PgMultiState](sys.arena, sys.heap, sys.io, opts, &st, BodyWk7PublishAll)
    if st.passed.Load(atomic.Acquire) != 1 {
        w := Cast[u64](st.cycles.Load(atomic.Acquire))
        ar := st.aux2.Load(atomic.Acquire)
        sfp := st.shapes_freed.Load(atomic.Acquire)
        sys.Print("FAIL T3 code={c} pc={pc} sf1={sf1} sf2={sf2} hv1={h} rsn={r} fc={f} at={a} dt={d}\n", (c: st.code.Load(atomic.Acquire), pc: ar >> 8, sf1: sfp >> 32, sf2: sfp & 0xFFFFFFFF, h: st.aux.Load(atomic.Acquire), r: ar & 0xFF, f: w >> 48, a: (w >> 16) & 0xFFFFFFFF, d: w & 0xFFFF)) else {}
    }
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 4. OS1 PC1 trigger starts an agent's old-space mark cycle when PC1 starts
// ---------------------------------------------------------------------------

Os1TriggerWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    markings_before := w.env.cycle.Markings()
    // Allocate a valid JS object so old-space marking has real live objects without InvalidShapeId.
    _ = w.Eval("os1.js", "var __os1_keep = { a: 1, b: 2 }; 1") else { word.Undefined }
    // Signal readiness and let the supervisor run a public GC cycle while we execute safepoints.
    _ = sess.EndJob(&*w)
    sess.SetResult(word.BoxInt32(Cast[i32](markings_before)))
    // Keep alive briefly; safepoint wakes will run SyncPublicCycle which triggers OS1 on PC1!
    var iters: i32 = 0
    for !sess.Poll(&*w) && iters < 3000 {
        iters += 1
        runtime.Safepoint(mut w.env)
        if w.env.cycle.Markings() > markings_before {
            sess.SetResult(word.BoxInt32(Cast[i32](w.env.cycle.Markings())))
            break
        }
        sess.io.Sleep(time.Millis(1)) else { break }
    }
}

BodyOs1Pc1Trigger(e: mut Engine, sc: &Scope, st: &PgMultiState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(40, atomic.Release)
        return
    }
    ag := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, Os1TriggerWorker) else {
        st.code.Store(41, atomic.Release)
        c.Close(e)
        return
    }
    for {
        if st_ag := ag.State(&*e) {
            if st_ag != agents.AgentState.Starting {
                break
            }
        }
        e.Io().Yield() else { break }
    }
    c1 := c.CollectPublic(&*e) else { -1 }
    var no_exit: ?AgentExitEntry = none
    ex_opt := ag.Wait(&*e, e.Io()) else { no_exit }
    ag.Close()
    hv1 := c.AllHv1Ok(&*e)
    c.Close(e)
    if c1 >= 1 && hv1 {
        if ex := ex_opt {
            if v := PgDecodeInt(ex.result_word) {
                if v >= 1 {
                    st.passed.Store(1, atomic.Release)
                    return
                }
            }
            st.aux.Store(agents.ExitReasonCode(ex.exit.reason), atomic.Release)
            st.aux2.Store(if ex.hv1_ok { 1 } else { 0 }, atomic.Release)
        }
        st.code.Store(43, atomic.Release)
        return
    }
    if ex := ex_opt {
        st.aux.Store(agents.ExitReasonCode(ex.exit.reason), atomic.Release)
        st.aux2.Store(if ex.hv1_ok { 1 } else { 0 }, atomic.Release)
        st.cycles.Store(Cast[i64](ex.result_word & 0x00FF_FFFF_FFFF_FFFF), atomic.Release)
        st.shapes_freed.Store(Cast[i64](c1), atomic.Release)
    }
    st.code.Store(42, atomic.Release)
}

test "L6-01: OS1 PC1 trigger starts idle agent old-space marking cycle" (sys: &System) {
    var st := NewPgMultiState(sys.arena)
    try RunWithHeap[&PgMultiState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyOs1Pc1Trigger)
    if st.passed.Load(atomic.Acquire) != 1 {
        w := Cast[u64](st.cycles.Load(atomic.Acquire))
        sys.Print("FAIL T4 code={c} c1={c1} aux={a} hv1={h} fc={f} at={at} dt={dt}\n", (c: st.code.Load(atomic.Acquire), c1: st.shapes_freed.Load(atomic.Acquire), a: st.aux.Load(atomic.Acquire), h: st.aux2.Load(atomic.Acquire), f: w >> 48, at: (w >> 16) & 0xFFFFFFFF, dt: w & 0xFFFF)) else {}
    }
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 5. S20 multi-agent public cluster shape reclamation
// ---------------------------------------------------------------------------

S20ShapeWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    rk := shape.RootShapeKey(
        instance_type: 1,
        inline_cap: 0,
        internal_words: 0,
        realm_subspace: 0,
        owner: 0,
        prototype: 0,
        target_constructs: false,
        target_callable: false,
        html_dda: false,
        immutable_proto: false,
    )
    root_id := w.env.ss.GetOrCreateRootShape(none, rk) else { trusted.InvalidShapeId }
    dead_shape := if root_id != trusted.InvalidShapeId {
        w.env.ss.AddDataProperty(root_id, 9101, 0b111) else { trusted.InvalidShapeId }
    } else {
        trusted.InvalidShapeId
    }
    live_shape := if root_id != trusted.InvalidShapeId {
        w.env.ss.AddDataProperty(root_id, 9102, 0b111) else { trusted.InvalidShapeId }
    } else {
        trusted.InvalidShapeId
    }
    if live_shape != trusted.InvalidShapeId {
        pub_live := w.env.s.public.AllocPublic(
            w.env.s.c, w.env.s.tbl, w.env.s.pool, mut *w.env.s.bt, mut *w.env.s.chunks, &*w.env.s.agent_cx,
            32, live_shape, 0, false, none,
        ) else { u32(0) }
        if pub_live != 0 {
            _ = w.env.realm.DefineGlobalProperty(9199, word.EncodeObjectUnchecked(pub_live), 0b111, w.env.realm.GlobalShapeId(), 0) else { none }
        }
    }
    _ = dead_shape
    _ = sess.EndJob(&*w)
    sess.SetKeepAlive(true)
}

BodyS20ClusterShapes(e: mut Engine, sc: &Scope, st: &PgMultiState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(50, atomic.Release)
        return
    }
    a0 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, S20ShapeWorker) else {
        st.code.Store(51, atomic.Release)
        c.Close(e)
        return
    }
    a1 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, PgIdleWorker) else {
        st.code.Store(52, atomic.Release)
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
    c1 := c.CollectPublic(&*e) else { -1 }
    c2 := c.CollectPublic(&*e) else { -1 }
    freed := c.PublicShapesFreed(&*e) else { -1 }
    st.shapes_freed.Store(Cast[i64](freed), atomic.Release)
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
    } else {
        st.code.Store(53, atomic.Release)
    }
}

test "L6-01: S20 multi-agent public cluster shapes are reclaimed when unreachable while live shapes remain" (sys: &System) {
    var st := NewPgMultiState(sys.arena)
    try RunWithHeap[&PgMultiState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyS20ClusterShapes)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 6. H9 / BR2 (d): private-into-public with backstop ends offending agent while cluster survives
// ---------------------------------------------------------------------------

PgSurvivorWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    res := w.Eval("h9_surv.js", "21 * 2") else { word.Undefined }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
}

BodyPrivateIntoPublicBackstop(e: mut Engine, sc: &Scope, st: &PgMultiState into sc) {
    _ = sc
    // Verify lockdown forces backstop=true even if opts.backstop is false.
    var lock_opts := ClusterOptions.Default()
    lock_opts.lockdown = true
    lock_opts.backstop = false
    var c_lock := e.NewCluster(st.a, lock_opts) else {
        st.code.Store(60, atomic.Release)
        return
    }
    if !c_lock.Backstop() || !c_lock.Lockdown() {
        st.code.Store(61, atomic.Release)
        c_lock.Close(e)
        return
    }
    c_lock.Close(e)

    // With StressPrivateIntoPublic, backstop is automatically enabled; offending agent triggers FlagIntegrity & exits
    // with ExitReason.Memory + !hv1_ok while sibling survivor & post-incident survivor evaluate JS cleanly.
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(62, atomic.Release)
        return
    }
    if !c.Backstop() {
        st.code.Store(63, atomic.Release)
        c.Close(e)
        return
    }
    offender := c.SpawnEval(&*e, AgentSpawnOptions.Default(), "1 + 1") else {
        st.code.Store(64, atomic.Release)
        c.Close(e)
        return
    }
    surv1 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, PgSurvivorWorker) else {
        st.code.Store(65, atomic.Release)
        offender.Close()
        c.Close(e)
        return
    }

    var no_exit: ?AgentExitEntry = none
    ex_off := offender.Wait(&*e, e.Io()) else { no_exit }
    ex_s1 := surv1.Wait(&*e, e.Io()) else { no_exit }
    offender.Close()
    surv1.Close()

    // Spawn a second survivor after offender died to prove the cluster remains healthy.
    surv2 := c.SpawnEval(&*e, AgentSpawnOptions.Default(), "100 + 23") else {
        st.code.Store(66, atomic.Release)
        c.Close(e)
        return
    }
    ex_s2 := surv2.Wait(&*e, e.Io()) else { no_exit }
    surv2.Close()

    all_ok := c.AllHv1Ok(&*e)
    c.Close(e)

    off_ok := if ex := ex_off { ex.exit.reason == agents.ExitReason.Memory && !ex.hv1_ok } else { false }
    s1_ok := if ex := ex_s1 { !ex.hv1_ok } else { false }
    // Under StressPrivateIntoPublic, every spawned agent injects at teardown; verify offender hit Memory + !hv1_ok,
    // and both survivors completed their JS evaluations before teardown!
    _ = s1_ok
    s1_eval := if ex := ex_s1 { PgOptI32Eq(PgDecodeInt(ex.result_word), 42) } else { false }
    s2_eval := if ex := ex_s2 { PgOptI32Eq(PgDecodeInt(ex.result_word), 123) } else { false }
    if off_ok && !all_ok && s1_eval && s2_eval {
        st.passed.Store(1, atomic.Release)
    } else {
        st.code.Store(67, atomic.Release)
    }
}

test "L6-01: private-into-public with backstop ends offending agent with heap-integrity report while cluster survives" (sys: &System) {
    var st := NewPgMultiState(sys.arena)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressPrivateIntoPublic),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    try RunWithHeap[&PgMultiState](sys.arena, sys.heap, sys.io, opts, &st, BodyPrivateIntoPublicBackstop)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

H9OffenderWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    pub_c := w.env.s.public.AllocPublic(
        w.env.s.c, w.env.s.tbl, w.env.s.pool, mut *w.env.s.bt, mut *w.env.s.chunks, &*w.env.s.agent_cx,
        32, trusted.InvalidShapeId, 0, true, none,
    ) else { u32(0) }
    priv_c := w.env.s.old.AllocOld(
        w.env.s.c, w.env.s.tbl, w.env.s.pool, mut *w.env.s.bt, mut *w.env.s.chunks, &*w.env.s.agent_cx,
        32, trusted.InvalidShapeId, 0, none,
    ) else { u32(0) }
    if pub_c != 0 && priv_c != 0 {
        _ = barrier.WriteBarrierValue(
            w.env.s.c, mut *w.env.s.bt, mut *w.env.s.bctx, mut *w.env.s.agent_cx,
            pub_c, 32, 16, word.EncodeObjectUnchecked(priv_c),
        )
    }
    _ = sess.EndJob(&*w)
}

BodyExplicitBackstopIsolation(e: mut Engine, sc: &Scope, st: &PgMultiState into sc) {
    _ = sc
    var b_opts := ClusterOptions.Default()
    b_opts.backstop = true
    var c := e.NewCluster(st.a, b_opts) else {
        st.code.Store(68, atomic.Release)
        return
    }
    if !c.Backstop() {
        st.code.Store(69, atomic.Release)
        c.Close(e)
        return
    }
    offender := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, H9OffenderWorker) else {
        st.code.Store(680, atomic.Release)
        c.Close(e)
        return
    }
    surv1 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, PgSurvivorWorker) else {
        st.code.Store(681, atomic.Release)
        offender.Close()
        c.Close(e)
        return
    }
    var no_exit: ?AgentExitEntry = none
    ex_off := offender.Wait(&*e, e.Io()) else { no_exit }
    ex_s1 := surv1.Wait(&*e, e.Io()) else { no_exit }
    offender.Close()
    surv1.Close()

    surv2 := c.SpawnEval(&*e, AgentSpawnOptions.Default(), "100 + 23") else {
        st.code.Store(682, atomic.Release)
        c.Close(e)
        return
    }
    ex_s2 := surv2.Wait(&*e, e.Io()) else { no_exit }
    surv2.Close()
    c.Close(e)

    off_ok := if ex := ex_off { ex.exit.reason == agents.ExitReason.Memory && !ex.hv1_ok } else { false }
    s1_ok := if ex := ex_s1 { ex.exit.reason == agents.ExitReason.Returned && ex.hv1_ok && PgOptI32Eq(PgDecodeInt(ex.result_word), 42) } else { false }
    s2_ok := if ex := ex_s2 { ex.exit.reason == agents.ExitReason.Returned && ex.hv1_ok && PgOptI32Eq(PgDecodeInt(ex.result_word), 123) } else { false }
    if off_ok && s1_ok && s2_ok {
        st.passed.Store(1, atomic.Release)
    } else {
        st.code.Store(683, atomic.Release)
    }
}

test "L6-01: explicit backstop=true isolates offending agent while sibling agents exit cleanly with HV1 ok" (sys: &System) {
    var st := NewPgMultiState(sys.arena)
    try RunWithHeap[&PgMultiState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyExplicitBackstopIsolation)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 7. H9: default backstop=false avoids slow path on public writes outside cycles
// ---------------------------------------------------------------------------

H9OffWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    pub_a := w.env.s.public.AllocPublic(
        w.env.s.c, w.env.s.tbl, w.env.s.pool, mut *w.env.s.bt, mut *w.env.s.chunks, &*w.env.s.agent_cx,
        32, trusted.InvalidShapeId, 0, false, none,
    ) else { u32(0) }
    pub_b := w.env.s.public.AllocPublic(
        w.env.s.c, w.env.s.tbl, w.env.s.pool, mut *w.env.s.bt, mut *w.env.s.chunks, &*w.env.s.agent_cx,
        32, trusted.InvalidShapeId, 0, false, none,
    ) else { u32(0) }
    if pub_a != 0 && pub_b != 0 && !w.env.s.bctx.BackstopEnabled() {
        before_slow := w.env.s.bctx.SlowCallCount()
        ok := barrier.WriteBarrierValue(
            w.env.s.c, mut *w.env.s.bt, mut *w.env.s.bctx, mut *w.env.s.agent_cx,
            pub_a, 32, 16, word.EncodeObjectUnchecked(pub_b),
        )
        after_slow := w.env.s.bctx.SlowCallCount()
        if ok && after_slow == before_slow && !w.HeapLost() {
            sess.SetResult(word.BoxInt32(1))
        }
    }
    _ = sess.EndJob(&*w)
}

BodyH9DefaultOff(e: mut Engine, sc: &Scope, st: &PgMultiState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(70, atomic.Release)
        return
    }
    if c.Backstop() {
        st.code.Store(71, atomic.Release)
        c.Close(e)
        return
    }
    ag := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, H9OffWorker) else {
        st.code.Store(72, atomic.Release)
        c.Close(e)
        return
    }
    var no_exit: ?AgentExitEntry = none
    ex_opt := ag.Wait(&*e, e.Io()) else { no_exit }
    ag.Close()
    hv1 := c.AllHv1Ok(&*e)
    c.Close(e)
    if hv1 {
        if ex := ex_opt {
            if PgOptI32Eq(PgDecodeInt(ex.result_word), 1) {
                st.passed.Store(1, atomic.Release)
                return
            }
        }
    }
    st.code.Store(73, atomic.Release)
}

test "L6-01: H9 default backstop=false enters zero slow paths for public-into-public writes outside cycles" (sys: &System) {
    var st := NewPgMultiState(sys.arena)
    try RunWithHeap[&PgMultiState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyH9DefaultOff)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 8. Regression tests (>64 slots, orphan_large, mixed-sweep race)
// ---------------------------------------------------------------------------

PgEmptyKeepWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    _ = sess.EndJob(&*w)
    if !w.HeapLost() {
        sess.SetKeepAlive(true)
    }
}

BodySlotsOver64(e: mut Engine, sc: &Scope, st: &PgMultiState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(80, atomic.Release)
        return
    }
    alloc := st.a.Alloc()
    var ags := HeapList[Agent].New(alloc)
    defer {
        for ag := ags.Pop() {
            ag.Close()
        }
        ags.FreeEmpty(alloc)
    }
    var no_exit: ?AgentExitEntry = none
    var spawn_ok := true
    for _ in 0..66 {
        ag := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, PgEmptyKeepWorker) else {
            spawn_ok = false
            break
        }
        ags.Push(alloc, ag) else {
            _ = ag.Terminate(&*e)
            _ = ag.Wait(&*e, e.Io()) else { no_exit }
            ag.Close()
            spawn_ok = false
            break
        }
    }
    var c1: int = -1
    var c2: int = -1
    if spawn_ok {
        c1 = c.CollectPublic(&*e) else { -1 }
        c2 = c.CollectPublic(&*e) else { -1 }
    }
    var all_exited := true
    for ag := ags.Pop() {
        _ = ag.Terminate(&*e)
        ex := ag.Wait(&*e, e.Io()) else { no_exit }
        if !ex.IsSome() {
            all_exited = false
        }
        ag.Close()
    }
    hv1 := c.AllHv1Ok(&*e)
    c.Close(e)
    if spawn_ok && all_exited && c1 >= 1 && c2 >= 2 && hv1 {
        st.passed.Store(1, atomic.Release)
    } else {
        st.code.Store(81, atomic.Release)
    }
}

test "L6-01 review: >64 agent slots (66 concurrent agents) coordinate public cycles cleanly with AllHv1Ok" (sys: &System) {
    var st := NewPgMultiState(sys.arena)
    try RunWithHeap[&PgMultiState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodySlotsOver64)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

PgLargeOrphanWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    rk := shape.RootShapeKey(
        instance_type: 1,
        inline_cap: 0,
        internal_words: 0,
        realm_subspace: 0,
        owner: 0,
        prototype: 0,
        target_constructs: false,
        target_callable: false,
        html_dda: false,
        immutable_proto: false,
    )
    root_id := w.env.ss.GetOrCreateRootShape(none, rk) else { trusted.InvalidShapeId }
    if root_id != trusted.InvalidShapeId {
        // Unrooted 64 KiB public large allocation handed off via orphan_large at teardown.
        orphan_lg := w.env.s.public.AllocPublic(
            w.env.s.c, w.env.s.tbl, w.env.s.pool, mut *w.env.s.bt, mut *w.env.s.chunks, &*w.env.s.agent_cx,
            64 * 1024, root_id, 0, true, none,
        ) else { u32(0) }
        if orphan_lg != 0 {
            sess.SetResult(word.BoxInt32(1))
        }
    }
    _ = sess.EndJob(&*w)
}

PgLargeKeepWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    rk := shape.RootShapeKey(
        instance_type: 1,
        inline_cap: 0,
        internal_words: 0,
        realm_subspace: 0,
        owner: 0,
        prototype: 0,
        target_constructs: false,
        target_callable: false,
        html_dda: false,
        immutable_proto: false,
    )
    root_id := w.env.ss.GetOrCreateRootShape(none, rk) else { trusted.InvalidShapeId }
    if root_id != trusted.InvalidShapeId {
        live_lg := w.env.s.public.AllocPublic(
            w.env.s.c, w.env.s.tbl, w.env.s.pool, mut *w.env.s.bt, mut *w.env.s.chunks, &*w.env.s.agent_cx,
            64 * 1024, root_id, 0, true, none,
        ) else { u32(0) }
        drop_lg := w.env.s.public.AllocPublic(
            w.env.s.c, w.env.s.tbl, w.env.s.pool, mut *w.env.s.bt, mut *w.env.s.chunks, &*w.env.s.agent_cx,
            64 * 1024, root_id, 0, true, none,
        ) else { u32(0) }
        _ = drop_lg
        if live_lg != 0 {
            _ = w.env.realm.DefineGlobalProperty(9201, word.EncodeObjectUnchecked(live_lg), 0b111, w.env.realm.GlobalShapeId(), 0) else { none }
            sess.SetResult(word.BoxInt32(2))
        }
    }
    _ = sess.EndJob(&*w)
    if !w.HeapLost() {
        sess.SetKeepAlive(true)
    }
}

BodyOrphanAndLiveLarge(e: mut Engine, sc: &Scope, st: &PgMultiState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(82, atomic.Release)
        return
    }
    orph := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, PgLargeOrphanWorker) else {
        st.code.Store(83, atomic.Release)
        c.Close(e)
        return
    }
    var no_exit: ?AgentExitEntry = none
    ex_orph := orph.Wait(&*e, e.Io()) else { no_exit }
    orph.Close()

    keeper := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, PgLargeKeepWorker) else {
        st.code.Store(84, atomic.Release)
        c.Close(e)
        return
    }
    c1 := c.CollectPublic(&*e) else { -1 }
    freed := c.PublicFreedBlocks(&*e) else { -1 }
    _ = keeper.Terminate(&*e)
    ex_keep := keeper.Wait(&*e, e.Io()) else { no_exit }
    keeper.Close()
    hv1 := c.AllHv1Ok(&*e)
    c.Close(e)

    ok_o := if ex := ex_orph { ex.hv1_ok && PgOptI32Eq(PgDecodeInt(ex.result_word), 1) } else { false }
    ok_k := if ex := ex_keep { ex.hv1_ok && PgOptI32Eq(PgDecodeInt(ex.result_word), 2) } else { false }
    if ok_o && ok_k && c1 >= 1 && freed >= 1 && hv1 {
        st.passed.Store(1, atomic.Release)
    } else {
        st.code.Store(85, atomic.Release)
    }
}

test "L6-01 review: public large allocation sweeps live and via orphan_large after owner exits" (sys: &System) {
    var st := NewPgMultiState(sys.arena)
    try RunWithHeap[&PgMultiState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyOrphanAndLiveLarge)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

H8AndActivityJsWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    src := "var __live_mix = []; for (let i = 0; i < 400; i++) { var tmp = { a: i, b: i + 1 }; if ((i & 7) === 0) __live_mix.push(tmp); } let s = 0; for (let j = 0; j < 20000; j++) { s = (s + j) | 0; } __live_mix.length"
    res := w.Eval("h8_mix.js", src) else { word.Undefined }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
    if !w.HeapLost() {
        sess.SetKeepAlive(true)
    }
}

BodyH8AndMutatorDeferral(e: mut Engine, sc: &Scope, st: &PgMultiState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(86, atomic.Release)
        return
    }
    a0 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, H8AndActivityJsWorker) else {
        st.code.Store(87, atomic.Release)
        c.Close(e)
        return
    }
    a1 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, S20ShapeWorker) else {
        st.code.Store(88, atomic.Release)
        _ = a0.Terminate(&*e)
        a0.Close()
        c.Close(e)
        return
    }
    a2 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, Pc4LongLoopWorker) else {
        st.code.Store(89, atomic.Release)
        _ = a0.Terminate(&*e)
        _ = a1.Terminate(&*e)
        a0.Close()
        a1.Close()
        c.Close(e)
        return
    }
    c1 := c.CollectPublic(&*e) else { -1 }
    var no_exit: ?AgentExitEntry = none
    ex2 := a2.Wait(&*e, e.Io()) else { no_exit }
    a2.Close()
    for {
        s0 := a0.State(&*e) else { agents.AgentState.Dead }
        s1 := a1.State(&*e) else { agents.AgentState.Dead }
        d0 := s0 == agents.AgentState.Idle || s0 == agents.AgentState.Dead || s0 == agents.AgentState.Reaped
        d1 := s1 == agents.AgentState.Idle || s1 == agents.AgentState.Dead || s1 == agents.AgentState.Reaped
        if d0 && d1 {
            break
        }
        e.Io().Yield() else { break }
    }
    c2 := c.CollectPublic(&*e) else { -1 }
    _ = a0.Terminate(&*e)
    _ = a1.Terminate(&*e)
    ex0 := a0.Wait(&*e, e.Io()) else { no_exit }
    ex1 := a1.Wait(&*e, e.Io()) else { no_exit }
    a0.Close()
    a1.Close()
    hv1 := c.AllHv1Ok(&*e)
    c.Close(e)
    ok0 := if ex := ex0 { ex.hv1_ok && PgOptI32Eq(PgDecodeInt(ex.result_word), 50) } else { false }
    ok1 := if ex := ex1 { ex.hv1_ok } else { false }
    ok2 := if ex := ex2 { ex.hv1_ok && PgOptI32Eq(PgDecodeInt(ex.result_word), 799980000) } else { false }
    if ok0 && ok1 && ok2 && c1 >= 1 && c2 >= 2 && hv1 {
        st.passed.Store(1, atomic.Release)
    } else {
        st.code.Store(90, atomic.Release)
    }
}

test "L6-01 review: multi-agent H8 mixed sweep under publish-all and concurrent mutator runs HV1-clean" (sys: &System) {
    var st := NewPgMultiState(sys.arena)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressPublishAll),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    try RunWithHeap[&PgMultiState](sys.arena, sys.heap, sys.io, opts, &st, BodyH8AndMutatorDeferral)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// WeakRef.deref() phase semantics across WeakWait / WeakClear / Sweeping
// ---------------------------------------------------------------------------

PgWeakRefPhaseWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    _ = w.Eval(
        "wr_setup.js",
        "var wait_o = { tag: 33 }; var dead_o = { tag: 11 }; var live_o = { tag: 22 }; var wr_wait = new WeakRef(wait_o); var wr_dead = new WeakRef(dead_o); var wr_live = new WeakRef(live_o); $262.gc();",
    ) else {
        _ = sess.EndJob(&*w)
        return
    }
    w.MicrotaskCheckpoint() else {}
    k_wait := Atom(mut w.env, "wait_o") else {
        _ = sess.EndJob(&*w)
        return
    }
    k_dead := Atom(mut w.env, "dead_o") else {
        _ = sess.EndJob(&*w)
        return
    }
    k_live := Atom(mut w.env, "live_o") else {
        _ = sess.EndJob(&*w)
        return
    }
    v_wait := w.env.realm.GetGlobalBinding(k_wait).val
    v_dead := w.env.realm.GetGlobalBinding(k_dead).val
    v_live := w.env.realm.GetGlobalBinding(k_live).val
    pgc := sess.sup.pub_gc
    if !word.IsObject(v_wait) || !word.IsObject(v_dead) || !word.IsObject(v_live) {
        _ = sess.EndJob(&*w)
        return
    }
    wait_idx := word.RefIndex(v_wait)
    dead_idx := word.RefIndex(v_dead)
    live_idx := word.RefIndex(v_live)
    var ag_blk := trusted.AgentBlock.NewUnpublished() else {
        _ = sess.EndJob(&*w)
        return
    }
    defer { _ = ag_blk.Free() }
    var ag := ag_blk.Split()
    var hp := roots.Heap.Of(mut ag)
    var ents: [3]halo.PublishEntry = [
        halo.PublishEntry(idx: wait_idx, size_bytes: 32, is_string: false, is_slice: false, slice_parent: 0),
        halo.PublishEntry(idx: dead_idx, size_bytes: 32, is_string: false, is_slice: false, slice_parent: 0),
        halo.PublishEntry(idx: live_idx, size_bytes: 32, is_string: false, is_slice: false, slice_parent: 0),
    ]
    if halo.CommitPublishBitsInCycle(&hp, w.env.s.c, mut *w.env.s.bt, mut w.env.cycle.pub_starts, &ents, false, some(pgc), 0) != 3 {
        _ = sess.EndJob(&*w)
        return
    }
    _ = w.Eval("wr_drop.js", "wait_o = null; dead_o = null;") else {}
    w.MicrotaskCheckpoint() else {}

    layouts := halo.Layouts(shapes: w.env.ss.Table(), types: w.env.types)
    c1 := pgc.BeginPublicCycle(w.env.s.c, &*w.env.s.bt, layouts)
    if c1 == 0 {
        _ = sess.EndJob(&*w)
        return
    }
    // Mark ONLY live_idx; leave wait_idx and dead_idx unmarked entering PubPhaseWeakWait.
    _ = pgc.MarkPublicRef(w.env.s.c, &*w.env.s.bt, live_idx, c1)
    var sy := sync.EngineSync.New()

    // 1. PubPhaseWeakWait: WeakRef.deref preserves monotonicity by keeping wait_idx alive via HelperEnter + MarkPublicRef.
    _ = pgc.proto.EnterWeakWait(mut sy)
    ww_res := w.Eval("wr_ww.js", "(wr_wait.deref().tag === 33 && wr_live.deref().tag === 22) ? 1 : 0") else { word.BoxInt32(0) }
    ww_wait_marked := halo.IsPublicCellAlive(pgc, w.env.s.c, &*w.env.s.bt, wait_idx, c1)
    ww_helpers_clear := pgc.proto.BusyHelpers(mut sy) == 0

    // 2. PubPhaseWeakClear: unmarked dead_idx returns undefined without resurrection; live & wait-kept targets stay live.
    pgc.proto.EnterWeakClear(mut sy)
    wc_res := w.Eval("wr_wc.js", "(wr_dead.deref() === undefined && wr_wait.deref().tag === 33 && wr_live.deref().tag === 22) ? 1 : 0") else { word.BoxInt32(0) }
    wc_dead_not_resurrected := !halo.IsPublicCellAlive(pgc, w.env.s.c, &*w.env.s.bt, dead_idx, c1)

    // 3. PubPhaseSweeping: live and freshly published (unmarked for c1) public targets never suffer false-dead undefined.
    pgc.proto.EnterSweep(mut sy)
    _ = w.Eval("wr_fresh.js", "var fresh_o = { tag: 44 }; var wr_fresh = new WeakRef(fresh_o);") else {}
    k_fresh := Atom(mut w.env, "fresh_o") else {
        pgc.proto.FinishCycle(mut sy)
        _ = sess.EndJob(&*w)
        return
    }
    v_fresh := w.env.realm.GetGlobalBinding(k_fresh).val
    var fresh_ok := false
    if word.IsObject(v_fresh) {
        fresh_idx := word.RefIndex(v_fresh)
        var f_ents: [1]halo.PublishEntry = [
            halo.PublishEntry(idx: fresh_idx, size_bytes: 32, is_string: false, is_slice: false, slice_parent: 0),
        ]
        if halo.CommitPublishBitsInCycle(&hp, w.env.s.c, mut *w.env.s.bt, mut w.env.cycle.pub_starts, &f_ents, false, some(pgc), 0) == 1 {
            sw_res := w.Eval("wr_sw.js", "(wr_live.deref().tag === 22 && wr_wait.deref().tag === 33 && wr_fresh.deref().tag === 44) ? 1 : 0") else { word.BoxInt32(0) }
            fresh_ok = PgOptI32Eq(PgDecodeInt(sw_res), 1)
        }
    }

    pgc.proto.FinishCycle(mut sy)
    ok := PgOptI32Eq(PgDecodeInt(ww_res), 1) && ww_wait_marked && ww_helpers_clear &&
        PgOptI32Eq(PgDecodeInt(wc_res), 1) && wc_dead_not_resurrected && fresh_ok
    sess.SetResult(word.BoxInt32(if ok { 1 } else { 0 }))
    _ = sess.EndJob(&*w)
}

BodyO03WeakRefPublicPhases(e: mut Engine, sc: &Scope, st: &PgMultiState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(1, atomic.Release)
        return
    }
    a1 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, PgWeakRefPhaseWorker) else {
        c.Close(e)
        st.code.Store(2, atomic.Release)
        return
    }
    var no_e: ?AgentExitEntry = none
    ex := a1.Wait(&*e, e.Io()) else { no_e }
    a1.Close()
    c.Close(e)
    if entry := ex {
        if entry.exit.reason == agents.ExitReason.Returned && PgOptI32Eq(PgDecodeInt(entry.result_word), 1) {
            st.passed.Store(1, atomic.Release)
            return
        }
    }
    st.code.Store(3, atomic.Release)
}

test "O03 [B-4]: WeakRef.deref() keeps targets alive in WeakWait, hides dead in WeakClear, and avoids false-dead in Sweeping" (sys: &System) {
    var st := NewPgMultiState(sys.arena)
    try RunWithHeap[&PgMultiState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyO03WeakRefPublicPhases)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// Concurrent BeginPublicCycle blocks while BusyLargeSweepers > 0
// ---------------------------------------------------------------------------

PgB1BeginCycleTask(
    pgc: &halo.PublicGC,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    shapes: &trusted.ShapeTable,
    types: &trusted.InstanceTypeTable,
    entered: &atomic.Atomic[u32],
    started: &atomic.Atomic[u32],
) {
    // release; pairs with acquire wait in test body
    entered.Store(1, atomic.Release)
    layouts := halo.Layouts(shapes: shapes, types: types)
    c2 := pgc.BeginPublicCycle(c, bt, layouts)
    // release; pairs with acquire load in test body
    started.Store(c2, atomic.Release)
}

test "O03 [B-1]: BeginPublicCycle waits for BusyLargeSweepers == 0 before wiping large mark bits" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(1024, 256)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 1024)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.New(256, 256)
    defer types.Release()
    try types.Register(trusted.InstanceTypeDesc(
        instance_type: 1,
        fixed_internal_words: 0,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [0; 8],
    ))
    var rec := trusted.InvalidShapeRecord
    rec.instance_type = 1
    rec.inline_cap = 2
    rec.prototype = word.Null
    obj_sid := try shapes.AllocShape(rec)
    layouts := halo.Layouts(shapes: &shapes, types: &types)

    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var pub_pool := try halo.PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_gc := try halo.PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()
    var pub_alloc := halo.PublicBlockAllocator.NewWithPool(&a, 1, &pub_pool)
    defer pub_alloc.Close()
    var agent_cx := cx.NewCx()
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = 1
    var s := sync.EngineSync.New()

    lg_idx := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32 * 1024, obj_sid, 0, true, none)
    _ = pub_gc.SlotJoin(mut s, 1)
    c1 := pub_gc.BeginPublicCycle(&c, &bt, layouts)
    Assert(c1 != 0)
    Assert(pub_gc.MarkPublicRef(&c, &bt, lg_idx, c1))
    Assert(bt.HasMarkBit(lg_idx))
    pub_gc.proto.EnterSweep(mut s)
    sw_c := pub_gc.TryClaimLargeSweep(mut s, 1)
    Assert(sw_c == c1 && pub_gc.proto.BusyLargeSweepers(mut s) == 1)
    // Simulate coordinator finishing AllActiveMixedSwept and returning to PubPhaseIdle while slot 1 is still
    // preempted inside SweepPublicLargeIfDue.
    pub_gc.proto.FinishCycle(mut s)

    entered := atomic.Atomic[u32].New(0)
    started := atomic.Atomic[u32].New(0)
    scope sc := sys.io.Scope() {
        sc.go PgB1BeginCycleTask(&pub_gc, &c, &bt, &shapes, &types, &entered, &started)
        for {
            // acquire; pairs with release in PgB1BeginCycleTask
            if entered.Load(atomic.Acquire) != 0 {
                break
            }
            atomic.Pause()
        }
        sys.io.Sleep(time.Millis(15)) else {}
        // acquire; pairs with release in PgB1BeginCycleTask
        Assert(started.Load(atomic.Acquire) == 0)
        Assert(bt.HasMarkBit(lg_idx))
        pub_gc.FinishLargeSweep(mut s)
    }

    // acquire; pairs with release in PgB1BeginCycleTask
    Assert(started.Load(atomic.Acquire) == c1 +% 1)
    Assert(pub_gc.proto.BusyLargeSweepers(mut s) == 0)
    Assert(!bt.HasMarkBit(lg_idx))
    pub_gc.proto.FinishCycle(mut s)
    pub_gc.SlotLeave(mut s, 1)
}
