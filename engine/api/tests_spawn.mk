// Why: agent spawning must enforce job boundaries, clean termination, waiter cleanup, HV1 verification, public symbols, and registry scaling.
// What: tests for SpawnEval traces, MK_CARRIERS=2 job migration, Starting/Idle/Running termination, WaiterTable cleanup, HV1 teardown, shared public symbols, >=48 live agents, Cluster.Close, and disjoint data-cage windows.
// How: spawns up to 148 agents sequentially and 48+ simultaneously while checking exit records and registry slot reuse.

import oct_exec.agents
import oct_exec.runtime
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_object.symbol
import std.atomic
import std.proc
import stdrt = std.runtime
import std.time

// ---------------------------------------------------------------------------
// Local helpers (no var globals, all state flows through `octavian.RunWithHeap`).
// ---------------------------------------------------------------------------

DecodeIntWord(w: word.Value): ?i32 {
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

OptI32Eq(a: ?i32, b: i32): bool {
    if v := a {
        return v == b
    }
    return false
}

OptIntEq(a: ?int, b: int): bool {
    if v := a {
        return v == b
    }
    return false
}

OptBoolEq(a: ?bool, b: bool): bool {
    if v := a {
        return v == b
    }
    return false
}

OptStateEq(a: ?agents.AgentState, b: agents.AgentState): bool {
    if v := a {
        return v == b
    }
    return false
}

linear struct IndexedAgent {
    idx: int
    ag: Agent
}

struct SpawnEvalTestState {
    a: &Arena
    passed: atomic.Atomic[u32]
    code: atomic.Atomic[u32]
    reason_u32: atomic.Atomic[u32]
    res_word: atomic.Atomic[u64]
}

BodySpawnEvalAndTrace(e: mut Engine, sc: &Scope, st: &SpawnEvalTestState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else err {
        _ = err
        st.code.Store(2, atomic.Release)
        return
    }
    {
        ag := c.SpawnEval(&*e, AgentSpawnOptions.Default(), "1 + 2") else err {
            _ = err
            st.code.Store(3, atomic.Release)
            c.Close(e)
            return
        }
        defer ag.Close()
        var no_exit: ?AgentExitEntry = none
        exit_opt := ag.Wait(&*e, e.Io()) else { no_exit }
        if entry := exit_opt {
            st.reason_u32.Store(agents.ExitReasonCode(entry.exit.reason), atomic.Release)
            st.res_word.Store(entry.result_word, atomic.Release)
            decoded := DecodeIntWord(entry.result_word)
            if entry.exit.reason == agents.ExitReason.Returned && OptI32Eq(decoded, 3) {
                if tc := c.AgentTraceCount(&*e) {
                    if tc == 2 {
                        st.passed.Store(1, atomic.Release)
                    } else {
                        st.code.Store(4, atomic.Release)
                    }
                } else {
                    st.code.Store(5, atomic.Release)
                }
            } else {
                st.code.Store(6, atomic.Release)
            }
        } else {
            st.code.Store(7, atomic.Release)
        }
    }
    c.Close(e)
}

test "L6-06: SpawnEval returns JS result and emits agent spawn/end trace events" (sys: &System) {
    var st := SpawnEvalTestState(
        a: sys.arena,
        passed: atomic.Atomic[u32].New(0),
        code: atomic.Atomic[u32].New(0),
        reason_u32: atomic.Atomic[u32].New(99),
        res_word: atomic.Atomic[u64].New(0),
    )
    try RunWithHeap[&SpawnEvalTestState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodySpawnEvalAndTrace)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// A1: 4 agents on MK_CARRIERS=2 migrating only at job boundaries / forced yields.
// ---------------------------------------------------------------------------

A1Worker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    var total := Cast[i32](arg)
    var job: int = 0
    for job < 3 {
        if !sess.BeginJob() {
            sess.SetResult(word.BoxInt32(-10))
            return
        }
        res := w.Eval("a1_job.js", "7 * 6") else { word.Undefined }
        if val := DecodeIntWord(res) {
            total += val
        }
        _ = w.MicrotaskCheckpoint() else {}
        if !sess.EndJob(&*w) {
            sess.SetResult(word.BoxInt32(-11))
            return
        }
        // Forced yield only between jobs; no yield inside a job.
        sess.Yield()
        job += 1
    }
    // Verify recorded boundaries hold pairwise matching stack bounds & non-zero carriers inside each job.
    bs := sess.Boundaries()
    if bs.Len() != 6 {
        sess.SetResult(word.BoxInt32(-12))
        return
    }
    var ok := true
    var k: int = 0
    for k < 3 {
        b0 := bs[k * 2]
        b1 := bs[k * 2 + 1]
        if b0.job_seq != b1.job_seq || b0.stack_lo != b1.stack_lo || b0.stack_hi != b1.stack_hi || b0.carriers != 2 || b1.carriers != 2 || b0.yields != b1.yields {
            ok = false
        }
        k += 1
    }
    if ok {
        sess.SetResult(word.BoxInt32(total))
    }
}

BodyA1Child(e: mut Engine, sc: &Scope, a: &Arena into sc) {
    _ = sc
    if stdrt.Carriers() != 2 {
        proc.Exit(11)
    }
    var c := e.NewCluster(a, ClusterOptions.Default()) else {
        proc.Exit(12)
    }
    alloc := a.Alloc()
    var list := HeapList[IndexedAgent].New(alloc)
    defer list.FreeEmpty(alloc)
    var i: int = 0
    for i < 4 {
        ag := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), Cast[u64](i + 1), A1Worker) else {
            for item := list.Pop() {
                IndexedAgent(idx: _, ag: old) := item
                old.Close()
            }
            c.Close(e)
            proc.Exit(13)
        }
        list.Push(alloc, IndexedAgent(idx: i, ag: ag)) else {
            for item := list.Pop() {
                IndexedAgent(idx: _, ag: old) := item
                old.Close()
            }
            c.Close(e)
            proc.Exit(13)
        }
        i += 1
    }
    var fail_code: u32 = 0
    for item := list.Pop() {
        IndexedAgent(idx, ag) := item
        var no_exit: ?AgentExitEntry = none
        exit_opt := ag.Wait(&*e, e.Io()) else { no_exit }
        if entry := exit_opt {
            expected := Cast[i32](idx + 1) + 126
            if entry.exit.reason != agents.ExitReason.Returned {
                fail_code = 14
            } else if !OptI32Eq(DecodeIntWord(entry.result_word), expected) {
                if OptI32Eq(DecodeIntWord(entry.result_word), -99) {
                    fail_code = 26
                } else if OptI32Eq(DecodeIntWord(entry.result_word), -10) {
                    fail_code = 27
                } else if OptI32Eq(DecodeIntWord(entry.result_word), -11) {
                    fail_code = 28
                } else if OptI32Eq(DecodeIntWord(entry.result_word), -12) {
                    fail_code = 29
                } else if entry.result_word == 0 {
                    fail_code = 25
                } else {
                    fail_code = 15
                }
            } else if entry.boundaries_len != 6 {
                fail_code = 16
            } else if entry.carriers_seen != 2 {
                fail_code = 17
            } else if entry.yields_done < 3 {
                fail_code = 18
            }
        } else {
            fail_code = 19
        }
        ag.Close()
    }
    c.Close(e)
    if fail_code != 0 {
        proc.Exit(Cast[int](fail_code))
    }
}

test "L6-06 A1: 4 agents on MK_CARRIERS=2 migrate only at job boundaries and forced yields" (sys: &System) {
    if sys.args.Len() > 2 && sys.args[2] == "a1-child" {
        RunWithHeap[&Arena](sys.arena, sys.heap, sys.io, Options.Default(), sys.arena, BodyA1Child) else {
            proc.Exit(10)
        }
        proc.Exit(0)
    }
    args_arr := [sys.args[0], sys.args[1], "a1-child"]
    env_arr := ["MK_CARRIERS=2"]
    var cmd := proc.DefaultCommand
    cmd.args = &args_arr
    cmd.env = proc.Env.Extend(vars: &env_arr)
    cmd.stdin = proc.Stdio.Null
    cmd.stdout = proc.Stdio.Inherit
    cmd.stderr = proc.Stdio.Inherit
    (child, stdin, stdout, stderr) := try proc.Spawn(sys.arena, sys.io, &cmd)
    if w := stdin {
        w.Close()
    }
    if r := stdout {
        r.Close()
    }
    if r := stderr {
        r.Close()
    }
    st := child.Wait(sys.io) else err {
        child.Detach()
        fail err
    }
    if !OptIntEq(st.code, 0) {
        sys.PrintErr("L6-06 A1 child exited code={c}\n", (c: st.code)) else {}
    }
    Assert(OptIntEq(st.code, 0))
}

// ---------------------------------------------------------------------------
// A4: Terminate 1 of 16 agents while Starting, Idle, and Running; remaining 15 finish exact JS results.
// ---------------------------------------------------------------------------

A4SurvivorWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    res := w.Eval("a4_surv.js", "100 + 23") else { word.Undefined }
    if val := DecodeIntWord(res) {
        sess.SetResult(word.BoxInt32(val + Cast[i32](arg)))
    }
}

A4IdleVictimWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = w
    _ = arg
    // Stay parked in Idle via `keepAlive = true` until `Agent.Terminate` wakes `AgentGate.Park` with `TERM`.
    sess.SetKeepAlive(true)
}

A4RunningVictimWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    // Evaluate live JS in `Running` state and poll at safepoints until `AgentRef.Terminate` delivers `TERM`.
    res := w.Eval("a4_spin.js", "1 + 1") else { word.Undefined }
    sess.SetResult(res)
    for !sess.Poll(&*w) {
        _ = w.Eval("a4_spin.js", "1 + 1") else { word.Undefined }
        if w.env.s.agent_cx.pending != word.Undefined {
            _ = w.TakeException()
        }
        sess.Yield()
        sess.io.Sleep(time.Millis(1)) else {
            break
        }
    }
    _ = sess.EndJob(&*w)
}

struct A4TestState {
    a: &Arena
    ok: atomic.Atomic[u32]
    code: atomic.Atomic[u32]
    stage: atomic.Atomic[u32]
}

// Shared driver for the 3 `A4` legs (`leg`: 0=Starting, 1=Idle, 2=Running).
RunA4Leg(e: mut Engine, a: &Arena, leg: int, stage: &atomic.Atomic[u32]): u32 {
    base := Cast[u32](leg) * 100
    stage.Store(base + 1, atomic.Release)
    var c := e.NewCluster(a, ClusterOptions.Default()) else {
        return 100
    }
    var gate_id_opt: ?int = none
    if leg == 0 {
        gate_id_opt = e.AllocStartGate()
        if gate_id_opt.IsNone() {
            c.Close(e)
            return 101
        }
    }

    var victim_opts := AgentSpawnOptions.Default()
    victim_opts.start_gate_id = gate_id_opt
    var victim_fn: SpawnBodyFn = A4SurvivorWorker
    if leg == 1 {
        victim_fn = A4IdleVictimWorker
    } else if leg == 2 {
        victim_fn = A4RunningVictimWorker
    }

    stage.Store(base + 2, atomic.Release)
    victim := c.SpawnAgent(&*e, victim_opts, 999, victim_fn) else {
        if gid := gate_id_opt {
            e.FreeStartGate(gid)
        }
        c.Close(e)
        return 102
    }

    stage.Store(base + 3, atomic.Release)
    alloc := a.Alloc()
    var survivors := HeapList[IndexedAgent].New(alloc)
    defer survivors.FreeEmpty(alloc)
    var i: int = 0
    for i < 15 {
        ag := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), Cast[u64](i + 1), A4SurvivorWorker) else {
            for item := survivors.Pop() {
                IndexedAgent(idx: _, ag: old) := item
                old.Close()
            }
            _ = victim.Terminate(&*e)
            if gid := gate_id_opt {
                e.ReleaseStartGate(gid)
            }
            var no_v_exit: ?AgentExitEntry = none
            _ = victim.Wait(&*e, e.Io()) else { no_v_exit }
            victim.Close()
            if gid := gate_id_opt {
                e.FreeStartGate(gid)
            }
            c.Close(e)
            return 103
        }
        item := IndexedAgent(idx: i, ag: ag)
        survivors.Push(alloc, item) else {
            IndexedAgent(idx: _, ag: cur) := item
            cur.Close()
            for rem := survivors.Pop() {
                IndexedAgent(idx: _, ag: old) := rem
                old.Close()
            }
            _ = victim.Terminate(&*e)
            if gid := gate_id_opt {
                e.ReleaseStartGate(gid)
            }
            var no_v_exit: ?AgentExitEntry = none
            _ = victim.Wait(&*e, e.Io()) else { no_v_exit }
            victim.Close()
            if gid := gate_id_opt {
                e.FreeStartGate(gid)
            }
            c.Close(e)
            return 103
        }
        i += 1
    }

    stage.Store(base + 4, atomic.Release)
    var pre_ok := true
    var err_code: u32 = 0
    if leg == 0 {
        if gid := gate_id_opt {
            if !e.WaitStartGateEntered(gid) {
                pre_ok = false
                err_code = 104
            } else if !OptStateEq(victim.State(&*e), agents.AgentState.Starting) {
                pre_ok = false
                err_code = 105
            } else if !victim.Terminate(&*e) {
                pre_ok = false
                err_code = 106
            }
            e.ReleaseStartGate(gid)
        } else {
            pre_ok = false
            err_code = 104
        }
    } else if leg == 1 {
        var tries: int = 0
        for tries < 10000 {
            if OptStateEq(victim.State(&*e), agents.AgentState.Idle) {
                break
            }
            _ = e.Io().Sleep(time.Millis(1)) else {}
            tries += 1
        }
        if !OptStateEq(victim.State(&*e), agents.AgentState.Idle) {
            pre_ok = false
            err_code = 107
            _ = victim.Ref().Terminate(&*e)
        } else if !victim.Ref().Terminate(&*e) {
            pre_ok = false
            err_code = 108
        }
    } else {
        var tries: int = 0
        for tries < 10000 {
            if OptStateEq(victim.State(&*e), agents.AgentState.Running) {
                break
            }
            _ = e.Io().Sleep(time.Millis(1)) else {}
            tries += 1
        }
        if !OptStateEq(victim.State(&*e), agents.AgentState.Running) {
            pre_ok = false
            err_code = 111
            _ = victim.Ref().Terminate(&*e)
        } else {
            vref := victim.Ref()
            if !vref.Terminate(&*e) {
                pre_ok = false
                err_code = 109
            }
        }
    }

    stage.Store(base + 5, atomic.Release)
    var ok := pre_ok
    var no_ve: ?AgentExitEntry = none
    v_exit := victim.Wait(&*e, e.Io()) else { no_ve }
    if ve := v_exit {
        if ve.exit.reason != agents.ExitReason.Terminated {
            ok = false
        }
    } else {
        ok = false
    }
    // Stale `AgentRef.Terminate` after teardown must return false (`OCT_CLOSED`).
    if victim.Ref().Terminate(&*e) {
        ok = false
    }
    victim.Close()
    if gid := gate_id_opt {
        e.FreeStartGate(gid)
    }

    stage.Store(base + 6, atomic.Release)
    for item := survivors.Pop() {
        IndexedAgent(idx, ag) := item
        var no_se: ?AgentExitEntry = none
        se_opt := ag.Wait(&*e, e.Io()) else { no_se }
        if se := se_opt {
            expected := i32(123) + Cast[i32](idx + 1)
            if se.exit.reason != agents.ExitReason.Returned || !OptI32Eq(DecodeIntWord(se.result_word), expected) {
                ok = false
            }
        } else {
            ok = false
        }
        ag.Close()
    }

    stage.Store(base + 7, atomic.Release)
    // Two complete watchdog scan epochs (`scan_epoch >= first_seen + 2` -> 3 ticks) drain Reaped slots back to Free.
    // Allow brief scheduler slack on loaded runners for the 16 exiting agent tasks to finish posting Reaped before ticking.
    var all_free := false
    for attempt in 0..200 {
        _ = attempt
        _ = e.TickWatchdogReclaim()
        _ = e.TickWatchdogReclaim()
        _ = e.TickWatchdogReclaim()
        all_free = true
        if reg := e.RegistryOf(c.Id()) {
            for slot_i in 0..16 {
                if sl := reg.Slot(Trunc[u32](slot_i)) {
                    if sl.ReadState() != agents.AgentState.Free {
                        all_free = false
                        break
                    }
                }
            }
        }
        if all_free {
            break
        }
        _ = e.Io().Sleep(time.Millis(2)) else {}
    }
    if !all_free {
        ok = false
    }
    c.Close(e)
    stage.Store(base + 8, atomic.Release)
    if !ok {
        return if err_code != 0 { err_code } else { 110 }
    }
    return 0
}

BodyA4AllLegs(e: mut Engine, sc: &Scope, st: &A4TestState into sc) {
    _ = sc
    var leg: int = 0
    for leg < 3 {
        rc := RunA4Leg(e, st.a, leg, &st.stage)
        if rc != 0 {
            st.code.Store(rc + Cast[u32](leg) * 1000, atomic.Release)
            return
        }
        leg += 1
    }
    st.ok.Store(1, atomic.Release)
}

test "L6-06 A4: terminate 1 of 16 agents while Starting, Idle, and Running while 15 finish cleanly" (sys: &System) {
    var st := A4TestState(a: sys.arena, ok: atomic.Atomic[u32].New(0), code: atomic.Atomic[u32].New(0), stage: atomic.Atomic[u32].New(0))
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(30))
        RunWithHeap[&A4TestState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyA4AllLegs) else {}
    }
    if st.ok.Load(atomic.Acquire) != 1 {
        sys.PrintErr("L6-06 A4 stage={s} code={c}\n", (s: st.stage.Load(atomic.Acquire), c: st.code.Load(atomic.Acquire))) else {}
    }
    Assert(st.ok.Load(atomic.Acquire) == 1)
}

// The interpreter can consume TERM between two host polls. Drive that exact
// order without relying on a scheduler race or a timeout to detect failure.
A4TakenWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    runtime.RaiseTermForTest(&w.env)
    ag := trusted.LendAgent(mut *w.env.s.agent_cx, w.env.pk) else {
        return
    }
    if agents.HandleAtPoll(0, ag) != word.Term || runtime.TermPending(&w.env) {
        return
    }
    if !sess.PollShared(&*w) || sess.terminated {
        return
    }
    if !sess.Poll(&*w) || !sess.terminated || sess.EndJob(&*w) {
        return
    }
    sess.SetResult(word.BoxInt32(42))
}

BodyA4Taken(e: mut Engine, sc: &Scope, st: &A4TestState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        return
    }
    child := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, A4TakenWorker) else {
        c.Close(e)
        return
    }
    var no_exit: ?AgentExitEntry = none
    result := child.Wait(&*e, e.Io()) else { no_exit }
    child.Close()
    c.Close(e)
    if ex := result {
        if ex.exit.reason == agents.ExitReason.Terminated && OptI32Eq(DecodeIntWord(ex.result_word), 42) {
            st.ok.Store(1, atomic.Release)
        }
    }
}

test "L6-06 host polls observe TERM already taken by a JavaScript poll" (sys: &System) {
    var st := A4TestState(a: sys.arena, ok: atomic.Atomic[u32].New(0), code: atomic.Atomic[u32].New(0), stage: atomic.Atomic[u32].New(0))
    try RunWithHeap[&A4TestState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyA4Taken)
    Assert(st.ok.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// A41: WaiterTable entries are removed at step 4 teardown.
// ---------------------------------------------------------------------------

A41VictimWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = w
    _ = sess.AppendWaiter(arg, agents.BlockRef(index: 1, generation: 2), agents.WaiterKind.Async, 11) else {
        return
    }
    sess.SetResult(word.BoxInt32(1))
}

A41SurvivorWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = w
    _ = sess.AppendWaiter(arg, agents.BlockRef(index: 3, generation: 4), agents.WaiterKind.Sync, 22) else {
        return
    }
    // Park in Idle until parent inspects waiter table after victim has finished teardown.
    sess.SetKeepAlive(true)
    sess.SetResult(word.BoxInt32(2))
}

struct A41TestState {
    a: &Arena
    ok: atomic.Atomic[u32]
}

BodyA41(e: mut Engine, sc: &Scope, st: &A41TestState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        return
    }
    surv := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0xA410_0002, A41SurvivorWorker) else {
        c.Close(e)
        return
    }
    // Wait until survivor is parked Idle (meaning its waiter entry was appended).
    var tries: int = 0
    for tries < 2000 {
        if OptStateEq(surv.State(&*e), agents.AgentState.Idle) {
            break
        }
        _ = e.Io().Sleep(time.Millis(1)) else {}
        tries += 1
    }

    vic := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0xA410_0001, A41VictimWorker) else {
        _ = surv.Terminate(&*e)
        var no_surv: ?AgentExitEntry = none
        _ = surv.Wait(&*e, e.Io()) else { no_surv }
        surv.Close()
        c.Close(e)
        return
    }
    var no_vic: ?AgentExitEntry = none
    v_exit := vic.Wait(&*e, e.Io()) else { no_vic }
    v_sig := vic.Ref().signifier
    s_sig := surv.Ref().signifier
    vic.Close()

    var ok := v_exit.IsSome()
    if !OptBoolEq(c.WaiterContainsAgent(&*e, v_sig), false) {
        ok = false
    }
    if !OptBoolEq(c.WaiterContainsAgent(&*e, s_sig), true) {
        ok = false
    }

    _ = surv.Terminate(&*e)
    var no_surv2: ?AgentExitEntry = none
    _ = surv.Wait(&*e, e.Io()) else { no_surv2 }
    if !OptBoolEq(c.WaiterContainsAgent(&*e, s_sig), false) {
        ok = false
    }
    surv.Close()
    c.Close(e)
    if ok {
        st.ok.Store(1, atomic.Release)
    }
}

test "L6-06 A41: WaiterTable entries are removed cleanly on agent teardown without affecting live siblings" (sys: &System) {
    var st := A41TestState(a: sys.arena, ok: atomic.Atomic[u32].New(0))
    try RunWithHeap[&A41TestState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyA41)
    Assert(st.ok.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// A46: HV1 heap verification after each agent teardown.
// ---------------------------------------------------------------------------

A46Worker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    // Allocate objects/strings on private heap across evaluations so HV1 checks live + handed-off state.
    res := w.Eval("a46.js", "var o = { x: 11, y: 31 }; o.x + o.y") else { word.Undefined }
    if val := DecodeIntWord(res) {
        sess.SetResult(word.BoxInt32(val + Cast[i32](arg)))
    }
    _ = w.MicrotaskCheckpoint() else {}
}

struct A46TestState {
    a: &Arena
    ok: atomic.Atomic[u32]
}

BodyA46(e: mut Engine, sc: &Scope, st: &A46TestState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        return
    }
    var opts := AgentSpawnOptions.Default()
    opts.verify_hv1 = true

    a1 := c.SpawnAgent(&*e, opts, 10, A46Worker) else {
        c.Close(e)
        return
    }
    a2 := c.SpawnAgent(&*e, opts, 20, A46Worker) else {
        var no_e1: ?AgentExitEntry = none
        _ = a1.Wait(&*e, e.Io()) else { no_e1 }
        a1.Close()
        c.Close(e)
        return
    }

    var no_e1b: ?AgentExitEntry = none
    e1 := a1.Wait(&*e, e.Io()) else { no_e1b }
    var no_e2b: ?AgentExitEntry = none
    e2 := a2.Wait(&*e, e.Io()) else { no_e2b }
    a1.Close()
    a2.Close()

    var ok := c.AllHv1Ok(&*e)
    if x1 := e1 {
        if !x1.hv1_ok || !OptI32Eq(DecodeIntWord(x1.result_word), 52) {
            ok = false
        }
    } else {
        ok = false
    }
    if x2 := e2 {
        if !x2.hv1_ok || !OptI32Eq(DecodeIntWord(x2.result_word), 62) {
            ok = false
        }
    } else {
        ok = false
    }
    c.Close(e)
    if ok {
        st.ok.Store(1, atomic.Release)
    }
}

test "L6-06 A46: HV1 verification passes at teardown for every spawned agent" (sys: &System) {
    var st := A46TestState(a: sys.arena, ok: atomic.Atomic[u32].New(0))
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap),
        coverage: 0,
        nursery_blocks: 0,
        cluster_inbox_slots: 0,
    )
    try RunWithHeap[&A46TestState](sys.arena, sys.heap, sys.io, opts, &st, BodyA46)
    Assert(st.ok.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// SY2: Multi-agent public symbols (`Symbol.iterator`, `Symbol.for("x")`, `Symbol.keyFor`).
// ---------------------------------------------------------------------------

Sy2AgentOne(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    wk := w.Eval("sy2_wk.js", "Symbol.iterator") else { word.Undefined }
    cl_wk := sess.ClusterWellKnownSymbol(symbol.WellKnownId.Iterator)
    if wk != cl_wk || !word.IsSymbol(wk) {
        return
    }
    sym := sess.SymbolForCluster(w, "x")
    if !word.IsSymbol(sym) {
        return
    }
    sess.SetResult(sym)
}

Sy2AgentTwo(w: mut Inside, sess: mut SpawnAgentSession, expected_sym: u64) {
    wk := w.Eval("sy2_wk2.js", "Symbol.iterator") else { word.Undefined }
    cl_wk := sess.ClusterWellKnownSymbol(symbol.WellKnownId.Iterator)
    if wk != cl_wk || !word.IsSymbol(wk) {
        return
    }
    sym2 := sess.SymbolForCluster(w, "x")
    key_str := sess.SymbolKeyForCluster(w, expected_sym)
    // Verify identical Symbol.for("x") value word AND valid keyFor string across agents.
    if sym2 == expected_sym && word.IsString(key_str) {
        sess.SetResult(sym2)
    }
}

struct Sy2TestState {
    a: &Arena
    ok: atomic.Atomic[u32]
}

BodySy2(e: mut Engine, sc: &Scope, st: &Sy2TestState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        return
    }
    a1 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, Sy2AgentOne) else {
        c.Close(e)
        return
    }
    var no_e1: ?AgentExitEntry = none
    e1_opt := a1.Wait(&*e, e.Io()) else { no_e1 }
    a1.Close()
    e1 := e1_opt else {
        c.Close(e)
        return
    }
    sym1 := e1.result_word
    if !word.IsSymbol(sym1) {
        c.Close(e)
        return
    }

    a2 := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), sym1, Sy2AgentTwo) else {
        c.Close(e)
        return
    }
    var no_e2: ?AgentExitEntry = none
    e2_opt := a2.Wait(&*e, e.Io()) else { no_e2 }
    a2.Close()
    if e2 := e2_opt {
        if e2.result_word == sym1 && e2.exit.reason == agents.ExitReason.Returned {
            st.ok.Store(1, atomic.Release)
        }
    }
    c.Close(e)
}

test "L6-06 SY2: Symbol.iterator and Symbol.for(\"x\") return identical cluster public symbols across multiple agents" (sys: &System) {
    var st := Sy2TestState(a: sys.arena, ok: atomic.Atomic[u32].New(0))
    try RunWithHeap[&Sy2TestState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodySy2)
    Assert(st.ok.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// Scale / Teardown / Disjoint Data Cage regression tests.
// ---------------------------------------------------------------------------

KeepAliveValBody(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = w
    sess.SetResult(word.BoxInt32(Trunc[i32](arg)))
}

struct MultiScaleState {
    a: &Arena
    ok: atomic.Atomic[u32]
    code: atomic.Atomic[u32]
}

BodyMultiScale(e: mut Engine, sc: &Scope, st: &MultiScaleState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(1, atomic.Release)
        return
    }
    alloc := st.a.Alloc()
    // Phase 1: hold 48 simultaneous keepAlive agents live at once -> forces AgentRegistry block 1 commit (>= 64 capacity).
    var live := HeapList[IndexedAgent].New(alloc)
    defer live.FreeEmpty(alloc)
    var opts_ka := AgentSpawnOptions.Default()
    opts_ka.keep_alive = true
    for i in 0..48 {
        ag := c.SpawnAgent(&*e, opts_ka, Cast[u64](i + 1), KeepAliveValBody) else {
            st.code.Store(2, atomic.Release)
            for item := live.Pop() {
                IndexedAgent(idx: _, ag: old) := item
                _ = old.Terminate(&*e)
                old.Close()
            }
            c.Close(e)
            return
        }
        item := IndexedAgent(idx: i, ag: ag)
        live.Push(alloc, item) else {
            IndexedAgent(idx: _, ag: cur) := item
            _ = cur.Terminate(&*e)
            cur.Close()
            st.code.Store(3, atomic.Release)
            for rem := live.Pop() {
                IndexedAgent(idx: _, ag: old) := rem
                _ = old.Terminate(&*e)
                old.Close()
            }
            c.Close(e)
            return
        }
    }
    var reg_ok := false
    if reg := e.RegistryOf(c.Id()) {
        if reg.Capacity() >= 64 && reg.CommittedBlocks() >= 2 {
            reg_ok = true
        }
    }
    if !reg_ok {
        st.code.Store(4, atomic.Release)
        for item := live.Pop() {
            IndexedAgent(idx: _, ag) := item
            _ = ag.Terminate(&*e)
            ag.Close()
        }
        c.Close(e)
        return
    }
    for item := live.Pop() {
        IndexedAgent(idx, ag) := item
        var wait_idle := 0
        for wait_idle < 2000 {
            if OptStateEq(ag.State(&*e), agents.AgentState.Idle) {
                break
            }
            _ = e.Io().Sleep(time.Millis(1)) else {}
            wait_idle += 1
        }
        _ = ag.Terminate(&*e)
        var no_ex: ?AgentExitEntry = none
        ex_opt := ag.Wait(&*e, e.Io()) else { no_ex }
        if ex := ex_opt {
            if ex.exit.reason != agents.ExitReason.Terminated || !OptI32Eq(DecodeIntWord(ex.result_word), Cast[i32](idx + 1)) {
                st.code.Store(5, atomic.Release)
            }
        } else {
            st.code.Store(6, atomic.Release)
        }
        ag.Close()
    }
    _ = e.TickWatchdogReclaim()
    _ = e.TickWatchdogReclaim()
    _ = e.TickWatchdogReclaim()

    // Phase 2: spawn 100 more agents sequentially (total 148 > MaxClusterExitEntries = 128), testing chunk reuse & exit ring wrap.
    for j in 0..100 {
        ag := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), Cast[u64](j + 100), KeepAliveValBody) else {
            st.code.Store(7, atomic.Release)
            c.Close(e)
            return
        }
        var no_ex2: ?AgentExitEntry = none
        ex_opt := ag.Wait(&*e, e.Io()) else { no_ex2 }
        if ex := ex_opt {
            if ex.exit.reason != agents.ExitReason.Returned || !OptI32Eq(DecodeIntWord(ex.result_word), Cast[i32](j + 100)) {
                st.code.Store(8, atomic.Release)
            }
        } else {
            st.code.Store(9, atomic.Release)
        }
        ag.Close()
    }
    if !c.AllHv1Ok(&*e) {
        st.code.Store(10, atomic.Release)
    }
    c.Close(e)
    if st.code.Load(atomic.Acquire) == 0 {
        st.ok.Store(1, atomic.Release)
    }
}

test "L6-06 scale: >= 48 simultaneous live agents grow AgentRegistry past 32 and 148 total exits wrap cleanly" (sys: &System) {
    var st := MultiScaleState(a: sys.arena, ok: atomic.Atomic[u32].New(0), code: atomic.Atomic[u32].New(0))
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(30))
        RunWithHeap[&MultiScaleState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyMultiScale) else {}
    }
    if st.ok.Load(atomic.Acquire) != 1 {
        sys.PrintErr("L6-06 scale code={c}\n", (c: st.code.Load(atomic.Acquire))) else {}
    }
    Assert(st.ok.Load(atomic.Acquire) == 1)
}

BodyCloseKeepAlive(e: mut Engine, sc: &Scope, st: &MultiScaleState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(1, atomic.Release)
        return
    }
    alloc := st.a.Alloc()
    var opts_ka := AgentSpawnOptions.Default()
    opts_ka.keep_alive = true
    var handles := HeapList[Agent].New(alloc)
    defer handles.FreeEmpty(alloc)
    for i in 0..4 {
        ag := c.SpawnAgent(&*e, opts_ka, Cast[u64](i), KeepAliveValBody) else {
            st.code.Store(2, atomic.Release)
            break
        }
        handles.Push(alloc, ag) else {
            ag.Close()
            st.code.Store(3, atomic.Release)
            break
        }
    }
    // Wait until agents reach Idle, then close handles without calling Terminate, and invoke Cluster.Close(e).
    for ag := handles.Pop() {
        var tries := 0
        for tries < 500 {
            if OptStateEq(ag.State(&*e), agents.AgentState.Idle) {
                break
            }
            _ = e.Io().Sleep(time.Millis(1)) else {}
            tries += 1
        }
        ag.Close()
    }
    c.Close(e)
    if st.code.Load(atomic.Acquire) == 0 {
        st.ok.Store(1, atomic.Release)
    }
}

test "L6-06 Cluster.Close terminates active keepAlive agents cleanly without deadlock" (sys: &System) {
    var st := MultiScaleState(a: sys.arena, ok: atomic.Atomic[u32].New(0), code: atomic.Atomic[u32].New(0))
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(5))
        RunWithHeap[&MultiScaleState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyCloseKeepAlive) else {}
    }
    Assert(st.ok.Load(atomic.Acquire) == 1)
}

ConcurrentDataCageBody(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    tag := Trunc[u32](arg) +% 1
    // Allocate both a non-shared 8 KiB store and a 4 KiB SharedArrayBuffer store in this agent's disjoint data-cage window.
    idx1 := w.env.realm.AllocateSharedStore(w.env.s.c, w.env.s.tbl, 8192, 8192, 0) else {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    idx2 := w.env.realm.AllocateSharedStore(w.env.s.c, w.env.s.tbl, 4096, 4096, trusted.StoreFlagShared) else {
        sess.SetResult(word.BoxInt32(-2))
        return
    }
    v1 := w.env.realm.SharedStoreView(idx1)
    v2 := w.env.realm.SharedStoreView(idx2)
    // Verify disjoint windows past DataLowGuardPages (64 KiB) with non-overlapping offsets.
    if v1.offset < 65536 || v2.offset < 65536 || v1.offset == v2.offset {
        sess.SetResult(word.BoxInt32(-3))
        return
    }
    w.env.s.c.DataStore32(v1.offset, tag *% 100)
    w.env.s.c.DataStore32(v2.offset, tag *% 7)
    sess.Yield()
    a1 := w.env.s.c.DataLoad32(v1.offset)
    a2 := w.env.s.c.DataLoad32(v2.offset)
    if a1 != tag *% 100 || a2 != tag *% 7 {
        sess.SetResult(word.BoxInt32(-5))
        return
    }
    // Check JS ArrayBuffer constructor works alongside direct data-cage allocations.
    ev := w.Eval("ab.js", "new ArrayBuffer(4096).byteLength") else { word.Undefined }
    if !OptI32Eq(DecodeIntWord(ev), 4096) {
        sess.SetResult(word.BoxInt32(-6))
        return
    }
    sess.SetResult(word.BoxInt32(Cast[i32](a1 +% a2)))
}

BodyConcurrentDataCage(e: mut Engine, sc: &Scope, st: &MultiScaleState into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.shared_memory = true
    var c := e.NewCluster(st.a, copts) else {
        st.code.Store(1, atomic.Release)
        return
    }
    alloc := st.a.Alloc()
    var handles := HeapList[IndexedAgent].New(alloc)
    defer handles.FreeEmpty(alloc)
    for i in 0..8 {
        ag := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), Cast[u64](i), ConcurrentDataCageBody) else {
            st.code.Store(2, atomic.Release)
            break
        }
        item := IndexedAgent(idx: i, ag: ag)
        handles.Push(alloc, item) else {
            IndexedAgent(idx: _, ag: cur) := item
            cur.Close()
            st.code.Store(3, atomic.Release)
            break
        }
    }
    for item := handles.Pop() {
        IndexedAgent(idx, ag) := item
        var no_ex: ?AgentExitEntry = none
        ex_opt := ag.Wait(&*e, e.Io()) else { no_ex }
        if ex := ex_opt {
            expected := Cast[i32]((idx + 1) * 107)
            if ex.exit.reason != agents.ExitReason.Returned || !OptI32Eq(DecodeIntWord(ex.result_word), expected) {
                st.code.Store(4, atomic.Release)
            }
        } else {
            st.code.Store(5, atomic.Release)
        }
        ag.Close()
    }
    c.Close(e)
    if st.code.Load(atomic.Acquire) == 0 {
        st.ok.Store(1, atomic.Release)
    }
}

test "L6-06 concurrent ArrayBuffer and SharedArrayBuffer allocations across spawned agents use disjoint data-cage windows" (sys: &System) {
    var st := MultiScaleState(a: sys.arena, ok: atomic.Atomic[u32].New(0), code: atomic.Atomic[u32].New(0))
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(15))
        RunWithHeap[&MultiScaleState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyConcurrentDataCage) else {}
    }
    if st.ok.Load(atomic.Acquire) != 1 {
        sys.PrintErr("L6-06 data cage code={c}\n", (c: st.code.Load(atomic.Acquire))) else {}
    }
    Assert(st.ok.Load(atomic.Acquire) == 1)
}
