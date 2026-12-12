// Why: Atomics.Mutex, Atomics.Condition, and UnlockToken need thorough multi-agent, starvation, timeout, and teardown tests.
// What: tests for MutexPolicy gating, SharedStruct Mutex/Condition wait/notify, 16-agent contention, lockIfAvailable, [[CanBlock]]=false, teardown lock release, and soft/term interrupts.
// How: coordinates up to 16 concurrent JS agents on shared structs and verifies atomic counters, FIFO ordering, and clean exit.

import oct_base.sync
import oct_exec.agents
import oct_exec.runtime
import oct_heap.word
import oct_object.exotic
import oct_object.shape
import oct_object.value
import oct_platform.native
import std.atomic
import std.build
import std.time

struct McDiag {
    a: &Arena
    ok: atomic.Atomic[u32]
    fail_step: atomic.Atomic[u32]
    extra: atomic.Atomic[u32]
}

struct McAgentItem {
    idx: int
    ag: Agent
}

struct McPolicyParams {
    a: &Arena
    policy: MutexPolicy
    iters_per_agent: int
    check_starvation: bool
    ok: bool
    fail_step: int
    bad_idx: int
    bad_val: i32
    bad_reason: int
}

McSetGlobal(w: mut Inside, name: str, val: word.Value): bool {
    t := runtime.ReserveTopWith(mut w.env, &[val]) else {
        return false
    }
    defer runtime.Release(mut w.env, t)
    atom := w.env.s.InternBytes(w.env.atoms, name.AsBytes()) else {
        return false
    }
    res := runtime.GenericSetGlobal(mut w.env, atom, t.Load(&*w.env.vs, 0), false)
    return !word.IsSentinel(res)
}

McPackBoxAndId(box_idx: u32, worker_id: u32): u64 {
    return (u64(box_idx) << 32) | u64(worker_id)
}

McUnpackBoxIdx(arg: u64): u32 {
    return Trunc[u32]((arg >> 32) & 0xFFFF_FFFF)
}

McUnpackWorkerId(arg: u64): u32 {
    return Trunc[u32](arg & 0xFFFF_FFFF)
}

McBindBox(w: mut Inside, box_idx: u32): bool {
    if box_idx == 0 {
        return false
    }
    return McSetGlobal(w, "gBox", word.EncodeObjectUnchecked(box_idx))
}

McMakeSharedStruct(w: mut Inside, token: u64, field_names: []str): u32 {
    alloc := w.a.Alloc()
    var atoms := HeapList[u32].New(alloc)
    defer atoms.Free(alloc)
    for name in field_names {
        atom := w.env.s.InternBytes(w.env.atoms, name.AsBytes()) else { return 0 }
        atoms.Push(alloc, atom) else { return 0 }
    }
    sid := w.env.ss.CreateSharedStructShape(token, word.Null, atoms.Items(), shape.AttrWritable | shape.AttrEnumerable) else { return 0 }
    rec := w.env.ss.GetShape(sid)
    return exotic.SharedStructCreate(
        mut *w.env.s.public,
        w.env.s.c,
        w.env.s.tbl,
        w.env.s.pool,
        mut *w.env.s.bt,
        mut *w.env.s.chunks,
        &*w.env.s.agent_cx,
        sid,
        &rec,
    ) else { 0 }
}

McCheckClusterExitOk(ex_opt: ?AgentExitEntry, want_val: i32): bool {
    ex := ex_opt else { return false }
    if ex.exit.reason != agents.ExitReason.Returned {
        return false
    }
    v := DecodeIntWord(ex.result_word) else { return false }
    return v == want_val
}

McAwaitWorkers(e: &Engine, list: mut HeapList[McAgentItem], want_val: i32, p: mut McPolicyParams): bool {
    var all_ok := true
    for item := list.Pop() {
        McAgentItem(idx, ag) := item
        var no_ex: ?AgentExitEntry = none
        ex_opt := ag.Wait(e, e.Io()) else { no_ex }
        if !McCheckClusterExitOk(ex_opt, want_val) {
            if all_ok {
                p.bad_idx = idx
                if ex := ex_opt {
                    p.bad_val = DecodeIntWord(ex.result_word) else { -777 }
                    p.bad_reason = match ex.exit.reason {
                        agents.ExitReason.Returned { 1 }
                        agents.ExitReason.Host { 2 }
                        agents.ExitReason.Terminated { 3 }
                        agents.ExitReason.Deadline { 4 }
                        agents.ExitReason.Memory { 5 }
                    }
                }
            }
            all_ok = false
        }
        ag.Close()
    }
    return all_ok
}

McKillAndClose(ag: Agent, e: &Engine) {
    _ = ag.Terminate(e)
    var no_ex: ?AgentExitEntry = none
    _ = ag.Wait(e, e.Io()) else { no_ex }
    ag.Close()
}

McParkingEq(cl: &Cluster, e: &Engine, want: int): bool {
    v := cl.ParkingTotalEntries(e) else { return false }
    return v == want
}

// ---------------------------------------------------------------------------
// 1. ClusterOptions.mutex_policy default + experimental_structs gating
// ---------------------------------------------------------------------------

SetupCondAndFlags(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    v := w.Eval("flags.js", """
        var ok = 0;
        if (typeof Atomics.Mutex === 'undefined' && typeof Atomics.Condition === 'undefined') ok = 1;
        else if (typeof Atomics.Mutex === 'function' && typeof Atomics.Condition === 'function') ok = 2;
        ok;
    """) else { word.BoxInt32(-1) }
    sess.SetResult(v)
}

RunGatingBody(e: mut Engine, sc: &Scope, diag: &McDiag into sc) {
    _ = sc
    var off_opts := ClusterOptions.Default()
    if off_opts.mutex_policy != MutexPolicy.Barging || off_opts.experimental_structs {
        diag.fail_step.Store(1, atomic.Release)
        return
    }
    off_opts.shared_memory = true
    var cl_off := e.NewCluster(diag.a, off_opts) else {
        diag.fail_step.Store(2, atomic.Release)
        return
    }
    ag_off := cl_off.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, SetupCondAndFlags) else {
        cl_off.Close(e)
        diag.fail_step.Store(3, atomic.Release)
        return
    }
    var no_ex: ?AgentExitEntry = none
    ex_off := ag_off.Wait(&*e, e.Io()) else { no_ex }
    ag_off.Close()
    cl_off.Close(e)
    if !McCheckClusterExitOk(ex_off, 1) {
        diag.fail_step.Store(4, atomic.Release)
        return
    }

    var on_opts := ClusterOptions.Default()
    on_opts.shared_memory = true
    on_opts.experimental_structs = true
    var cl_on := e.NewCluster(diag.a, on_opts) else {
        diag.fail_step.Store(5, atomic.Release)
        return
    }
    ag_on := cl_on.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, SetupCondAndFlags) else {
        cl_on.Close(e)
        diag.fail_step.Store(6, atomic.Release)
        return
    }
    ex_on := ag_on.Wait(&*e, e.Io()) else { no_ex }
    ag_on.Close()
    cl_on.Close(e)
    if !McCheckClusterExitOk(ex_on, 2) {
        diag.fail_step.Store(7, atomic.Release)
        return
    }
    diag.ok.Store(1, atomic.Release)
}

test "L6-12 ClusterOptions mutex_policy default and experimental_structs gating on Atomics.Mutex/Condition" (sys: &System) {
    var diag := McDiag(
        a: sys.arena,
        ok: atomic.Atomic[u32].New(0),
        fail_step: atomic.Atomic[u32].New(0),
        extra: atomic.Atomic[u32].New(0),
    )
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(15))
        RunWithHeap[&McDiag](sys.arena, sys.heap, sys.io, Options.Default(), &diag, RunGatingBody) else {}
    }
    Assert(diag.fail_step.Load(atomic.Acquire) == 0)
    Assert(diag.ok.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 2. A13 SharedStruct storing Mutex & Condition + Condition.wait, waitFor, notify FIFO
// ---------------------------------------------------------------------------

SetupSharedCondBox(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    box_idx := McMakeSharedStruct(w, 0x4D43_0001, &["mtx", "cv", "stage", "woke0", "woke1", "woke2", "ready"])
    if box_idx == 0 || !McSetGlobal(w, "box", word.EncodeObjectUnchecked(box_idx)) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    _ = w.Eval("setup_cond.js", """
        box.mtx = new Atomics.Mutex();
        box.cv = new Atomics.Condition();
        box.stage = 0;
        box.woke0 = 0;
        box.woke1 = 0;
        box.woke2 = 0;
        box.ready = false;

        // Check unlock token one-shot + waitFor timeout returns false + SharedArray A13 if exposed.
        var tok = Atomics.Mutex.lock(box.mtx);
        var wfTimedOut = Atomics.Condition.waitFor(box.cv, tok, function() { return false; }, 1);
        if (wfTimedOut !== false) throw new Error("expected waitFor timeout false");
        tok.unlock();
        if (typeof SharedArray === 'function') {
            var sa = new SharedArray(2);
            sa[0] = box.mtx;
            sa[1] = box.cv;
            if (sa[0] !== box.mtx || sa[1] !== box.cv) throw new Error("SharedArray A13 mismatch");
        }
        1;
    """) else {
        sess.SetResult(word.BoxInt32(-2))
        return
    }
    sess.SetResult(word.BoxInt32(Cast[i32](box_idx)))
}

CondFifoWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    id := McUnpackWorkerId(arg)
    if !McBindBox(w, box_idx) || !McSetGlobal(w, "myId", word.BoxInt32(Cast[i32](id))) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("cond_waiter.js", """
        // Serialize enqueue arrival order strictly: worker 0 first, then 1, then 2.
        while (true) {
            var tok = Atomics.Mutex.lock(gBox.mtx);
            if (gBox.stage === myId) {
                gBox.stage = myId + 1;
                var ok = Atomics.Condition.wait(gBox.cv, tok);
                if (ok !== undefined) throw new Error("wait did not return undefined");
                if (myId === 0) gBox.woke0 = 1;
                else if (myId === 1) gBox.woke1 = 1;
                else if (myId === 2) gBox.woke2 = 1;
                tok.unlock();
                break;
            }
            tok.unlock();
            Atomics.pause();
        }
        1;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

CondNotifierAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    cnt := McUnpackWorkerId(arg)
    if !McBindBox(w, box_idx) || !McSetGlobal(w, "notifyCnt", word.BoxInt32(Cast[i32](cnt))) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("cond_notify.js", """
        var tok = Atomics.Mutex.lock(gBox.mtx);
        var n = Atomics.Condition.notify(gBox.cv, notifyCnt);
        tok.unlock();
        n;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

CondWaitForPredicateAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("cond_waitfor.js", """
        var tok = Atomics.Mutex.lock(gBox.mtx);
        gBox.stage = 10;
        var got = Atomics.Condition.waitFor(gBox.cv, tok, function() { return gBox.ready === true; });
        if (got !== true || gBox.ready !== true) throw new Error("waitFor predicate failed");
        tok.unlock();
        77;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

CondSetReadyAndNotifyAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("cond_ready.js", """
        var tok = Atomics.Mutex.lock(gBox.mtx);
        gBox.ready = true;
        var n = Atomics.Condition.notify(gBox.cv, 1);
        tok.unlock();
        n;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

ReadCondBoxFlagsAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("cond_read.js", """
        var tok = Atomics.Mutex.lock(gBox.mtx);
        var mask = (gBox.woke0 ? 1 : 0) | (gBox.woke1 ? 2 : 0) | (gBox.woke2 ? 4 : 0) | ((gBox.stage & 0xFF) << 4);
        tok.unlock();
        mask;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

RunCondFifoBody(e: mut Engine, sc: &Scope, diag: &McDiag into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.experimental_structs = true
    copts.shared_memory = true
    copts.mutex_policy = MutexPolicy.Fifo
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step.Store(1, atomic.Release)
        return
    }
    defer cl.Close(e)

    setup := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, SetupSharedCondBox) else {
        diag.fail_step.Store(2, atomic.Release)
        return
    }
    var no_ex: ?AgentExitEntry = none
    sex := setup.Wait(&*e, e.Io()) else { no_ex }
    setup.Close()
    ex := sex else {
        diag.fail_step.Store(3, atomic.Release)
        return
    }
    box_i32 := DecodeIntWord(ex.result_word) else { -1 }
    if ex.exit.reason != agents.ExitReason.Returned || box_i32 <= 0 {
        diag.fail_step.Store(4, atomic.Release)
        return
    }
    box_idx := Cast[u32](box_i32)

    w0 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), CondFifoWorker) else {
        diag.fail_step.Store(5, atomic.Release)
        return
    }
    w1 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 1), CondFifoWorker) else {
        McKillAndClose(w0, &*e)
        diag.fail_step.Store(6, atomic.Release)
        return
    }
    w2 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 2), CondFifoWorker) else {
        McKillAndClose(w0, &*e)
        McKillAndClose(w1, &*e)
        diag.fail_step.Store(7, atomic.Release)
        return
    }

    // Wait until all 3 workers are deterministically parked in `box.cv` in 0 -> 1 -> 2 order.
    var all_parked := false
    for _ in 0..5000 {
        if pe := cl.ParkingTotalEntries(&*e) {
            if pe == 3 {
                all_parked = true
                break
            }
        }
        e.Io().Sleep(time.Millis(1)) else { break }
    }
    if !all_parked {
        McKillAndClose(w0, &*e)
        McKillAndClose(w1, &*e)
        McKillAndClose(w2, &*e)
        diag.fail_step.Store(8, atomic.Release)
        return
    }

    // Notify up to 2: must wake workers 0 and 1 in FIFO order, leaving worker 2 parked.
    n1 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 2), CondNotifierAgent) else {
        McKillAndClose(w0, &*e)
        McKillAndClose(w1, &*e)
        McKillAndClose(w2, &*e)
        diag.fail_step.Store(9, atomic.Release)
        return
    }
    n1_ex := n1.Wait(&*e, e.Io()) else { no_ex }
    n1.Close()
    if !McCheckClusterExitOk(n1_ex, 2) {
        McKillAndClose(w0, &*e)
        McKillAndClose(w1, &*e)
        McKillAndClose(w2, &*e)
        diag.fail_step.Store(10, atomic.Release)
        return
    }

    ex0 := w0.Wait(&*e, e.Io()) else { no_ex }
    ex1 := w1.Wait(&*e, e.Io()) else { no_ex }
    w0.Close()
    w1.Close()
    if !McCheckClusterExitOk(ex0, 1) || !McCheckClusterExitOk(ex1, 1) {
        McKillAndClose(w2, &*e)
        diag.fail_step.Store(11, atomic.Release)
        return
    }

    // Verify worker 2 is still parked (entry count == 1, woke2 == 0).
    if !McParkingEq(&cl, &*e, 1) {
        McKillAndClose(w2, &*e)
        diag.fail_step.Store(12, atomic.Release)
        return
    }
    rd1 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), ReadCondBoxFlagsAgent) else {
        McKillAndClose(w2, &*e)
        diag.fail_step.Store(13, atomic.Release)
        return
    }
    rd1_ex := rd1.Wait(&*e, e.Io()) else { no_ex }
    rd1.Close()
    if !McCheckClusterExitOk(rd1_ex, (3 << 4) | 3) {
        McKillAndClose(w2, &*e)
        diag.fail_step.Store(14, atomic.Release)
        return
    }

    // Final notify wakes worker 2 cleanly.
    n2 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 10), CondNotifierAgent) else {
        McKillAndClose(w2, &*e)
        diag.fail_step.Store(15, atomic.Release)
        return
    }
    n2_ex := n2.Wait(&*e, e.Io()) else { no_ex }
    n2.Close()
    ex2 := w2.Wait(&*e, e.Io()) else { no_ex }
    w2.Close()
    if !McCheckClusterExitOk(n2_ex, 1) || !McCheckClusterExitOk(ex2, 1) {
        diag.fail_step.Store(16, atomic.Release)
        return
    }

    // Verify waitFor predicate loop: wait until `box.ready === true`.
    wf := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), CondWaitForPredicateAgent) else {
        diag.fail_step.Store(17, atomic.Release)
        return
    }
    var wf_parked := false
    for _ in 0..5000 {
        if pe := cl.ParkingTotalEntries(&*e) {
            if pe == 1 {
                wf_parked = true
                break
            }
        }
        e.Io().Sleep(time.Millis(1)) else { break }
    }
    if !wf_parked {
        McKillAndClose(wf, &*e)
        diag.fail_step.Store(18, atomic.Release)
        return
    }
    // First notify while ready is false keeps wf parked (waitFor re-checks predicate and re-waits)!
    nf0 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 1), CondNotifierAgent) else {
        McKillAndClose(wf, &*e)
        diag.fail_step.Store(19, atomic.Release)
        return
    }
    nf0_ex := nf0.Wait(&*e, e.Io()) else { no_ex }
    nf0.Close()
    if !McCheckClusterExitOk(nf0_ex, 1) {
        McKillAndClose(wf, &*e)
        diag.fail_step.Store(20, atomic.Release)
        return
    }
    // Now wait until wf re-parks, then set `ready = true` and notify!
    var reparked := false
    for _ in 0..5000 {
        if pe := cl.ParkingTotalEntries(&*e) {
            if pe == 1 {
                reparked = true
                break
            }
        }
        e.Io().Sleep(time.Millis(1)) else { break }
    }
    if !reparked {
        McKillAndClose(wf, &*e)
        diag.fail_step.Store(21, atomic.Release)
        return
    }
    sr := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), CondSetReadyAndNotifyAgent) else {
        McKillAndClose(wf, &*e)
        diag.fail_step.Store(22, atomic.Release)
        return
    }
    sr_ex := sr.Wait(&*e, e.Io()) else { no_ex }
    sr.Close()
    wf_ex := wf.Wait(&*e, e.Io()) else { no_ex }
    wf.Close()
    if !McCheckClusterExitOk(sr_ex, 1) || !McCheckClusterExitOk(wf_ex, 77) {
        diag.fail_step.Store(23, atomic.Release)
        return
    }
    if !McParkingEq(&cl, &*e, 0) {
        diag.fail_step.Store(24, atomic.Release)
        return
    }
    diag.ok.Store(1, atomic.Release)
}

test "L6-12 A13 SharedStruct storing Atomics.Mutex and Atomics.Condition + Condition.wait, waitFor, notify FIFO" (sys: &System) {
    var diag := McDiag(
        a: sys.arena,
        ok: atomic.Atomic[u32].New(0),
        fail_step: atomic.Atomic[u32].New(0),
        extra: atomic.Atomic[u32].New(0),
    )
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(15))
        RunWithHeap[&McDiag](sys.arena, sys.heap, sys.io, Options.Default(), &diag, RunCondFifoBody) else {}
    }
    if diag.fail_step.Load(atomic.Acquire) != 0 {
        sys.PrintErr("L6-12 CondFIFO fail_step={s}\n", (s: diag.fail_step.Load(atomic.Acquire))) else {}
    }
    Assert(diag.fail_step.Load(atomic.Acquire) == 0)
    Assert(diag.ok.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 3. A14 16-agent shared-struct counter increment (Barging & Fifo) + starvation bound
// ---------------------------------------------------------------------------

SetupCounterBox(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    box_idx := McMakeSharedStruct(w, 0x4D43_0002, &["mtx", "count"])
    if box_idx == 0 || !McSetGlobal(w, "box", word.EncodeObjectUnchecked(box_idx)) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    _ = w.Eval("setup_counter.js", """
        box.mtx = new Atomics.Mutex();
        box.count = 0;
        1;
    """) else {
        sess.SetResult(word.BoxInt32(-2))
        return
    }
    sess.SetResult(word.BoxInt32(Cast[i32](box_idx)))
}

HostNowMsSlow(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return value.FromNumber(Cast[f64](native.MonotonicNowNs() / 1_000_000))
}

HostNowMsBinding(): HostFnBinding {
    var name_bytes: [64]u8 = [0; 64]
    nb := "HostNowMs".AsBytes()
    for i in 0..nb.Len() {
        name_bytes[i] = nb[i]
    }
    return HostFnBinding(
        name_bytes: name_bytes,
        name_len: Trunc[u8](nb.Len()),
        arity: 0,
        blocking: false,
        may_throw: false,
        may_collect: false,
        may_run_script: false,
        fast_ok: false,
        arg_guards: 0,
        slow: HostNowMsSlow,
        fast_call: none,
        blocking_work: none,
    )
}

CounterIncrementWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    iters := McUnpackWorkerId(arg)
    if !McBindBox(w, box_idx) || !McSetGlobal(w, "nIters", word.BoxInt32(Cast[i32](iters))) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("counter_worker.js", """
        var maxWaitMs = 0;
        for (var i = 0; i < nIters; i++) {
            var t0 = HostNowMs();
            var tok = Atomics.Mutex.lock(gBox.mtx);
            var dt = HostNowMs() - t0;
            if (dt > maxWaitMs) maxWaitMs = dt;
            gBox.count = gBox.count + 1;
            tok.unlock();
        }
        maxWaitMs <= 1000 ? 1 : (-100 - maxWaitMs);
    """) else err {
        code_err: i32 = match err {
            runtime.ScriptThrow(phase) {
                if phase == runtime.Phase.Parse { -301 } else { -302 }
            }
            OutOfMemory { -303 }
            runtime.ScriptTerminated { -304 }
            runtime.ScriptRefused { -305 }
        }
        sess.SetResult(word.BoxInt32(code_err))
        return
    }
    sess.SetResult(res)
}

VerifyCounterTotalAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    expected := McUnpackWorkerId(arg)
    if !McBindBox(w, box_idx) || !McSetGlobal(w, "expectedTotal", word.BoxInt32(Cast[i32](expected))) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("counter_verify.js", """
        var tok = Atomics.Mutex.lockIfAvailable(gBox.mtx);
        if (tok === undefined) throw new Error("mutex stuck locked");
        var ok = (gBox.count === expectedTotal);
        tok.unlock();
        ok ? 1 : 0;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

RunA14PolicyBody(e: mut Engine, sc: &Scope, p: mut McPolicyParams into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.experimental_structs = true
    copts.shared_memory = true
    copts.mutex_policy = p.policy
    var cl := e.NewCluster(p.a, copts) else {
        p.fail_step = 1
        return
    }
    defer cl.Close(e)
    _ = cl.RegisterHostFunction(HostNowMsBinding())

    setup := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, SetupCounterBox) else {
        p.fail_step = 2
        return
    }
    var no_ex: ?AgentExitEntry = none
    sex := setup.Wait(&*e, e.Io()) else { no_ex }
    setup.Close()
    ex := sex else {
        p.fail_step = 3
        return
    }
    box_i32 := DecodeIntWord(ex.result_word) else { -1 }
    if ex.exit.reason != agents.ExitReason.Returned || box_i32 <= 0 {
        p.fail_step = 4
        return
    }
    box_idx := Cast[u32](box_i32)

    alloc := p.a.Alloc()
    var workers := HeapList[McAgentItem].New(alloc)
    defer workers.FreeEmpty(alloc)

    iters_u32 := Cast[u32](p.iters_per_agent)
    for i in 0..16 {
        ag := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, iters_u32), CounterIncrementWorker) else {
            p.fail_step = 5
            break
        }
        item := McAgentItem(idx: i, ag: ag)
        workers.Push(alloc, item) else {
            McAgentItem(idx: _, ag: drop_ag) := item
            drop_ag.Close()
            p.fail_step = 6
            break
        }
    }
    all_done := McAwaitWorkers(&*e, mut workers, 1, p)
    if p.fail_step != 0 || !all_done {
        if p.fail_step == 0 {
            p.fail_step = 7
        }
        return
    }

    if !McParkingEq(&cl, &*e, 0) {
        p.fail_step = 8
        return
    }

    expected := Cast[u32](16 * p.iters_per_agent)
    chk := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, expected), VerifyCounterTotalAgent) else {
        p.fail_step = 9
        return
    }
    cex := chk.Wait(&*e, e.Io()) else { no_ex }
    chk.Close()
    if !McCheckClusterExitOk(cex, 1) {
        p.fail_step = 10
        return
    }
    if p.check_starvation && !all_done {
        p.fail_step = 11
        return
    }
    p.ok = true
}

RunA14PolicyTest(sys: &System, policy: MutexPolicy, iters_per_agent: int): bool {
    var p := McPolicyParams(
        a: sys.arena,
        policy: policy,
        iters_per_agent: iters_per_agent,
        check_starvation: true,
        ok: false,
        fail_step: 0,
        bad_idx: -1,
        bad_val: 0,
        bad_reason: 0,
    )
    timeout := if build.Profile == build.ProfileKind.Release { time.Seconds(60) } else { time.Seconds(20) }
    scope to := sys.io.Scope() {
        to.CancelAfter(timeout)
        RunWithHeap[mut McPolicyParams](sys.arena, sys.heap, sys.io, Options.Default(), mut p, RunA14PolicyBody) else {}
    }
    if p.fail_step != 0 {
        sys.PrintErr("L6-12 A14 fail_step={s} bad_idx={i} bad_val={v} bad_reason={r}\n", (s: p.fail_step, i: p.bad_idx, v: p.bad_val, r: p.bad_reason)) else {}
    }
    return p.fail_step == 0 && p.ok
}

test "L6-12 A14 16-agent shared-struct counter increment under MutexPolicy.Barging and Fifo with starvation bound" (sys: &System) {
    iters := if build.Profile == build.ProfileKind.Release { 62_500 } else { 200 }
    Assert(RunA14PolicyTest(sys, MutexPolicy.Barging, iters))
    Assert(RunA14PolicyTest(sys, MutexPolicy.Fifo, iters))
}

// ---------------------------------------------------------------------------
// 4. A14b: 8 lockers with short lockIfAvailable timeouts + 8 unlockers -> lock word 0 & empty buckets
// ---------------------------------------------------------------------------

TryLockTimeoutWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    iters := McUnpackWorkerId(arg)
    if !McBindBox(w, box_idx) || !McSetGlobal(w, "nIters", word.BoxInt32(Cast[i32](iters))) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("trylock_worker.js", """
        for (var i = 0; i < nIters; i++) {
            var tok = Atomics.Mutex.lockIfAvailable(gBox.mtx, (i & 3) + 1);
            if (tok !== undefined) {
                gBox.count = gBox.count + 1;
                tok.unlock();
            }
        }
        1;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

VerifyA14bLockZeroAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    min_count := McUnpackWorkerId(arg)
    if !McBindBox(w, box_idx) || !McSetGlobal(w, "minCount", word.BoxInt32(Cast[i32](min_count))) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("a14b_verify.js", """
        var tok = Atomics.Mutex.lockIfAvailable(gBox.mtx);
        if (tok === undefined) throw new Error("mutex stuck locked after A14b");
        var ok = (gBox.count >= minCount);
        tok.unlock();
        ok ? 1 : 0;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

RunA14bStressBody(e: mut Engine, sc: &Scope, p: mut McPolicyParams into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.experimental_structs = true
    copts.shared_memory = true
    copts.mutex_policy = p.policy
    var cl := e.NewCluster(p.a, copts) else {
        p.fail_step = 1
        return
    }
    defer cl.Close(e)
    _ = cl.RegisterHostFunction(HostNowMsBinding())

    setup := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, SetupCounterBox) else {
        p.fail_step = 2
        return
    }
    var no_ex: ?AgentExitEntry = none
    sex := setup.Wait(&*e, e.Io()) else { no_ex }
    setup.Close()
    ex := sex else {
        p.fail_step = 3
        return
    }
    box_i32 := DecodeIntWord(ex.result_word) else { -1 }
    if ex.exit.reason != agents.ExitReason.Returned || box_i32 <= 0 {
        p.fail_step = 4
        return
    }
    box_idx := Cast[u32](box_i32)

    alloc := p.a.Alloc()
    var workers := HeapList[McAgentItem].New(alloc)
    defer workers.FreeEmpty(alloc)

    iters_u32 := Cast[u32](p.iters_per_agent)
    for i in 0..8 {
        ag := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, iters_u32), TryLockTimeoutWorker) else {
            p.fail_step = 5
            break
        }
        item := McAgentItem(idx: i, ag: ag)
        workers.Push(alloc, item) else {
            McAgentItem(idx: _, ag: drop_ag) := item
            drop_ag.Close()
            p.fail_step = 6
            break
        }
    }
    for i in 0..8 {
        ag := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, iters_u32), CounterIncrementWorker) else {
            p.fail_step = 7
            break
        }
        item := McAgentItem(idx: i + 8, ag: ag)
        workers.Push(alloc, item) else {
            McAgentItem(idx: _, ag: drop_ag) := item
            drop_ag.Close()
            p.fail_step = 8
            break
        }
    }
    if !McAwaitWorkers(&*e, mut workers, 1, p) || p.fail_step != 0 {
        if p.fail_step == 0 {
            p.fail_step = 9
        }
        return
    }
    if !McParkingEq(&cl, &*e, 0) {
        p.fail_step = 10
        return
    }
    // Verify lock word returned to 0 (unlocked & uncontended) and exact minimum increments held.
    min_expected := Cast[u32](8 * p.iters_per_agent)
    chk := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, min_expected), VerifyA14bLockZeroAgent) else {
        p.fail_step = 11
        return
    }
    cex := chk.Wait(&*e, e.Io()) else { no_ex }
    chk.Close()
    if !McCheckClusterExitOk(cex, 1) {
        p.fail_step = 12
        return
    }
    p.ok = true
}

test "L6-12 A14b 8 lockers with short lockIfAvailable timeouts + 8 unlockers leaves lock word 0 and buckets empty" (sys: &System) {
    iters := if build.Profile == build.ProfileKind.Release { 400 } else { 40 }
    var p := McPolicyParams(
        a: sys.arena,
        policy: MutexPolicy.Barging,
        iters_per_agent: iters,
        check_starvation: false,
        ok: false,
        fail_step: 0,
        bad_idx: -1,
        bad_val: 0,
        bad_reason: 0,
    )
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(30))
        RunWithHeap[mut McPolicyParams](sys.arena, sys.heap, sys.io, Options.Default(), mut p, RunA14bStressBody) else {}
    }
    if p.fail_step != 0 {
        sys.PrintErr("L6-12 A14b fail_step={s} bad_idx={i} bad_val={v} bad_reason={r}\n", (s: p.fail_step, i: p.bad_idx, v: p.bad_val, r: p.bad_reason)) else {}
    }
    Assert(p.fail_step == 0)
    Assert(p.ok)
}

// ---------------------------------------------------------------------------
// 5. A15: [[CanBlock]] == false agent throws TypeError without mutating state
// ---------------------------------------------------------------------------

NonBlockingWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("a15.js", """
        var errs = 0;
        try { Atomics.Mutex.lock(gBox.mtx); } catch (e) { if (e instanceof TypeError) errs++; }
        try { Atomics.Mutex.lockIfAvailable(gBox.mtx, 5); } catch (e) { if (e instanceof TypeError) errs++; }
        try { Atomics.Condition.wait(gBox.cv, gBox.mtx); } catch (e) { if (e instanceof TypeError) errs++; }
        try { Atomics.Condition.waitFor(gBox.cv, gBox.mtx, function() { return false; }); } catch (e) { if (e instanceof TypeError) errs++; }
        // Non-blocking lockIfAvailable(m) / (m, 0) returns undefined cleanly while locked.
        if (Atomics.Mutex.lockIfAvailable(gBox.mtx) !== undefined) throw new Error("expected undefined");
        if (Atomics.Mutex.lockIfAvailable(gBox.mtx, 0) !== undefined) throw new Error("expected undefined on 0");
        errs;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

HolderKeepAliveWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    _ = w.Eval("holder.js", """
        // Deliberately keep token locked and do not unlock.
        var heldTok = Atomics.Mutex.lock(gBox.mtx);
        gBox.stage = 1;
    """) else { word.Undefined }
    sess.SetKeepAlive(true)
}

RunA15AndQ16Body(e: mut Engine, sc: &Scope, diag: &McDiag into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.experimental_structs = true
    copts.shared_memory = true
    copts.agents_module = true
    copts.mutex_policy = MutexPolicy.Fifo
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step.Store(1, atomic.Release)
        return
    }
    defer cl.Close(e)

    setup := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, SetupSharedCondBox) else {
        diag.fail_step.Store(2, atomic.Release)
        return
    }
    var no_ex: ?AgentExitEntry = none
    sex := setup.Wait(&*e, e.Io()) else { no_ex }
    setup.Close()
    ex := sex else {
        diag.fail_step.Store(3, atomic.Release)
        return
    }
    box_i32 := DecodeIntWord(ex.result_word) else { -1 }
    if ex.exit.reason != agents.ExitReason.Returned || box_i32 <= 0 {
        diag.fail_step.Store(4, atomic.Release)
        return
    }
    box_idx := Cast[u32](box_i32)

    // Start holder that acquires `gBox.mtx` and sets `gBox.stage = 1`.
    var h_opts := AgentSpawnOptions.Default()
    h_opts.keep_alive = true
    holder := cl.SpawnAgent(&*e, h_opts, McPackBoxAndId(box_idx, 0), HolderKeepAliveWorker) else {
        diag.fail_step.Store(5, atomic.Release)
        return
    }
    // Wait until waiter observes stage == 1 OR simply wait until holder is idle after acquiring lock.
    for _ in 0..2000 {
        if st := holder.State(&*e) {
            if st == agents.AgentState.Idle {
                break
            }
        }
        e.Io().Sleep(time.Millis(1)) else { break }
    }

    // A15: non-blocking agent (`can_block = false`) gets TypeError on all blocking calls without mutating state.
    var nb_opts := AgentSpawnOptions.Default()
    nb_opts.can_block = false
    nb := cl.SpawnAgent(&*e, nb_opts, McPackBoxAndId(box_idx, 0), NonBlockingWorker) else {
        McKillAndClose(holder, &*e)
        diag.fail_step.Store(6, atomic.Release)
        return
    }
    nb_ex := nb.Wait(&*e, e.Io()) else { no_ex }
    nb.Close()
    if !McCheckClusterExitOk(nb_ex, 4) || !McParkingEq(&cl, &*e, 0) {
        McKillAndClose(holder, &*e)
        diag.fail_step.Store(7, atomic.Release)
        return
    }

    // Part 1: blocking waiter parks on `gBox.mtx`, then terminate holder -> holder exits with held_locks == true and waiter acquires!
    waiter := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), AESQ16WaiterWorker) else {
        McKillAndClose(holder, &*e)
        diag.fail_step.Store(8, atomic.Release)
        return
    }
    var waiter_parked := false
    for _ in 0..5000 {
        if pe := cl.ParkingTotalEntries(&*e) {
            if pe == 1 {
                waiter_parked = true
                break
            }
        }
        e.Io().Sleep(time.Millis(1)) else { break }
    }
    if !waiter_parked {
        McKillAndClose(holder, &*e)
        McKillAndClose(waiter, &*e)
        diag.fail_step.Store(9, atomic.Release)
        return
    }

    _ = holder.Terminate(&*e)
    hex := holder.Wait(&*e, e.Io()) else { no_ex }
    holder.Close()
    wex := waiter.Wait(&*e, e.Io()) else { no_ex }
    waiter.Close()

    h_entry := hex else {
        diag.fail_step.Store(10, atomic.Release)
        return
    }
    if h_entry.exit.reason != agents.ExitReason.Terminated || !h_entry.exit.held_locks {
        diag.fail_step.Store(11, atomic.Release)
        return
    }
    if !McCheckClusterExitOk(wex, 2) || !McParkingEq(&cl, &*e, 0) {
        if we := wex {
            exi := DecodeIntWord(we.result_word) else { -999 }
            if exi < 0 {
                diag.extra.Store(Cast[u32](-exi), atomic.Release)
            } else {
                diag.extra.Store(Cast[u32](exi), atomic.Release)
            }
        }
        diag.fail_step.Store(12, atomic.Release)
        return
    }

    // Part 2: JS `agent.closed` Promise receives `{ reason: 'terminated', held_locks: true }`.
    var bctx := McPolicyParams(
        a: diag.a,
        policy: MutexPolicy.Fifo,
        iters_per_agent: 0,
        check_starvation: false,
        ok: false,
        fail_step: 0,
        bad_idx: -1,
        bad_val: 0,
        bad_reason: 0,
    )
    _ = cl.RunAgentWith[McPolicyParams](&*e, diag.a, AgentSpawnOptions.Default(), mut bctx, BridgeCheckAgentClosedHeldLocks) else {
        diag.fail_step.Store(13, atomic.Release)
        return
    }
    if bctx.fail_step != 0 {
        diag.fail_step.Store(Cast[u32](bctx.fail_step), atomic.Release)
        return
    }
    diag.ok.Store(1, atomic.Release)
}

AESQ16WaiterWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("q16_waiter.js", """
        while (gBox.stage !== 1) {
            Atomics.pause();
        }
        var tok = Atomics.Mutex.lock(gBox.mtx);
        gBox.stage = 2;
        tok.unlock();
        2;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

BridgeCheckAgentClosedHeldLocks(bridge: mut AgentBridge, ctx: mut McPolicyParams) {
    if !bridge.ExposeOctAgents("la") {
        ctx.fail_step = 14
        return
    }
    s := bridge.Eval("q16_closed.js", """
        var gotReason = '';
        var gotHeld = false;
        la.Agent.spawn(
            "var m = new Atomics.Mutex(); function lockIt() { Atomics.Mutex.lock(m); return 1; }",
            { keepAlive: true }
        ).then(function(w) {
            return w.call("lockIt").then(function() {
                w.closed.then(function(rec) {
                    gotReason = rec.reason;
                    gotHeld = rec.held_locks;
                });
                return w.terminate();
            });
        });
    """)
    if !s.ok || !bridge.PumpAsync() {
        ctx.fail_step = 15
        return
    }
    chk := bridge.Eval("q16_closed_chk.js", "if (gotReason !== 'terminated' || gotHeld !== true) throw new Error(gotReason + ':' + gotHeld);")
    if !chk.ok {
        ctx.fail_step = 16
        return
    }
    ctx.ok = true
}

test "L6-12 A15 non-blocking agent TypeError and AES Q16 terminated holder sets held_locks true" (sys: &System) {
    var diag := McDiag(
        a: sys.arena,
        ok: atomic.Atomic[u32].New(0),
        fail_step: atomic.Atomic[u32].New(0),
        extra: atomic.Atomic[u32].New(0),
    )
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(20))
        RunWithHeap[&McDiag](sys.arena, sys.heap, sys.io, Options.Default(), &diag, RunA15AndQ16Body) else {}
    }
    if diag.fail_step.Load(atomic.Acquire) != 0 {
        sys.PrintErr("L6-12 A15/Q16 fail_step={s} extra={x}\n", (s: diag.fail_step.Load(atomic.Acquire), x: diag.extra.Load(atomic.Acquire))) else {}
    }
    if diag.fail_step.Load(atomic.Acquire) != 0 {
        sys.PrintErr("L6-12 A15/Q16 diag extra={x}\n", (x: diag.extra.Load(atomic.Acquire))) else {}
    }
    Assert(diag.fail_step.Load(atomic.Acquire) == 0)
    Assert(diag.ok.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 7. A25 AgentState.Blocked + public GC + SOFT + TERM vs unlocker race
// ---------------------------------------------------------------------------

SetupBlockedRaceBox(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    box_idx := McMakeSharedStruct(w, 0x4D43_0007, &["mtx", "mtx2", "cond", "stage", "ready"])
    if box_idx == 0 || !McSetGlobal(w, "box", word.EncodeObjectUnchecked(box_idx)) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    _ = w.Eval("setup_blocked_race.js", """
        box.mtx = new Atomics.Mutex();
        box.mtx2 = new Atomics.Mutex();
        box.cond = new Atomics.Condition();
        box.stage = 0;
        box.ready = 0;
        1;
    """) else {
        sess.SetResult(word.BoxInt32(-2))
        return
    }
    sess.SetResult(word.BoxInt32(Cast[i32](box_idx)))
}

HoldUntilStageTwoAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    if !sess.BeginJob() {
        sess.SetResult(word.BoxInt32(-3))
        return
    }
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        _ = sess.EndJob(&*w)
        return
    }
    res := w.Eval("hold_stage2.js", """
        var tok = Atomics.Mutex.lock(gBox.mtx);
        gBox.stage = 1;
        while (gBox.stage < 2) {
            Atomics.pause();
        }
        tok.unlock();
        1;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
    _ = sess.EndJob(&*w)
}

SetStageAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    target_stage := McUnpackWorkerId(arg)
    if !McBindBox(w, box_idx) || !McSetGlobal(w, "targetStage", word.BoxInt32(Cast[i32](target_stage))) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("set_stage.js", """
        gBox.stage = targetStage;
        1;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

VerifyMtxFreeAfterAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("verify_mtx_free.js", """
        var tok = Atomics.Mutex.lockIfAvailable(gBox.mtx);
        if (tok === undefined) throw new Error("mtx still locked");
        tok.unlock();
        1;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

AcquireMtxReturnAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    if !sess.BeginJob() {
        sess.SetResult(word.BoxInt32(-3))
        return
    }
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        _ = sess.EndJob(&*w)
        return
    }
    res := w.Eval("acquire_ret.js", """
        var tok = Atomics.Mutex.lock(gBox.mtx);
        tok.unlock();
        1;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
    _ = sess.EndJob(&*w)
}

CondWaitBlockedGcAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    if !sess.BeginJob() {
        sess.SetResult(word.BoxInt32(-3))
        return
    }
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        _ = sess.EndJob(&*w)
        return
    }
    res := w.Eval("cond_blocked_gc.js", """
        var tok = Atomics.Mutex.lock(gBox.mtx2);
        Atomics.Condition.wait(gBox.cond, tok);
        tok.unlock();
        gBox.ready === 1 ? 1 : -3;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
    _ = sess.EndJob(&*w)
}

WakeCondReadyAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("wake_cond.js", """
        var tok = Atomics.Mutex.lock(gBox.mtx2);
        gBox.ready = 1;
        var woke = Atomics.Condition.notify(gBox.cond, 1);
        tok.unlock();
        woke === 1 ? 1 : -4;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

SoftCatchMutexWaiterAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    if !sess.BeginJob() {
        sess.SetResult(word.BoxInt32(-3))
        return
    }
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        _ = sess.EndJob(&*w)
        return
    }
    res := w.Eval("soft_catch_waiter.js", """
        var out = -9;
        try {
            var tok = Atomics.Mutex.lock(gBox.mtx);
            tok.unlock();
            out = -10;
        } catch (e) {
            out = (e instanceof RangeError) ? 77 : -11;
        }
        out;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
    _ = sess.EndJob(&*w)
}

WaitAgentBlocked(e: &Engine, ag: &Agent): bool {
    for _ in 0..2000 {
        if st := ag.State(e) {
            if st == agents.AgentState.Blocked {
                return true
            }
        }
        e.Io().Sleep(time.Millis(1)) else { return false }
    }
    return false
}

WaitStageOneAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("wait_s1.js", """
        while (gBox.stage !== 1) Atomics.pause();
        1;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

ResetStageZeroAgent(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    box_idx := McUnpackBoxIdx(arg)
    if !McBindBox(w, box_idx) {
        sess.SetResult(word.BoxInt32(-1))
        return
    }
    res := w.Eval("reset_stage.js", "gBox.stage = 0; 1;") else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

SetStageReset(cl: mut Cluster, e: &Engine, box_idx: u32): bool {
    r := cl.SpawnAgent(e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), ResetStageZeroAgent) else { return false }
    var no_ex: ?AgentExitEntry = none
    ex := r.Wait(e, e.Io()) else { no_ex }
    r.Close()
    return McCheckClusterExitOk(ex, 1)
}

IsAgentBlocked(e: &Engine, ag: &Agent): bool {
    if st := ag.State(e) {
        return st == agents.AgentState.Blocked
    }
    return false
}

RunBlockedGcSoftTermRaceBody(e: mut Engine, sc: &Scope, diag: &McDiag into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.experimental_structs = true
    copts.shared_memory = true
    copts.mutex_policy = MutexPolicy.Fifo
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step.Store(1, atomic.Release)
        return
    }
    defer cl.Close(e)

    setup := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, SetupBlockedRaceBox) else {
        diag.fail_step.Store(2, atomic.Release)
        return
    }
    var no_ex: ?AgentExitEntry = none
    sex := setup.Wait(&*e, e.Io()) else { no_ex }
    setup.Close()
    ex := sex else {
        diag.fail_step.Store(3, atomic.Release)
        return
    }
    box_i32 := DecodeIntWord(ex.result_word) else { -1 }
    if ex.exit.reason != agents.ExitReason.Returned || box_i32 <= 0 {
        diag.fail_step.Store(4, atomic.Release)
        return
    }
    box_idx := Cast[u32](box_i32)

    // Part 1: AgentState.Blocked + public GC safepoint while parked on Mutex and Condition.
    holder1 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), HoldUntilStageTwoAgent) else {
        diag.fail_step.Store(5, atomic.Release)
        return
    }
    ws1 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), WaitStageOneAgent) else {
        McKillAndClose(holder1, &*e)
        diag.fail_step.Store(6, atomic.Release)
        return
    }
    ws1_ex := ws1.Wait(&*e, e.Io()) else { no_ex }
    ws1.Close()
    if !McCheckClusterExitOk(ws1_ex, 1) {
        McKillAndClose(holder1, &*e)
        diag.fail_step.Store(7, atomic.Release)
        return
    }

    waiter_m := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), AcquireMtxReturnAgent) else {
        McKillAndClose(holder1, &*e)
        diag.fail_step.Store(8, atomic.Release)
        return
    }
    waiter_c := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), CondWaitBlockedGcAgent) else {
        McKillAndClose(waiter_m, &*e)
        McKillAndClose(holder1, &*e)
        diag.fail_step.Store(9, atomic.Release)
        return
    }
    if !WaitAgentBlocked(&*e, &waiter_m) || !WaitAgentBlocked(&*e, &waiter_c) {
        McKillAndClose(waiter_c, &*e)
        McKillAndClose(waiter_m, &*e)
        McKillAndClose(holder1, &*e)
        diag.fail_step.Store(10, atomic.Release)
        return
    }
    gc_c := cl.CollectPublic(&*e) else { -1 }
    if gc_c < 1 {
        McKillAndClose(waiter_c, &*e)
        McKillAndClose(waiter_m, &*e)
        McKillAndClose(holder1, &*e)
        diag.fail_step.Store(11, atomic.Release)
        return
    }
    if !IsAgentBlocked(&*e, &waiter_m) || !IsAgentBlocked(&*e, &waiter_c) {
        McKillAndClose(waiter_c, &*e)
        McKillAndClose(waiter_m, &*e)
        McKillAndClose(holder1, &*e)
        diag.fail_step.Store(12, atomic.Release)
        return
    }
    rel_m := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 2), SetStageAgent) else {
        McKillAndClose(waiter_c, &*e)
        McKillAndClose(waiter_m, &*e)
        McKillAndClose(holder1, &*e)
        diag.fail_step.Store(13, atomic.Release)
        return
    }
    rel_c := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), WakeCondReadyAgent) else {
        McKillAndClose(rel_m, &*e)
        McKillAndClose(waiter_c, &*e)
        McKillAndClose(waiter_m, &*e)
        McKillAndClose(holder1, &*e)
        diag.fail_step.Store(14, atomic.Release)
        return
    }
    h1_ex := holder1.Wait(&*e, e.Io()) else { no_ex }
    rm_ex := rel_m.Wait(&*e, e.Io()) else { no_ex }
    rc_ex := rel_c.Wait(&*e, e.Io()) else { no_ex }
    wm_ex := waiter_m.Wait(&*e, e.Io()) else { no_ex }
    wc_ex := waiter_c.Wait(&*e, e.Io()) else { no_ex }
    holder1.Close()
    rel_m.Close()
    rel_c.Close()
    waiter_m.Close()
    waiter_c.Close()
    if !McCheckClusterExitOk(h1_ex, 1) || !McCheckClusterExitOk(rm_ex, 1) || !McCheckClusterExitOk(rc_ex, 1) ||
        !McCheckClusterExitOk(wm_ex, 1) || !McCheckClusterExitOk(wc_ex, 1) || !McParkingEq(&cl, &*e, 0) {
        diag.fail_step.Store(15, atomic.Release)
        return
    }

    // Part 2: TERM on parked waiter B concurrent with holder unlock -> survivor C MUST still get the lock!
    _ = SetStageReset(mut cl, &*e, box_idx)
    holder2 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), HoldUntilStageTwoAgent) else {
        diag.fail_step.Store(16, atomic.Release)
        return
    }
    ws2 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), WaitStageOneAgent) else {
        McKillAndClose(holder2, &*e)
        diag.fail_step.Store(17, atomic.Release)
        return
    }
    ws2_ex := ws2.Wait(&*e, e.Io()) else { no_ex }
    ws2.Close()
    if !McCheckClusterExitOk(ws2_ex, 1) {
        McKillAndClose(holder2, &*e)
        diag.fail_step.Store(18, atomic.Release)
        return
    }
    term_victim := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), AcquireMtxReturnAgent) else {
        McKillAndClose(holder2, &*e)
        diag.fail_step.Store(19, atomic.Release)
        return
    }
    if !WaitAgentBlocked(&*e, &term_victim) {
        McKillAndClose(term_victim, &*e)
        McKillAndClose(holder2, &*e)
        diag.fail_step.Store(20, atomic.Release)
        return
    }
    survivor := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), AcquireMtxReturnAgent) else {
        McKillAndClose(term_victim, &*e)
        McKillAndClose(holder2, &*e)
        diag.fail_step.Store(21, atomic.Release)
        return
    }
    if !WaitAgentBlocked(&*e, &survivor) {
        McKillAndClose(survivor, &*e)
        McKillAndClose(term_victim, &*e)
        McKillAndClose(holder2, &*e)
        diag.fail_step.Store(22, atomic.Release)
        return
    }
    _ = term_victim.Terminate(&*e)
    rel2 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 2), SetStageAgent) else {
        McKillAndClose(survivor, &*e)
        McKillAndClose(term_victim, &*e)
        McKillAndClose(holder2, &*e)
        diag.fail_step.Store(23, atomic.Release)
        return
    }
    tv_ex := term_victim.Wait(&*e, e.Io()) else { no_ex }
    rel2_ex := rel2.Wait(&*e, e.Io()) else { no_ex }
    h2_ex := holder2.Wait(&*e, e.Io()) else { no_ex }
    surv_ex := survivor.Wait(&*e, e.Io()) else { no_ex }
    term_victim.Close()
    rel2.Close()
    holder2.Close()
    survivor.Close()
    _ = tv_ex
    if !McCheckClusterExitOk(rel2_ex, 1) || !McCheckClusterExitOk(h2_ex, 1) || !McCheckClusterExitOk(surv_ex, 1) || !McParkingEq(&cl, &*e, 0) {
        diag.fail_step.Store(24, atomic.Release)
        return
    }

    // Part 3: InterruptSoftBit while parked in Atomics.Mutex.lock throws catchable RangeError cleanly.
    _ = SetStageReset(mut cl, &*e, box_idx)
    holder3 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), HoldUntilStageTwoAgent) else {
        diag.fail_step.Store(25, atomic.Release)
        return
    }
    ws3 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), WaitStageOneAgent) else {
        McKillAndClose(holder3, &*e)
        diag.fail_step.Store(26, atomic.Release)
        return
    }
    ws3_ex := ws3.Wait(&*e, e.Io()) else { no_ex }
    ws3.Close()
    if !McCheckClusterExitOk(ws3_ex, 1) {
        McKillAndClose(holder3, &*e)
        diag.fail_step.Store(27, atomic.Release)
        return
    }
    soft_waiter := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), SoftCatchMutexWaiterAgent) else {
        McKillAndClose(holder3, &*e)
        diag.fail_step.Store(28, atomic.Release)
        return
    }
    if !WaitAgentBlocked(&*e, &soft_waiter) {
        McKillAndClose(soft_waiter, &*e)
        McKillAndClose(holder3, &*e)
        diag.fail_step.Store(29, atomic.Release)
        return
    }
    var poked_soft := false
    if reg := e.RegistryOf(soft_waiter.ClusterId()) {
        if slot := reg.Slot(soft_waiter.Slot()) {
            var sy := sync.EngineSync.New()
            if slot.Gate().Poke(mut sy, soft_waiter.Signifier(), agents.InterruptSoftBit) {
                slot.WakePark()
                poked_soft = true
            }
        }
    }
    if !poked_soft {
        McKillAndClose(soft_waiter, &*e)
        McKillAndClose(holder3, &*e)
        diag.fail_step.Store(30, atomic.Release)
        return
    }
    sw_ex := soft_waiter.Wait(&*e, e.Io()) else { no_ex }
    soft_waiter.Close()
    rel3 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 2), SetStageAgent) else {
        McKillAndClose(holder3, &*e)
        diag.fail_step.Store(31, atomic.Release)
        return
    }
    rel3_ex := rel3.Wait(&*e, e.Io()) else { no_ex }
    h3_ex := holder3.Wait(&*e, e.Io()) else { no_ex }
    rel3.Close()
    holder3.Close()
    if !McCheckClusterExitOk(sw_ex, 77) || !McCheckClusterExitOk(rel3_ex, 1) || !McCheckClusterExitOk(h3_ex, 1) || !McParkingEq(&cl, &*e, 0) {
        diag.fail_step.Store(32, atomic.Release)
        return
    }
    chk3 := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), McPackBoxAndId(box_idx, 0), VerifyMtxFreeAfterAgent) else {
        diag.fail_step.Store(33, atomic.Release)
        return
    }
    chk3_ex := chk3.Wait(&*e, e.Io()) else { no_ex }
    chk3.Close()
    if !McCheckClusterExitOk(chk3_ex, 1) {
        diag.fail_step.Store(34, atomic.Release)
        return
    }
    diag.ok.Store(1, atomic.Release)
}

test "L6-12 A25 AgentState.Blocked + public GC safepoint + SOFT A43 + TERM vs unlocker race" (sys: &System) {
    var diag := McDiag(
        a: sys.arena,
        ok: atomic.Atomic[u32].New(0),
        fail_step: atomic.Atomic[u32].New(0),
        extra: atomic.Atomic[u32].New(0),
    )
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(20))
        RunWithHeap[&McDiag](sys.arena, sys.heap, sys.io, Options.Default(), &diag, RunBlockedGcSoftTermRaceBody) else {}
    }
    if diag.fail_step.Load(atomic.Acquire) != 0 {
        sys.PrintErr("L6-12 Blocked/GC/SOFT/TERM fail_step={s}\n", (s: diag.fail_step.Load(atomic.Acquire))) else {}
    }
    Assert(diag.fail_step.Load(atomic.Acquire) == 0)
    Assert(diag.ok.Load(atomic.Acquire) == 1)
}

TokenAndWaitForValidationWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    res := w.Eval("tok_wf_valid.js", """
        var step = 0;
        try {
            step = 1;
            var m = new Atomics.Mutex();
            var cv = new Atomics.Condition();
            step = 2;
            var tok1 = Atomics.Mutex.lock(m);
            step = 3;
            Atomics.Mutex.unlock(m);
            step = 4;
            var tok2 = Atomics.Mutex.lock(m);

            step = 5;
            var threwUnlock = false;
            try { tok1.unlock(); } catch (e) { threwUnlock = (e instanceof TypeError); }
            if (!threwUnlock) step = -105;
            else {
                step = 6;
                var threwWait = false;
                try { Atomics.Condition.wait(cv, tok1, 5); } catch (e) { threwWait = (e instanceof TypeError); }
                if (!threwWait) step = -106;
                else if (Atomics.Mutex.lockIfAvailable(m) !== undefined) step = -107;
                else {
                    step = 7;
                    tok2.unlock();
                    step = 8;
                    var tok3 = Atomics.Mutex.lock(m);
                    var threwPred = false;
                    try {
                        Atomics.Condition.waitFor(cv, tok3, function() { tok3.unlock(); return false; }, 10);
                    } catch (e) {
                        threwPred = (e instanceof TypeError);
                    }
                    if (!threwPred) step = -108;
                    else {
                        step = 9;
                        var tok4 = Atomics.Mutex.lock(m);
                        var t0 = HostNowMs();
                        var wfRes = Atomics.Condition.waitFor(cv, tok4, function() { return false; }, 15);
                        var elapsed = HostNowMs() - t0;
                        if (wfRes !== false) step = -109;
                        else {
                            tok4.unlock();
                            var tok5 = Atomics.Mutex.lockIfAvailable(m);
                            if (tok5 === undefined) step = -110;
                            else { tok5.unlock(); step = elapsed < 2000 ? 1 : -111; }
                        }
                    }
                }
            }
        } catch (e) {
            step = -200 - step;
        }
        step;
    """) else { word.BoxInt32(-2) }
    sess.SetResult(res)
}

EnterSingleAgentCondTimeout(w: mut Inside, ctx: mut McDiag) {
    res := w.Eval("enter_cond_to.js", """
        var m = new Atomics.Mutex();
        var cv = new Atomics.Condition();
        var tok = Atomics.Mutex.lock(m);
        var r = Atomics.Condition.wait(cv, tok, 5);
        tok.unlock();
        r === false ? 1 : -2;
    """) else { word.BoxInt32(-1) }
    got_c := DecodeIntWord(res) else { -99 }
    if got_c != 1 {
        ctx.fail_step.Store(4, atomic.Release)
        return
    }
    ctx.ok.Store(1, atomic.Release)
}

RunTokenAndWaitForBody(e: mut Engine, sc: &Scope, diag: &McDiag into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.experimental_structs = true
    copts.shared_memory = true
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step.Store(1, atomic.Release)
        return
    }
    defer cl.Close(e)
    _ = cl.RegisterHostFunction(HostNowMsBinding())

    ag := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, TokenAndWaitForValidationWorker) else {
        diag.fail_step.Store(2, atomic.Release)
        return
    }
    var no_ex: ?AgentExitEntry = none
    ex := ag.Wait(&*e, e.Io()) else { no_ex }
    ag.Close()
    if !McCheckClusterExitOk(ex, 1) || !McParkingEq(&cl, &*e, 0) {
        if ex2 := ex {
            diag.extra.Store(Trunc[u32](Cast[i64](DecodeIntWord(ex2.result_word) else { -99 })), atomic.Release)
        }
        diag.fail_step.Store(3, atomic.Release)
        return
    }

    var enter_diag := McDiag(
        a: diag.a,
        ok: atomic.Atomic[u32].New(0),
        fail_step: atomic.Atomic[u32].New(0),
        extra: atomic.Atomic[u32].New(0),
    )
    _ = cl.Enter(&*e, diag.a, none, mut enter_diag, EnterSingleAgentCondTimeout) else {
        diag.fail_step.Store(6, atomic.Release)
        return
    }
    if enter_diag.fail_step.Load(atomic.Acquire) != 0 || enter_diag.ok.Load(atomic.Acquire) != 1 {
        diag.fail_step.Store(5, atomic.Release)
        return
    }
    diag.ok.Store(1, atomic.Release)
}

test "L6-12 Cluster UnlockToken direct unlock invalidation and Condition.waitFor predicate unlock / deadline" (sys: &System) {
    var diag := McDiag(
        a: sys.arena,
        ok: atomic.Atomic[u32].New(0),
        fail_step: atomic.Atomic[u32].New(0),
        extra: atomic.Atomic[u32].New(0),
    )
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(15))
        RunWithHeap[&McDiag](sys.arena, sys.heap, sys.io, Options.Default(), &diag, RunTokenAndWaitForBody) else {}
    }
    if diag.fail_step.Load(atomic.Acquire) != 0 {
        sys.PrintErr("L6-12 Token/WF fail_step={s} extra={x}\n", (s: diag.fail_step.Load(atomic.Acquire), x: diag.extra.Load(atomic.Acquire))) else {}
    }
    Assert(diag.fail_step.Load(atomic.Acquire) == 0)
    Assert(diag.ok.Load(atomic.Acquire) == 1)
}
