// Why: warm cluster request loops, bridge teardown, and dynamic chunk-window allocation must run without leaks or hangs.
// What: tests for 1000-request warm-cluster shape stability, SpawnEvalFull/RunAgentWith teardown safety, and >64 chunk-window recycling.
// How: tracks live shape segments, store blocks, feedback runs, and reservations before, during, and after repeated cluster workloads.

import oct_exec.agents
import oct_heap.cage
import oct_heap.trusted
import oct_platform.vm
import std.atomic
import std.time

struct O02LeakDiag {
    a: &Arena
    passed: atomic.Atomic[u32]
    completed_reqs: atomic.Atomic[u32]
    fail_step: atomic.Atomic[u32]
    live_segs_after_warmup: atomic.Atomic[u32]
    live_segs_after_1000: atomic.Atomic[u32]
    store_blocks_after_warmup: atomic.Atomic[u32]
    store_blocks_after_1000: atomic.Atomic[u32]
    fb_runs_after_warmup: atomic.Atomic[u32]
    fb_runs_after_1000: atomic.Atomic[u32]
    live_res_before_spawn: atomic.Atomic[u32]
    live_res_active: atomic.Atomic[u32]
    live_res_after_close: atomic.Atomic[u32]
}

NewO02LeakDiag(a: &Arena): O02LeakDiag from a {
    return O02LeakDiag(
        a: a,
        passed: atomic.Atomic[u32].New(0),
        completed_reqs: atomic.Atomic[u32].New(0),
        fail_step: atomic.Atomic[u32].New(0),
        live_segs_after_warmup: atomic.Atomic[u32].New(0),
        live_segs_after_1000: atomic.Atomic[u32].New(0),
        store_blocks_after_warmup: atomic.Atomic[u32].New(0),
        store_blocks_after_1000: atomic.Atomic[u32].New(0),
        fb_runs_after_warmup: atomic.Atomic[u32].New(0),
        fb_runs_after_1000: atomic.Atomic[u32].New(0),
        live_res_before_spawn: atomic.Atomic[u32].New(0),
        live_res_active: atomic.Atomic[u32].New(0),
        live_res_after_close: atomic.Atomic[u32].New(0),
    )
}

const WarmClusterShapeScript: str = """
function T(v) {
    this.a = v;
    this.b = v + 1;
    this.c = v + 2;
}
T.prototype.sum = function() { return this.a + this.b + this.c; };
var t = new T(10);
var proto = { base: 7 };
var o = Object.create(proto);
o.x = t.sum();
o.y = o.base + 1;
if (o.x !== 33 || o.y !== 8) {
    throw new Error('bad result: ' + o.x + ',' + o.y);
}
"""

BodyO02WarmCluster1000Reqs(e: mut Engine, sc: &Scope, st: &O02LeakDiag into sc) {
    _ = sc
    var cl := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.fail_step.Store(1, atomic.Release)
        return
    }
    // Single-cage unification under RunWithHeap: NewCluster reserves zero duplicate Cage before supervisor start.
    st.live_res_before_spawn.Store(Trunc[u32](Cast[u64](e.LiveReservations())), atomic.Release)

    var req_a := st.a.Sub() else {
        st.fail_step.Store(10, atomic.Release)
        cl.Close(e)
        return
    }
    defer req_a.Free()
    var empty_inc: [0]SpawnEvalInclude = []
    req := SpawnEvalRequest(
        source_name: "o02_warm.js",
        source: WarmClusterShapeScript,
        includes: &empty_inc,
        is_async: false,
        is_module: false,
        capture_output: false,
    )
    for i in 0..1000 {
        req_a.Reset()
        out := cl.SpawnEvalFull(&*e, &req_a, AgentSpawnOptions.Default(), req) else {
            st.completed_reqs.Store(Trunc[u32](Cast[u64](i)), atomic.Release)
            st.fail_step.Store(2, atomic.Release)
            cl.Close(e)
            return
        }
        if !out.pass {
            st.completed_reqs.Store(Trunc[u32](Cast[u64](i)), atomic.Release)
            st.fail_step.Store(3, atomic.Release)
            cl.Close(e)
            return
        }
        if i == 0 {
            // Single 129 GiB Cage + 1 TrustedSpace = 3 live OS reservations total (not 6).
            st.live_res_active.Store(Trunc[u32](Cast[u64](e.LiveReservations())), atomic.Release)
        }
        if i == 9 {
            segs := cl.ShapeLiveSegments(&*e) else { 9999 }
            blocks := cl.ShapeStoreBlocks(&*e) else { 9999 }
            runs := cl.ShapeFeedbackRuns(&*e) else { 9999 }
            st.live_segs_after_warmup.Store(Trunc[u32](Cast[u64](segs)), atomic.Release)
            st.store_blocks_after_warmup.Store(Trunc[u32](Cast[u64](blocks)), atomic.Release)
            st.fb_runs_after_warmup.Store(Trunc[u32](Cast[u64](runs)), atomic.Release)
        }
        st.completed_reqs.Store(Trunc[u32](Cast[u64](i + 1)), atomic.Release)
    }

    segs_end := cl.ShapeLiveSegments(&*e) else { 9999 }
    blocks_end := cl.ShapeStoreBlocks(&*e) else { 9999 }
    runs_end := cl.ShapeFeedbackRuns(&*e) else { 9999 }
    st.live_segs_after_1000.Store(Trunc[u32](Cast[u64](segs_end)), atomic.Release)
    st.store_blocks_after_1000.Store(Trunc[u32](Cast[u64](blocks_end)), atomic.Release)
    st.fb_runs_after_1000.Store(Trunc[u32](Cast[u64](runs_end)), atomic.Release)

    cl.Close(e)
    st.live_res_after_close.Store(Trunc[u32](Cast[u64](e.LiveReservations())), atomic.Release)
    st.passed.Store(1, atomic.Release)
}

test "O02 warm-cluster 1000-request new T() + Object.create({}) without shape leak" (sys: &System) {
    var st := NewO02LeakDiag(sys.arena)
    try RunWithHeap[&O02LeakDiag](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyO02WarmCluster1000Reqs)

    Assert(st.fail_step.Load(atomic.Acquire) == 0)
    Assert(st.completed_reqs.Load(atomic.Acquire) == 1000)
    Assert(st.passed.Load(atomic.Acquire) == 1)

    // Single-cage unification: 0 before supervisor start, 3 while active (1 Cage = 2 + 1 TrustedSpace), 0 after Close.
    Assert(st.live_res_before_spawn.Load(atomic.Acquire) == 0)
    Assert(st.live_res_active.Load(atomic.Acquire) == 3)
    Assert(st.live_res_after_close.Load(atomic.Acquire) == 0)

    // Zero shape leaks and <= 4 live shape segments after 1,000 requests.
    segs_warm := st.live_segs_after_warmup.Load(atomic.Acquire)
    segs_end := st.live_segs_after_1000.Load(atomic.Acquire)
    blocks_warm := st.store_blocks_after_warmup.Load(atomic.Acquire)
    blocks_end := st.store_blocks_after_1000.Load(atomic.Acquire)
    runs_warm := st.fb_runs_after_warmup.Load(atomic.Acquire)
    runs_end := st.fb_runs_after_1000.Load(atomic.Acquire)

    Assert(segs_end <= 4 && segs_end <= segs_warm)
    Assert(blocks_end == blocks_warm)
    Assert(runs_end == runs_warm)
}

struct O02BridgeHangDiag {
    a: &Arena
    ok: atomic.Atomic[u32]
    fail_step: atomic.Atomic[u32]
}

BridgeBodyNoClose(b: mut AgentBridge, diag: mut O02BridgeHangDiag) {
    st := b.Eval("no_close.js", "var z = 40 + 2; z;")
    if !st.ok {
        diag.fail_step.Store(11, atomic.Release)
    }
    // Intentionally return without calling Finish/Close; RunAgentWith must cleanly signal and wait without hanging.
}

BridgeBodyEarlyCancel(b: mut AgentBridge, diag: mut O02BridgeHangDiag) {
    _ = b.Eval("early.js", "1 + 1")
    // Force close the underlying pipe while worker is waiting in RecvReq; subsequent Transact must return cleanly,
    // and RunAgentWith teardown must exit promptly without hanging.
    b.pipe.SignalClose()
    st := b.Eval("after_close.js", "2 + 2")
    if st.ok {
        diag.fail_step.Store(12, atomic.Release)
    }
}

TerminateLiveAgentHelper(io: Io, reg: &agents.AgentRegistry, c_id: u32, pipe: ?&BridgePipe, stop: &atomic.Atomic[u32]) {
    for stop.Load(atomic.Acquire) == 0 {
        cap_n := reg.Capacity()
        var si: u32 = 0
        for si < cap_n {
            if sl := reg.Slot(si) {
                st := sl.ReadState()
                if st == agents.AgentState.Running || st == agents.AgentState.Idle || st == agents.AgentState.Blocked {
                    sig := sl.ReadSignifier()
                    if sig != 0 {
                        if bp := pipe {
                            bp.SignalClose()
                        }
                        aref := AgentRef(cluster: c_id, slot: si, signifier: sig)
                        _ = aref.TerminateIn(reg)
                        return
                    }
                }
            }
            si = si +% 1
        }
        io.Sleep(time.Millis(2)) else { return }
    }
}

BodyO02BridgeNoHang(e: mut Engine, sc: &Scope, st: &O02BridgeHangDiag into sc) {
    _ = sc
    var cl := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.fail_step.Store(1, atomic.Release)
        return
    }
    defer cl.Close(e)

    // 1. RunAgentWith where body omits explicit Finish and where pipe closes early mid-session.
    var d1 := O02BridgeHangDiag(a: st.a, ok: atomic.Atomic[u32].New(0), fail_step: atomic.Atomic[u32].New(0))
    ex1 := cl.RunAgentWith[O02BridgeHangDiag](&*e, st.a, AgentSpawnOptions.Default(), mut d1, BridgeBodyNoClose) else {
        st.fail_step.Store(2, atomic.Release)
        return
    }
    if d1.fail_step.Load(atomic.Acquire) != 0 || ex1.IsNone() {
        st.fail_step.Store(3, atomic.Release)
        return
    }

    var d2 := O02BridgeHangDiag(a: st.a, ok: atomic.Atomic[u32].New(0), fail_step: atomic.Atomic[u32].New(0))
    ex2 := cl.RunAgentWith[O02BridgeHangDiag](&*e, st.a, AgentSpawnOptions.Default(), mut d2, BridgeBodyEarlyCancel) else {
        st.fail_step.Store(4, atomic.Release)
        return
    }
    if d2.fail_step.Load(atomic.Acquire) != 0 || ex2.IsNone() {
        st.fail_step.Store(5, atomic.Release)
        return
    }

    reg := e.RegistryOf(cl.Id()) else {
        st.fail_step.Store(13, atomic.Release)
        return
    }

    // 2. SpawnEvalFull running an infinite loop terminated externally via TERM must return cleanly without hanging.
    var empty_inc: [0]SpawnEvalInclude = []
    spin_req := SpawnEvalRequest(
        source_name: "spin.js",
        source: "for (;;) {}",
        includes: &empty_inc,
        is_async: false,
        is_module: false,
        capture_output: false,
    )
    var stop1 := atomic.Atomic[u32].New(0)
    var term_out_pass := true
    scope s1 := e.Io().Scope() {
        s1.go TerminateLiveAgentHelper(e.Io(), reg, cl.Id(), none, &stop1)
        out := cl.SpawnEvalFull(&*e, st.a, AgentSpawnOptions.Default(), spin_req) else {
            term_out_pass = false
            SpawnEvalOutcome(pass: false, phase: "", error_type: "", message: "", async_done: false, can_block: true, output: "", harness_failed: false, exit_reason: agents.ExitReason.Terminated)
        }
        term_out_pass = out.pass
        stop1.Store(1, atomic.Release)
    }
    if term_out_pass {
        st.fail_step.Store(14, atomic.Release)
        return
    }

    // 3. SpawnEvalFull whose BridgePipe closes before reply must take the RecvRep error cleanup path (terminate +
    //    wait + reset) without hanging or leaking its bridge slot.
    bp0 := e.BridgePipeAt(cl.Id(), 0)
    var stop2 := atomic.Atomic[u32].New(0)
    var pipe_closed_err := false
    scope s2 := e.Io().Scope() {
        s2.go TerminateLiveAgentHelper(e.Io(), reg, cl.Id(), bp0, &stop2)
        _ = cl.SpawnEvalFull(&*e, st.a, AgentSpawnOptions.Default(), spin_req) else {
            pipe_closed_err = true
            SpawnEvalOutcome(pass: false, phase: "", error_type: "", message: "", async_done: false, can_block: true, output: "", harness_failed: false, exit_reason: agents.ExitReason.Terminated)
        }
        stop2.Store(1, atomic.Release)
    }
    _ = pipe_closed_err

    // 4. Subsequent SpawnEvalFull on the same cluster succeeds cleanly (bridge slot & pipe cleanly reset).
    ok_req := SpawnEvalRequest(
        source_name: "ok_after.js",
        source: "if (2 + 2 !== 4) throw new Error('math');",
        includes: &empty_inc,
        is_async: false,
        is_module: false,
        capture_output: false,
    )
    ok_out := cl.SpawnEvalFull(&*e, st.a, AgentSpawnOptions.Default(), ok_req) else {
        st.fail_step.Store(6, atomic.Release)
        return
    }
    if !ok_out.pass {
        st.fail_step.Store(7, atomic.Release)
        return
    }
    st.ok.Store(1, atomic.Release)
}

test "O02 bridge SpawnEvalFull and RunAgentWith teardown paths never hang" (sys: &System) {
    var st := O02BridgeHangDiag(a: sys.arena, ok: atomic.Atomic[u32].New(0), fail_step: atomic.Atomic[u32].New(0))
    try RunWithHeap[&O02BridgeHangDiag](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyO02BridgeNoHang)
    Assert(st.fail_step.Load(atomic.Acquire) == 0 && st.ok.Load(atomic.Acquire) == 1)
}

test "O02 ChunkWindowAllocator recycles more than 64 chunk windows dynamically" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var cm := try trusted.ClusterBlockMeta.NewDefault(&pool)
    defer cm.Release()

    first: u32 = 2
    var alloc := ChunkWindowAllocator.New(sys.heap, first, cage.TotalUsableChunks)
    defer alloc.Close()

    var acquired: [80]u32 = [0; 80]
    for i in 0..80 {
        ch := alloc.Acquire().Must()
        acquired[i] = ch
        Assert(ch == first +% (Trunc[u32](Cast[u64](i)) *% SpawnChunksPerAgent))
    }
    for i in 0..80 {
        alloc.Release(acquired[i], &cm, true)
    }
    // Re-acquiring 80 windows must reuse ALL 80 recycled windows without advancing past window 79.
    limit := first +% (80 *% SpawnChunksPerAgent)
    for _ in 0..80 {
        ch := alloc.Acquire().Must()
        Assert(ch >= first && ch < limit)
    }
    next_fresh := alloc.Acquire().Must()
    Assert(next_fresh == limit)
}
