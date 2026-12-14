// Why: Concurrent host tasks using `Engine.EnterIsolated` must keep realms,
// cluster slots, watchdog deadlines, and VM reservations strictly isolated.
// What: Regression tests for concurrent `EnterIsolated` under `Run` and
// `RunWithHeap`, watchdog timeout cleanup, and invalid-option error cleanup.
// How: Synchronizes concurrent callbacks at an atomic barrier, exercises a
// hard watchdog deadline and invalid cluster options, and checks reservation counts.

import oct_exec.agents
import oct_heap.word
import std.atomic
import std.time

const IsolatedJobLimitMs: u32 = 5_000
const IsolatedTimeoutLimitMs: u32 = 80
const IsolatedBarrierMs: i64 = 3_000

struct IsolatedCounter {
    entered: atomic.Atomic[u32]
    passed: atomic.Atomic[u32]
}

view struct IsolatedJob {
    io: Io
    count: &IsolatedCounter
    ok: bool
}

IsolatedInside(w: mut Inside, job: mut IsolatedJob) {
    _ = w.Eval("init.js", "if ('occupied' in globalThis) throw Error('shared global'); globalThis.occupied = true;") else { return }
    // acq_rel; pairs with the Acquire load below so both tasks observe each other's arrival
    _ = job.count.entered.FetchAdd(1, atomic.AcqRel)
    job.count.entered.Wake(true)
    scope wait := job.io.Scope() {
        wait.CancelAfter(time.Millis(IsolatedBarrierMs))
        // acquire; pairs with the AcqRel FetchAdd above
        for job.count.entered.Load(atomic.Acquire) < 2 {
            job.count.entered.Wait(job.io, 1) else { return }
        }
    }
    _ = w.Eval("verify.js", "if (globalThis.occupied !== true) throw Error('lost global')") else { return }
    job.ok = true
}

IsolatedTask(e: &Engine, heap: &agents.ProcessHeap, count: &IsolatedCounter) {
    var a := Arena.New(heap) else { return }
    defer a.Free()
    var job := IsolatedJob(io: e.Io(), count: count, ok: false)
    _ = e.EnterIsolated(&a, ClusterOptions.Default(), none, NoEnterHooks, IsolatedJobLimitMs, mut job, IsolatedInside) else { return }
    if job.ok {
        // relaxed: the parent reads `passed` only after joining the task scope
        _ = count.passed.FetchAdd(1, atomic.Relaxed)
    }
}

view struct IsolatedRunState {
    heap: &agents.ProcessHeap
    ok: &atomic.Atomic[u32]
}

RunIsolatedJobs(e: mut Engine, sc: &Scope, st: IsolatedRunState) {
    _ = sc
    var all_ok := true
    for _ in 0..2 {
        count := IsolatedCounter(entered: atomic.Atomic[u32].New(0), passed: atomic.Atomic[u32].New(0))
        scope pair := e.Io().Scope() {
            pair.go IsolatedTask(&*e, st.heap, &count)
            pair.go IsolatedTask(&*e, st.heap, &count)
        }
        // relaxed: all child tasks joined before this load
        if count.passed.Load(atomic.Relaxed) != 2 || e.LiveReservations() != 0 {
            all_ok = false
        }
    }
    if all_ok {
        // release; pairs with Acquire load in the test after Run returns
        st.ok.Store(1, atomic.Release)
    }
}

SpinLoopInside(w: mut Inside, terminated: mut bool) {
    _ = w.Eval("spin.js", "for (;;) {}") else err {
        if FailureOf(err) == Failure.Terminated {
            *terminated = true
        }
        return
    }
}

QuickEvalInside(w: mut Inside, ok: mut bool) {
    val := w.Eval("ok.js", "40 + 2") else { return }
    *ok = val == word.BoxInt32(42)
}

RunIsolatedTimeoutAndErrors(e: mut Engine, sc: &Scope, st: IsolatedRunState) {
    _ = sc
    var a := Arena.New(st.heap) else { return }
    defer a.Free()

    // 1. Misaligned trusted_space_size must fail before entering JS and leak 0 reservations.
    var bad_opts := ClusterOptions.Default()
    bad_opts.trusted_space_size = 123
    var bad_ok := false
    var bad_failed := false
    _ = e.EnterIsolated(&a, bad_opts, none, NoEnterHooks, IsolatedJobLimitMs, mut bad_ok, QuickEvalInside) else {
        bad_failed = true
    }
    if !bad_failed || bad_ok || e.LiveReservations() != 0 {
        return
    }

    // 2. A spinning script must be stopped by the watchdog timeout and leave 0 live reservations.
    var terminated := false
    _ = e.EnterIsolated(&a, ClusterOptions.Default(), none, NoEnterHooks, IsolatedTimeoutLimitMs, mut terminated, SpinLoopInside) else {}
    if !terminated || e.LiveReservations() != 0 {
        return
    }

    // 3. A subsequent isolated call on the same engine must succeed cleanly.
    var follow_ok := false
    _ = e.EnterIsolated(&a, ClusterOptions.Default(), none, NoEnterHooks, IsolatedJobLimitMs, mut follow_ok, QuickEvalInside) else { return }
    if follow_ok && e.LiveReservations() == 0 {
        // release; pairs with Acquire load in the test after Run returns
        st.ok.Store(1, atomic.Release)
    }
}

test "EnterIsolated runs two host jobs concurrently and frees both realms before reuse" (sys: &System) {
    ok := atomic.Atomic[u32].New(0)
    try Run[IsolatedRunState](sys.arena, sys.io, Options.Default(), IsolatedRunState(heap: sys.heap, ok: &ok), RunIsolatedJobs)
    // acquire; pairs with Release store in RunIsolatedJobs
    Assert(ok.Load(atomic.Acquire) == 1)
}

test "EnterIsolated runs concurrently under RunWithHeap and frees reservations" (sys: &System) {
    ok := atomic.Atomic[u32].New(0)
    try RunWithHeap[IsolatedRunState](sys.arena, sys.heap, sys.io, Options.Default(), IsolatedRunState(heap: sys.heap, ok: &ok), RunIsolatedJobs)
    // acquire; pairs with Release store in RunIsolatedJobs
    Assert(ok.Load(atomic.Acquire) == 1)
}

test "EnterIsolated enforces watchdog timeout and cleans up failed cluster setup" (sys: &System) {
    ok := atomic.Atomic[u32].New(0)
    try Run[IsolatedRunState](sys.arena, sys.io, Options.Default(), IsolatedRunState(heap: sys.heap, ok: &ok), RunIsolatedTimeoutAndErrors)
    // acquire; pairs with Release store in RunIsolatedTimeoutAndErrors
    Assert(ok.Load(atomic.Acquire) == 1)
}
