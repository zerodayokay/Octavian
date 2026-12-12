// Why: Inside.Eval, MicrotaskCheckpoint, Describe, and HV1-lite heap verification need end-to-end API coverage.
// What: tests for Eval completion values, parse vs runtime throw phases, microtask FIFO order, and planted HV1-lite fault detection.
// How: enters a cluster with Probe counters and verifies both normal JS evaluation and planted cell corruption checks.

import oct_exec.runtime
import oct_heap.word
import oct_object.elements
import oct_object.realm
import std.atomic

// What a test body records: checks seen and failed (a body is no test block, so it holds no panic site).
struct Probe {
    seen: atomic.Atomic[u32]
    failed: atomic.Atomic[u32]
    census_blocks: atomic.Atomic[u64]
}

Probe.That(&self, ok: bool) {
    // relaxed; read after octavian.Run returns, which joins every task
    _ = self.seen.FetchAdd(1, atomic.Relaxed)
    if !ok {
        // relaxed; as above
        _ = self.failed.FetchAdd(1, atomic.Relaxed)
    }
}

Probe.AllHeld(&self): bool {
    // relaxed; as above
    return self.failed.Load(atomic.Relaxed) == 0 && self.seen.Load(atomic.Relaxed) > 0
}

// The body to run inside the agent, and the probe it records into.
view struct Case {
    body: InsideBody[&Probe]
    probe: &Probe
    a: &Arena
}

// octavian.Run's body: a cluster, its agent entered with the case's body, then the cluster closed.
EngineBody(e: mut Engine, sc: &Scope, c: &Case into sc) {
    _ = sc
    a := c.a
    var cl := e.NewCluster(a, ClusterOptions.Default()) else {
        c.probe.That(false)
        return
    }
    var p := c.probe
    census := cl.Enter(&*e, a, some(7), mut p, c.body) else {
        c.probe.That(false)
        cl.Close(e)
        return
    }
    // relaxed; read after octavian.Run returns
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

// Runs `body` inside a fresh cluster's agent; true when it recorded checks, every one held, and nothing leaked.
RunInside(sys: &System, body: InsideBody[&Probe]): bool {
    probe := Probe(seen: atomic.Atomic[u32].New(0), failed: atomic.Atomic[u32].New(0), census_blocks: atomic.Atomic[u64].New(99))
    c := Case(body: body, probe: &probe, a: sys.arena)
    Run[&Case](sys.arena, sys.io, Options.Default(), &c, EngineBody) else {
        return false
    }
    // relaxed; octavian.Run joined the body
    return probe.AllHeld() && probe.census_blocks.Load(atomic.Relaxed) == 0
}

// Whether `got` is `want`.
IsPhase(got: ?Phase, want: Phase): bool {
    if ph := got {
        return ph == want
    }
    return false
}

// Enqueues job `n` (a boxed int32 the recording seam reads); false when the queue could not grow.
Enqueue(w: mut Inside, n: int): bool {
    w.EnqueueJob(word.BoxInt32(Trunc[i32](n))) else {
        return false
    }
    return true
}

// Runs a checkpoint; true when it drained the queue.
Drained(w: mut Inside): bool {
    w.MicrotaskCheckpoint() else {
        return false
    }
    return true
}

// The phase of a ScriptThrow, or none for any other outcome.
ThrowPhase(w: mut Inside, src: str): ?Phase {
    _ = w.Eval("t.js", src) else err {
        return match err {
            runtime.ScriptThrow(phase) { some(phase) }
            _ { none }
        }
    }
    return none
}

EvalBody(w: mut Inside, p: mut &Probe) {
    // A script returns its completion value (16.1.6).
    // OCT: uses a constant literal when fallback arithmetic is unavailable.
    v := w.Eval("t.js", "7; 42;") else {
        p.That(false)
        return
    }
    p.That(v == word.BoxInt32(42))
    // An uncaught exception: phase runtime, its value pending and taken once.
    p.That(IsPhase(ThrowPhase(w, "throw 7;"), Phase.Runtime))
    p.That(w.TakeException() == word.BoxInt32(7) && w.TakeException() == word.Undefined)
    // An early error: phase parse, a SyntaxError object pending, and none of the script ran (its throw did not).
    p.That(IsPhase(ThrowPhase(w, "throw 9; let x = ;"), Phase.Parse))
    e := w.TakeException()
    p.That(word.IsObject(e) && e != word.BoxInt32(9))
    // The host reads its type and message ('s error_type and message).
    info := w.Describe(w.a, e) else {
        p.That(false)
        return
    }
    p.That(info.error_type == "SyntaxError" && info.message.Len() > 0)
    plain := w.Describe(w.a, word.BoxInt32(7)) else {
        p.That(false)
        return
    }
    p.That(plain.error_type == "" && plain.message == "7")
    // The shell's line: `Uncaught 7` for a primitive, `Uncaught Name: message` for an error.
    p.That((FormatException(w.a, &plain, "") else { "" }) == "Uncaught 7\n")
    err_x := ExceptionInfo(error_type: "Error", message: "x")
    p.That((FormatException(w.a, &err_x, "") else { "" }) == "Uncaught Error: x\n")
    err_t := ExceptionInfo(error_type: "TypeError", message: "")
    p.That((FormatException(w.a, &err_t, "") else { "" }) == "Uncaught TypeError\n")
    // The agent goes on after both.
    again := w.Eval("t.js", "5;") else {
        p.That(false)
        return
    }
    p.That(again == word.BoxInt32(5))
}

test "Eval: completion value; an uncaught throw has phase runtime, an early error phase parse before any code runs" (sys: &System) {
    Assert(RunInside(sys, EvalBody))
}

// The call seam the checkpoint test installs: job n appends digit n to the number pending on the agent, and job 0
// throws it.
RecordingCall(env: mut runtime.Env, f: word.Value, this: word.Value, args: []word.Value): word.Value {
    _ = this
    _ = args
    c := mut *env.s.agent_cx
    if f == word.BoxInt32(0) {
        return word.Exc
    }
    prev := if c.pending == word.Undefined { 0 } else { word.UnboxInt32(c.pending) }
    c.pending = word.BoxInt32(prev * 10 + word.UnboxInt32(f))
    return word.Undefined
}

CheckpointBody(w: mut Inside, p: mut &Probe) {
    w.env.call = RecordingCall
    for n in [1, 2, 3] {
        p.That(Enqueue(w, n))
    }
    // The jobs ran in the order they were enqueued, and the queue is empty after.
    p.That(Drained(w))
    p.That(w.TakeException() == word.BoxInt32(123) && w.env.jobs.Len() == 0)
    // A job that throws stops the checkpoint with phase runtime; the job after it stays queued and runs next time.
    for n in [4, 0, 5] {
        p.That(Enqueue(w, n))
    }
    var phase: ?Phase = none
    w.MicrotaskCheckpoint() else err {
        phase = match err {
            runtime.ScriptThrow(phase: ph) { some(ph) }
            _ { none }
        }
    }
    p.That(IsPhase(phase, Phase.Runtime) && w.env.jobs.Len() == 1)
    p.That(w.TakeException() == word.BoxInt32(4))
    p.That(Drained(w) && w.TakeException() == word.BoxInt32(5))
}

test "MicrotaskCheckpoint drains the agent's microtask queue in order; a throwing job stops it with phase runtime" (sys: &System) {
    Assert(RunInside(sys, CheckpointBody))
}

VerifyBody(w: mut Inside, p: mut &Probe) {
    _ = w.Eval("t.js", "throw 1;") else {}
    _ = w.TakeException()
    // The agent's heap (the realm's intrinsic objects, an Error object and its message) passes HV1-lite.
    clean := w.VerifyHeap() else {
        p.That(false)
        return
    }
    p.That(clean == 0)
    // A planted bad kind byte on %Object.prototype% fails it through the filled check_object hook (O4).
    o := word.RefIndex(w.env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto))
    var h := runtime.HeapOf(mut *w.env.s)
    p.That(h.SetKind(o, elements.KindTypedLast + 1))
    bad := w.VerifyHeap() else {
        p.That(false)
        return
    }
    p.That(bad > 0)
}

test "HV1-lite runs the object-side checks through the cluster's VerifyHooks and fails on a planted bad cell (L-282)" (sys: &System) {
    Assert(RunInside(sys, VerifyBody))
}
