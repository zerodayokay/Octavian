// Why: validates the protocol scheduler itself against known-racy, known-safe, and coarse multi-op test protocols.
// What: tests for `sched.Run`, `sched.Sweep`, `sched.Explore`, seed replay determinism, `Coarse` step rejection, and `Rng.Below`.
// How: runs two-task `LostUpdate`, `AtomicAdd`, and `CoarseStep` state machines through `SimSync`.

import oct_base.sync
import std.atomic

// Each task reads the counter in one step and writes the read value plus one in the next: two tasks can both read 0,
// the planted lost update. Check fails with 1 when the counter is not 2.
struct LostUpdate {
    counter: atomic.Atomic[u64]
    pc: [2]u8
    seen: [2]u64
}

NewLostUpdate(): LostUpdate {
    return LostUpdate(counter: atomic.Atomic[u64].New(0), pc: [0; 2], seen: [0; 2])
}

impl Protocol for LostUpdate {
    Tasks(&self): u32 {
        return 2
    }

    Reset(mut self) {
        self.counter.Store(0, atomic.Relaxed)
        self.pc = [0; 2]
        self.seen = [0; 2]
    }

    Step(mut self, s: mut SimSync, task: u32): bool {
        t := Cast[int](task)
        if self.pc[t] == 0 {
            self.seen[t] = sync.Load(mut *s, &self.counter, atomic.Acquire)
            self.pc[t] = 1
            return false
        }
        sync.Store(mut *s, &self.counter, self.seen[t] +% 1, atomic.Release)
        return true
    }

    Check(&self): u32 {
        return if self.counter.Load(atomic.Relaxed) == 2 { 0 } else { 1 }
    }
}

// The fix: each task adds with one read-modify-write, then reads the counter back (two steps, so the search has six
// interleavings of two tasks).
struct AtomicAdd {
    counter: atomic.Atomic[u64]
    pc: [2]u8
}

impl Protocol for AtomicAdd {
    Tasks(&self): u32 {
        return 2
    }

    Reset(mut self) {
        self.counter.Store(0, atomic.Relaxed)
        self.pc = [0; 2]
    }

    Step(mut self, s: mut SimSync, task: u32): bool {
        t := Cast[int](task)
        if self.pc[t] == 0 {
            _ = sync.FetchAdd(mut *s, &self.counter, 1, atomic.AcqRel)
            self.pc[t] = 1
            return false
        }
        _ = sync.Load(mut *s, &self.counter, atomic.Acquire)
        return true
    }

    Check(&self): u32 {
        return if self.counter.Load(atomic.Relaxed) == 2 { 0 } else { 1 }
    }
}

// A step that reads and writes in one step hides the interleaving between them: the scheduler refuses it.
struct CoarseStep {
    counter: atomic.Atomic[u64]
}

impl Protocol for CoarseStep {
    Tasks(&self): u32 {
        return 1
    }

    Reset(mut self) {
        self.counter.Store(0, atomic.Relaxed)
    }

    Step(mut self, s: mut SimSync, task: u32): bool {
        _ = task
        v := sync.Load(mut *s, &self.counter, atomic.Acquire)
        sync.Store(mut *s, &self.counter, v +% 1, atomic.Release)
        return true
    }

    Check(&self): u32 {
        return 0
    }
}

SameTrace(a: []u8, b: []u8): bool {
    if a.Len() != b.Len() {
        return false
    }
    for i in 0..a.Len() {
        if a[i] != b[i] {
            return false
        }
    }
    return true
}

test "HV3: the scheduler finds a planted lost update, by seed and exhaustively" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    var p := NewLostUpdate()
    found := try Sweep(mut p, 1, 10_000, mut trace)
    Assert(found.verdict == Verdict.Failed && found.code == 1 && trace.Len() == 4)
    ex := try Explore(mut p, ExhaustiveDepth, mut trace)
    Assert(ex.outcome.verdict == Verdict.Failed && ex.outcome.code == 1)
}

test "HV3: a failing seed replays to the same interleaving and the same failure" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var first := List[u8].New(&a)
    var again := List[u8].New(&a)
    var p := NewLostUpdate()
    failing := try Sweep(mut p, 1, 10_000, mut first)
    Assert(!failing.Passed())
    replay := try Run(mut p, failing.seed, mut again)
    Assert(replay.verdict == failing.verdict && replay.code == failing.code && replay.steps == failing.steps)
    Assert(SameTrace(first.Items(), again.Items()))
    // Seeds differ in what they choose: some seed of the first hundred passes, so the failure is the seed's, not the
    // protocol's under every schedule.
    var other := List[u8].New(&a)
    var passing := false
    for seed in 0..100 {
        if (try Run(mut p, Cast[u64](seed), mut other)).Passed() {
            passing = true
        }
    }
    Assert(passing)
}

test "HV3: the atomic fix passes 10^4 seeds and every interleaving, six of them" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    var p := AtomicAdd(counter: atomic.Atomic[u64].New(0), pc: [0; 2])
    swept := try Sweep(mut p, 1, 10_000, mut trace)
    Assert(swept.Passed())
    ex := try Explore(mut p, ExhaustiveDepth, mut trace)
    Assert(ex.outcome.Passed() && ex.runs == 6)
}

test "HV3: a step with two shared-memory operations is refused" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    var p := CoarseStep(counter: atomic.Atomic[u64].New(0))
    out := try Run(mut p, 7, mut trace)
    Assert(out.verdict == Verdict.Coarse && out.code == 0)
}

test "HV3: the scheduler's generator is splitmix64 and Below stays in range" {
    var r := Rng.New(0)
    // splitmix64's first output at seed 0 (the reference implementation's published value).
    Assert(r.Next() == 0xE220_A839_7B1D_CDAF)
    for n in 1..50 {
        Assert(r.Below(Trunc[u32](Cast[u64](n))) < Trunc[u32](Cast[u64](n)))
    }
}
