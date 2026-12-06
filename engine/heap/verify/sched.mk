// Why: concurrent GC and barrier protocols need a deterministic interleaving scheduler supporting both seeded replay and exhaustive depth-bounded search.
// What: `Protocol`, `MaxTasks`, `ExhaustiveDepth`, `MaxExploreDepth`, `DefaultStepLimit`, `Verdict`, `Outcome`, `Rng`, `Run`, `Sweep`, `Exploration`, and `Explore`.
// How: drives `Protocol.Step` one shared-memory operation at a time using a splitmix64 PRNG for seeded runs or DFS backtracking for exhaustive exploration.

import std.math

/// A protocol simulation the scheduler drives (HV3). `Step` must do at most one shared-memory operation through `s`,
/// so that every interleaving point is a step boundary; the scheduler refuses a step that does more (`Coarse`).
export interface Protocol {
    /// The number of tasks, 1 to `MaxTasks`.
    Tasks(&self): u32
    /// Restores the initial state; every run starts with it.
    Reset(mut self)
    /// Runs one step of `task`, which has not finished; returns true when `task` has now finished.
    Step(mut self, s: mut SimSync, task: u32): bool
    /// Checks the final state once every task has finished: 0 when it holds, else a failure code of the protocol's.
    Check(&self): u32
}

/// The most tasks one simulation runs: the finished set is one word.
export const MaxTasks: u32 = 64

/// HV3's exhaustive depth (17 section 10: depth 12, a target).
export const ExhaustiveDepth: u32 = 12

/// The deepest `Explore` accepts.
export const MaxExploreDepth: u32 = 20

/// Steps one run may take before it is a livelock (a task spinning on a word no other task will change).
export const DefaultStepLimit: u32 = 100_000

/// How a run ended.
export enum Verdict {
    /// Every task finished and `Check` returned 0.
    Pass
    /// Every task finished and `Check` returned the outcome's code.
    Failed
    /// The task in the outcome's code did more than one shared-memory operation in one step.
    Coarse
    /// The run reached its step limit.
    Livelock
    /// `Tasks` returned 0 or more than `MaxTasks`.
    BadTasks
}

/// One run's result, or a sweep's first failing run.
export struct Outcome {
    /// How the run ended.
    export verdict: Verdict
    /// `Check`'s code for `Failed`, the task for `Coarse`, else 0.
    export code: u32
    /// The steps the run took.
    export steps: u32
    /// The run's seed (0 for an exhaustive run).
    export seed: u64
}

/// True when the run passed.
export Outcome.Passed(&self): bool {
    return self.verdict == Verdict.Pass
}

/// The seeded generator of the scheduler's choices: splitmix64, so a seed names one sequence on every target.
export struct Rng {
    state: u64
}

/// A generator at `seed`.
export Rng.New(seed: u64): Rng {
    return Rng(state: seed)
}

/// The next 64 random bits.
export Rng.Next(mut self): u64 {
    self.state = self.state +% 0x9E37_79B9_7F4A_7C15
    var z := self.state
    z = (z ^ (z >> 30)) *% 0xBF58_476D_1CE4_E5B9
    z = (z ^ (z >> 27)) *% 0x94D0_49BB_1331_11EB
    return z ^ (z >> 31)
}

/// A number in [0, n), n > 0, by the high half of a 32-by-32 product (bias below 2^-32 n, nothing a schedule notices).
export Rng.Below(mut self, n: u32): u32 {
    return Trunc[u32](((self.Next() >> 32) *% u64(n)) >> 32)
}

// What picks the task at a branching point (two or more runnable tasks): index `pick` in the rotation of the runnable
// tasks that starts after the task that ran last, so index 0 is the fair round-robin choice.
interface Chooser {
    Pick(mut self, point: u32, runnable: u32): u32
}

struct SeededChooser {
    rng: Rng
}

impl Chooser for SeededChooser {
    Pick(mut self, point: u32, runnable: u32): u32 {
        _ = point
        return self.rng.Below(runnable)
    }
}

// The exhaustive search's chooser: the first `forced` points take `idx`, the later ones up to `depth` take 0 and
// record their width, and the points past `depth` take 0 (round robin).
struct ForcedChooser {
    idx: [MaxExploreDepth]u8
    width: [MaxExploreDepth]u8
    forced: u32
    depth: u32
    seen: u32
}

impl Chooser for ForcedChooser {
    Pick(mut self, point: u32, runnable: u32): u32 {
        if point >= self.depth {
            return 0
        }
        i := Cast[int](point)
        if point >= self.forced {
            self.idx[i] = 0
        }
        self.width[i] = Trunc[u8](runnable)
        self.seen = point +% 1
        return u32(self.idx[i])
    }
}

// The `pick`-th runnable task counted from the one after `last`, in task order modulo `n`.
NthRunnable(runnable: u64, n: u32, last: u32, pick: u32): u32 {
    var left := pick
    var t := last
    for {
        t = if t +% 1 >= n { 0 } else { t +% 1 }
        if ((runnable >> u64(t)) & 1) != 0 {
            if left == 0 {
                return t
            }
            left = left -% 1
        }
    }
}

// Drives one run of `p` from its initial state, recording each step's task in `trace`.
Drive[P: Protocol, C: Chooser](p: mut P, ch: mut C, trace: mut List[u8], limit: u32, seed: u64): OutOfMemory!Outcome {
    p.Reset()
    trace.Clear()
    n := p.Tasks()
    if n == 0 || n > MaxTasks {
        return Outcome(verdict: Verdict.BadTasks, code: n, steps: 0, seed: seed)
    }
    all: u64 = if n == MaxTasks { 0xFFFF_FFFF_FFFF_FFFF } else { (u64(1) << u64(n)) -% 1 }
    var done: u64 = 0
    var last := n -% 1
    var s := SimSync.New()
    var steps: u32 = 0
    var point: u32 = 0
    for done != all {
        if steps >= limit {
            return Outcome(verdict: Verdict.Livelock, code: 0, steps: steps, seed: seed)
        }
        runnable := all & (done ^ 0xFFFF_FFFF_FFFF_FFFF)
        count := Trunc[u32](Cast[u64](math.OnesCount64(runnable)))
        var pick: u32 = 0
        if count > 1 {
            pick = ch.Pick(point, count)
            point = point +% 1
        }
        t := NthRunnable(runnable, n, last, pick)
        s.BeginStep()
        finished := p.Step(mut s, t)
        try trace.Push(Trunc[u8](t))
        steps = steps +% 1
        if s.StepOps() > 1 {
            return Outcome(verdict: Verdict.Coarse, code: t, steps: steps, seed: seed)
        }
        if finished {
            done = done | (u64(1) << u64(t))
        }
        last = t
    }
    code := p.Check()
    verdict := if code == 0 { Verdict.Pass } else { Verdict.Failed }
    return Outcome(verdict: verdict, code: code, steps: steps, seed: seed)
}

/// Runs `p` once under `seed`, recording each step's task in `trace` (HV3). The same seed gives the same trace and the
/// same outcome, which is how a failing seed is replayed.
export Run[P: Protocol](p: mut P, seed: u64, trace: mut List[u8]): OutOfMemory!Outcome {
    var ch := SeededChooser(rng: Rng.New(seed))
    return try Drive(mut *p, mut ch, mut *trace, DefaultStepLimit, seed)
}

/// Runs `p` under seeds `first` to `first + count - 1` and returns the first run that does not pass, or the last run
/// (VT18: 10^4 seeds in T1). `trace` holds the returned run's steps.
export Sweep[P: Protocol](p: mut P, first: u64, count: u64, trace: mut List[u8]): OutOfMemory!Outcome {
    var last := Outcome(verdict: Verdict.Pass, code: 0, steps: 0, seed: first)
    var i: u64 = 0
    for i < count {
        last = try Run(mut *p, first +% i, mut *trace)
        if !last.Passed() {
            return last
        }
        i = i +% 1
    }
    return last
}

/// An exhaustive search's result.
export struct Exploration {
    /// The first run that did not pass, or the last run.
    export outcome: Outcome
    /// The runs made.
    export runs: u64
}

/// HV3's exhaustive mode: runs `p` once for every sequence of choices at its first `depth` branching points (at most
/// `MaxExploreDepth`), round robin after them, and stops at the first run that does not pass. `trace` holds the
/// returned run's steps. The search is deterministic, so rerunning it replays its failure.
export Explore[P: Protocol](p: mut P, depth: u32, trace: mut List[u8]): OutOfMemory!Exploration {
    d := if depth > MaxExploreDepth { MaxExploreDepth } else { depth }
    var ch := ForcedChooser(idx: [0; MaxExploreDepth], width: [0; MaxExploreDepth], forced: 0, depth: d, seen: 0)
    var runs: u64 = 0
    for {
        ch.seen = 0
        outcome := try Drive(mut *p, mut ch, mut *trace, DefaultStepLimit, 0)
        runs = runs +% 1
        if !outcome.Passed() {
            return Exploration(outcome: outcome, runs: runs)
        }
        // The next sequence: the deepest point with an untried choice takes it, and every later point restarts at 0.
        var k := ch.seen
        for k > 0 && u32(ch.idx[Cast[int](k -% 1)]) +% 1 >= u32(ch.width[Cast[int](k -% 1)]) {
            k = k -% 1
        }
        if k == 0 {
            return Exploration(outcome: outcome, runs: runs)
        }
        at := Cast[int](k -% 1)
        ch.idx[at] = ch.idx[at] +% 1
        ch.forced = k
    }
}
