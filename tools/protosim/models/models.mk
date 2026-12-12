// Why: Registry and runner wrapper for all protocol simulations driven through `oct_heap.verify`.
// What: `T1Seeds`, `T2Seeds`, `RunConfig`, `SimRow`, `VerdictWord`, `RunProtocol`, `Registered`, `L6Registered`, `RegisteredIndex`, `RunL6Protocol`, `RunOne`, and `RunAll`.
// How: Executes exhaustive depth-bounded exploration followed by deterministic PRNG seed sweeps for each registered protocol.

import oct_heap.verify
import std.time

/// Quick-tier seed count per protocol.
export const T1Seeds: u64 = 10_000

/// Full-tier seed count per protocol.
export const T2Seeds: u64 = 1_000_000

/// What one invocation runs for each protocol it selects.
export struct RunConfig {
    /// The first seed of the sweep.
    export first: u64
    /// Seeds to sweep; 0 skips the sweep.
    export seeds: u64
    /// Exhaustive search depth (`verify.ExhaustiveDepth`); 0 skips exhaustive search.
    export depth: u32
    /// Replays `first` once instead of sweeping and searching.
    export replay: bool
}

/// One protocol's result.
export struct SimRow {
    /// The protocol, as `DueProtocols` and tools/models/models.txt name it.
    export protocol: str
    /// The sweep's (or the replay's) first run that did not pass, or its last run.
    export outcome: verify.Outcome
    /// Seeds run, up to and including a failing one.
    export seeds: u64
    /// The sweep's wall time in nanoseconds.
    export nanos: i64
    /// The exhaustive search's first run that did not pass, or its last run.
    export explored: verify.Outcome
    /// The exhaustive search's runs; 0 when it did not run.
    export runs: u64
}

/// True when the sweep and the exhaustive search passed (a skipped part passes).
export SimRow.Passed(&self): bool {
    return self.outcome.Passed() && self.explored.Passed()
}

/// Seeds per second of the sweep, or 0 when it took no measurable time.
export SimRow.SeedsPerSecond(&self): u64 {
    if self.nanos <= 0 {
        return 0
    }
    return self.seeds *% 1_000_000_000 / Cast[u64](self.nanos)
}

/// A verdict's word in the output.
export VerdictWord(v: verify.Verdict): str {
    return match v {
        .Pass { "pass" }
        .Failed { "fail" }
        .Coarse { "coarse" }
        .Livelock { "livelock" }
        .BadTasks { "bad-tasks" }
    }
}

const Skipped: verify.Outcome = verify.Outcome(verdict: verify.Verdict.Pass, code: 0, steps: 0, seed: 0)

/// Runs `p` under `cfg`: exhaustive search first, then the seed sweep, leaving `trace` holding the
/// sweep's returned run, which a replay of its seed reproduces; or, under `cfg.replay`, the one run of seed
/// `cfg.first`. The scheduler reuses `trace` and the protocol's own buffers, so a run allocates nothing once `trace`
/// has grown to the longest run.
export RunProtocol[P: verify.Protocol](io: Io, name: str, p: mut P, cfg: &RunConfig, trace: mut List[u8]): OutOfMemory!SimRow from name {
    if cfg.replay {
        start := time.Now(io)
        once := try verify.Run(mut *p, cfg.first, mut *trace)
        took := time.Now(io).Since(start).Nanos()
        return SimRow(protocol: name, outcome: once, seeds: 1, nanos: took, explored: Skipped, runs: 0)
    }
    var explored := Skipped
    var runs: u64 = 0
    if cfg.depth > 0 {
        ex := try verify.Explore(mut *p, cfg.depth, mut *trace)
        explored = ex.outcome
        runs = ex.runs
    }
    var outcome := Skipped
    var seeds: u64 = 0
    var took: i64 = 0
    if cfg.seeds > 0 {
        start := time.Now(io)
        outcome = try verify.Sweep(mut *p, cfg.first, cfg.seeds, mut *trace)
        took = time.Now(io).Since(start).Nanos()
        // Sweep returns the first failing run or the last one: its seed bounds the seeds run.
        seeds = (outcome.seed -% cfg.first) +% 1
    }
    return SimRow(protocol: name, outcome: outcome, seeds: seeds, nanos: took, explored: explored, runs: runs)
}

/// The registered protocol simulations, by the protocol names of `DueProtocols` and tools/models/models.txt. The
/// registration point: a new protocol adds its name here and its arm in `RunRegistered`.
export const Registered: [12]str = [
    "BR1 BR3 buffers",
    "PC1 to PC4",
    "WK7 public weak",
    "A14 A14b mutex",
    "A24 users",
    "A25 claims",
    "A39 waiter",
    "CT11.7 poke",
    "OS2 phases",
    "NU5 claim",
    "O5 hash CAS",
    "T13 S17 order",
]

/// Public-collector protocols implemented over `oct_base.sync` (also included in `Registered`).
export const L6Registered: [2]str = ["PC1 to PC4", "WK7 public weak"]

/// The index in `Registered` of `name`, or none.
export RegisteredIndex(name: str): ?int {
    for at in 0..Registered.Len() {
        if Registered[at] == name {
            return some(at)
        }
    }
    return none
}

// Builds registered protocol `at` in `a` and runs it under `cfg`.
RunRegistered(a: &Arena, io: Io, at: int, cfg: &RunConfig, trace: mut List[u8]): OutOfMemory!SimRow from a {
    if at == 0 {
        var race := NewDrainRace(a, false)
        return try RunProtocol(io, Registered[at], mut race, cfg, mut *trace)
    }
    if at == 1 {
        var race := NewPc14Race(false)
        return try RunProtocol(io, Registered[at], mut race, cfg, mut *trace)
    }
    if at == 2 {
        var race := NewWk7Race(false)
        return try RunProtocol(io, Registered[at], mut race, cfg, mut *trace)
    }
    if at == 3 {
        var race := NewA14MutexRace(false)
        return try RunProtocol(io, Registered[at], mut race, cfg, mut *trace)
    }
    if at == 4 {
        var race := NewA24UsersRace(false)
        return try RunProtocol(io, Registered[at], mut race, cfg, mut *trace)
    }
    if at == 5 {
        var race := NewA25ClaimsRace(false)
        return try RunProtocol(io, Registered[at], mut race, cfg, mut *trace)
    }
    if at == 6 {
        var race := NewA39WaiterRace(false)
        return try RunProtocol(io, Registered[at], mut race, cfg, mut *trace)
    }
    if at == 7 {
        var race := NewCt117PokeRace(false)
        return try RunProtocol(io, Registered[at], mut race, cfg, mut *trace)
    }
    if at == 8 {
        var race := verify.NewPhaseRace(false)
        return try RunProtocol(io, Registered[at], mut race, cfg, mut *trace)
    }
    if at == 9 {
        var race := verify.NewScavengeRace(0, false)
        return try RunProtocol(io, Registered[at], mut race, cfg, mut *trace)
    }
    if at == 10 {
        var race := NewHashRace(false)
        return try RunProtocol(io, Registered[at], mut race, cfg, mut *trace)
    }
    if at == 11 {
        var race := NewPublicationRace(false)
        return try RunProtocol(io, Registered[at], mut race, cfg, mut *trace)
    }
    // A name with no arm fails as a protocol with no tasks would, so a forgotten arm fails the run, never passes it.
    unarmed := verify.Outcome(verdict: verify.Verdict.BadTasks, code: 0, steps: 0, seed: cfg.first)
    return SimRow(protocol: Registered[at], outcome: unarmed, seeds: 0, nanos: 0, explored: unarmed, runs: 0)
}

/// Runs public-collector protocol simulation `name` ("PC1 to PC4" or "WK7 public weak") under `cfg`.
export RunL6Protocol(io: Io, name: str, cfg: &RunConfig, trace: mut List[u8]): OutOfMemory!SimRow from name {
    if name == L6Registered[0] {
        var race := NewPc14Race(false)
        return try RunProtocol(io, L6Registered[0], mut race, cfg, mut *trace)
    }
    if name == L6Registered[1] {
        var race := NewWk7Race(false)
        return try RunProtocol(io, L6Registered[1], mut race, cfg, mut *trace)
    }
    unknown := verify.Outcome(verdict: verify.Verdict.BadTasks, code: 0, steps: 0, seed: cfg.first)
    return SimRow(protocol: name, outcome: unknown, seeds: 0, nanos: 0, explored: unknown, runs: 0)
}

/// Runs the registered protocol `name` under `cfg` into `trace` (a replay prints it); a name not registered gives a
/// failing row, as a forgotten arm does.
export RunOne(a: &Arena, io: Io, name: str, cfg: &RunConfig, trace: mut List[u8]): OutOfMemory!SimRow from a, name {
    at := RegisteredIndex(name) else {
        unknown := verify.Outcome(verdict: verify.Verdict.BadTasks, code: 0, steps: 0, seed: cfg.first)
        return SimRow(protocol: name, outcome: unknown, seeds: 0, nanos: 0, explored: unknown, runs: 0)
    }
    return try RunRegistered(a, io, at, cfg, mut *trace)
}

/// Runs every registered protocol, or only `only` when it is not empty, under `cfg`; one row per protocol run, in
/// registration order. One trace serves every run.
export RunAll(a: &Arena, io: Io, cfg: &RunConfig, only: str): OutOfMemory!List[SimRow] from a {
    var rows := List[SimRow].New(a)
    var trace := List[u8].New(a)
    for at in 0..Registered.Len() {
        if only.Len() == 0 || Registered[at] == only {
            try rows.Push(try RunRegistered(a, io, at, cfg, mut trace))
        }
    }
    return rows
}
