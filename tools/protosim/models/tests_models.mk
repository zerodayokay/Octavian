// Why: Tests protocol simulation sweeps, failing-seed replay, and all registered engine concurrency models.
// What: `PlantedCounter` and seven `test` blocks covering planted race detection and every registered protocol.
// How: Verifies a planted lost-update counter is caught and replayed deterministically, then runs all registered GC and agent protocols.

import oct_base.sync
import oct_heap.verify
import std.atomic

// Two tasks add one to a counter. Correct: one read-modify-write, then a read back (so the search has six
// interleavings). Buggy (the planted bug): a read, then a write of the read value plus one, the lost update.
struct PlantedCounter {
    counter: atomic.Atomic[u64]
    pc: [2]u8
    seen: [2]u64
    buggy: bool
}

NewPlanted(buggy: bool): PlantedCounter {
    return PlantedCounter(counter: atomic.Atomic[u64].New(0), pc: [0; 2], seen: [0; 2], buggy: buggy)
}

impl verify.Protocol for PlantedCounter {
    Tasks(&self): u32 {
        return 2
    }

    Reset(mut self) {
        self.counter.Store(0, atomic.Relaxed)
        self.pc = [0; 2]
        self.seen = [0; 2]
    }

    Step(mut self, s: mut verify.SimSync, task: u32): bool {
        t := Cast[int](task)
        if self.pc[t] == 0 {
            self.pc[t] = 1
            if self.buggy {
                self.seen[t] = sync.Load(mut *s, &self.counter, atomic.Acquire)
            } else {
                _ = sync.FetchAdd(mut *s, &self.counter, 1, atomic.AcqRel)
            }
            return false
        }
        if self.buggy {
            sync.Store(mut *s, &self.counter, self.seen[t] +% 1, atomic.Release)
        } else {
            _ = sync.Load(mut *s, &self.counter, atomic.Acquire)
        }
        return true
    }

    Check(&self): u32 {
        return if self.counter.Load(atomic.Relaxed) == 2 { 0 } else { 1 }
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

test "VT18: a planted protocol runs T1's and T2's seed counts and its exhaustive search" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    var p := NewPlanted(false)
    for count in [T1Seeds, T2Seeds] {
        cfg := RunConfig(first: 1, seeds: count, depth: verify.ExhaustiveDepth, replay: false)
        row := try RunProtocol(sys.io, "planted", mut p, &cfg, mut trace)
        Assert(row.Passed() && row.seeds == count && row.outcome.seed == count)
        Assert(row.runs == 6 && row.explored.Passed())
    }
}

test "VT18: a planted bug is found by seed and exhaustively, and its recorded seed replays to the same failure" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var first := List[u8].New(&a)
    var again := List[u8].New(&a)
    var p := NewPlanted(true)
    cfg := RunConfig(first: 1, seeds: T1Seeds, depth: verify.ExhaustiveDepth, replay: false)
    found := try RunProtocol(sys.io, "planted", mut p, &cfg, mut first)
    Assert(!found.Passed() && found.outcome.verdict == verify.Verdict.Failed && found.outcome.code == 1)
    Assert(found.seeds == found.outcome.seed && found.seeds < T1Seeds)
    Assert(found.explored.verdict == verify.Verdict.Failed && found.runs >= 1)
    // The recorded seed, replayed: the same verdict, code, steps and interleaving.
    replay := RunConfig(first: found.outcome.seed, seeds: 0, depth: 0, replay: true)
    back := try RunProtocol(sys.io, "planted", mut p, &replay, mut again)
    Assert(back.seeds == 1 && back.runs == 0 && back.outcome.seed == found.outcome.seed)
    Assert(back.outcome.verdict == found.outcome.verdict && back.outcome.code == found.outcome.code)
    Assert(back.outcome.steps == found.outcome.steps && SameTrace(first.Items(), again.Items()))
    // The search is deterministic: a second search fails at the same run.
    ex := RunConfig(first: 1, seeds: 0, depth: verify.ExhaustiveDepth, replay: false)
    twice := try RunProtocol(sys.io, "planted", mut p, &ex, mut again)
    Assert(twice.runs == found.runs && twice.explored.code == found.explored.code && twice.seeds == 0)
}

test "VT18: every registered protocol passes T1's seeds and its exhaustive search to depth 12" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    cfg := RunConfig(first: 1, seeds: T1Seeds, depth: verify.ExhaustiveDepth, replay: false)
    rows := try RunAll(&a, sys.io, &cfg, "")
    Assert(rows.Len() == Registered.Len())
    for at in 0..rows.Len() {
        row := rows.Items()[at]
        Assert(row.protocol == Registered[at] && row.Passed() && row.seeds == T1Seeds && row.runs > 1)
    }
    only := try RunAll(&a, sys.io, &cfg, Registered[0])
    Assert(only.Len() == 1 && RegisteredIndex(Registered[0]).IsSome() && !RegisteredIndex("no such").IsSome())
    Assert((try RunAll(&a, sys.io, &cfg, "no such")).Len() == 0)
}

test "BR3: the registered drain race finds its planted mark that misses races" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    var race := NewDrainRace(&a, true)
    cfg := RunConfig(first: 1, seeds: T1Seeds, depth: 0, replay: false)
    row := try RunProtocol(sys.io, Registered[0], mut race, &cfg, mut trace)
    Assert(row.outcome.verdict == verify.Verdict.Failed && row.outcome.code == 2)
}

test "PC1-PC4: the registered public protocol passes 10^4 seeds + exhaustive search and catches broken helper Dekker order" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    ok_cfg := RunConfig(first: 1, seeds: T1Seeds, depth: verify.ExhaustiveDepth, replay: false)
    ok_row := try RunL6Protocol(sys.io, L6Registered[0], &ok_cfg, mut trace)
    Assert(ok_row.Passed() && ok_row.seeds == T1Seeds && ok_row.runs > 1)

    var bad_sim := NewPc14Race(true)
    bad_cfg := RunConfig(first: 1, seeds: T1Seeds, depth: 0, replay: false)
    bad_row := try RunProtocol(sys.io, L6Registered[0], mut bad_sim, &bad_cfg, mut trace)
    Assert(!bad_row.Passed() && bad_row.outcome.verdict == verify.Verdict.Failed && bad_row.outcome.code == 1)
}

test "WK7: the registered public weak protocol passes 10^4 seeds + exhaustive search and catches skipped convergence round" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    ok_cfg := RunConfig(first: 1, seeds: T1Seeds, depth: verify.ExhaustiveDepth, replay: false)
    ok_row := try RunL6Protocol(sys.io, L6Registered[1], &ok_cfg, mut trace)
    Assert(ok_row.Passed() && ok_row.seeds == T1Seeds && ok_row.runs > 1)

    var bad_sim := NewWk7Race(true)
    bad_cfg := RunConfig(first: 1, seeds: T1Seeds, depth: 0, replay: false)
    bad_row := try RunProtocol(sys.io, L6Registered[1], mut bad_sim, &bad_cfg, mut trace)
    Assert(!bad_row.Passed() && bad_row.outcome.verdict == verify.Verdict.Failed && bad_row.outcome.code == 3)
}

test "L6-25 O08: all 5 agent concurrency models catch their planted faults under sweep and exhaustive search" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    bad_cfg := RunConfig(first: 1, seeds: T1Seeds, depth: verify.ExhaustiveDepth, replay: false)

    var bad_a14 := NewA14MutexRace(true)
    r_a14 := try RunProtocol(sys.io, "A14 A14b mutex", mut bad_a14, &bad_cfg, mut trace)
    Assert(!r_a14.Passed() && r_a14.outcome.verdict == verify.Verdict.Failed && r_a14.outcome.code == 2)

    var bad_a24 := NewA24UsersRace(true)
    r_a24 := try RunProtocol(sys.io, "A24 users", mut bad_a24, &bad_cfg, mut trace)
    Assert(!r_a24.Passed() && r_a24.outcome.verdict == verify.Verdict.Failed && r_a24.outcome.code == 1)

    var bad_a25 := NewA25ClaimsRace(true)
    r_a25 := try RunProtocol(sys.io, "A25 claims", mut bad_a25, &bad_cfg, mut trace)
    Assert(!r_a25.Passed() && r_a25.outcome.verdict == verify.Verdict.Failed && r_a25.outcome.code == 1)

    var bad_a39 := NewA39WaiterRace(true)
    r_a39 := try RunProtocol(sys.io, "A39 waiter", mut bad_a39, &bad_cfg, mut trace)
    Assert(!r_a39.Passed() && r_a39.outcome.verdict == verify.Verdict.Failed && r_a39.outcome.code == 1)

    var bad_ct := NewCt117PokeRace(true)
    r_ct := try RunProtocol(sys.io, "CT11.7 poke", mut bad_ct, &bad_cfg, mut trace)
    Assert(!r_ct.Passed() && r_ct.outcome.verdict == verify.Verdict.Failed && r_ct.outcome.code == 1)
}

test "shared metadata rejects losing hash stores and early field feedback" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    var hashes := NewHashRace(true)
    var fields_race := NewPublicationRace(true)
    h := try verify.Explore(mut hashes, verify.ExhaustiveDepth, mut trace)
    f := try verify.Explore(mut fields_race, verify.ExhaustiveDepth, mut trace)
    Assert(h.outcome.verdict == verify.Verdict.Failed && f.outcome.verdict == verify.Verdict.Failed)
}
