// Why: AgentSlot users counts, AgentGate pokes, and slot reclamation must remain ABA-free and era-isolated under multi-carrier contention.
// What: EraBit, GateStress, StressPoker, StressReclaimer, StressSpawner, RunStress, CheckSpawns, and two multi-carrier stress tests.
// How: cycles one slot across 10,000 spawns/reclaims with competing pokers and reclaimers, and verifies unique 64-bit generations across 16-bit wrap.

import oct_base.sync
import oct_heap.trusted
import std.atomic
import stdrt = std.runtime

// Cross-thread users count and slot reclamation under real threads: one registry slot is spawned, ended, and
// reclaimed thousands of times while pokers, each on a carrier of its own, poke it with signifiers they read before a
// delay, so many act on an occupant that has ended or on the slot's next one, and two reclaimers race each other and
// the next spawn. An occupant's pokes raise only its own era's bit, so a poke that reached another occupant's page
// shows in the bits `Free` takes, and one accepted after `Free`'s last exchange shows as a missing bit. The windows
// inside `TryAcquireUser` (between its load and its CAS, and before its re-check) are covered by gate model tests.

const StressEras: u64 = 10_000
const StressPokers: int = 3
const StressActors: int = 5

// The bit era `era`'s pokes raise (bits 1 to 8; TERM, bit 0, is left alone).
EraBit(era: u64): u32 {
    return Cast[u32](2) << Trunc[u32](era % 8)
}

struct GateStress {
    // 1 once the spawner is done (its release store).
    stop: atomic.Atomic[u32]
    // The pokers and reclaimers running.
    started: atomic.Atomic[u32]
    // Successful reclaims, summed at the end.
    reclaims: atomic.Atomic[u64]
}

// A poker: reads the slot's signifier, waits up to about 128 pauses, then pokes the era's bit through the gate, or,
// one time in four, holds a count over a little work as an inbox push does. `hits[era]` is set when a poke of era
// `era` was accepted.
StressPoker(slot: &trusted.AgentGate, hits: []atomic.Atomic[u32], st: &GateStress, seed: u64) {
    var s := sync.EngineSync.New()
    var rng := seed
    // release; pairs with the spawner's acquire load
    _ = st.started.FetchAdd(1, atomic.Release)
    // acquire; pairs with the spawner's release store
    for st.stop.Load(atomic.Acquire) == 0 {
        sig := slot.Signifier()
        if sig == 0 {
            atomic.Pause()
            continue
        }
        rng = rng *% 6_364_136_223_846_793_005 +% 1_442_695_040_888_963_407
        for _ in 0..Cast[int](rng >> 57) {
            atomic.Pause()
        }
        era := SignifierGen(sig)
        if (rng & 3) == 0 {
            if count := slot.TryAcquireUser(sig) {
                for _ in 0..8 {
                    atomic.Pause()
                }
                count.Release()
            }
        } else if slot.Poke(mut s, sig, EraBit(era)) {
            // relaxed; read after the scopes join
            hits[Cast[int](era)].Store(1, atomic.Relaxed)
        }
    }
}

// A reclaimer, as the watchdog's with no wait between scans.
StressReclaimer(slot: &AgentSlot, st: &GateStress) {
    var n: u64 = 0
    // release; pairs with the spawner's acquire load
    _ = st.started.FetchAdd(1, atomic.Release)
    // acquire; pairs with the spawner's release store
    for st.stop.Load(atomic.Acquire) == 0 {
        if slot.ReclaimFree() {
            n += 1
        }
        atomic.Pause()
    }
    // relaxed; read after the scopes join
    _ = st.reclaims.FetchAdd(n, atomic.Relaxed)
}

// The spawner: `StressEras` occupants of the one slot, each checked at its end; `lefts[era]` is what its Free took.
// Returns the number of checks that failed.
StressSpawner(reg: &AgentRegistry, slot: &AgentSlot, lefts: mut []u32, st: &GateStress): u64 {
    // acquire; pairs with each actor's release
    for st.started.Load(atomic.Acquire) < Cast[u32](StressActors) {
        atomic.Pause()
    }
    var spawned: u64 = 0
    var bad: u64 = 0
    for spawned < StressEras {
        claim := reg.SpawnSlot(true, false) else {
            // Reaped and not yet reclaimed.
            atomic.Pause()
            continue
        }
        id := reg.IdOf(&claim)
        era := SignifierGen(id.signifier)
        var b := trusted.AgentBlock.New(claim)
        for _ in 0..Cast[int](era % 64) {
            atomic.Pause()
        }
        // R2: no reclaim, late or racing, has zeroed this occupant's signifier.
        if slot.ReadSignifier() != id.signifier || !slot.TransitionToTerminating() {
            bad += 1
        }
        left := b.Free()
        // Only this era's pokes reached this page.
        if (left & ~EraBit(era)) != 0 {
            bad += 1
        }
        lefts[Cast[int](era)] = left
        if !slot.MarkDead() || !slot.MarkReaped() {
            // Never reaped, so never reclaimed: no later spawn could take the slot.
            bad += 1
            break
        }
        spawned += 1
    }
    // The reclaimers return the last occupant's slot too.
    for bad == 0 && slot.ReadState() != AgentState.Free {
        atomic.Pause()
    }
    // release; pairs with the actors' acquire loads
    st.stop.Store(1, atomic.Release)
    return bad
}

// Starts actor `n` (pokers first, then reclaimers) on a carrier of its own, then the next; the last runs the spawner.
// Returns the spawner's failed checks.
RunStress(
    io: Io,
    n: int,
    reg: &AgentRegistry,
    slot: &AgentSlot,
    hits: []atomic.Atomic[u32],
    lefts: mut []u32,
    st: &GateStress,
): u64 {
    if n == StressActors {
        return StressSpawner(reg, slot, lefts, st)
    }
    var bad: u64 = 0
    d := stdrt.Dedicated(io)
    scope sc := d.Scope() {
        if n < StressPokers {
            sc.go StressPoker(slot.Gate(), hits, st, 0x9E37_79B9 *% Cast[u64](n + 1))
        } else {
            sc.go StressReclaimer(slot, st)
        }
        bad = RunStress(io, n + 1, reg, slot, hits, lefts, st)
    }
    return bad
}

test "agents gate stress: stale and live pokes over 10^4 spawns, ends and racing reclaims of one slot (A24; C1u round 2)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    reg := try AgentRegistry.New(&a, 1, 1)
    defer reg.Close()
    slot := reg.Slot(0).Must()
    n := Cast[int](StressEras) + 2
    var hits := List[atomic.Atomic[u32]].New(&a)
    for _ in 0..n {
        try hits.Push(atomic.Atomic[u32].New(0))
    }
    var lefts := try a.Slice[u32](n)
    st := GateStress(
        stop: atomic.Atomic[u32].New(0),
        started: atomic.Atomic[u32].New(0),
        reclaims: atomic.Atomic[u64].New(0),
    )
    Assert(RunStress(sys.io, 0, &reg, slot, hits.Items(), lefts, &st) == 0)
    // Every occupant was reclaimed exactly once.
    // relaxed; the actors have joined
    Assert(st.reclaims.Load(atomic.Relaxed) == StressEras)
    var accepted: u64 = 0
    for era in 1..n - 1 {
        // relaxed; the pokers have joined
        if hits.Items()[era].Load(atomic.Relaxed) != 0 {
            // An accepted poke landed on its own occupant's page.
            Assert((lefts[era] & EraBit(Cast[u64](era))) != 0)
            accepted += 1
        }
    }
    Assert(accepted > 0)
    // No count was left behind or taken past zero: the next occupant's count opens, and its Free drains.
    claim := reg.SpawnSlot(true, false).Must()
    id := reg.IdOf(&claim)
    var b := trusted.AgentBlock.New(claim)
    slot.TryAcquireUser(id.signifier).Must().Release()
    Assert(b.Free() == 0)
}

const SpawnsPerWorker: int = 1_000

struct SpawnChecks {
    ready: atomic.Atomic[u32]
    next: atomic.Atomic[u64]
    failed: atomic.Atomic[u32]
}

// Both spawners acquire the same slot, record the generation, and return the slot before trying again.
CheckSpawns(slot: &AgentSlot, next_gen: &atomic.Atomic[u64], checks: &SpawnChecks) {
    // release/acquire; both spawners start together
    _ = checks.ready.FetchAdd(1, atomic.Release)
    for checks.ready.Load(atomic.Acquire) != 2 {
        atomic.Pause()
    }
    for _ in 0..SpawnsPerWorker {
        // acquire; stops waiting if the other spawner could not return the slot
        for checks.failed.Load(atomic.Acquire) == 0 {
            claim := slot.AcquireRegistered(0, next_gen, false, false) else {
                atomic.Pause()
                continue
            }
            generation := SignifierGen(claim.Signifier())
            // relaxed; the claimed slot serializes generation checks
            expected := checks.next.FetchAdd(1, atomic.Relaxed)
            packed := slot.state.Load(atomic.Relaxed) >> SlotGenShift
            terminating := slot.TransitionToTerminating()
            _ = claim.Abandon()
            reclaimed := terminating && slot.MarkDead() && slot.MarkReaped() && slot.ReclaimFree()
            if generation != expected || packed != Trunc[u32](expected & 0xFFFF) || !reclaimed {
                // release; lets the other spawner stop even if the slot could not be reclaimed
                checks.failed.Store(1, atomic.Release)
                return
            }
            break
        }
    }
}

test "agents registry: competing spawners get unique full generations across the packed generation wrap" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    reg := try AgentRegistry.New(&a, 1, 1)
    defer reg.Close()
    slot := reg.Slot(0).Must()
    next_gen := reg.Generation(0).Must()
    first: u64 = 0xFFFF
    // relaxed; set the initial generation before sharing the fixture with either spawner
    next_gen.Store(first, atomic.Relaxed)
    slot.state.Store(Trunc[u32](first) << SlotGenShift, atomic.Relaxed)
    checks := SpawnChecks(
        ready: atomic.Atomic[u32].New(0),
        next: atomic.Atomic[u64].New(first),
        failed: atomic.Atomic[u32].New(0),
    )
    d := stdrt.Dedicated(sys.io)
    scope sc := d.Scope() {
        sc.go CheckSpawns(slot, next_gen, &checks)
        CheckSpawns(slot, next_gen, &checks)
    }
    // relaxed; both spawners have joined
    Assert(checks.failed.Load(atomic.Relaxed) == 0)
    Assert(checks.next.Load(atomic.Relaxed) == first + Cast[u64](2 * SpawnsPerWorker))
    Assert(slot.ReadState() == AgentState.Free)
}
