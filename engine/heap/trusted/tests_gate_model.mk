// Why: the AgentGate cross-task user-count and slot-reclaim protocol must remain free of use-after-free and lost-drain races across all interleavings.
// What: exhaustive state-space model checker (ExploreGate) and unit tests validating the clean gate protocol and confirming detection of six planted concurrency bugs.
// How: packs gate, slot, owner, poker, and reclaimer state into a u64 and performs BFS over every atomic interleaving under both clean and buggy transitions.

// Exhaustive state-space model of the agent gate: the users word, the signifier, the
// block word, the pages' liveness and the slot's state, with the protocol's steps as atomic transitions. An owner
// claims twice (one commit may fail), runs, closes, drains and frees; pokers read the signifier, then take a count,
// re-check, poke and release (one that read before an end and acts after the reuse is the stale poker); reclaimers
// return the slot to free (`AgentSlot.ReclaimFree`). `ExploreGate` visits every reachable state once, so every
// interleaving of the scenario is covered, the CAS loop and the drain's spin included. The model is sequentially
// consistent; planted bugs (store reopen, three reordered steps, a late clear, and a clear by a store)
// show what the search finds.
// The planted bugs.
const ModelBugNone: u32 = 0
// Claim bug: `users.Store(0)` before the commit, leaving a failed claim open.
const ModelBugStoreReopen: u32 = 1
// The reopen before the claim's clear of the old signifier.
const ModelBugReopenFirst: u32 = 2
// The signifier published before the block.
const ModelBugSigFirst: u32 = 3
// `TryAcquireUser` without the re-check after its CAS.
const ModelBugNoRecheck: u32 = 4
// `ReclaimFree` before R2: publishes Free, then stores 0 over the signifier.
const ModelBugLateClear: u32 = 5
// R2's order with the clear a store, not a CAS from the signifier read: safe with one reclaimer only.
const ModelBugStoreClear: u32 = 6
// Not a bug: reopening via store after the commit is clean because the word is exclusively owned.
// closed with count 0, so the store erases nothing; the read-modify-write makes that independent of the placement.
const ModelStoreAfterCommit: u32 = 7

// What a step can find, as bits of `ExploreGate`'s result: a poker touching or holding a released page; a minted
// count reaching another occupant's page, or no page; a decrement of a zero count; a live occupant's signifier
// zeroed; Free published with a signifier set; no actor able to move; a count left at the end; a state the model's
// own protocol excludes.
const ModelUaf: u32 = 1
const ModelWrongPage: u32 = 2
const ModelLost: u32 = 4
const ModelUnderflow: u32 = 8
const ModelErase: u32 = 16
const ModelFreeSig: u32 = 32
const ModelDeadlock: u32 = 64
const ModelCountLeft: u32 = 128
const ModelBroken: u32 = 256
// A step whose actor cannot move (finished, waiting, or no such choice).
const ModelBlocked: u32 = 0x8000_0000

// The owner's step kinds; its program is one era's list of them (`GateModel.prog`).
const OwnSpawn: u32 = 0
const OwnCas: u32 = 1
const OwnSig0: u32 = 2
const OwnStore0: u32 = 3
const OwnCommit: u32 = 4
const OwnReopen: u32 = 5
const OwnPubBlock: u32 = 6
const OwnPubSig: u32 = 7
const OwnClose: u32 = 8
const OwnDrain: u32 = 9
const OwnUnpublish: u32 = 10
const OwnRelease: u32 = 11
const OwnAfter: u32 = 12
const OwnFailBlock: u32 = 13
const OwnFailState: u32 = 14
const OwnReap: u32 = 16
const OwnDone: u32 = 15

// A poker's program counter.
const PokerStart: u32 = 0
const PokerLoad: u32 = 1
const PokerCheck: u32 = 2
const PokerCas: u32 = 3
const PokerRecheck: u32 = 4
const PokerBlock: u32 = 5
const PokerAccess: u32 = 6
const PokerRelease: u32 = 7
const PokerRefuse: u32 = 8
const PokerDone: u32 = 9

// A reclaimer's program counter.
const ReclaimWait: u32 = 0
const ReclaimSig: u32 = 1
const ReclaimState: u32 = 2
const ReclaimClear: u32 = 3
const ReclaimPublish: u32 = 4
const ReclaimDone: u32 = 5

// How the owner reuses the gate: directly, as `AgentGate`'s own tests do; through the slot's states with the block
// freed before the slot is reaped; or reaped first and freed after, as `AgentLoop` does (its teardown ends `Reaped`
// and the agent's `AgentBlock.Free` follows), so a reclaim may publish Free while the old block is still published.
// One owner does both, so a spawn whose claim finds the old block still published (it refuses, writing nothing) is
// not a path here.
const ModelBareGate: u32 = 0
const ModelFreeThenReap: u32 = 1
const ModelReapThenFree: u32 = 2

// The slot's states the model needs.
const ModelSlotFree: u32 = 0
const ModelSlotLive: u32 = 1
const ModelSlotReaped: u32 = 2

// The block word: 0 none, 1 claiming, then era e's page is e + 1. A signifier is its era's number.
const ModelClaiming: u32 = 1

// The five actors: the owner, two pokers, two reclaimers.
const ModelActors: int = 5

// One state: the shared words and every actor's program counter and locals. Dead locals are kept 0, so equal states
// pack equal.
struct ModelState {
    count: u32
    closed: bool
    sig: u32
    block: u32
    // Bit e - 1: era e's page is committed and not yet released.
    live: u32
    slot: u32
    o_pc: u32
    o_era: u32
    o_failed: bool
    // The last era whose occupant reached Reaped.
    reaped: u32
    p_pc: [2]u32
    p_sig: [2]u32
    p_u: [2]u32
    p_base: [2]u32
    // The pokes a poker has finished (each poker pokes `GateModel.rounds` times).
    p_round: [2]u32
    r_pc: [2]u32
    r_old: [2]u32
}

// A packer of small fields into one word, in the order they are put.
struct ModelBits {
    word: u64
    at: u64
}

ModelBits.Put(mut self, v: u32, width: u64) {
    self.word |= u64(v) << self.at
    self.at += width
}

ModelBits.Take(mut self, width: u64): u32 {
    v := Trunc[u32]((self.word >> self.at) & ((u64(1) << width) - 1))
    self.at += width
    return v
}

ModelBit(b: bool): u32 {
    return if b { 1 } else { 0 }
}

// The state as one word below 2^63 (52 bits); `ModelUnpack` reads the fields in the same order.
ModelState.Pack(&self): u64 {
    var b := ModelBits(word: 0, at: 0)
    b.Put(self.count, 2)
    b.Put(ModelBit(self.closed), 1)
    b.Put(self.sig, 2)
    b.Put(self.block, 2)
    b.Put(self.live, 2)
    b.Put(self.slot, 2)
    b.Put(self.o_pc, 4)
    b.Put(self.o_era, 2)
    b.Put(ModelBit(self.o_failed), 1)
    b.Put(self.reaped, 2)
    for i in 0..2 {
        b.Put(self.p_pc[i], 4)
        b.Put(self.p_sig[i], 2)
        b.Put(self.p_u[i], 2)
        b.Put(self.p_base[i], 2)
        b.Put(self.p_round[i], 1)
        b.Put(self.r_pc[i], 3)
        b.Put(self.r_old[i], 2)
    }
    return b.word
}

ModelUnpack(word: u64): ModelState {
    var b := ModelBits(word: word, at: 0)
    var s := ModelState(
        count: 0,
        closed: false,
        sig: 0,
        block: 0,
        live: 0,
        slot: 0,
        o_pc: 0,
        o_era: 0,
        o_failed: false,
        reaped: 0,
        p_pc: [0, 0],
        p_sig: [0, 0],
        p_u: [0, 0],
        p_base: [0, 0],
        p_round: [0, 0],
        r_pc: [0, 0],
        r_old: [0, 0],
    )
    s.count = b.Take(2)
    s.closed = b.Take(1) != 0
    s.sig = b.Take(2)
    s.block = b.Take(2)
    s.live = b.Take(2)
    s.slot = b.Take(2)
    s.o_pc = b.Take(4)
    s.o_era = b.Take(2)
    s.o_failed = b.Take(1) != 0
    s.reaped = b.Take(2)
    for i in 0..2 {
        s.p_pc[i] = b.Take(4)
        s.p_sig[i] = b.Take(2)
        s.p_u[i] = b.Take(2)
        s.p_base[i] = b.Take(2)
        s.p_round[i] = b.Take(1)
        s.r_pc[i] = b.Take(3)
        s.r_old[i] = b.Take(2)
    }
    return s
}

// A scenario: how many pokers, how many pokes each, how many reclaimers, whether the owner spawns through the slot's
// states (else it reuses the gate directly, as `AgentGate`'s own tests do), the planted bug, and the owner's program
// for one era.
struct GateModel {
    pokers: int
    rounds: u32
    reclaimers: int
    slot: u32
    bug: u32
    prog: [16]u32
    len: u32
    // The program's index of the failed commit's path. A program has at most 15 steps, so no index is `OwnDone`.
    fail_at: u32
}

GateModel.Add(mut self, k: u32) {
    self.prog[Cast[int](self.len)] = k
    self.len += 1
}

NewGateModel(pokers: int, rounds: u32, reclaimers: int, slot: u32, bug: u32): GateModel {
    var m := GateModel(
        pokers: pokers,
        rounds: rounds,
        reclaimers: reclaimers,
        slot: slot,
        bug: bug,
        prog: [0; 16],
        len: 0,
        fail_at: 0,
    )
    if slot != ModelBareGate {
        m.Add(OwnSpawn)
    }
    // `AgentGate.Claim`: the block CAS, the old signifier's clear, the commit, the reopen, the block, the signifier.
    m.Add(OwnCas)
    if bug == ModelBugReopenFirst {
        m.Add(OwnCommit)
        m.Add(OwnReopen)
        m.Add(OwnSig0)
    } else {
        m.Add(OwnSig0)
        if bug == ModelBugStoreReopen {
            m.Add(OwnStore0)
        }
        m.Add(OwnCommit)
        if bug != ModelBugStoreReopen {
            m.Add(OwnReopen)
        }
    }
    if bug == ModelBugSigFirst {
        m.Add(OwnPubSig)
        m.Add(OwnPubBlock)
    } else {
        m.Add(OwnPubBlock)
        m.Add(OwnPubSig)
    }
    // `AgentBlock.Free`: close, drain, unpublish, release the page; then the slot's Reaped or the gate's next claim.
    m.Add(OwnClose)
    m.Add(OwnDrain)
    if slot == ModelReapThenFree {
        m.Add(OwnReap)
    }
    m.Add(OwnUnpublish)
    m.Add(OwnRelease)
    m.Add(OwnAfter)
    m.fail_at = m.len
    m.Add(OwnFailBlock)
    if slot != ModelBareGate {
        m.Add(OwnFailState)
    }
    return m
}

ModelStart(m: &GateModel): ModelState {
    var s := ModelUnpack(0)
    s.o_era = 1
    for i in 0..2 {
        s.p_pc[i] = if i < m.pokers { PokerStart } else { PokerDone }
        s.r_pc[i] = if i < m.reclaimers { ReclaimWait } else { ReclaimDone }
    }
    return s
}

ModelFinished(s: &ModelState): bool {
    for i in 0..2 {
        if s.p_pc[i] != PokerDone || s.r_pc[i] != ReclaimDone {
            return false
        }
    }
    return s.o_pc == OwnDone
}

ModelPageBit(block: u32): u32 {
    return Cast[u32](1) << (block - 2)
}

// The owner's next step. `alt` 1 is the failed commit (once per run) or, on the bare gate, the end's optional
// `ClearSignifier`.
ModelOwnerStep(m: &GateModel, s: mut ModelState, alt: int): u32 {
    if s.o_pc == OwnDone {
        return ModelBlocked
    }
    k := m.prog[Cast[int](s.o_pc)]
    if alt != 0 && k != OwnCommit && !(k == OwnAfter && m.slot == ModelBareGate) {
        return ModelBlocked
    }
    page := s.o_era + 1
    var next := s.o_pc + 1
    if k == OwnSpawn {
        if s.slot != ModelSlotFree {
            return ModelBlocked
        }
        s.slot = ModelSlotLive
    } else if k == OwnCas {
        if s.block != 0 {
            return ModelBroken
        }
        s.block = ModelClaiming
    } else if k == OwnSig0 {
        s.sig = 0
    } else if k == OwnStore0 {
        s.count = 0
        s.closed = false
    } else if k == OwnCommit {
        if alt == 1 {
            if s.o_failed {
                return ModelBlocked
            }
            s.o_failed = true
            next = m.fail_at
        } else {
            s.live |= ModelPageBit(page)
        }
    } else if k == OwnReopen {
        if m.bug == ModelStoreAfterCommit {
            s.count = 0
        }
        s.closed = false
    } else if k == OwnPubBlock {
        s.block = page
    } else if k == OwnPubSig {
        s.sig = s.o_era
    } else if k == OwnClose {
        s.closed = true
    } else if k == OwnDrain {
        if s.count != 0 {
            return ModelBlocked
        }
    } else if k == OwnUnpublish {
        s.block = 0
    } else if k == OwnRelease {
        s.live &= ~ModelPageBit(page)
    } else if k == OwnReap {
        s.slot = ModelSlotReaped
        s.reaped = s.o_era
    } else if k == OwnAfter {
        if m.slot == ModelFreeThenReap {
            s.slot = ModelSlotReaped
            s.reaped = s.o_era
        } else if alt == 1 && s.sig == s.o_era {
            s.sig = 0
        }
        if s.o_era == 1 {
            s.o_era = 2
            next = 0
        } else {
            next = OwnDone
        }
    } else if k == OwnFailBlock {
        s.block = 0
        next = if m.slot != ModelBareGate { s.o_pc + 1 } else { 0 }
    } else {
        s.slot = ModelSlotFree
        next = 0
    }
    s.o_pc = next
    return 0
}

// Poker `i`'s next step: `AgentGate.Poke` through `TryAcquireUser`, with the signifier it read first.
ModelPokerStep(m: &GateModel, s: mut ModelState, i: int, alt: int): u32 {
    pc := s.p_pc[i]
    if alt != 0 || pc == PokerDone {
        return ModelBlocked
    }
    var next := PokerDone
    if pc == PokerStart {
        if s.sig != 0 {
            s.p_sig[i] = s.sig
            next = PokerLoad
        }
    } else if pc == PokerLoad {
        if !s.closed {
            s.p_u[i] = s.count
            next = PokerCheck
        }
    } else if pc == PokerCheck {
        if s.sig == s.p_sig[i] {
            next = PokerCas
        }
    } else if pc == PokerCas {
        if !s.closed && s.count == s.p_u[i] {
            if s.count >= 3 {
                return ModelBroken
            }
            s.count += 1
            next = if m.bug == ModelBugNoRecheck { PokerBlock } else { PokerRecheck }
        } else {
            next = PokerLoad
        }
        s.p_u[i] = 0
    } else if pc == PokerRecheck {
        next = if s.sig == s.p_sig[i] { PokerBlock } else { PokerRefuse }
    } else if pc == PokerBlock {
        // A minted count was taken under the signifier of era `p_sig`, so the block must be that era's page.
        if s.block != s.p_sig[i] + 1 {
            return if s.block <= ModelClaiming { ModelLost } else { ModelWrongPage }
        }
        s.p_base[i] = s.block
        next = PokerAccess
    } else if pc == PokerAccess {
        if (s.live & ModelPageBit(s.p_base[i])) == 0 {
            return ModelUaf
        }
        next = PokerRelease
    } else {
        // The guard's release, or the refused increment's: under a guard the page must still be live.
        if pc == PokerRelease && (s.live & ModelPageBit(s.p_base[i])) == 0 {
            return ModelUaf
        }
        if s.count == 0 {
            return ModelUnderflow
        }
        s.count -= 1
    }
    if next == PokerDone {
        s.p_sig[i] = 0
        s.p_base[i] = 0
        if s.p_round[i] +% 1 < m.rounds {
            s.p_round[i] += 1
            next = PokerStart
        }
    }
    s.p_pc[i] = next
    return 0
}

// Zeroes the signifier; a live occupant's (one not yet reaped) is the liveness bug R2 fixed.
ModelZeroSig(s: mut ModelState): u32 {
    if s.sig != 0 && s.reaped < s.sig {
        return ModelErase
    }
    s.sig = 0
    return 0
}

// Publishes Free; with the signifier still set, a free slot would match the old occupant's handles.
ModelFreeSlot(s: mut ModelState): u32 {
    if s.sig != 0 {
        return ModelFreeSig
    }
    s.slot = ModelSlotFree
    return 0
}

// Reclaimer `j`'s next step: `AgentSlot.ReclaimFree` (signifier, state, clear by CAS, Free), or the order before R2.
ModelReclaimStep(m: &GateModel, s: mut ModelState, j: int, alt: int): u32 {
    pc := s.r_pc[j]
    if alt != 0 || pc == ReclaimDone {
        return ModelBlocked
    }
    var next := ReclaimDone
    var err: u32 = 0
    if pc == ReclaimWait {
        // The watchdog's scan finds the slot reaped, or stops once the owner is done.
        if s.slot == ModelSlotReaped {
            next = ReclaimSig
        } else if s.o_pc != OwnDone {
            return ModelBlocked
        }
    } else if pc == ReclaimSig {
        if m.bug == ModelBugLateClear || s.sig != 0 {
            s.r_old[j] = s.sig
            next = ReclaimState
        }
    } else if pc == ReclaimState {
        if s.slot == ModelSlotReaped {
            next = if m.bug == ModelBugLateClear { ReclaimPublish } else { ReclaimClear }
        }
    } else if pc == ReclaimClear {
        if m.bug == ModelBugLateClear {
            err = ModelZeroSig(mut *s)
        } else if m.bug == ModelBugStoreClear || s.sig == s.r_old[j] {
            err = ModelZeroSig(mut *s)
            next = ReclaimPublish
        }
    } else if s.slot == ModelSlotReaped {
        if m.bug == ModelBugLateClear {
            // Before R2 the signifier is still set here, by design of that order: its clear follows.
            s.slot = ModelSlotFree
            next = ReclaimClear
        } else {
            err = ModelFreeSlot(mut *s)
        }
    } else if m.bug == ModelBugLateClear {
        // The state CAS failed: reload.
        next = ReclaimState
    }
    if err != 0 {
        return err
    }
    if next == ReclaimDone {
        s.r_old[j] = 0
    }
    s.r_pc[j] = next
    return 0
}

ModelStep(m: &GateModel, s: mut ModelState, actor: int, alt: int): u32 {
    if actor == 0 {
        return ModelOwnerStep(m, mut *s, alt)
    }
    if actor <= 2 {
        return ModelPokerStep(m, mut *s, actor - 1, alt)
    }
    return ModelReclaimStep(m, mut *s, actor - 3, alt)
}

// The states seen: open addressing over packed states, tagged with the top bit so 0 marks an empty slot.
struct ModelVisited {
    keys: mut []u64
    used: int
}

const ModelPresent: u64 = 0x8000_0000_0000_0000

ModelVisited.New(a: &Arena, n: int): OutOfMemory!ModelVisited from a {
    return ModelVisited(keys: try a.Slice[u64](n), used: 0)
}

// True when `key` was not in the set; adds it.
ModelVisited.Add(mut self, key: u64): bool {
    mask := self.keys.Len() - 1
    tagged := key | ModelPresent
    var i := Cast[int]((key *% 0x9E37_79B9_7F4A_7C15) >> 32) & mask
    for {
        k := self.keys[i]
        if k == 0 {
            self.keys[i] = tagged
            self.used += 1
            return true
        }
        if k == tagged {
            return false
        }
        i = (i + 1) & mask
    }
}

// The same set in a table twice the size.
ModelVisited.Grown(&self, a: &Arena): OutOfMemory!ModelVisited from a {
    var g := try ModelVisited.New(a, self.keys.Len() * 2)
    for k in self.keys {
        if k != 0 {
            _ = g.Add(k & ~ModelPresent)
        }
    }
    return g
}

// Every state the scenario reaches, each expanded once by every actor's every choice: the union of the errors found
// and the number of states.
ExploreGate(a: &Arena, m: &GateModel): OutOfMemory!(errors: u32, states: int) {
    var seen := try ModelVisited.New(a, 1 << 16)
    var todo := List[u64].New(a)
    first := ModelStart(m).Pack()
    _ = seen.Add(first)
    try todo.Push(first)
    var errors: u32 = 0
    for {
        key := todo.Pop() else {
            break
        }
        cur := ModelUnpack(key)
        if ModelFinished(&cur) {
            if cur.count != 0 {
                errors |= ModelCountLeft
            }
            continue
        }
        var moved := false
        for actor in 0..ModelActors {
            for alt in 0..2 {
                var next := cur
                r := ModelStep(m, mut next, actor, alt)
                if r == ModelBlocked {
                    continue
                }
                moved = true
                if r != 0 {
                    errors |= r
                    continue
                }
                if seen.used * 2 >= seen.keys.Len() {
                    seen = try seen.Grown(a)
                }
                k := next.Pack()
                if seen.Add(k) {
                    try todo.Push(k)
                }
            }
        }
        if !moved {
            errors |= ModelDeadlock
        }
    }
    return (errors: errors, states: seen.used)
}

test "gate model: a state packs and unpacks to itself" {
    m := NewGateModel(2, 2, 2, ModelFreeThenReap, ModelBugNone)
    var s := ModelStart(&m)
    s.count = 3
    s.closed = true
    s.sig = 2
    s.block = 3
    s.live = 3
    s.slot = ModelSlotReaped
    s.o_pc = OwnDone
    s.o_era = 2
    s.o_failed = true
    s.reaped = 2
    s.p_pc = [PokerRefuse, PokerDone]
    s.p_sig = [1, 2]
    s.p_u = [3, 1]
    s.p_base = [2, 3]
    s.p_round = [1, 0]
    s.r_pc = [ReclaimPublish, ReclaimDone]
    s.r_old = [2, 1]
    k := s.Pack()
    Assert(k < ModelPresent && ModelUnpack(k).Pack() == k)
    Assert(ModelStart(&m).Pack() == ModelUnpack(ModelStart(&m).Pack()).Pack())
}

test "gate model: every interleaving of two claims (one commit may fail), stale and live pokes, ends and reclaims is safe (A24, K8)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    // The bare gate, reused as its own tests do: two pokers poking twice each, so one of them reads the signifier
    // before an end and acts after the reuse; the old signifier cleared at the end, or left for the claim's own clear.
    gate := NewGateModel(2, 2, 0, ModelBareGate, ModelBugNone)
    g := try ExploreGate(&a, &gate)
    // Through the slot's states: each spawn waits for Free, and two reclaimers race each other and the next spawn, so
    // no live occupant's signifier may be zeroed and a free slot may carry none (R2).
    slot := NewGateModel(2, 2, 2, ModelFreeThenReap, ModelBugNone)
    sl := try ExploreGate(&a, &slot)
    // The engine's order: the slot reaped before the block is freed, so a reclaim may publish Free first.
    reap_first := NewGateModel(2, 2, 2, ModelReapThenFree, ModelBugNone)
    lt := try ExploreGate(&a, &reap_first)
    if g.errors != 0 || sl.errors != 0 || lt.errors != 0 {
        sys.Print("gate model error bits: {g}, {s}, {l}\n", (g: g.errors, s: sl.errors, l: lt.errors)) else {}
    }
    // 13,466, 119,996 and 166,806 states at this commit: the floors catch a model that stops reaching what it did.
    Assert(g.errors == 0 && g.states > 10_000)
    Assert(sl.errors == 0 && sl.states > 100_000)
    Assert(lt.errors == 0 && lt.states > 100_000)
    // Reopening the word after the commit is clean.
    for mode in 0..3 {
        after := NewGateModel(2, 2, 2, Trunc[u32](Cast[u64](mode)), ModelStoreAfterCommit)
        Assert((try ExploreGate(&a, &after)).errors == 0)
    }
}
test "gate model: the search finds C1's store reopen, each reordered step and the late clear (C1u reviews R1, R2)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    // Store reopen wipes a stale increment; its decrement then ends a live poker's count, and the drain
    // frees the page under it.
    store := NewGateModel(2, 1, 0, ModelBareGate, ModelBugStoreReopen)
    Assert(((try ExploreGate(&a, &store)).errors & ModelUaf) != 0)
    // The reopen before the old signifier's clear: a stale poker mints a count while the block is being built.
    first := NewGateModel(2, 1, 0, ModelBareGate, ModelBugReopenFirst)
    Assert(((try ExploreGate(&a, &first)).errors & (ModelLost | ModelWrongPage)) != 0)
    // The signifier before the block: a live poker's count finds no block.
    sig := NewGateModel(2, 1, 0, ModelBareGate, ModelBugSigFirst)
    Assert(((try ExploreGate(&a, &sig)).errors & ModelLost) != 0)
    // No re-check: a stale poker reaches the next occupant's block.
    norecheck := NewGateModel(2, 1, 0, ModelBareGate, ModelBugNoRecheck)
    Assert(((try ExploreGate(&a, &norecheck)).errors & (ModelLost | ModelWrongPage)) != 0)
    // R2: Free published before the clear, so a reclaimer zeroes the next occupant's signifier.
    late := NewGateModel(0, 1, 2, ModelFreeThenReap, ModelBugLateClear)
    Assert(((try ExploreGate(&a, &late)).errors & ModelErase) != 0)
    // R2's order with a store for the clear: one reclaimer is safe, a second one's late clear zeroes the next
    // occupant's signifier, so the clear is a CAS from the signifier read.
    one := NewGateModel(0, 1, 1, ModelFreeThenReap, ModelBugStoreClear)
    Assert((try ExploreGate(&a, &one)).errors == 0)
    two := NewGateModel(0, 1, 2, ModelFreeThenReap, ModelBugStoreClear)
    Assert(((try ExploreGate(&a, &two)).errors & ModelErase) != 0)
}
