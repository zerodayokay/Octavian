// Why: UserCount linear guards and AgentGate claims must enforce signifier matching, safe reopen without clobbering in-flight increments, and blocking drain on Free.
// What: unit tests covering UserCount size/counting, signifier/close refusal, late-clear protection, concurrent claim-vs-acquire safety, and AgentBlock.Free waiting on held guards.
// How: exercises gate acquire/release transitions and spawns a background task holding a UserCount while AgentBlock.Free waits.

import oct_base.sync
import std.atomic
import stdrt = std.runtime

// UserCount linear guard tests: one word minted only by an open gate matching the signifier,
// and `AgentBlock.Free` waits until every held guard is released.

test "user count: the guard is one word, and the count it holds is the gate's" {
    Assert(SizeOf[UserCount]() == 8)
    var gate := AgentGate.New()
    var b := AgentBlock.New(gate.Claim(0x10001).Must())
    c1 := gate.TryAcquireUser(0x10001).Must()
    {
        c2 := gate.TryAcquireUser(0x10001).Must()
        defer c2.Release()
        // relaxed; read on the one task that took both counts
        Assert((gate.users.Load(atomic.Relaxed) & UsersCountMask) == 2)
        c1.Release()
    }
    // relaxed; as above
    Assert(gate.users.Load(atomic.Relaxed) == 0)
    Assert(b.Free() == 0)
}

// True when the gate refuses a user count for `sig`; a count it grants is given back.
UserRefused(gate: &AgentGate, sig: u64): bool {
    if c := gate.TryAcquireUser(sig) {
        c.Release()
        return false
    }
    return true
}

test "user count: none for signifier 0, another signifier, or once CloseUsers has run; a new claim reopens it (A24)" {
    var gate := AgentGate.New()
    // No agent published: the signifier is 0, so nothing matches.
    Assert(UserRefused(&gate, 0) && UserRefused(&gate, 0x10001))
    var b := AgentBlock.New(gate.Claim(0x10001).Must())
    Assert(UserRefused(&gate, 0) && UserRefused(&gate, 0x20001) && !UserRefused(&gate, 0x10001))
    // Close, then drain: no count is minted after the close, for any signifier.
    gate.CloseUsers()
    Assert(UserRefused(&gate, 0x10001))
    // The speculative increment of a refused acquire is never left behind: the count is still drained.
    // relaxed; read on the task that closed the gate
    Assert((gate.users.Load(atomic.Relaxed) & UsersCountMask) == 0)
    Assert(b.Free() == 0)
    Assert(UserRefused(&gate, 0x10001))
    // The slot returns to free and is claimed again: the count reopens under the new signifier only.
    Assert(gate.ClearSignifier(0x10001))
    var b2 := AgentBlock.New(gate.Claim(0x20001).Must())
    Assert(UserRefused(&gate, 0x10001) && !UserRefused(&gate, 0x20001))
    Assert(b2.Free() == 0)
}

test "agent gate: a late clear takes only the signifier it read, never the next occupant's (A24; C1u review R2)" {
    var gate := AgentGate.New()
    Assert(gate.Claim(0x10001).Must().Abandon() == 0)
    // Two reclaimers read the ended occupant's signifier; the first clears it.
    old := gate.Signifier()
    Assert(old == 0x10001 && gate.ClearSignifier(old) && gate.Signifier() == 0)
    // The slot is claimed again before the second reclaimer's clear lands: that clear fails and the new signifier
    // stays (a plain store of 0 there would erase it, and every handle of the new agent would stop matching).
    var b := AgentBlock.New(gate.Claim(0x20001).Must())
    Assert(!gate.ClearSignifier(old) && gate.Signifier() == 0x20001 && !UserRefused(&gate, 0x20001))
    // 0 is never a signifier: clearing it reports nothing cleared.
    Assert(!gate.ClearSignifier(0) && gate.Signifier() == 0x20001)
    Assert(b.Free() == 0)
    Assert(gate.ClearSignifier(0x20001) && gate.Signifier() == 0)
}

test "user count: a claim reopens the count without wiping an increment in flight (K8; C1u review R1)" {
    var gate := AgentGate.New()
    // A stale poker's speculative increment, made on an open word with no block (as a claim that failed to commit left
    // it before R1) and not yet given back: it is between its CAS and its signifier re-check.
    // relaxed; one task
    _ = gate.users.FetchAdd(1, atomic.Relaxed)
    var b := AgentBlock.New(gate.Claim(0x10001).Must())
    // relaxed; one task. A store reopening the word would leave 0 here, and the stale decrement below would then end
    // the next holder's count.
    Assert(gate.users.Load(atomic.Relaxed) == 1)
    {
        c := gate.TryAcquireUser(0x10001).Must()
        defer c.Release()
        // The stale poker's re-check fails (the signifier is not its own) and it gives its increment back.
        // release; as TryAcquireUser's refuse path
        _ = gate.users.FetchSub(1, atomic.Release)
        // relaxed; one task: the live guard's count is still held
        Assert(gate.users.Load(atomic.Relaxed) == 1)
    }
    Assert(b.Free() == 0)
}

// The flags the holder and the freer share in the Free-waits test.
struct HeldFree {
    // 1 once the holder has its count (its release store).
    held: atomic.Atomic[u32]
    // 1 once `Free` has returned (the freer's release store).
    freed: atomic.Atomic[u32]
    // 1 when the holder saw `Free` still waiting at the moment it released its count.
    waited: atomic.Atomic[u32]
}

// The holder, on a carrier of its own: takes a count, waits until the gate refuses a second one (`Free` has closed
// the count and is draining it), checks that `Free` has not returned, then releases. Yields only while it waits for
// the close, which a test may do: the freer spins on another carrier.
HoldThroughFree(io: Io, gate: &AgentGate, sig: u64, hf: &HeldFree) {
    count := gate.TryAcquireUser(sig) else {
        return
    }
    // release; pairs with the freer's acquire load: the count is held before Free starts
    hf.held.Store(1, atomic.Release)
    for !UserRefused(gate, sig) {
        _ = io.Yield() else {}
    }
    // The close is set and this count is still held, so the drain cannot have ended. Give Free time to go wrong.
    for _ in 0..1000 {
        _ = io.Yield() else {}
    }
    // acquire; pairs with the freer's release store after Free returned
    if hf.freed.Load(atomic.Acquire) == 0 {
        // relaxed; read after the scope joins
        hf.waited.Store(1, atomic.Relaxed)
    }
    count.Release()
}

test "user count: AgentBlock.Free waits for a guard held on another task, and returns once it is released (A24)" (sys: &System) {
    var gate := AgentGate.New()
    var b := AgentBlock.New(gate.Claim(0x10001).Must())
    hf := HeldFree(held: atomic.Atomic[u32].New(0), freed: atomic.Atomic[u32].New(0), waited: atomic.Atomic[u32].New(0))
    var s := sync.EngineSync.New()
    // The holder runs on a dedicated carrier, so the freer's spin (no yield, by design) cannot starve it.
    d := stdrt.Dedicated(sys.io)
    scope sc := d.Scope() {
        sc.go HoldThroughFree(d, &gate, 0x10001, &hf)
        // acquire; pairs with the holder's release store
        for hf.held.Load(atomic.Acquire) == 0 {
            _ = sys.io.Yield() else {}
        }
        // A poke under the holder's count lands; Free then takes it as a leftover bit.
        Assert(gate.Poke(mut s, 0x10001, 0x4))
        Assert(b.Free() == 0x4)
        // release; pairs with the holder's acquire load
        hf.freed.Store(1, atomic.Release)
    }
    // relaxed; the holder has joined
    Assert(hf.held.Load(atomic.Relaxed) == 1 && hf.waited.Load(atomic.Relaxed) == 1)
    Assert(!gate.Poke(mut s, 0x10001, 0x2))
}
