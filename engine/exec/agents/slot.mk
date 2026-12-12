// Why: cluster agents need type-stable 128-byte registry slots with generation-safe signifiers, atomic lifecycle/wait state, and demand-committed virtual memory.
// What: Slot* constants, MaxAgentGeneration, MakeSignifier/SignifierSlot/SignifierGen, AgentSlot, RegistryBlockSlots, RegistryMaxSlots, and AgentRegistry.
// How: backs AgentRegistry with a page-committed trusted.BlockSlab bounded by atomic committed_count, synchronizes cross-thread access through AgentGate, and reclaims Reaped slots after two watchdog scans.

import oct_base.sync
import oct_heap.trusted
import std.atomic
import stdrt = std.runtime

/// Mask for the 8-bit AgentState stored in `AgentSlot.state`.
export const SlotStateMask: u32 = 0xFF

/// Bit 8 of `AgentSlot.state`: set while a collector helper holds the claim.
export const SlotClaimedBit: u32 = 1 << 8

/// Bit shift of the low 16 bits of the generation inside `AgentSlot.state`.
export const SlotGenShift: u32 = 16

/// Bit 0 of `AgentSlot.flags`: agent allows blocking (`[[CanBlock]]`).
export const SlotFlagCanBlock: u32 = 1 << 0

/// Bit 1 of `AgentSlot.flags`: agent belongs to the `scope()` pool.
export const SlotFlagPool: u32 = 1 << 1

/// Bit 2 of `AgentSlot.flags`: agent called `Atomics.pause` since last yield.
export const SlotFlagSpinning: u32 = 1 << 2

/// Bit 3 of `AgentSlot.flags`: agent is paused in a debugger loop.
export const SlotFlagPaused: u32 = 1 << 3

/// Bit 4 of `AgentSlot.flags`: agent is executing a forwarded caller-thread call.
export const SlotFlagForwarding: u32 = 1 << 4

/// Bit 5 of `AgentSlot.flags`: set by the watchdog right before poking `TERM` for an expired hard deadline.
export const SlotFlagHardDeadline: u32 = 1 << 5

/// Maximum generation keeping `signifier = (gen << 16) | slot` exact in an IEEE-754 number (`< 2^53`).
export const MaxAgentGeneration: u64 = 0x001F_FFFF_FFFF

/// Encodes a 64-bit ECMA-262 `[[Signifier]]` from `(generation, slot)`.
export MakeSignifier(generation: u64, slot: u32): u64 {
    return (generation << 16) | u64(slot & 0xFFFF)
}

/// Extracts the 16-bit slot index from a signifier.
export SignifierSlot(signifier: u64): u32 {
    return Trunc[u32](signifier & 0xFFFF)
}

/// Extracts the generation counter from a signifier.
export SignifierGen(signifier: u64): u64 {
    return signifier >> 16
}

StateCode(st: AgentState): u32 {
    return match st {
        .Free { 0 }
        .Starting { 1 }
        .Idle { 2 }
        .Running { 3 }
        .Blocked { 4 }
        .Terminating { 5 }
        .Dead { 6 }
        .Reaped { 7 }
    }
}

DecodeState(code: u32): AgentState {
    return match code & SlotStateMask {
        0 { AgentState.Free }
        1 { AgentState.Starting }
        2 { AgentState.Idle }
        3 { AgentState.Running }
        4 { AgentState.Blocked }
        5 { AgentState.Terminating }
        6 { AgentState.Dead }
        7 { AgentState.Reaped }
        _ { AgentState.Free }
    }
}

WaitStatusCode(ws: WaitStatus): u32 {
    return match ws {
        .None { 0 }
        .Waiting { 1 }
        .Ok { 2 }
        .Retry { 3 }
    }
}

DecodeWaitStatus(code: u32): WaitStatus {
    return match code {
        1 { WaitStatus.Waiting }
        2 { WaitStatus.Ok }
        3 { WaitStatus.Retry }
        _ { WaitStatus.None }
    }
}

/// 128-byte (two cache lines) cluster-registry slot for one agent.
/// Memory is type-stable for the cluster lifetime; cross-thread readers synchronize via atomics. `trusted.AgentGate`
/// holds the users count, signifier, park `Waker`, and occupant's block — the only route from another task to the
/// agent's block.
export view struct AgentSlot {
    /// Offset 0: packed `(gen16 << 16) | claimed_bit | state`.
    state: atomic.Atomic[u32]
    /// Offset 4: bitmask of `SlotFlag*` bits.
    flags: atomic.Atomic[u32]
    /// Offset 8: reserved, zero.
    reserved8: u64
    /// Offset 16: monotonic ns when current running quantum began, or 0 when parked/free.
    run_since: atomic.Atomic[u64]
    /// Offset 24: hard deadline monotonic timestamp in ns, or 0 for none.
    deadline: atomic.Atomic[u64]
    /// Offset 32: soft deadline monotonic timestamp in ns, or 0 for none.
    soft_deadline: atomic.Atomic[u64]
    /// Offset 40: packed `(wait_seq << 32) | wait_status`.
    wait: atomic.Atomic[u64]
    /// Offset 48: `users` (48), `signifier` (56), the park `Waker` (64), and the occupant's block (72).
    a24: trusted.AgentGate
    /// Offset 80..127: cache-line isolation padding keeping each slot 128 bytes.
    reserved: [12]u32
}

/// Constructs an unused Free 128-byte AgentSlot.
export AgentSlot.New(): AgentSlot {
    return AgentSlot(
        state: atomic.Atomic[u32].New(0),
        flags: atomic.Atomic[u32].New(0),
        reserved8: 0,
        run_since: atomic.Atomic[u64].New(0),
        deadline: atomic.Atomic[u64].New(0),
        soft_deadline: atomic.Atomic[u64].New(0),
        wait: atomic.Atomic[u64].New(0),
        a24: trusted.AgentGate.New(),
        reserved: [0; 12],
    )
}

/// Cross-thread gate of the slot: the poke route (`AgentGate.Poke`), the users count, and the park `Waker`.
export AgentSlot.Gate(&self): &trusted.AgentGate from self {
    return &self.a24
}

/// Returns the current lifecycle state of this slot.
export AgentSlot.ReadState(&self): AgentState {
    // acquire; pairs with state transition AcqRel CAS writes on this slot
    raw_st := self.state.Load(atomic.Acquire)
    return DecodeState(raw_st)
}

/// Returns true if a collector helper currently holds the `claimed` bit on this slot (A25).
export AgentSlot.IsClaimed(&self): bool {
    // acquire; pairs with TryClaim AcqRel CAS and ReleaseClaim AcqRel FetchAnd
    raw_st := self.state.Load(atomic.Acquire)
    return (raw_st & SlotClaimedBit) != 0
}

/// Returns the current occupant's 64-bit signifier, or 0 when the slot is Free.
export AgentSlot.ReadSignifier(&self): u64 {
    return self.a24.Signifier()
}

/// Returns the slot's flag bitmask.
export AgentSlot.ReadFlags(&self): u32 {
    // acquire; pairs with SetFlag/ClearFlag AcqRel RMWs
    return self.flags.Load(atomic.Acquire)
}

/// Sets `bit` in the slot's flag bitmask.
export AgentSlot.SetFlag(&self, bit: u32) {
    // acq_rel; pairs with ReadFlags Acquire loads
    _ = self.flags.FetchOr(bit, atomic.AcqRel)
}

/// Clears `bit` in the slot's flag bitmask.
export AgentSlot.ClearFlag(&self, bit: u32) {
    // acq_rel; pairs with ReadFlags Acquire loads
    _ = self.flags.FetchAnd(~bit, atomic.AcqRel)
}

/// Returns the `run_since` monotonic timestamp (0 when not running).
export AgentSlot.ReadRunSince(&self): u64 {
    // acquire; pairs with SetRunning/SetIdle release stores
    return self.run_since.Load(atomic.Acquire)
}

/// Sets the hard and soft deadline words on the slot.
export AgentSlot.SetDeadlines(&self, deadline_ns: u64, soft_deadline_ns: u64) {
    // release; pairs with watchdog Acquire loads
    self.deadline.Store(deadline_ns, atomic.Release)
    // release; pairs with watchdog Acquire loads
    self.soft_deadline.Store(soft_deadline_ns, atomic.Release)
}

/// Returns `(deadline_ns, soft_deadline_ns)`.
export AgentSlot.Deadlines(&self): (deadline: u64, soft_deadline: u64) {
    // acquire; pairs with SetDeadlines release stores
    d := self.deadline.Load(atomic.Acquire)
    // acquire; pairs with SetDeadlines release stores
    s := self.soft_deadline.Load(atomic.Acquire)
    return (deadline: d, soft_deadline: s)
}

/// Marks that the watchdog fired an expired hard deadline for this slot.
export AgentSlot.MarkHardDeadline(&self) {
    // acq_rel; pairs with HardDeadlineFired acquire loads on teardown
    _ = self.flags.FetchOr(SlotFlagHardDeadline, atomic.AcqRel)
}

/// Reports whether the watchdog fired an expired hard deadline for this slot.
export AgentSlot.HardDeadlineFired(&self): bool {
    // acquire; pairs with MarkHardDeadline acq_rel FetchOr
    return (self.flags.Load(atomic.Acquire) & SlotFlagHardDeadline) != 0
}

/// Checks and atomically disarms an expired soft deadline on this slot.
export AgentSlot.TakeSoftDeadlineDue(&self, now_ns: u64): (fired: bool, left: ?u64) {
    return TakeDeadlineDue(&self.soft_deadline, now_ns)
}

/// Checks and atomically disarms an expired hard deadline on this slot.
export AgentSlot.TakeHardDeadlineDue(&self, now_ns: u64): (fired: bool, left: ?u64) {
    return TakeDeadlineDue(&self.deadline, now_ns)
}

/// Returns a shared borrow of the slot's 4-byte `runtime.Waker` for parking.
export AgentSlot.ParkWaker(&self): &stdrt.Waker from self {
    return self.a24.ParkWaker()
}

/// Wakes the slot's park `Waker` (safe from any task or foreign OS thread).
export AgentSlot.WakePark(&self) {
    self.a24.WakePark()
}

/// Claims a `Free` slot at `slot_idx` for a new agent with generation `slot_gen` (`1 <= slot_gen <= MaxAgentGeneration`):
/// transitions `Free -> Starting`, resets the per-occupant words, then has the gate build and publish the agent's
/// block under the new signifier (block before signifier). The claim goes to the agent's task, which constructs its
/// `trusted.AgentBlock` from it. Returns `none` when the slot is not free, the generation is out of range, or the
/// block cannot be committed (leaving the slot free again).
export AgentSlot.AcquireForSpawn(
    &self,
    slot_idx: u32,
    slot_gen: u64,
    can_block: bool,
    is_pool: bool,
): ?trusted.SpawnClaim from self {
    if slot_gen == 0 || slot_gen > MaxAgentGeneration {
        return none
    }
    gen16 := Trunc[u32](slot_gen & 0xFFFF)
    free := self.ReserveSpawn(some(gen16)) else {
        return none
    }
    return self.FinishSpawn(free, slot_idx, slot_gen, can_block, is_pool)
}

// Claims the Free state exclusively and returns the old word for rollback. The registry keeps the Free word's
// generation bits. A standalone caller supplies its own.
AgentSlot.ReserveSpawn(&self, gen16: ?u32): ?u32 {
    // acquire; pairs with ReclaimFree CAS publishing Free state
    cur := self.state.Load(atomic.Acquire)
    if (cur & SlotStateMask) != StateCode(AgentState.Free) || (cur & SlotClaimedBit) != 0 {
        return none
    }
    var bits := cur >> SlotGenShift
    if given := gen16 {
        bits = given
    }
    desired := (bits << SlotGenShift) | StateCode(AgentState.Starting)
    // acq_rel/acquire; pairs with the acq_rel CAS in ReclaimFree that publishes Free and the acquire state
    // loads in TransitionState, TryClaim and the readers: claims the Free slot exclusively for this spawner
    cas := self.state.CompareExchange(cur, desired, atomic.AcqRel, atomic.Acquire)
    if !cas.ok {
        return none
    }
    return some(cur)
}

// Resets and publishes an occupant after ReserveSpawn won this slot.
AgentSlot.FinishSpawn(
    &self,
    free: u32,
    slot_idx: u32,
    slot_gen: u64,
    can_block: bool,
    is_pool: bool,
): ?trusted.SpawnClaim from self {
    var fl: u32 = 0
    if can_block {
        fl |= SlotFlagCanBlock
    }
    if is_pool {
        fl |= SlotFlagPool
    }
    // release; pairs with Flags Acquire loads
    self.flags.Store(fl, atomic.Release)
    // release; pairs with RunSince Acquire loads
    self.run_since.Store(0, atomic.Release)
    // release; pairs with Deadlines Acquire loads
    self.deadline.Store(0, atomic.Release)
    // release; pairs with Deadlines Acquire loads
    self.soft_deadline.Store(0, atomic.Release)
    claim := self.a24.Claim(MakeSignifier(slot_gen, slot_idx)) else {
        // release; pairs with the next spawner's acquire state load: the slot is Free again, its generation unchanged
        self.state.Store(free, atomic.Release)
        return none
    }
    return some(claim)
}

// Acquires one registry slot. The Free state carries the packed low generation, and next_gen carries all its bits.
AgentSlot.AcquireRegistered(
    &self,
    slot_idx: u32,
    next_gen: &atomic.Atomic[u64],
    can_block: bool,
    is_pool: bool,
): ?trusted.SpawnClaim from self {
    free := self.ReserveSpawn(none) else {
        return none
    }
    // Read only after winning Free -> Starting. A spawner that waited across a reuse now reads the generation
    // of the Free state it actually reserved. Acquire pairs with the previous spawner's release below.
    slot_gen := next_gen.Load(atomic.Acquire)
    if slot_gen > MaxAgentGeneration {
        // Release restores Free and pairs with the next ReserveSpawn acquire load.
        self.state.Store(free, atomic.Release)
        return none
    }
    claim := self.FinishSpawn(free, slot_idx, slot_gen, can_block, is_pool) else {
        return none
    }
    // release; pairs with the next winner's acquire load above. Advance before handing off the claim.
    next_gen.Store(slot_gen +% 1, atomic.Release)
    return some(claim)
}

/// Transitions `state` from `from` to `to` while preserving the generation bits.
/// Refuses to move out of a parked state (`Idle` / `Blocked`) while `SlotClaimedBit` is set (A25).
export AgentSlot.TransitionState(&self, from: AgentState, to: AgentState): bool {
    want := StateCode(from)
    next_code := StateCode(to)
    for {
        // acquire; pairs with state transition CAS and TryClaim/ReleaseClaim
        cur := self.state.Load(atomic.Acquire)
        if (cur & SlotStateMask) != want {
            return false
        }
        if (from == AgentState.Idle || from == AgentState.Blocked) && (cur & SlotClaimedBit) != 0 {
            return false
        }
        desired := (cur & ~SlotStateMask) | next_code
        // acq_rel; pairs with concurrent state observers and helper claims
        cas := self.state.CompareExchange(cur, desired, atomic.AcqRel, atomic.Acquire)
        if cas.ok {
            return true
        }
    }
}

/// Collector helper claim on a parked (`Idle` or `Blocked`) unclaimed slot.
export AgentSlot.TryClaim(&self): bool {
    for {
        // acquire; pairs with ReleaseClaim and TransitionState
        cur := self.state.Load(atomic.Acquire)
        st := cur & SlotStateMask
        if (st != StateCode(AgentState.Idle) && st != StateCode(AgentState.Blocked)) || (cur & SlotClaimedBit) != 0 {
            return false
        }
        desired := cur | SlotClaimedBit
        // acq_rel/acquire; pairs with the acq_rel FetchAnd in ReleaseClaim and the acq_rel CAS in
        // TransitionState: establishes the helper's exclusive scan claim on a parked state
        cas := self.state.CompareExchange(cur, desired, atomic.AcqRel, atomic.Acquire)
        if cas.ok {
            return true
        }
    }
}

/// Clears the collector helper claim bit (`SlotClaimedBit`) on this slot (A25).
export AgentSlot.ReleaseClaim(&self) {
    // acq_rel; pairs with TryClaim and TransitionState Acquire loads
    _ = self.state.FetchAnd(~SlotClaimedBit, atomic.AcqRel)
}

/// Transitions `Starting -> Idle` once agent setup is complete.
export AgentSlot.SetStartingToIdle(&self): bool {
    return self.TransitionState(AgentState.Starting, AgentState.Idle)
}

/// Marks the slot `Running` and publishes `run_since = now_ns`.
export AgentSlot.SetRunning(&self, now_ns: u64): bool {
    for {
        // acquire; pairs with state transitions and helper claims
        cur := self.state.Load(atomic.Acquire)
        st := cur & SlotStateMask
        if st == StateCode(AgentState.Running) {
            return true
        }
        if st != StateCode(AgentState.Starting) && st != StateCode(AgentState.Idle) && st != StateCode(AgentState.Blocked) {
            return false
        }
        if (st == StateCode(AgentState.Idle) || st == StateCode(AgentState.Blocked)) && (cur & SlotClaimedBit) != 0 {
            return false
        }
        // release; pairs with watchdog RunSince Acquire load before publishing Running via AcqRel CAS
        self.run_since.Store(now_ns, atomic.Release)
        desired := (cur & ~SlotStateMask) | StateCode(AgentState.Running)
        // acq_rel/acquire; pairs with the acquire state loads in TransitionState, TryClaim and the readers:
        // publishes Running after the run_since store
        cas := self.state.CompareExchange(cur, desired, atomic.AcqRel, atomic.Acquire)
        if cas.ok {
            return true
        }
        // release; pairs with the acquire load in ReadRunSince: restores 0 if the CAS lost to a concurrent
        // helper claim or state change
        self.run_since.Store(0, atomic.Release)
    }
}

/// Marks the slot `Idle` and clears `run_since` to 0.
export AgentSlot.SetIdle(&self): bool {
    // release; pairs with watchdog RunSince Acquire load
    self.run_since.Store(0, atomic.Release)
    for {
        // acquire; pairs with state transitions
        cur := self.state.Load(atomic.Acquire)
        st := cur & SlotStateMask
        if st == StateCode(AgentState.Idle) {
            return true
        }
        if st != StateCode(AgentState.Starting) && st != StateCode(AgentState.Running) && st != StateCode(AgentState.Blocked) {
            return false
        }
        if st == StateCode(AgentState.Blocked) && (cur & SlotClaimedBit) != 0 {
            return false
        }
        desired := (cur & ~SlotStateMask) | StateCode(AgentState.Idle)
        // acq_rel/acquire; pairs with the acquire state loads in TransitionState, TryClaim and the readers:
        // publishes Idle
        cas := self.state.CompareExchange(cur, desired, atomic.AcqRel, atomic.Acquire)
        if cas.ok {
            return true
        }
    }
}

/// Transitions `Running -> Blocked`.
export AgentSlot.SetBlocked(&self): bool {
    // release; pairs with the acquire load in ReadRunSince: clears run_since while blocked
    self.run_since.Store(0, atomic.Release)
    return self.TransitionState(AgentState.Running, AgentState.Blocked)
}

/// Transitions any live state (`Starting`, `Idle`, `Running`, `Blocked`) to `Terminating`.
/// Waits with `atomic.Pause()` if a collector helper temporarily holds `SlotClaimedBit` (A25).
export AgentSlot.TransitionToTerminating(&self): bool {
    // release; pairs with the acquire load in ReadRunSince: clears run_since as the agent enters
    // teardown
    self.run_since.Store(0, atomic.Release)
    for {
        // acquire; pairs with state transitions and helper claims
        cur := self.state.Load(atomic.Acquire)
        st := cur & SlotStateMask
        if st == StateCode(AgentState.Terminating) {
            return true
        }
        if st != StateCode(AgentState.Starting) && st != StateCode(AgentState.Idle) && st != StateCode(AgentState.Running) && st != StateCode(AgentState.Blocked) {
            return false
        }
        if (cur & SlotClaimedBit) != 0 {
            atomic.Pause()
            continue
        }
        desired := (cur & ~SlotStateMask) | StateCode(AgentState.Terminating)
        // acq_rel/acquire; pairs with the acquire state loads in TransitionState, TryClaim and the readers:
        // moves the live occupant to Terminating
        cas := self.state.CompareExchange(cur, desired, atomic.AcqRel, atomic.Acquire)
        if cas.ok {
            return true
        }
    }
}

/// Transitions `Terminating -> Dead` at teardown step 11.
export AgentSlot.MarkDead(&self): bool {
    return self.TransitionState(AgentState.Terminating, AgentState.Dead)
}

/// Transitions `Dead -> Reaped` as the agent task exits at teardown step 12.
export AgentSlot.MarkReaped(&self): bool {
    return self.TransitionState(AgentState.Dead, AgentState.Reaped)
}

/// Reclaims a `Reaped` slot back to `Free` after two watchdog scans (A24): unpublishes the occupant's signifier, then
/// publishes `Free`, so a free slot matches no handle and the clear can never land on the next occupant's signifier.
/// Safe with any number of reclaimers: the signifier's compare-exchange from the occupant's own value lets exactly one
/// through per occupant (C1u review R2). False when the slot is not reaped, another reclaimer got there first, or its
/// generation reached `MaxAgentGeneration` (the slot is retired).
export AgentSlot.ReclaimFree(&self): bool {
    // Read before the state: a `Reaped` read after this acquire load is this occupant's or a later one's (its spawn's
    // state CAS precedes the claim that published the signifier read here), and a later one's fails the clear below.
    old_sig := self.a24.Signifier()
    cur_gen := SignifierGen(old_sig)
    if old_sig == 0 || cur_gen >= MaxAgentGeneration {
        return false
    }
    // acquire; pairs with MarkReaped's CAS
    reaped := self.state.Load(atomic.Acquire)
    if (reaped & SlotStateMask) != StateCode(AgentState.Reaped) || (reaped & SlotClaimedBit) != 0 {
        return false
    }
    // Before `Free` is published, so no next occupant exists yet. Of several reclaimers, one passes per occupant.
    if !self.a24.ClearSignifier(old_sig) {
        return false
    }
    next_gen16 := Trunc[u32]((cur_gen +% 1) & 0xFFFF)
    desired := (next_gen16 << SlotGenShift) | StateCode(AgentState.Free)
    // acq_rel/acquire; pairs with the acquire state load and CAS in AcquireForSpawn: publishes the Free slot, its
    // signifier cleared, with its low 16-bit generation incremented. Of the slot's transitions only a reclaim leaves
    // Reaped, and only this one passed the clear, so the state is still `reaped`.
    return self.state.CompareExchange(reaped, desired, atomic.AcqRel, atomic.Acquire).ok
}

/// Acquires a cross-thread user count on this slot if `closed` is clear and `signifier == expected_sig`:
/// a linear guard, given back by its `Release` within one non-suspending step.
/// A poke never takes the count here: it goes through `Gate().Poke`.
export AgentSlot.TryAcquireUser(&self, expected_sig: u64): ?trusted.UserCount from self {
    return self.a24.TryAcquireUser(expected_sig)
}

/// Closes cross-thread access during teardown and spins until all active users drain.
export AgentSlot.CloseUsers(&self) {
    self.a24.CloseUsers()
}

/// Opens a new wait with sequence `seq` (`wait = (seq << 32) | Waiting`) generic over `S: sync.Sync`.
export AgentSlot.OpenWaitWith[S: sync.Sync](&self, s: mut S, seq: u32) {
    w := (u64(seq) << 32) | u64(WaitStatusCode(WaitStatus.Waiting))
    // release; pairs with notifier CompleteWait CAS and ReadWait Acquire load
    sync.Store(s, &self.wait, w, atomic.Release)
}

/// Atomically completes a wait matching `seq` from `Waiting` to `status` generic over `S: sync.Sync`.
/// Returns false if `seq` is stale or the wait already left `Waiting`.
export AgentSlot.CompleteWaitWith[S: sync.Sync](&self, s: mut S, seq: u32, status: WaitStatus): bool {
    expected := (u64(seq) << 32) | u64(WaitStatusCode(WaitStatus.Waiting))
    desired := (u64(seq) << 32) | u64(WaitStatusCode(status))
    // acq_rel; pairs with OpenWait Release store and ReadWait Acquire load
    cas := sync.CompareExchange(s, &self.wait, expected, desired, atomic.AcqRel, atomic.Acquire)
    return cas.ok
}

/// Reads the current `(seq, status)` wait word generic over `S: sync.Sync`.
export AgentSlot.ReadWaitWith[S: sync.Sync](&self, s: mut S): (seq: u32, status: WaitStatus) {
    // acquire; pairs with OpenWait and CompleteWait stores
    w := sync.Load(s, &self.wait, atomic.Acquire)
    seq := Trunc[u32](w >> 32)
    st := DecodeWaitStatus(Trunc[u32](w & 0xFFFF_FFFF))
    return (seq: seq, status: st)
}

/// Opens a new wait with sequence `seq` (`wait = (seq << 32) | Waiting`).
export AgentSlot.OpenWait(&self, seq: u32) {
    var s := sync.EngineSync.New()
    self.OpenWaitWith[sync.EngineSync](mut s, seq)
}

/// Atomically completes a wait matching `seq` from `Waiting` to `status`.
/// Returns false if `seq` is stale or the wait already left `Waiting`.
export AgentSlot.CompleteWait(&self, seq: u32, status: WaitStatus): bool {
    var s := sync.EngineSync.New()
    return self.CompleteWaitWith[sync.EngineSync](mut s, seq, status)
}

/// Reads the current `(seq, status)` wait word.
export AgentSlot.ReadWait(&self): (seq: u32, status: WaitStatus) {
    var s := sync.EngineSync.New()
    return self.ReadWaitWith[sync.EngineSync](mut s)
}

/// Number of 128-byte `AgentSlot` entries per committed registry block (`32 * 128 = 4096` bytes = 1 page).
export const RegistryBlockSlots: int = 32

/// Maximum slots per cluster registry (65,536 slots = 2,048 blocks).
export const RegistryMaxSlots: int = 65536

/// One 4 KiB page-sized block of 32 type-stable `AgentSlot`s and per-slot generation counters.
view struct RegistryBlock {
    slots: [32]AgentSlot
    generations: [32]atomic.Atomic[u64]
    reap_epoch: [32]atomic.Atomic[u64]
}

RegistryBlock.New(): RegistryBlock {
    var slots: [32]AgentSlot = [
        AgentSlot.New(), AgentSlot.New(), AgentSlot.New(), AgentSlot.New(),
        AgentSlot.New(), AgentSlot.New(), AgentSlot.New(), AgentSlot.New(),
        AgentSlot.New(), AgentSlot.New(), AgentSlot.New(), AgentSlot.New(),
        AgentSlot.New(), AgentSlot.New(), AgentSlot.New(), AgentSlot.New(),
        AgentSlot.New(), AgentSlot.New(), AgentSlot.New(), AgentSlot.New(),
        AgentSlot.New(), AgentSlot.New(), AgentSlot.New(), AgentSlot.New(),
        AgentSlot.New(), AgentSlot.New(), AgentSlot.New(), AgentSlot.New(),
        AgentSlot.New(), AgentSlot.New(), AgentSlot.New(), AgentSlot.New(),
    ]
    var gens: [32]atomic.Atomic[u64] = [
        atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1),
        atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1),
        atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1),
        atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1),
        atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1),
        atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1),
        atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1),
        atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1), atomic.Atomic[u64].New(1),
    ]
    var reaps: [32]atomic.Atomic[u64] = [
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
    ]
    for i in 0..RegistryBlockSlots {
        // relaxed; fresh block initialized before release-store of `committed_count`
        slots[i].state.Store(1 << SlotGenShift, atomic.Relaxed)
    }
    return RegistryBlock(slots: slots, generations: gens, reap_epoch: reaps)
}

MakeRegistryBlock(): RegistryBlock {
    return RegistryBlock.New()
}

/// Cluster-owned block-committed array of stable 128-byte `AgentSlot`s.
/// Reserves virtual space for 32-slot blocks up front and commits pages on demand via `trusted.BlockSlab` so
/// committed blocks never relocate while referenced, and every reader bounds slot indexes by `committed_count` (`Acquire`/`Release`).
export linear view struct AgentRegistry {
    cluster_id: atomic.Atomic[u32]
    max_slots: u32
    max_blocks: int
    slab: trusted.BlockSlab[RegistryBlock]
    committed_blocks: atomic.Atomic[u32]
    committed_count: atomic.Atomic[u32]
}

ClampRegistryCapacity(capacity: int): int {
    if capacity <= 0 {
        return 1
    }
    if capacity > RegistryMaxSlots {
        return RegistryMaxSlots
    }
    return capacity
}

/// Creates a cluster registry with capacity up to `capacity` (capped at `RegistryMaxSlots = 65,536`).
/// Commits only the initial block (up to `RegistryBlockSlots = 32` slots) up front; later blocks are committed on demand
/// via `CommitNextBlock` before publishing `committed_count`.
export AgentRegistry.New(a: &Arena, cluster_id: u32, capacity: int): OutOfMemory!AgentRegistry {
    _ = a
    max_cap := ClampRegistryCapacity(capacity)
    num_blocks := (max_cap + RegistryBlockSlots - 1) / RegistryBlockSlots
    first_slots := if max_cap < RegistryBlockSlots { max_cap } else { RegistryBlockSlots }
    slab := trusted.BlockSlab[RegistryBlock].New(Trunc[u32](num_blocks), MakeRegistryBlock()) else {
        fail OutOfMemory
    }
    return AgentRegistry(
        cluster_id: atomic.Atomic[u32].New(cluster_id),
        max_slots: Trunc[u32](max_cap),
        max_blocks: num_blocks,
        slab: slab,
        committed_blocks: atomic.Atomic[u32].New(1),
        committed_count: atomic.Atomic[u32].New(Trunc[u32](first_slots)),
    )
}

/// Creates a lazy cluster registry with capacity up to `capacity` (capped at `RegistryMaxSlots = 65,536`)
/// with `0` OS syscalls and `0` committed memory.
/// Block `0` is reserved and committed on the first `SpawnSlot` or `CommitNextBlock` call.
export AgentRegistry.NewLazy(cluster_id: u32, capacity: int): OutOfMemory!AgentRegistry {
    max_cap := ClampRegistryCapacity(capacity)
    num_blocks := (max_cap + RegistryBlockSlots - 1) / RegistryBlockSlots
    slab := trusted.BlockSlab[RegistryBlock].NewLazy(Trunc[u32](num_blocks)) else {
        fail OutOfMemory
    }
    return AgentRegistry(
        cluster_id: atomic.Atomic[u32].New(cluster_id),
        max_slots: Trunc[u32](max_cap),
        max_blocks: num_blocks,
        slab: slab,
        committed_blocks: atomic.Atomic[u32].New(0),
        committed_count: atomic.Atomic[u32].New(0),
    )
}

/// Releases the underlying block slab and all committed virtual memory.
export AgentRegistry.Close(self) {
    AgentRegistry(cluster_id: _, max_slots: _, max_blocks: _, slab, committed_blocks: _, committed_count: _) := self
    slab.Release()
}

/// Returns the number of committed slots currently visible to readers (`Acquire`).
export AgentRegistry.Capacity(&self): u32 {
    // acquire; pairs with Release store in `CommitNextBlock` bounding every reader's slot index
    return self.committed_count.Load(atomic.Acquire)
}

/// Returns the maximum capacity (slots) reserved for this registry.
export AgentRegistry.MaxCapacity(&self): u32 {
    return self.max_slots
}

/// Returns the number of committed 32-slot blocks (`Acquire`).
export AgentRegistry.CommittedBlocks(&self): u32 {
    // acquire; pairs with Release store in `CommitNextBlock`
    return self.committed_blocks.Load(atomic.Acquire)
}

AgentRegistry.GetBlock(&self, blk_idx: int): ?&RegistryBlock from self {
    if blk_idx < 0 || blk_idx >= self.max_blocks {
        return none
    }
    return self.slab.At(Trunc[u32](blk_idx))
}

PublishMonotonicMax(a: &atomic.Atomic[u32], val: u32) {
    // acquire; pairs with the acq_rel CAS in PublishMonotonicMax
    var cur := a.Load(atomic.Acquire)
    for cur < val {
        // acq_rel/acquire; pairs with the acquire load in PublishMonotonicMax
        res := a.CompareExchange(cur, val, atomic.AcqRel, atomic.Acquire)
        if res.ok {
            return
        }
        cur = res.value
    }
}

/// Commits the next uncommitted 32-slot block in virtual storage and publishes the raised `committed_count` (`Release`).
/// Returns `false` if the registry has already committed its full `MaxCapacity()`.
export AgentRegistry.CommitNextBlock(&self): OutOfMemory!bool {
    // acquire; pairs with Release stores in CommitNextBlock
    if self.committed_count.Load(atomic.Acquire) >= self.max_slots {
        return false
    }
    res := self.slab.CommitNext(MakeRegistryBlock) else {
        fail OutOfMemory
    }
    if !res.committed {
        return false
    }
    next_blk := res.blocks
    next_count_raw := next_blk *% Trunc[u32](RegistryBlockSlots)
    next_count := if next_count_raw > self.max_slots { self.max_slots } else { next_count_raw }
    PublishMonotonicMax(&self.committed_blocks, next_blk)
    PublishMonotonicMax(&self.committed_count, next_count)
    return true
}

/// Reassigns `cluster_id` and resets committed slots back to `Free` generation 1 when recycling a pre-allocated slot.
export AgentRegistry.ResetForCluster(&self, cluster_id: u32) {
    // release; pairs with Acquire loads in IdOf and LookupLive
    self.cluster_id.Store(cluster_id, atomic.Release)
    cap := Cast[int](self.Capacity())
    for i in 0..cap {
        if blk := self.GetBlock(i / RegistryBlockSlots) {
            off := i % RegistryBlockSlots
            old_sig := blk.slots[off].a24.Signifier()
            if old_sig != 0 {
                _ = blk.slots[off].a24.ClearSignifier(old_sig)
            }
            // relaxed; slot state reset while exclusively reclaimed between clusters
            blk.slots[off].state.Store(1 << SlotGenShift, atomic.Relaxed)
            // relaxed; slot flags reset while exclusively reclaimed between clusters
            blk.slots[off].flags.Store(0, atomic.Relaxed)
            // relaxed; slot run_since reset while exclusively reclaimed between clusters
            blk.slots[off].run_since.Store(0, atomic.Relaxed)
            // relaxed; slot deadline reset while exclusively reclaimed between clusters
            blk.slots[off].deadline.Store(0, atomic.Relaxed)
            // relaxed; slot soft_deadline reset while exclusively reclaimed between clusters
            blk.slots[off].soft_deadline.Store(0, atomic.Relaxed)
            // relaxed; generations reset while exclusively reclaimed between clusters
            blk.generations[off].Store(1, atomic.Relaxed)
            // relaxed; reap epoch reset while exclusively reclaimed between clusters
            blk.reap_epoch[off].Store(0, atomic.Relaxed)
        }
    }
}

AgentRegistry.EnsureFirstBlock(&self): OutOfMemory!void {
    // acquire; pairs with Release stores in EnsureFirstBlock and CommitNextBlock
    if self.committed_count.Load(atomic.Acquire) > 0 {
        return
    }
    res := self.slab.CommitFirst(MakeRegistryBlock) else {
        fail OutOfMemory
    }
    if res.blocks > 0 {
        first_raw := res.blocks *% Trunc[u32](RegistryBlockSlots)
        first_count := if first_raw > self.max_slots { self.max_slots } else { first_raw }
        PublishMonotonicMax(&self.committed_blocks, res.blocks)
        PublishMonotonicMax(&self.committed_count, first_count)
    }
}

/// Claims the next free committed slot in the registry for a new agent (04-agents.md 11.1): the claim carries the
/// agent's block, already published under its signifier (`IdOf` names it); none if every committed slot is taken.
/// When constructed lazily (`NewLazy`), commits block `0` on the first spawn without committing later blocks.
export AgentRegistry.SpawnSlot(&self, can_block: bool, is_pool: bool): ?trusted.SpawnClaim from self {
    var cap := Cast[int](self.Capacity())
    if cap == 0 {
        self.EnsureFirstBlock() else {
            return none
        }
        cap = Cast[int](self.Capacity())
    }
    for i in 0..cap {
        blk_idx := i / RegistryBlockSlots
        local_idx := i % RegistryBlockSlots
        if blk := self.GetBlock(blk_idx) {
            slot := &blk.slots[local_idx]
            next_gen := &blk.generations[local_idx]
            if claim := slot.AcquireRegistered(Trunc[u32](i), next_gen, can_block, is_pool) {
                return some(claim)
            }
        }
    }
    return none
}

/// The identity of the agent a claim of this registry names.
export AgentRegistry.IdOf(&self, claim: &trusted.SpawnClaim): AgentId {
    sig := claim.Signifier()
    // acquire; pairs with Release store in ResetForCluster
    cid := self.cluster_id.Load(atomic.Acquire)
    return NewAgentId(cid, SignifierSlot(sig), sig)
}

/// Returns a shared borrow of slot `idx` if within committed bounds, else `none` (`CS17`).
export AgentRegistry.Slot(&self, idx: u32): ?&AgentSlot from self {
    cap := self.Capacity()
    if idx >= cap {
        return none
    }
    blk_idx := Cast[int](idx) / RegistryBlockSlots
    local_idx := Cast[int](idx) % RegistryBlockSlots
    blk := self.GetBlock(blk_idx) else {
        return none
    }
    return some(&blk.slots[local_idx])
}

/// Returns a shared borrow of slot `idx`'s generation atomic if within committed bounds, else `none`.
export AgentRegistry.Generation(&self, idx: u32): ?&atomic.Atomic[u64] from self {
    cap := self.Capacity()
    if idx >= cap {
        return none
    }
    blk_idx := Cast[int](idx) / RegistryBlockSlots
    local_idx := Cast[int](idx) % RegistryBlockSlots
    blk := self.GetBlock(blk_idx) else {
        return none
    }
    return some(&blk.generations[local_idx])
}

/// Looks up a live slot matching `id` (`cluster`, `slot`, and current `signifier`).
export AgentRegistry.LookupLive(&self, id: AgentId): ?&AgentSlot from self {
    // acquire; pairs with Release store in ResetForCluster
    if id.cluster != self.cluster_id.Load(atomic.Acquire) {
        return none
    }
    s := self.Slot(id.slot) else { return none }
    if s.ReadSignifier() != id.signifier || id.signifier == 0 {
        return none
    }
    return some(s)
}

/// Watchdog two-scan reclamation: records `scan_epoch` the first time a `Reaped`
/// slot is observed, and calls `ReclaimFree()` (`Reaped -> Free`) once `scan_epoch >= first_seen + 2` (two complete scans).
export AgentRegistry.SweepReaped(&self, scan_epoch: u64): u32 {
    if scan_epoch == 0 {
        return 0
    }
    cap := Cast[int](self.Capacity())
    var reclaimed: u32 = 0
    for i in 0..cap {
        blk_idx := i / RegistryBlockSlots
        local_idx := i % RegistryBlockSlots
        if blk := self.GetBlock(blk_idx) {
            slot := &blk.slots[local_idx]
            if slot.ReadState() != AgentState.Reaped {
                continue
            }
            seen := &blk.reap_epoch[local_idx]
            // acquire; pairs with release/acq_rel updates on this slot's reap epoch
            prev := seen.Load(atomic.Acquire)
            if prev == 0 {
                // acq_rel/acquire; pairs with Acquire loads in SweepReaped
                _ = seen.CompareExchange(0, scan_epoch, atomic.AcqRel, atomic.Acquire)
                continue
            }
            if scan_epoch >= prev +% 2 {
                if slot.ReclaimFree() {
                    // release; pairs with Acquire loads in SweepReaped
                    seen.Store(0, atomic.Release)
                    reclaimed = reclaimed +% 1
                }
            }
        }
    }
    return reclaimed
}
