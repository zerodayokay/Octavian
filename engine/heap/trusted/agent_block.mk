// Why: an agent's Cx, cross-task poke record, interrupt tail, and poke counters must live in one committed trusted page with linear cross-task lifetime guards.
// What: Poke, PokeCounts, AgentTail, AgentGate, UserCount, SpawnClaim, AgentBlock, Agent, NoSend, BlockSlab, and layout/poke constants.
// How: places Poke directly before Cx in an isolated reservation so no Mk type joins them, gates cross-task pokes behind UserCount reference counts with SeqCst/AcqRel drain on teardown, and provides BlockSlab for demand-committed arrays.

import cx
import oct_base.sync
import oct_platform.vm
import std.atomic
import std.math
import std.mem
import std.raw
import stdrt = std.runtime

// The agent block: one committed trusted page per agent, laid out as:
// agent, laid out
//   [0, 16)                     Poke        the two words another task writes (CT11.7), at a fixed offset before the Cx
//   [16, 16 + CxSize)           cx.Cx       agent-only plain words (CT1)
//   [BlockTailOffset, ...)      AgentTail   the agent record's words the interrupt hook reaches (sticky TERM, yield)
//   [BlockCountsOffset, ...)    PokeCounts  the `poke-count` hook's counts, written by pokers and the agent
// No Mk type encloses the Poke with the Cx or the tail (cx-poke-split C1): the block is not a Mk value, and the agent
// holds references to each part through `Agent`, minted only by `AgentBlock.Split`. Another task reaches the block
// only through `AgentGate.Poke`, which takes A24's users count, pokes, wakes and releases in one step (K2); no poke
// reference or address leaves this module, and a users count leaves it only as a `UserCount`, which only the gate
// mints and only its holder's `Release` ends.

/// `native_limit`'s poked value: every JIT prologue's limit check fails on it (CT11.2, CT11.7).
export const PokedNativeLimit: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// The number of interrupt bits assigned by the execution layer, which `PokeCounts` counts one by one.
export const PokeCountBits: int = 9

// Every bit of `interrupt`: a poll's "anything pending" test.
const PokeAllBits: u32 = 0xFFFF_FFFF

/// Bit 63 of `AgentGate.users`: set during teardown to refuse new cross-task users.
export const UsersClosedBit: u64 = 0x8000_0000_0000_0000

/// Mask of the 63-bit cross-task user count in `AgentGate.users`.
export const UsersCountMask: u64 = 0x7FFF_FFFF_FFFF_FFFF

// The gate's block word while a claim builds the block: nonzero, so a second claim is refused, and never a page
// address, so a poke under a matching count (impossible while the signifier is 0) would still touch nothing.
const BlockClaiming: u64 = 1

/// The poke record: `native_limit` (u64, +0) and `interrupt` (u32, +8).
/// The last word (+12) records a consumed TERM for shared polls on the agent's own task.
/// All three words are accessed atomically. The Cx still starts at +16 (cx-poke-split C4).
/// The fields are private and it has no methods outside this module: a poker reaches it only through `AgentGate.Poke`,
/// the agent through its `Agent` or its `AgentPoke` (K3). It is not Share (`ns`, zero-size, no offset moves), so no
/// reference to it crosses to another task (enforced by compile-fail test `agentblk_send_poke`).
export view struct Poke {
    native_limit: atomic.Atomic[u64]
    interrupt: atomic.Atomic[u32]
    term_taken: atomic.Atomic[u32]
    ns: [0]*u8
}

// True when one of `bits` is pending: the polls' fast path, one relaxed load (CT11.2, RY4).
Poke.Has(&self, bits: u32): bool {
    // relaxed; a stale zero is caught at the next poll, and the take's exchange acquires the pokes it takes
    return (self.interrupt.Load(atomic.Relaxed) & bits) != 0
}

/// Size of the poke record in bytes (16).
export const PokeSize: int = SizeOf[Poke]()

/// Byte offset of `native_limit` inside the poke record (0).
export const PokeOffNativeLimit: int = mem.OffsetOf[Poke]("native_limit")

/// Byte offset of `interrupt` inside the poke record (8).
export const PokeOffInterrupt: int = mem.OffsetOf[Poke]("interrupt")

/// The poke record's offset from the agent's Cx: it ends where the Cx begins (CT1).
export const PokeFromCx: int = -PokeSize

/// Per-bit counts of the `poke-count` hook: bits raised (newly set by a poke or a
/// `Defer`) and bits handled (taken by an exchange, those `TERM` drops included). Once nothing is pending the two are
/// equal. They live in the agent block's shared part, so a poker counts what it raised under its users count.
export view struct PokeCounts {
    on: atomic.Atomic[u32]
    raised: [PokeCountBits]atomic.Atomic[u64]
    handled: [PokeCountBits]atomic.Atomic[u64]
}

ZeroCounters(): [PokeCountBits]atomic.Atomic[u64] {
    return [
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
    ]
}

// Adds one to each counter of `counters` whose bit is set in `bits`; bits past the ninth are not counted.
CountBits(counters: &[PokeCountBits]atomic.Atomic[u64], bits: u32) {
    var rest := bits & ((Cast[u32](1) << Cast[u32](PokeCountBits)) - 1)
    for rest != 0 {
        i := math.TrailingZeros32(rest)
        // relaxed; counters are read only after the tasks that count have finished
        _ = counters[i].FetchAdd(1, atomic.Relaxed)
        rest &= rest - 1
    }
}

/// True while the agent runs with `poke-count` on.
export PokeCounts.Counting(&self): bool {
    // relaxed; set once by the agent before any task pokes it (Agent.CountPokes)
    return self.on.Load(atomic.Relaxed) != 0
}

// Counts `bits` as raised while the hook is on.
PokeCounts.Raise(&self, bits: u32) {
    if self.Counting() {
        CountBits(&self.raised, bits)
    }
}

// Counts `bits` as handled while the hook is on.
PokeCounts.Handle(&self, bits: u32) {
    if self.Counting() {
        CountBits(&self.handled, bits)
    }
}

/// The number of times bit `bit` (0 to 8) was raised; 0 for any other index.
export PokeCounts.RaisedOf(&self, bit: int): u64 {
    if bit < 0 || bit >= PokeCountBits {
        return 0
    }
    // relaxed; read after the counting tasks have finished
    return self.raised[bit].Load(atomic.Relaxed)
}

/// The number of times bit `bit` (0 to 8) was handled; 0 for any other index.
export PokeCounts.HandledOf(&self, bit: int): u64 {
    if bit < 0 || bit >= PokeCountBits {
        return 0
    }
    // relaxed; read after the counting tasks have finished
    return self.handled[bit].Load(atomic.Relaxed)
}

/// The total bits raised and handled, summed over the nine bits.
export PokeCounts.Totals(&self): (raised: u64, handled: u64) {
    var r: u64 = 0
    var h: u64 = 0
    for i in 0..PokeCountBits {
        r +%= self.RaisedOf(i)
        h +%= self.HandledOf(i)
    }
    return (raised: r, handled: h)
}

/// The agent record's words that the interrupt hook reaches through the agent's views: the sticky
/// terminate bit and the agent's `yield` hook with its count. Agent-only:
/// another task never touches them, since it is neither Send nor Share (`ns`, zero-size; neg cases
/// `agentblk_send_tail`, `agentblk_share_tail`).
export view struct AgentTail {
    term_sticky: bool
    yield_ctx: uint
    yield_fn: ?fn(uint): void
    yields: u64
    ns: [0]*u8
}

/// True once the agent has taken `TERM`: the sticky terminate bit, never cleared.
export AgentTail.Terminated(&self): bool {
    return self.term_sticky
}

/// Sets the sticky terminate bit; every later take answers `TERM`.
export AgentTail.MarkTerminated(mut self) {
    self.term_sticky = true
}

/// Installs the agent's `yield` hook, so Ray's polls yield through it as the event loop does.
export AgentTail.SetYieldHook(mut self, ctx: uint, f: fn(uint): void) {
    self.yield_ctx = ctx
    self.yield_fn = some(f)
}

/// Yields the carrier through the installed hook and counts it; false when no hook is installed.
export AgentTail.Yield(mut self): bool {
    f := self.yield_fn else {
        return false
    }
    self.yields += 1
    f(self.yield_ctx)
    return true
}

/// The number of yields made through the hook.
export AgentTail.YieldCount(&self): u64 {
    return self.yields
}

/// Byte offset of the agent's Cx in its block: right after the poke record (CT1).
export const BlockCxOffset: u64 = 16

/// Byte offset of the agent tail in the block.
export const BlockTailOffset: u64 = BlockCxOffset + Cast[u64](SizeOf[cx.Cx]())

/// Byte offset of the poke counts in the block.
export const BlockCountsOffset: u64 = (BlockTailOffset + Cast[u64](SizeOf[AgentTail]()) + 7) & ~Cast[u64](7)

/// Bytes the block uses; one committed page holds them (the block's test checks it).
export const BlockBytes: u64 = BlockCountsOffset + Cast[u64](SizeOf[PokeCounts]())

/// Gate part of an agent's registry slot: the cross-task users count, the signifier, the park
/// `Waker` and the address of the occupant's block, in one object so a count taken on one slot can never be paired with
/// another slot's block. `oct_exec.agents.AgentSlot` holds it at slot offset 48 (users 48, signifier 56, park 64, the
/// block 72). Only `Claim` publishes a block and only `AgentBlock.Free` unpublishes it.
export view struct AgentGate {
    users: atomic.Atomic[u64]
    sig: atomic.Atomic[u64]
    park: stdrt.Waker
    reserved: u32
    block: atomic.Atomic[u64]
}

/// An unused gate: no block, signifier 0, count 0.
export AgentGate.New(): AgentGate {
    return AgentGate(
        users: atomic.Atomic[u64].New(0),
        sig: atomic.Atomic[u64].New(0),
        park: stdrt.Waker.New(),
        reserved: 0,
        block: atomic.Atomic[u64].New(0),
    )
}

/// The occupant's signifier, or 0 while no agent is published.
export AgentGate.Signifier(&self): u64 {
    // acquire; pairs with Claim's release store of the signifier
    return self.sig.Load(atomic.Acquire)
}

/// Unpublishes the signifier `old` (nonzero) as the slot returns to `free`: one compare-exchange from
/// `old` to 0. Registry signifiers are unique per slot generation, so racing reclaimers can clear only the
/// occupant they read. False when `old` is zero or no longer matches.
export AgentGate.ClearSignifier(&self, old: u64): bool {
    if old == 0 {
        return false
    }
    // release; pairs with the acquire signifier loads in Signifier and TryAcquireUser, as Claim's stores do. Relaxed
    // on failure: a failed clear writes nothing, and its caller reads nothing it published
    return self.sig.CompareExchange(old, 0, atomic.Release, atomic.Relaxed).ok
}

/// The slot's park `Waker`.
export AgentGate.ParkWaker(&self): &stdrt.Waker from self {
    return &self.park
}

/// Wakes the slot's park `Waker`, safe from any task or foreign OS thread.
export AgentGate.WakePark(&self) {
    self.park.Wake()
}

/// One cross-task user count held on a gate. Only `AgentGate.TryAcquireUser`
/// mints one and only `Release` consumes it, so a count is given back exactly once, by its holder: no code can end
/// another task's count early. Dropping the guard is E0402, and an arena container refuses to store it (E0701).
/// The borrow (`from`) ties the guard to the gate. The count keeps the page live until the guard releases it.
/// Not Send or Share (`ns`): use it on the task that took it, without yielding. One word.
export linear view struct UserCount {
    gate: &AgentGate
    ns: [0]*u8
}

/// Takes one cross-task user count when `closed` is clear and the signifier is `sig`.
/// A24). A reservation can only start while `closed` is clear. If its signifier re-check fails, it releases the
/// reservation and returns none. Release a returned guard within one non-suspending step.
export AgentGate.TryAcquireUser(&self, sig: u64): ?UserCount from self {
    if sig == 0 {
        return none
    }
    for {
        // acquire; pairs with CloseUsers' FetchOr, Claim's reopen and UserCount.Release's FetchSub
        u := self.users.Load(atomic.Acquire)
        if (u & UsersClosedBit) != 0 {
            return none
        }
        // acquire; pairs with Claim's release store of the signifier
        if self.sig.Load(atomic.Acquire) != sig {
            return none
        }
        // acq_rel; pairs with CloseUsers' FetchOr (a CAS over a closed word fails), Claim's reopen (a CAS that reads it
        // sees the signifier Claim cleared before it, so the re-check below refuses a stale handle) and
        // UserCount.Release
        cas := self.users.CompareExchange(u, u +% 1, atomic.AcqRel, atomic.Acquire)
        if !cas.ok {
            continue
        }
        // acquire; pairs with Claim's release store of the signifier: re-checks it after the increment, catching a reuse
        // between the load and the CAS (step 2)
        if self.sig.Load(atomic.Acquire) != sig {
            // release; pairs with the acquire users loads in CloseUsers: balances the speculative increment
            _ = self.users.FetchSub(1, atomic.Release)
            return none
        }
        return some(UserCount(gate: self, ns: []))
    }
}

/// Gives the count back.
export UserCount.Release(self) {
    UserCount(gate, ns: _) := self
    // release; pairs with the acquire users loads in CloseUsers and TryAcquireUser: the holder's accesses to the
    // block happen before the drain sees the count go
    _ = gate.users.FetchSub(1, atomic.Release)
}

/// Teardown drain: sets `closed`, then spins with no yield until the count drains, so
/// no new reservation succeeds while closed. It waits for every outstanding reservation, including one still
/// rechecking its signifier. The calling task must hold no count of this gate. Idempotent for one occupant.
export AgentGate.CloseUsers(&self) {
    // acq_rel; pairs with the acquire users load and acq_rel CAS in TryAcquireUser: refuses every later user
    _ = self.users.FetchOr(UsersClosedBit, atomic.AcqRel)
    // No round limit: a holder's thread may be descheduled, and the page must remain live until it releases.
    for {
        // acquire; pairs with UserCount.Release's release FetchSub, so the users' accesses to the block happen before
        // this
        if (self.users.Load(atomic.Acquire) & UsersCountMask) == 0 {
            return
        }
        atomic.Pause()
    }
}

/// Cross-task poke: under one users count taken while the signifier
/// is `sig`, `interrupt |= bits` then all ones into `native_limit`, the raised bits counted by `poke-count`, then
/// `Wake` on the park `Waker`, then the count released. False when the slot is closed, reused or empty. Generic over
/// the atomics interface so deterministic scheduler tests run it; the count's own words are the engine's.
export AgentGate.Poke[S: sync.Sync](&self, s: mut S, sig: u64, bits: u32): bool {
    {
        count := self.TryAcquireUser(sig) else {
            return false
        }
        defer count.Release()
        // acquire; pairs with Claim's release store of the block, made before the signifier this count matched
        base := self.block.Load(atomic.Acquire)
        if base > BlockClaiming {
            p := PokeAt(base)
            CountsAt(base).Raise(PokeWords(mut *s, p, bits))
        }
        self.park.Wake()
    }
    return true
}

// `interrupt |= bits`, then all ones into `native_limit`; the bits this raised (those not already pending).
PokeWords[S: sync.Sync](s: mut S, p: &Poke, bits: u32): u32 {
    // OCT: SeqCst where CT11.7 says release and acquire (agents-interrupts Q2): with the take's restore and exchange
    // also SeqCst, either the take's exchange follows this `or`, or this store follows the take's restore, so a racing
    // take never leaves `native_limit` restored over a pending bit.
    // seq_cst; pairs with the take's exchange, which takes these bits and what the poker wrote before them
    prev := sync.FetchOr32(mut *s, &p.interrupt, bits, atomic.SeqCst)
    // seq_cst; pairs with the take's restore: after this `or` in the total order, so a racing restore cannot hide it
    sync.Store(mut *s, &p.native_limit, PokedNativeLimit, atomic.SeqCst)
    return bits & ~prev
}

// CT11.7's take: restores `native_limit` from `stack_limit`, then `exchange(interrupt, 0)`. A poke landing after the
// exchange leaves `native_limit` all ones, so it is handled at the next check.
TakeWords[S: sync.Sync](s: mut S, p: &Poke, stack_limit: u64): u32 {
    // seq_cst; pairs with the limit store in PokeWords: before this exchange in the total order
    sync.Store(mut *s, &p.native_limit, stack_limit, atomic.SeqCst)
    // seq_cst; pairs with the `or` in PokeWords: takes every poke ordered before it, and what the poker wrote before it
    return sync.Swap32(mut *s, &p.interrupt, 0, atomic.SeqCst)
}

// The poke record of the block at `base`.
PokeAt(base: u64): &Poke {
    return RawContextRef[Poke](Trunc[uint](base))
}

// The poke counts of the block at `base`.
CountsAt(base: u64): &PokeCounts {
    return RawContextRef[PokeCounts](Trunc[uint](base +% BlockCountsOffset))
}

// Reserves and commits one page and writes the poke record, a zero Cx, the tail and the counts into it.
NewBlockMemory(): vm.Error!(res: vm.Reservation, base: u64) {
    res := try vm.Reservation.ReserveRegion(vm.GranuleAlign)
    res.Commit(0, vm.PageBytes) else err {
        res.Release()
        fail err
    }
    base := res.Base()
    InitBlock(base)
    return (res: res, base: base)
}

// Writes the block's four parts into the fresh page at `base`.
InitBlock(base: u64) {
    RawWrite[Poke](base, Poke(
        native_limit: atomic.Atomic[u64].New(0),
        interrupt: atomic.Atomic[u32].New(0),
        term_taken: atomic.Atomic[u32].New(0),
        ns: [],
    ))
    RawWrite[cx.Cx](base +% BlockCxOffset, cx.NewCx())
    RawWrite[AgentTail](base +% BlockTailOffset, AgentTail(
        term_sticky: false,
        yield_ctx: 0,
        yield_fn: none,
        yields: 0,
        ns: [],
    ))
    RawWrite[PokeCounts](base +% BlockCountsOffset, PokeCounts(
        on: atomic.Atomic[u32].New(0),
        raised: ZeroCounters(),
        handled: ZeroCounters(),
    ))
}

/// A claim on a free registry slot for one new agent (K5): the agent's block already built and published in the
/// slot's gate, block before signifier (K8), so a message or poke sent from the spawn on is delivered. Linear and
/// `Send`: the spawner hands it to the agent's task, which turns it into the agent's `AgentBlock` (K6).
export linear view struct SpawnClaim {
    res: vm.Reservation
    base: u64
    gate: &AgentGate
}

/// Claims this gate for a new agent named `sig`: refused (none) while a block is published here, so
/// a live agent is never taken over (slot_hijack, K5), for a zero `sig`, or when the page cannot be committed. Builds
/// the block, reopens the users count while the signifier is 0, then publishes the block and then the signifier (K8).
export AgentGate.Claim(&self, sig: u64): ?SpawnClaim from self {
    if sig == 0 {
        return none
    }
    // acq_rel/acquire; pairs with AgentBlock.Free's release store of 0: the gate is free only after the last block's
    // users drained, and this CAS makes the claimer its only builder
    cas := self.block.CompareExchange(0, BlockClaiming, atomic.AcqRel, atomic.Acquire)
    if !cas.ok {
        return none
    }
    // release; pairs with TryAcquireUser's acquire loads: no stale handle matches while the count reopens
    self.sig.Store(0, atomic.Release)
    mem := NewBlockMemory() else {
        // release; pairs with the next Claim's CAS: gives the gate back, its count as the last teardown left it
        // (closed, so no stale poker's increment can land on it), or a fresh gate's 0, which no handle has matched
        self.block.Store(0, atomic.Release)
        return none
    }
    (res, base) := mem
    // release; pairs with TryAcquireUser's acquire load and CAS: reopens the count closed by the last occupant's
    // teardown after the commit. Every write is a read-modify-write, preserving each user's increment and the
    // release sequences that let the drain acquire every user's decrement
    _ = self.users.FetchAnd(UsersCountMask, atomic.Release)
    // release; pairs with Poke's acquire load of the block, made under a count that matched the signifier below
    self.block.Store(base, atomic.Release)
    // release; pairs with TryAcquireUser's acquire loads: publishes the agent after its block
    self.sig.Store(sig, atomic.Release)
    return some(SpawnClaim(res: res, base: base, gate: self))
}

/// The signifier the claim published.
export SpawnClaim.Signifier(&self): u64 {
    return self.gate.Signifier()
}

/// Gives the claim up when the agent never starts: as `AgentBlock.Free`.
export SpawnClaim.Abandon(self): u32 {
    SpawnClaim(res, base, gate) := self
    return ReleaseBlock(res, base, some(gate))
}

/// An agent's block: its unique owner, linear, with private fields, made only from a `SpawnClaim`
/// (or unpublished, for an agent no other task can name) and not `Send` (K6: the agent's own task makes it from its
/// claim). Its parts are reached only through `Split`.
export linear view struct AgentBlock {
    res: vm.Reservation
    base: u64
    gate: ?&AgentGate
    nosend: *u8
}

/// The agent's block from its claim, on the agent's own task (K5, K6).
export AgentBlock.New(claim: SpawnClaim): AgentBlock from claim {
    SpawnClaim(res, base, gate) := claim
    return AgentBlock(res: res, base: base, gate: some(gate), nosend: raw.Null[u8]())
}

/// A block published in no slot: no other task can poke it (the shell's and the tests' lone agents).
export AgentBlock.NewUnpublished(): vm.Error!AgentBlock {
    (res, base) := try NewBlockMemory()
    return AgentBlock(res: res, base: base, gate: none, nosend: raw.Null[u8]())
}

/// The block's poke counts, readable while no `Agent` of it lives.
export AgentBlock.Counts(&self): &PokeCounts from self {
    return CountsAt(self.base)
}

/// The agent's views of its block for its run, from one `mut self` borrow (cx-poke-split C2): the only `mut` references
/// to the Cx and the tail, beside shared references to the poke record and the counts.
export AgentBlock.Split(mut self): Agent from self {
    base := self.base
    unsafe "invariant: base + 16 is the initialised Cx and base + BlockTailOffset the initialised tail, disjoint from each other and from the poke record and counts, of a committed page this block owns; self is borrowed mut for the views' life, so no other mut reference to the Cx or the tail exists; established by: InitBlock" {
        return Agent(
            c: mut *raw.FromAddr[cx.Cx](Trunc[uint](base + BlockCxOffset)),
            p: PokeAt(base),
            t: mut *raw.FromAddr[AgentTail](Trunc[uint](base + BlockTailOffset)),
            sh: CountsAt(base),
            nosend: raw.Null[u8](),
        )
    }
}

/// Ends the agent's block (A24, cx-poke-split C6): closes the users count and waits for it to drain (the freeing task
/// must hold no count), takes the bits raised since the agent's last take with a final exchange, then unpublishes
/// the block and releases the page. Returns those leftover bits. The slot's signifier stays until the slot is
/// reclaimed (`AgentGate.ClearSignifier`, before it returns to `free`), whose generation it carries.
export AgentBlock.Free(self): u32 {
    AgentBlock(res, base, gate, nosend: _) := self
    return ReleaseBlock(res, base, gate)
}

// Free's steps for a block or an abandoned claim.
ReleaseBlock(res: vm.Reservation, base: u64, gate: ?&AgentGate): u32 {
    if g := gate {
        g.CloseUsers()
    }
    // seq_cst; pairs with PokeWords' `or`: the last exchange takes the bits raised after the agent's last take, now that no
    // poker remains
    left := PokeAt(base).interrupt.Swap(0, atomic.SeqCst)
    if g := gate {
        // release; pairs with Claim's acquire CAS: the gate may take a new block only after this one's users drained
        g.block.Store(0, atomic.Release)
    }
    res.Release()
    return left
}

/// A field that keeps its holder on the agent's task (K6): it holds a raw pointer, so a type with one is not Send.
/// `roots.Heap` holds one beside its Cx and token, which are not Send themselves, so the Heap stays put if either
/// marker is ever dropped.
export struct NoSend {
    p: *u8
}

/// The marker.
export NoSend.New(): NoSend {
    return NoSend(p: raw.Null[u8]())
}

/// The agent's views of its block: the Cx and the tail `mut`, the poke record and the counts
/// shared. Minted only by `AgentBlock.Split` (K4), not `Send` (K6). `roots.Heap` holds them for a job's run, and the
/// hooks block's interrupt and Ray entries receive them (`InterruptHooks`, `ExecHooks`).
export view struct Agent {
    c: mut cx.Cx
    p: &Poke
    t: mut AgentTail
    sh: &PokeCounts
    nosend: *u8
}

/// The same views re-lent from one `mut self` borrow, for a hook entry that takes them by value (K7: `?fn(uint,
/// Agent)`. Only an `Agent` makes another, so the views stay unforgeable.
export Agent.Lend(mut self): Agent from self {
    return Agent(c: mut *self.c, p: self.p, t: mut *self.t, sh: self.sh, nosend: raw.Null[u8]())
}

/// The agent's Cx, shared.
export Agent.Cx(&self): &cx.Cx from self {
    return &*self.c
}

/// The agent's Cx, exclusive.
export Agent.CxMut(mut self): mut cx.Cx from self {
    return mut *self.c
}

/// The agent's poke token (`AgentPoke`), for a holder of the Cx apart from these views (an environment, a
/// Heap). `from self.p`: the token borrows the block, not these views, so a caller may keep it while it lends the
/// views `mut` (K1; agent-block probe neg\poke_from_self).
export Agent.AgentPoke(&self): AgentPoke from self.p, self.sh {
    return AgentPoke(p: self.p, sh: self.sh)
}

/// The agent tail, shared.
export Agent.Tail(&self): &AgentTail from self {
    return &*self.t
}

/// The agent tail, exclusive.
export Agent.TailMut(mut self): mut AgentTail from self {
    return mut *self.t
}

/// The block's poke counts.
export Agent.Counts(&self): &PokeCounts from self.sh {
    return self.sh
}

/// Turns the `poke-count` hook on for this agent, before any task pokes it.
export Agent.CountPokes(&self) {
    // relaxed; published to pokers by the scope that starts them after this call
    self.sh.on.Store(1, atomic.Relaxed)
}

/// True when an interrupt bit is pending (the polls' fast path, CT11.2).
export Agent.Pending(&self): bool {
    return self.p.Has(PokeAllBits)
}

/// Bit 0 is TERM. Once consumed it is never deferred.
export const TermInterruptMask: u32 = 1 << 0

/// CT11.7's take, counted by `poke-count`: restores `native_limit` from the Cx's `stack_limit`, then exchanges
/// `interrupt` with 0, returning the bits taken.
export Agent.Take[S: sync.Sync](&self, s: mut S): u32 {
    taken := TakeWords(mut *s, self.p, self.c.stack_limit)
    if (taken & TermInterruptMask) != 0 {
        // relaxed; this task alone takes interrupts and polls the consumed bit.
        self.p.term_taken.Store(1, atomic.Relaxed)
    }
    self.sh.Handle(taken)
    return taken
}

/// `Defer(bits)`: writes back bits a take could not act on, by the poke's own protocol, so
/// the next check raises them again; counted by `poke-count`. Never called with `TERM` (16.3). Returns the bits raised.
export Agent.Defer[S: sync.Sync](&self, s: mut S, bits: u32): u32 {
    raised := PokeWords(mut *s, self.p, bits)
    self.sh.Raise(raised)
    return raised
}

/// Sets the agent's real native stack limit at its start, on its own task (CT1.7): `stack_limit` and its copy
/// `native_limit`. A poke may already have landed (the block is published at the spawn), so the store is followed by
/// a check of `interrupt` in the poke's own total order: a pending bit puts the poked value back.
export Agent.SetStackLimit(mut self, limit: u64) {
    StartLimitWords(mut *self.c, self.p, limit)
}

// SetStackLimit's words, for the views and for a checked pair (`StartStackLimit`).
StartLimitWords(c: mut cx.Cx, p: &Poke, limit: u64) {
    c.stack_limit = limit
    // seq_cst; pairs with PokeWords' limit store: if it is ordered before this store, its `or` is too and the load
    // below sees it
    p.native_limit.Store(limit, atomic.SeqCst)
    // seq_cst; pairs with PokeWords' `or`: a poke ordered after this load stores the poked limit itself
    if p.interrupt.Load(atomic.SeqCst) != 0 {
        // seq_cst; pairs with TakeWords' restore: puts back the poked value the store above may have hidden
        p.native_limit.Store(PokedNativeLimit, atomic.SeqCst)
    }
}

/// The current `native_limit` (tests and the checking bins read it; the JIT tiers compare against it, CT11.2).
export Agent.NativeLimit(&self): u64 {
    // relaxed; a read of the agent's own word
    return self.p.native_limit.Load(atomic.Relaxed)
}

SlabWriteAt[T](addr: u64, val: T) {
    RawWrite[T](addr, val)
}

/// Linear virtual-memory reservation state guarded by `BlockSlab.commit_lock`.
linear struct SlabCommitState {
    res: ?vm.Reservation
}

/// Demand-committed, address-stable virtual-memory slab of non-linear `T` blocks.
/// Reserves `max_blocks` page-rounded strides lazily (or up front via `New`) and commits blocks one stride at a time
/// under `commit_lock`. Readers bound block indices with an `Acquire` load of `committed_blocks`.
export linear view struct BlockSlab[T] {
    base: atomic.Atomic[u64]
    stride: u64
    reserve_bytes: u64
    max_blocks: u32
    committed_blocks: atomic.Atomic[u32]
    // lock BlockSlab commit lock
    commit_lock: atomic.Spin[SlabCommitState]
    marker: [0]&T
}

SlabLayout[T](max_blocks: u32): vm.Error!(stride: u64, reserve_bytes: u64) {
    elem_bytes := Cast[u64](SizeOf[T]())
    elem_align := Cast[u64](AlignOf[T]())
    if max_blocks == 0 || elem_bytes == 0 || elem_align == 0 || elem_align > vm.PageBytes {
        fail vm.Misaligned
    }
    if elem_bytes > 0x7FFF_FFFF_FFFF_FFFF -% (vm.PageBytes -% 1) {
        fail vm.RangeError
    }
    stride := (elem_bytes +% (vm.PageBytes -% 1)) & ~(vm.PageBytes -% 1)
    mul := math.MulOverflow[u64](u64(max_blocks), stride)
    if mul.overflow || mul.value > 0x7FFF_FFFF_FFFF_FFFF -% (vm.GranuleAlign -% 1) {
        fail vm.RangeError
    }
    reserve_bytes := (mul.value +% (vm.GranuleAlign -% 1)) & ~(vm.GranuleAlign -% 1)
    if reserve_bytes == 0 || reserve_bytes > 0x7FFF_FFFF_FFFF_FFFF {
        fail vm.RangeError
    }
    return (stride: stride, reserve_bytes: reserve_bytes)
}

/// Constructs a lazy `BlockSlab[T]` with `0` OS syscalls and `0` committed memory.
/// Virtual space for `max_blocks` strides is reserved on the first `CommitNext` / `CommitFirst`.
export BlockSlab[T].NewLazy(max_blocks: u32): vm.Error!BlockSlab[T] {
    lay := try SlabLayout[T](max_blocks)
    return BlockSlab[T](
        base: atomic.Atomic[u64].New(0),
        stride: lay.stride,
        reserve_bytes: lay.reserve_bytes,
        max_blocks: max_blocks,
        committed_blocks: atomic.Atomic[u32].New(0),
        commit_lock: atomic.Spin[SlabCommitState].New(SlabCommitState(res: none)),
        marker: [],
    )
}

/// Reserves `max_blocks` strides of `T` and commits and initializes block `0`.
export BlockSlab[T].New(max_blocks: u32, init0: T): vm.Error!BlockSlab[T] {
    lay := try SlabLayout[T](max_blocks)
    res := try vm.Reservation.ReserveRegion(lay.reserve_bytes)
    res.Commit(0, lay.stride) else err {
        res.Release()
        fail err
    }
    base := res.Base()
    SlabWriteAt[T](base, init0)
    var slab := BlockSlab[T](
        base: atomic.Atomic[u64].New(base),
        stride: lay.stride,
        reserve_bytes: lay.reserve_bytes,
        max_blocks: max_blocks,
        committed_blocks: atomic.Atomic[u32].New(1),
        commit_lock: atomic.Spin[SlabCommitState].New(SlabCommitState(res: some(res))),
        marker: [],
    )
    // release; pairs with Acquire loads in BlockSlab.At and CommittedBlocks
    slab.committed_blocks.Store(1, atomic.Release)
    return slab
}

/// Returns the number of committed blocks currently visible (`Acquire`).
export BlockSlab[T].CommittedBlocks(&self): u32 {
    // acquire; pairs with Release stores in BlockSlab.New and CommitOne
    return self.committed_blocks.Load(atomic.Acquire)
}

/// Returns the maximum reserved block capacity.
export BlockSlab[T].MaxBlocks(&self): u32 {
    return self.max_blocks
}

BlockSlab[T].CommitOne(&self, limit: u32, make_val: fn(): T): vm.Error!(committed: bool, blocks: u32) {
    var g := self.commit_lock.Lock()
    // relaxed; serialized by commit_lock
    cur := self.committed_blocks.Load(atomic.Relaxed)
    eff_limit := if limit < self.max_blocks { limit } else { self.max_blocks }
    if cur >= eff_limit {
        g.Unlock()
        return (committed: false, blocks: cur)
    }
    if g.Ref().res.IsNone() {
        res := vm.Reservation.ReserveRegion(self.reserve_bytes) else err {
            g.Unlock()
            fail err
        }
        // release; pairs with Acquire loads in BlockSlab.At before committed_blocks Release store
        self.base.Store(res.Base(), atomic.Release)
        var fresh: ?vm.Reservation = some(res)
        Swap(mut g.Mut().res, mut fresh)
        if prev := fresh {
            prev.Release()
        }
    }
    off := u64(cur) *% self.stride
    if r := &g.Ref().res {
        r.Commit(off, self.stride) else err {
            g.Unlock()
            fail err
        }
    } else {
        g.Unlock()
        fail vm.RangeError
    }
    // relaxed; serialized by commit_lock after res installation
    base := self.base.Load(atomic.Relaxed)
    SlabWriteAt[T](base +% off, make_val())
    next := cur +% 1
    // release; pairs with Acquire loads in BlockSlab.At and CommittedBlocks
    self.committed_blocks.Store(next, atomic.Release)
    g.Unlock()
    return (committed: true, blocks: next)
}

/// Commits and initializes the next uncommitted block using `make_val()` under `commit_lock`.
/// Lazily reserves virtual space on the first commit when constructed via `NewLazy`.
/// Returns `(committed: true, blocks: new_count)` or `(committed: false, blocks: MaxBlocks())` when full.
export BlockSlab[T].CommitNext(&self, make_val: fn(): T): vm.Error!(committed: bool, blocks: u32) {
    return try self.CommitOne(self.max_blocks, make_val)
}

/// Ensures block `0` is reserved, committed, and initialized under `commit_lock` without committing later blocks.
/// Returns `(committed: true, blocks: 1)` if this call committed block `0`, or `(committed: false, blocks: cur)` if already committed.
export BlockSlab[T].CommitFirst(&self, make_val: fn(): T): vm.Error!(committed: bool, blocks: u32) {
    // acquire; pairs with Release stores in BlockSlab.New and CommitOne
    cur := self.committed_blocks.Load(atomic.Acquire)
    if cur > 0 {
        return (committed: false, blocks: cur)
    }
    return try self.CommitOne(1, make_val)
}

/// Returns an immutable reference to committed block `blk_idx` (`Acquire` bounded), or `none` if uncommitted.
export BlockSlab[T].At(&self, blk_idx: u32): ?&T from self {
    // acquire; pairs with Release stores in BlockSlab.New and CommitOne
    cur := self.committed_blocks.Load(atomic.Acquire)
    if blk_idx >= cur {
        return none
    }
    // relaxed; ordered by the Acquire load of committed_blocks above
    base := self.base.Load(atomic.Relaxed)
    addr := base +% (u64(blk_idx) *% self.stride)
    return some(RawRef[BlockSlab[T], T](self, addr))
}

/// Releases all committed and reserved virtual memory of this slab (no-op if never reserved).
export BlockSlab[T].Release(self) {
    BlockSlab(base: _, stride: _, reserve_bytes: _, max_blocks: _, committed_blocks: _, commit_lock, marker: _) := self
    SlabCommitState(res) := commit_lock.Into()
    if r := res {
        r.Release()
    }
}
