// Why: agent block layout offsets, gate spawn claims, cross-task pokes, teardown user draining, and hooks-block dispatch must hold under concurrency.
// What: unit tests covering Poke/Cx/AgentBlock layout sizes, claim/signifier validation, concurrent GatePoker races, Free under active pokers, and InterruptHooks/ExecHooks calls.
// How: verifies compile-time offsets and runs multi-task poke-vs-take and free-vs-poke stress checks verifying raised/handled/left counter conservation.

import cx
import oct_base.sync
import oct_platform.vm
import std.atomic
import std.math
import std.mem
import word

// Agent block tests: layout, gate claim and user count, cross-task poke, Free under
// running pokers, and the hooks block's interrupt and Ray slots.

// A distinct real limit, so the tests see `native_limit` restored rather than left at a default.
const TestStackLimit: u64 = 0x0000_7FFF_0000_1000

// The poke-count bits a poker raises in these tests (bit 0, TERM, is left alone so takes stay plain).
const PokerBits: u32 = 0x1FE

test "agent block: the poke record is 16 bytes right before the Cx, and one page holds the whole block (CT1, L-352)" {
    Assert(PokeSize == 16 && PokeOffNativeLimit == 0 && PokeOffInterrupt == 8 && PokeFromCx == -16)
    Assert(SizeOf[atomic.Atomic[u64]]() == 8 && SizeOf[atomic.Atomic[u32]]() == 4)
    Assert(BlockCxOffset == Cast[u64](PokeSize) && BlockTailOffset == BlockCxOffset + Cast[u64](cx.CxSize))
    Assert(BlockCountsOffset >= BlockTailOffset + Cast[u64](SizeOf[AgentTail]()) && (BlockCountsOffset & 7) == 0)
    Assert(BlockBytes <= vm.PageBytes)
    // The gate sits at slot offset 48 with these inner offsets: users, signifier, park, block.
    Assert(SizeOf[AgentGate]() == 32 && mem.OffsetOf[AgentGate]("users") == 0 && mem.OffsetOf[AgentGate]("sig") == 8)
    Assert(mem.OffsetOf[AgentGate]("park") == 16 && mem.OffsetOf[AgentGate]("block") == 24)
}

test "agent block: a fresh block reads zero, its views reach one Cx, and the take restores native_limit" {
    var b := AgentBlock.NewUnpublished().Must()
    var ag := b.Split()
    Assert(!ag.Pending() && ag.NativeLimit() == 0 && ag.Cx().pending == word.Undefined && ag.Cx().collect_due == 0)
    ag.SetStackLimit(TestStackLimit)
    Assert(ag.Cx().stack_limit == TestStackLimit && ag.NativeLimit() == TestStackLimit)
    var s := sync.EngineSync.New()
    // The agent's own Defer is the poke's protocol: the bits pend and the limit is all ones until the take.
    Assert(ag.Defer(mut s, 0x6) == 0x6 && ag.Defer(mut s, 0x2) == 0)
    Assert(ag.Pending() && ag.NativeLimit() == PokedNativeLimit)
    Assert(ag.Take(mut s) == 0x6 && !ag.Pending() && ag.NativeLimit() == TestStackLimit)
    // The tail: the sticky bit only sets; no yield hook yields nothing and counts nothing.
    Assert(!ag.Tail().Terminated() && !ag.TailMut().Yield() && ag.Tail().YieldCount() == 0)
    ag.TailMut().MarkTerminated()
    Assert(ag.Tail().Terminated())
    Assert(b.Free() == 0)
}

test "agent block: a poke before the agent sets its limit is kept: SetStackLimit leaves native_limit poked (CT1.7)" {
    var gate := AgentGate.New()
    var b := AgentBlock.New(gate.Claim(0x10001).Must())
    var s := sync.EngineSync.New()
    Assert(gate.Poke(mut s, 0x10001, 0x80))
    var ag := b.Split()
    ag.SetStackLimit(TestStackLimit)
    Assert(ag.NativeLimit() == PokedNativeLimit && ag.Cx().stack_limit == TestStackLimit)
    Assert(ag.Take(mut s) == 0x80 && ag.NativeLimit() == TestStackLimit)
    Assert(b.Free() == 0)
}

// True when the gate refuses a claim for `sig`; a claim it grants is given back.
ClaimRefused(gate: &AgentGate, sig: u64): bool {
    if c := gate.Claim(sig) {
        _ = c.Abandon()
        return false
    }
    return true
}

test "agent block: the gate's claim: zero and live slots are refused (K5), a stale signifier never pokes, Free reopens it" {
    var gate := AgentGate.New()
    var s := sync.EngineSync.New()
    Assert(ClaimRefused(&gate, 0))
    claim := gate.Claim(0x10001).Must()
    Assert(claim.Signifier() == 0x10001 && gate.Signifier() == 0x10001)
    // A second claim on the live slot would take over the first agent (slot_hijack): refused.
    Assert(ClaimRefused(&gate, 0x20001) && gate.Signifier() == 0x10001)
    var b := AgentBlock.New(claim)
    // A poke with the wrong signifier is refused; the right one lands and is counted while the hook is on.
    var ag := b.Split()
    ag.CountPokes()
    Assert(!gate.Poke(mut s, 0x20001, 0x2) && !ag.Pending())
    Assert(gate.Poke(mut s, 0x10001, 0x2) && ag.Pending() && ag.NativeLimit() == PokedNativeLimit)
    Assert(gate.Poke(mut s, 0x10001, 0x4))
    Assert(ag.Take(mut s) == 0x6)
    Assert(gate.Poke(mut s, 0x10001, 0x8))
    // Free closes the count, takes the bit raised after the last take, and unpublishes the block.
    Assert(b.Counts().RaisedOf(3) == 1 && b.Counts().HandledOf(3) == 0 && b.Counts().Totals().handled == 2)
    Assert(b.Free() == 0x8)
    Assert(!gate.Poke(mut s, 0x10001, 0x2))
    // The slot returns to free: its signifier goes, and a new claim reopens the count under a new signifier.
    Assert(gate.ClearSignifier(0x10001))
    var b2 := AgentBlock.New(gate.Claim(0x20001).Must())
    Assert(!gate.Poke(mut s, 0x10001, 0x2) && gate.Poke(mut s, 0x20001, 0x10))
    Assert(b2.Free() == 0x10)
    // An abandoned claim frees as a block does.
    Assert(gate.ClearSignifier(0x20001))
    Assert(gate.Claim(0x30001).Must().Abandon() == 0)
    Assert(!gate.Poke(mut s, 0x30001, 0x2))
}

// A poker: pokes its bit through the gate until refused, yielding between pokes (never under the count, which the
// gate's one-step poke cannot hold across a yield), and counts its accepted pokes.
GatePoker(io: Io, gate: &AgentGate, sig: u64, bit: u32, max: u64, accepted: &atomic.Atomic[u64]) {
    var s := sync.EngineSync.New()
    var n: u64 = 0
    for n < max {
        if !gate.Poke(mut s, sig, bit) {
            break
        }
        n += 1
        _ = io.Yield() else {}
    }
    // relaxed; read after the scope joins
    _ = accepted.FetchAdd(n, atomic.Relaxed)
}

// Rounds of a few pokes each, so every round's last poke races a take: thousands of chances to lose one, where a single
// long run would expose only its final poke (each later poke re-stores all ones).
struct PokeRace {
    // The last round whose pokes are all done (the poker's release store).
    posted: atomic.Atomic[u64]
    // The last round the consumer has checked.
    checked: atomic.Atomic[u64]
    rounds: u64
}

RacePoker(io: Io, gate: &AgentGate, sig: u64, race: &PokeRace) {
    var s := sync.EngineSync.New()
    var r: u64 = 1
    for r <= race.rounds {
        for k in 0..Cast[int](1 + r % 3) {
            // INVARIANT TEST-RACE: the gate stays open until the test frees the block, after this task joins.
            Assert(gate.Poke(mut s, sig, Cast[u32](2) << Trunc[u32]((r + Cast[u64](k)) % 8)))
        }
        // release; pairs with the consumer's acquire load: the round's pokes precede it
        race.posted.Store(r, atomic.Release)
        var spins: u64 = 0
        // acquire; pairs with the consumer's release store of checked
        for race.checked.Load(atomic.Acquire) < r {
            spins += 1
            if (spins & 63) == 0 {
                _ = io.Yield() else {}
            }
        }
        r += 1
    }
}

// The agent's side: takes whenever the limit check would fail, as a JIT prologue does. When a round is posted and the
// limit reads restored, no bit of that round may still be pending: that would be the poke CT11.7 says is never lost.
// Returns the number of lost pokes seen.
RaceConsumer(io: Io, ag: &Agent, race: &PokeRace): u64 {
    var s := sync.EngineSync.New()
    var spins: u64 = 0
    var checked: u64 = 0
    var lost: u64 = 0
    for checked < race.rounds {
        // acquire; pairs with the poker's release store of posted
        posted := race.posted.Load(atomic.Acquire)
        // seq_cst; the limit check the poke's store targets, read after the round is seen posted
        if ag.p.native_limit.Load(atomic.SeqCst) == PokedNativeLimit {
            _ = ag.Take(mut s)
            continue
        }
        if posted > checked {
            // seq_cst; read after the restored limit: every poke of the round precedes `posted`
            if ag.p.interrupt.Load(atomic.SeqCst) != 0 {
                lost += 1
                _ = ag.Take(mut s)
            }
            checked = posted
            // release; pairs with the poker's acquire load
            race.checked.Store(checked, atomic.Release)
            continue
        }
        spins += 1
        if (spins & 63) == 0 {
            _ = io.Yield() else {}
        }
    }
    return lost
}

// The race on the block's views: the agent takes on this task while one poker pokes through the gate. True when no poke
// was lost and, once the poker is done, nothing is pending and one take restores `native_limit`: the last poke's all-ones
// store may follow the take of its bit (CT11.7's spurious slow path).
RunRace(io: Io, b: mut AgentBlock, gate: &AgentGate, race: &PokeRace): bool {
    var ag := b.Split()
    ag.SetStackLimit(TestStackLimit)
    ag.CountPokes()
    var lost: u64 = 0
    scope sc := io.Scope() {
        sc.go RacePoker(io, gate, 0x10001, race)
        lost = RaceConsumer(io, &ag, race)
    }
    var s := sync.EngineSync.New()
    return lost == 0 && !ag.Pending() && ag.Take(mut s) == 0 && ag.NativeLimit() == TestStackLimit
}

test "agent block: CT11.7 across tasks through the gate: no poke lost, and poke-count's raised and handled counts match" (sys: &System) {
    var gate := AgentGate.New()
    var b := AgentBlock.New(gate.Claim(0x10001).Must())
    race := PokeRace(posted: atomic.Atomic[u64].New(0), checked: atomic.Atomic[u64].New(0), rounds: 5_000)
    Assert(RunRace(sys.io, mut b, &gate, &race))
    t := b.Counts().Totals()
    Assert(t.raised >= race.rounds && t.raised == t.handled)
    for i in 0..PokeCountBits {
        Assert(b.Counts().RaisedOf(i) == b.Counts().HandledOf(i))
    }
    Assert(b.Free() == 0)
}

// The agent's side of the Free test: `rounds` polls, taking whenever a bit is pending; returns the takes.
TakeWhilePoked(io: Io, b: mut AgentBlock, rounds: int): u64 {
    var ag := b.Split()
    ag.SetStackLimit(TestStackLimit)
    var s := sync.EngineSync.New()
    var takes: u64 = 0
    for _ in 0..rounds {
        if ag.Pending() {
            _ = ag.Take(mut s)
            takes += 1
        }
        _ = io.Yield() else {}
    }
    return takes
}

test "agent block: Free while pokers run: pokers are refused once the count closes, and raised == handled + left per bit" (sys: &System) {
    var gate := AgentGate.New()
    var b := AgentBlock.New(gate.Claim(0x10001).Must())
    // Enable poke counting BEFORE spawning pokers so `sh.on` is published by `sc.go` (Agent.CountPokes contract).
    b.Split().CountPokes()
    accepted := atomic.Atomic[u64].New(0)
    var takes: u64 = 0
    var left: u32 = 0
    scope sc := sys.io.Scope() {
        for w in 0..8 {
            sc.go GatePoker(sys.io, &gate, 0x10001, Cast[u32](2) << Trunc[u32](w), 1_000_000, &accepted)
        }
        takes = TakeWhilePoked(sys.io, mut b, 20_000)
        // Teardown step 3 with the pokers still looping: every later poke is refused, so the counts are final.
        gate.CloseUsers()
        c := b.Counts()
        for i in 0..PokeCountBits {
            Assert(c.RaisedOf(i) >= c.HandledOf(i) && c.RaisedOf(i) - c.HandledOf(i) <= 1)
        }
        raised := c.Totals().raised
        handled := c.Totals().handled
        left = b.Free()
        // Each bit raised and not yet taken is in the final exchange, once.
        Assert(raised == handled + Cast[u64](math.OnesCount32(left)))
        Assert((left & ~PokerBits) == 0)
    }
    // relaxed; the pokers have joined
    Assert(accepted.Load(atomic.Relaxed) > 0 && takes > 0)
    var s := sync.EngineSync.New()
    Assert(!gate.Poke(mut s, 0x10001, 0x2))
}

// The interrupt slot's test handler: takes the bits, marks the Cx with its context word and sets the sticky bit.
TestInterruptHook(ctx: uint, ag: Agent): word.Value {
    var a := ag
    var s := sync.EngineSync.New()
    _ = a.Take(mut s)
    a.CxMut().realm = ctx
    a.TailMut().MarkTerminated()
    return word.Term
}

// A Ray entry for the slot test: answers the base and pc it was asked to run, and marks the Cx it ran on.
TestRay(ctx: uint, ag: Agent, base: u64, pc: u32): word.Value {
    var a := ag
    a.CxMut().pending = word.True
    return u64(ctx) + base + u64(pc)
}

test "hooks block: the interrupt slot passes its context word and the agent's views; the Ray slot reaches its entry" {
    var hb := NewHooksBlock()
    Assert(hb.heap.ctx == 0 && hb.heap.on_index_block.IsNone() && hb.verify.check_shape.IsNone())
    Assert(hb.checks == 0 && hb.coverage == 0)
    var b := AgentBlock.NewUnpublished().Must()
    var ag := b.Split()
    var s := sync.EngineSync.New()
    _ = ag.Defer(mut s, 0x2)
    // Unset, a poll goes on and leaves the bits; set, the handler gets its context word and the views.
    Assert(hb.interrupt.handle.IsNone() && hb.interrupt.Invoke(ag.Lend()) == word.Undefined && ag.Pending())
    hb.interrupt = InterruptHooks(ctx: 0x4242, handle: some(TestInterruptHook))
    Assert(hb.interrupt.Invoke(ag.Lend()) == word.Term)
    Assert(!ag.Pending() && ag.Cx().realm == 0x4242 && ag.Tail().Terminated())
    // The Ray slot: unset, none; set, its entry runs on the same views.
    Assert(hb.exec.CallRay(ag.Lend(), 8, 1).IsNone())
    hb.exec = ExecHooks(ctx: 100, run_ray: some(TestRay))
    Assert(hb.exec.CallRay(ag.Lend(), 8, 1).Must() == 109 && ag.Cx().pending == word.True)
    Assert(b.Free() == 0)
}

struct LazySlabItem {
    tag: u64
    seq: u32
}

MakeLazySlabItem(): LazySlabItem {
    return LazySlabItem(tag: 0x51AB_C0DE_1234_5678, seq: 42)
}

test "BlockSlab.NewLazy commits zero blocks until first CommitFirst/CommitNext and releases cleanly" {
    // Untouched lazy slab releases cleanly without reserving or committing.
    {
        var untouched := try BlockSlab[LazySlabItem].NewLazy(4)
        defer untouched.Release()
        Assert(untouched.MaxBlocks() == 4)
        Assert(untouched.CommittedBlocks() == 0)
        Assert(untouched.At(0).IsNone())
    }

    // CommitFirst reserves and commits block 0 only; repeated CommitFirst does not commit block 1.
    var slab := try BlockSlab[LazySlabItem].NewLazy(3)
    defer slab.Release()
    Assert(slab.CommittedBlocks() == 0 && slab.At(0).IsNone())
    r0 := try slab.CommitFirst(MakeLazySlabItem)
    Assert(r0.committed && r0.blocks == 1)
    Assert(slab.CommittedBlocks() == 1)
    item0 := slab.At(0).Must()
    Assert(item0.tag == 0x51AB_C0DE_1234_5678 && item0.seq == 42)
    Assert(slab.At(1).IsNone())

    r0_dup := try slab.CommitFirst(MakeLazySlabItem)
    Assert(!r0_dup.committed && r0_dup.blocks == 1)
    Assert(slab.CommittedBlocks() == 1)
    Assert(slab.At(1).IsNone())

    // CommitNext grows block 1 and preserves block 0.
    r1 := try slab.CommitNext(MakeLazySlabItem)
    Assert(r1.committed && r1.blocks == 2)
    Assert(slab.CommittedBlocks() == 2)
    Assert(slab.At(0).Must().tag == 0x51AB_C0DE_1234_5678)
    Assert(slab.At(1).Must().seq == 42)
    Assert(slab.At(2).IsNone())
}
