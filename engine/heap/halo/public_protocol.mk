// Why: concurrent mutator agents and helpers executing cluster-wide public GC need lock-free phase, SATB-drain, and weak-barrier coordination.
// What: PublicProtocol, PublicAgentSlot, PublicStats, ShapeSweepHooks, ClusterShapeReclaimer, PublicRequestQueue, and PubPhase* constants.
// How: generic over oct_base.sync so production atomics and model checkers share identical CAS state machines for cycle start, Dekker active-slot join/leave, drain rounds, weak-wait/clear barriers, mixed/large sweep claims, and waiter wakeup queues.

import barrier
import oct_base.sync
import oct_platform.vm
import std.atomic

// Public collector coordination protocol:
//
// `PublicProtocol` is generic over `oct_base.sync.Sync` so both production execution (`EngineSync`)
// and deterministic simulation (`oct_tool_protosim` / `oct_heap.verify`) exercise identical atomic
// state transitions and memory orderings.
//
// 1. PC1: `StartCycle` acquires `start_gate` via CAS before advancing `cycle`, clearing wrapped slot
//    stamps, publishing `phase = PubPhaseMarking` (`SeqCst`), and raising `flag_word = (cycle << 1) | 1`
//    (`SeqCst` for Dekker ordering with `SlotJoinAt`).
// 2. PC5: `SlotJoinAt` sets `active = 1` (`SeqCst`) before reading `flag_word` (`SeqCst`) and `phase`
//    (`SeqCst`), re-checking `flag_word` on `Idle -> Marking` races and monotonically advancing ack
//    fields (`reported_cycle`, `ack_round`, `weak_wake_ack`, `weak_cycle`, `mixed_swept_cycle`,
//    `large_swept_cycle`) via CAS so concurrent progress never regresses.
// 3. PC3/PC4/WK7/PC6: Helper Dekker entry/exit, SATB drain rounds, WK7 wake & final weak-clear
//    barriers, H8 mixed sweep barrier, and per-agent large-sweep cycle claim (`TryClaimLargeSweep`).
// 4. `PublicRequestQueue`: growable multi-waiter queue for concurrent `CollectPublic` requests,
//    replacing single-slot `Swap` overwrite hangs.

/// `PublicProtocol` phase: no public collection cycle is running.
export const PubPhaseIdle: u32 = 0
/// `PublicProtocol` phase (PC1-PC3): marking flag active, agents reporting, helpers tracing `PublicWorklist`.
export const PubPhaseMarking: u32 = 1
/// `PublicProtocol` phase (PC4): SATB flush handshake round (`InterruptGcBit`) in progress.
export const PubPhaseDrainRound: u32 = 2
/// `PublicProtocol` phase (WK7): resolving cross-collector `WeakMap` ephemeron fixed point.
export const PubPhaseWeakWait: u32 = 3
/// `PublicProtocol` phase (WK7): final public weak-clearing handshake before sweep.
export const PubPhaseWeakClear: u32 = 4
/// `PublicProtocol` phase (PC6): sweeping `BlockStatePublic`, mixed `pub_starts`, public large cells, and shapes.
export const PubPhaseSweeping: u32 = 5

/// Maximum concurrent agent slots tracked directly by `PublicProtocol`.
export const MaxPublicProtocolSlots: int = 64

/// PC7 minimum allocation/publish growth floor (bytes) before starting an automatic public cycle.
export const PublicTriggerMinBytes: u64 = 16 * 1024

/// Cumulative statistics recorded across public collection cycles.
export struct PublicStats {
    export cycles: u64
    export pub_live_after: u64
    export traced: u64
    export rescanned: u32
    export satb_pushed: u32
    export freed_blocks: u32
    export recycled_blocks: u32
    export freed_large: u32
    export mixed_cleared: u32
    export shapes_freed: u32
    export shapes_released: u32
    export wk7_woken: u64
    export wk7_cleared: u64
}

const EmptyPublicStats: PublicStats = PublicStats(
    cycles: 0,
    pub_live_after: 0,
    traced: 0,
    rescanned: 0,
    satb_pushed: 0,
    freed_blocks: 0,
    recycled_blocks: 0,
    freed_large: 0,
    mixed_cleared: 0,
    shapes_freed: 0,
    shapes_released: 0,
    wk7_woken: 0,
    wk7_cleared: 0,
)

/// Hook registered by `octavian` (`engine/api`) to unlink and retire unmarked cluster shapes.
export type ShapeFreeFn = fn(uint, u32): bool
/// Hook registered by `octavian` (`engine/api`) to release retired shape segments (`ShapeSpace.ReleaseRetiredShapes`).
export type ShapeReleaseFn = fn(uint): u32

/// Shape-sweep callback pair wired above `oct_heap.halo` (CS41/layer discipline).
export struct ShapeSweepHooks {
    export ctx: uint
    export free_fn: ShapeFreeFn
    export release_fn: ShapeReleaseFn
}

/// Type-safe interface for sweeping unmarked cluster shapes from `octavian` (`engine/api`) without `unsafe`.
export interface ClusterShapeReclaimer {
    FreeClusterShape(mut self, id: u32): bool
    ReleaseRetiredClusterShapes(mut self): u32
}

/// Per-agent atomic protocol slot for `PC1`, `PC4`, `PC5`, `PC6` (`H8` mixed & public-large sweep), and `WK7`.
export view struct PublicAgentSlot {
    active: atomic.Atomic[u32]
    reported_cycle: atomic.Atomic[u32]
    ack_round: atomic.Atomic[u32]
    weak_wake_ack: atomic.Atomic[u32]
    weak_cycle: atomic.Atomic[u32]
    mixed_swept_cycle: atomic.Atomic[u32]
    large_swept_cycle: atomic.Atomic[u32]
}

PublicAgentSlot.New(): PublicAgentSlot {
    return PublicAgentSlot(
        active: atomic.Atomic[u32].New(0),
        reported_cycle: atomic.Atomic[u32].New(0),
        ack_round: atomic.Atomic[u32].New(0),
        weak_wake_ack: atomic.Atomic[u32].New(0),
        weak_cycle: atomic.Atomic[u32].New(0),
        mixed_swept_cycle: atomic.Atomic[u32].New(0),
        large_swept_cycle: atomic.Atomic[u32].New(0),
    )
}

/// Lock-free public-collector coordination protocol generic over `S: sync.Sync`.
export view struct PublicProtocol {
    flag_word: atomic.Atomic[u32]
    phase: atomic.Atomic[u32]
    cycle: atomic.Atomic[u32]
    start_gate: atomic.Atomic[u32]
    busy_helpers: atomic.Atomic[u32]
    busy_large_sweepers: atomic.Atomic[u32]
    drain_round: atomic.Atomic[u32]
    weak_wake_round: atomic.Atomic[u32]
    work_seq: atomic.Atomic[u32]
    pub_mark_seq: atomic.Atomic[u32]
    sweep_epoch: atomic.Atomic[u32]
    slot_hwm: atomic.Atomic[u32]
    mid_cycle_join: atomic.Atomic[u32]
    mutated_in_cycle: atomic.Atomic[u32]
    slots: [64]PublicAgentSlot
}

/// Constructs an idle `PublicProtocol` with all 64 agent slots inactive.
export PublicProtocol.New(): PublicProtocol {
    return PublicProtocol(
        flag_word: atomic.Atomic[u32].New(0),
        phase: atomic.Atomic[u32].New(PubPhaseIdle),
        cycle: atomic.Atomic[u32].New(0),
        start_gate: atomic.Atomic[u32].New(0),
        busy_helpers: atomic.Atomic[u32].New(0),
        busy_large_sweepers: atomic.Atomic[u32].New(0),
        drain_round: atomic.Atomic[u32].New(0),
        weak_wake_round: atomic.Atomic[u32].New(0),
        work_seq: atomic.Atomic[u32].New(0),
        pub_mark_seq: atomic.Atomic[u32].New(0),
        sweep_epoch: atomic.Atomic[u32].New(1),
        slot_hwm: atomic.Atomic[u32].New(0),
        mid_cycle_join: atomic.Atomic[u32].New(0),
        mutated_in_cycle: atomic.Atomic[u32].New(0),
        slots: [
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
            PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(), PublicAgentSlot.New(),
        ],
    )
}

/// Advances monotonic `slot_hwm` to cover `slot`.
PublicProtocol.NoteSlotBound[S: sync.Sync](&self, s: mut S, slot: u32) {
    want := slot +% 1
    for {
        // acquire; pairs with the acq_rel CAS in NoteSlotBound
        cur := sync.Load32(mut *s, &self.slot_hwm, atomic.Acquire)
        if cur >= want {
            return
        }
        // acq_rel; pairs with the acquire in AllReported/AllAcked/AllWeakCleared
        r := sync.CompareExchange32(mut *s, &self.slot_hwm, cur, want, atomic.AcqRel, atomic.Acquire)
        if r.ok {
            return
        }
    }
}

/// Monotonic CAS advance helper for per-slot cycle/round watermarks.
SlotAdvanceAt[S: sync.Sync](s: mut S, field: &atomic.Atomic[u32], want: u32): bool {
    if want == 0 {
        return false
    }
    for {
        // acquire; pairs with the release CAS in SlotAdvanceAt
        cur := sync.Load32(mut *s, field, atomic.Acquire)
        if cur >= want {
            return false
        }
        // release; pairs with acquire readers checking slot completion
        r := sync.CompareExchange32(mut *s, field, cur, want, atomic.Release, atomic.Acquire)
        if r.ok {
            return true
        }
    }
}

SlotMarkReportedAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot, cycle: u32) {
    _ = SlotAdvanceAt(mut *s, &sl.reported_cycle, cycle)
}

SlotNeedsReportAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot, cycle: u32): bool {
    if cycle == 0 {
        return false
    }
    // seq_cst; pairs with the seq_cst store in Join and release in Leave
    if sync.Load32(mut *s, &sl.active, atomic.SeqCst) == 0 {
        return false
    }
    // acquire; pairs with the release in MarkReported/Join/Leave
    return sync.Load32(mut *s, &sl.reported_cycle, atomic.Acquire) < cycle
}

SlotAckDrainAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot, cycle: u32, round: u32) {
    if cycle == 0 {
        return
    }
    _ = SlotAdvanceAt(mut *s, &sl.ack_round, (cycle << 16) | (round & 0xFFFF))
}

SlotNeedsAckAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot, cycle: u32, round: u32): bool {
    if cycle == 0 || round == 0 {
        return false
    }
    // seq_cst; pairs with the seq_cst store in Join and release in Leave
    if sync.Load32(mut *s, &sl.active, atomic.SeqCst) == 0 {
        return false
    }
    want := (cycle << 16) | (round & 0xFFFF)
    // acquire; pairs with the release in AckDrainRound/Join/Leave
    return sync.Load32(mut *s, &sl.ack_round, atomic.Acquire) < want
}

SlotAckWeakWakeAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot, cycle: u32, wround: u32) {
    if cycle == 0 {
        return
    }
    _ = SlotAdvanceAt(mut *s, &sl.weak_wake_ack, (cycle << 16) | (wround & 0xFFFF))
}

SlotNeedsWeakWakeAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot, cycle: u32, wround: u32): bool {
    if cycle == 0 || wround == 0 {
        return false
    }
    // seq_cst; pairs with the seq_cst store in Join and release in Leave
    if sync.Load32(mut *s, &sl.active, atomic.SeqCst) == 0 {
        return false
    }
    want := (cycle << 16) | (wround & 0xFFFF)
    // acquire; pairs with the release in AckWeakWakeRound/Join/Leave
    return sync.Load32(mut *s, &sl.weak_wake_ack, atomic.Acquire) < want
}

SlotAckWeakClearAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot, cycle: u32) {
    _ = SlotAdvanceAt(mut *s, &sl.weak_cycle, cycle)
}

SlotNeedsWeakClearAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot, cycle: u32): bool {
    if cycle == 0 {
        return false
    }
    // seq_cst; pairs with the seq_cst store in Join and release in Leave
    if sync.Load32(mut *s, &sl.active, atomic.SeqCst) == 0 {
        return false
    }
    // acquire; pairs with the release in AckWeakClear/Join/Leave
    return sync.Load32(mut *s, &sl.weak_cycle, atomic.Acquire) < cycle
}

SlotAckMixedSweepAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot, cycle: u32) {
    _ = SlotAdvanceAt(mut *s, &sl.mixed_swept_cycle, cycle)
}

SlotNeedsMixedSweepAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot, cycle: u32): bool {
    if cycle == 0 {
        return false
    }
    // seq_cst; pairs with the seq_cst store in Join and release in Leave
    if sync.Load32(mut *s, &sl.active, atomic.SeqCst) == 0 {
        return false
    }
    // acquire; pairs with the release in AckMixedSweep/Join/Leave
    return sync.Load32(mut *s, &sl.mixed_swept_cycle, atomic.Acquire) < cycle
}

/// Claims one-shot public-large sweep for `(slot, cycle)`. Returns true iff this call advanced `large_swept_cycle`.
SlotTryClaimLargeSweepAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot, cycle: u32): bool {
    return SlotAdvanceAt(mut *s, &sl.large_swept_cycle, cycle)
}

SlotAckLargeSweepAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot, cycle: u32) {
    _ = SlotAdvanceAt(mut *s, &sl.large_swept_cycle, cycle)
}

ResetSlotStampsAt[S: sync.Sync](s: mut S, sl: &PublicAgentSlot) {
    // release; pairs with the acquire in SlotNeedsReportAt
    sync.Store32(mut *s, &sl.reported_cycle, 0, atomic.Release)
    // release; pairs with the acquire in SlotNeedsAckAt
    sync.Store32(mut *s, &sl.ack_round, 0, atomic.Release)
    // release; pairs with the acquire in SlotNeedsWeakWakeAt
    sync.Store32(mut *s, &sl.weak_wake_ack, 0, atomic.Release)
    // release; pairs with the acquire in SlotNeedsWeakClearAt
    sync.Store32(mut *s, &sl.weak_cycle, 0, atomic.Release)
    // release; pairs with the acquire in SlotNeedsMixedSweepAt
    sync.Store32(mut *s, &sl.mixed_swept_cycle, 0, atomic.Release)
    // release; pairs with the acquire in SlotAdvanceAt
    sync.Store32(mut *s, &sl.large_swept_cycle, 0, atomic.Release)
}

/// Shared helper implementing Dekker `Join` on a `&PublicAgentSlot` (PC5).
/// Resets stamps BEFORE publishing `active = 1` (`SeqCst`), then inspects `flag_word` and `phase`
/// consistently and uses monotonic CAS to satisfy all active-phase barriers without regressing concurrent progress.
PublicProtocol.SlotJoinAt[S: sync.Sync](&self, s: mut S, sl: &PublicAgentSlot): u32 {
    ResetSlotStampsAt(mut *s, sl)
    // seq_cst; pairs with StartCycle/EnterSweep's seq_cst store to flag_word (Dekker order)
    sync.Store32(mut *s, &sl.active, 1, atomic.SeqCst)
    // seq_cst; pairs with StartCycle/EnterSweep's seq_cst store to flag_word (Dekker order)
    var fw := sync.Load32(mut *s, &self.flag_word, atomic.SeqCst)
    // seq_cst; pairs with the seq_cst stores in StartCycle/EnterSweep/FinishCycle
    var ph_now := sync.Load32(mut *s, &self.phase, atomic.SeqCst)
    // Handle narrow Idle -> Marking or WeakClear -> Sweeping races where flag_word and phase change consecutively.
    if (fw & 1) == 0 && ph_now != PubPhaseIdle {
        // seq_cst; pairs with the seq_cst stores in StartCycle and EnterSweep
        fw = sync.Load32(mut *s, &self.flag_word, atomic.SeqCst)
        // seq_cst; pairs with the seq_cst stores in StartCycle/EnterSweep/FinishCycle
        ph_now = sync.Load32(mut *s, &self.phase, atomic.SeqCst)
    }
    if (fw & 1) != 0 {
        c := fw >> 1
        if c != 0 {
            // release; pairs with the acquire in HadMidCycleJoin
            sync.Store32(mut *s, &self.mid_cycle_join, c, atomic.Release)
            // PC5: an agent starting mid-cycle holds nothing older than the snapshot and counts as reported/acked.
            SlotMarkReportedAt(mut *s, sl, c)
            // acquire; pairs with the acq_rel in StartDrainRound
            r := sync.Load32(mut *s, &self.drain_round, atomic.Acquire)
            SlotAckDrainAt(mut *s, sl, c, r)
            // acquire; pairs with the acq_rel in EnterWeakWait
            wr := sync.Load32(mut *s, &self.weak_wake_round, atomic.Acquire)
            SlotAckWeakWakeAt(mut *s, sl, c, wr)
            if ph_now == PubPhaseWeakClear || ph_now == PubPhaseSweeping {
                SlotAckWeakClearAt(mut *s, sl, c)
            }
            if ph_now == PubPhaseSweeping {
                SlotAckMixedSweepAt(mut *s, sl, c)
                SlotAckLargeSweepAt(mut *s, sl, c)
            }
        }
        return barrier.BarrierStatePublicMark
    }
    if ph_now != PubPhaseIdle {
        // flag_word bit 0 was lowered by EnterSweep (possibly just before phase=PubPhaseSweeping became visible):
        // mark all cycle handshakes complete so the joining agent never blocks sweep completion.
        c_fw := fw >> 1
        // acquire; pairs with the release in StartCycle
        c_now := if c_fw != 0 { c_fw } else { sync.Load32(mut *s, &self.cycle, atomic.Acquire) }
        if c_now != 0 {
            // release; pairs with the acquire in HadMidCycleJoin
            sync.Store32(mut *s, &self.mid_cycle_join, c_now, atomic.Release)
            SlotMarkReportedAt(mut *s, sl, c_now)
            // acquire; pairs with the acq_rel in StartDrainRound
            r := sync.Load32(mut *s, &self.drain_round, atomic.Acquire)
            SlotAckDrainAt(mut *s, sl, c_now, r)
            // acquire; pairs with the acq_rel in EnterWeakWait
            wr := sync.Load32(mut *s, &self.weak_wake_round, atomic.Acquire)
            SlotAckWeakWakeAt(mut *s, sl, c_now, wr)
            SlotAckWeakClearAt(mut *s, sl, c_now)
            SlotAckMixedSweepAt(mut *s, sl, c_now)
            SlotAckLargeSweepAt(mut *s, sl, c_now)
        }
    }
    return 0
}

/// Shared helper implementing `Leave` on a `&PublicAgentSlot` (PC5).
PublicProtocol.SlotLeaveAt[S: sync.Sync](&self, s: mut S, sl: &PublicAgentSlot) {
    // acquire; pairs with the release in StartCycle
    c := sync.Load32(mut *s, &self.cycle, atomic.Acquire)
    // acquire; pairs with the acq_rel in StartDrainRound
    r := sync.Load32(mut *s, &self.drain_round, atomic.Acquire)
    // acquire; pairs with the acq_rel in EnterWeakWait
    wr := sync.Load32(mut *s, &self.weak_wake_round, atomic.Acquire)
    SlotMarkReportedAt(mut *s, sl, c)
    SlotAckDrainAt(mut *s, sl, c, r)
    SlotAckWeakWakeAt(mut *s, sl, c, wr)
    SlotAckWeakClearAt(mut *s, sl, c)
    SlotAckMixedSweepAt(mut *s, sl, c)
    SlotAckLargeSweepAt(mut *s, sl, c)
    // release; pairs with AllReported/AllAcked/AllWeakCleared/AllMixedSwept acquire loads of active.
    sync.Store32(mut *s, &sl.active, 0, atomic.Release)
}

/// PC5: Registers spawning/entering agent slot `slot` and copies `PC1`'s active marking flag into `barrier_state`.
export PublicProtocol.Join[S: sync.Sync](&self, s: mut S, slot: u32): u32 {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return 0
    }
    self.NoteSlotBound(mut *s, slot)
    return self.SlotJoinAt(mut *s, &self.slots[Cast[int](slot)])
}

/// Removes exiting agent slot `slot` from active cycle participation; counts as reported/acked.
export PublicProtocol.Leave[S: sync.Sync](&self, s: mut S, slot: u32) {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return
    }
    self.SlotLeaveAt(mut *s, &self.slots[Cast[int](slot)])
}

/// PC1: Starts a new public collection cycle if idle, serialized via atomic `start_gate` CAS so concurrent
/// callers can never race or clobber `cycle`/`sweep_epoch`/`flag_word`. Raises `flag_word = (cycle << 1) | 1`
/// (`SeqCst` for Dekker with `Join`). Returns the new cycle number (`> 0`), or `0` if a cycle is already running.
export PublicProtocol.StartCycle[S: sync.Sync](&self, s: mut S): u32 {
    // acq_rel on success, acquire on failure; pairs with the release store in StartCycle
    gate := sync.CompareExchange32(mut *s, &self.start_gate, 0, 1, atomic.AcqRel, atomic.Acquire)
    if !gate.ok {
        return 0
    }
    // seq_cst; pairs with the seq_cst stores in StartCycle and FinishCycle
    cur_p := sync.Load32(mut *s, &self.phase, atomic.SeqCst)
    if cur_p != PubPhaseIdle {
        // release; pairs with acq_rel CAS above
        sync.Store32(mut *s, &self.start_gate, 0, atomic.Release)
        return 0
    }
    // acquire; pairs with the release in StartCycle
    prev_c := sync.Load32(mut *s, &self.cycle, atomic.Acquire)
    wrapped := prev_c >= 0xFFFF
    next_c := if wrapped { 1 } else { prev_c +% 1 }
    if wrapped {
        // acquire; pairs with the acq_rel in NoteSlotBound
        hwm := sync.Load32(mut *s, &self.slot_hwm, atomic.Acquire)
        lim := if Cast[int](hwm) > MaxPublicProtocolSlots { MaxPublicProtocolSlots } else { Cast[int](hwm) }
        for i in 0..lim {
            ResetSlotStampsAt(mut *s, &self.slots[i])
        }
    }
    // relaxed; serialized by start_gate while phase == PubPhaseIdle
    prev_ep := sync.Load32(mut *s, &self.sweep_epoch, atomic.Relaxed)
    next_ep := if prev_ep >= 255 || prev_ep == 0 { 1 } else { prev_ep +% 1 }
    // release; pairs with acquire loads of SweepEpoch
    sync.Store32(mut *s, &self.sweep_epoch, next_ep, atomic.Release)
    // release; pairs with the acquire in Cycle/Join/Leave/EnterSweep
    sync.Store32(mut *s, &self.cycle, next_c, atomic.Release)
    // release; pairs with the acquire in HadMidCycleJoin
    sync.Store32(mut *s, &self.mid_cycle_join, 0, atomic.Release)
    // release; pairs with the acquire in HadMutatorActivity
    sync.Store32(mut *s, &self.mutated_in_cycle, 0, atomic.Release)
    // release; pairs with the acquire in DrainRound/Join/Leave
    sync.Store32(mut *s, &self.drain_round, 0, atomic.Release)
    // release; pairs with the acquire in WeakWakeRound/Join/Leave
    sync.Store32(mut *s, &self.weak_wake_round, 0, atomic.Release)
    // seq_cst; pairs with Join's seq_cst store to active and seq_cst load of flag_word
    sync.Store32(mut *s, &self.flag_word, (next_c << 1) | 1, atomic.SeqCst)
    // seq_cst; pairs with the seq_cst load in HelperEnter/Phase
    sync.Store32(mut *s, &self.phase, PubPhaseMarking, atomic.SeqCst)
    // release; pairs with acq_rel CAS at top of StartCycle
    sync.Store32(mut *s, &self.start_gate, 0, atomic.Release)
    return next_c
}

/// Returns true if an agent joined via PC5 mid-way through `cycle` (without reporting all pre-join shapes).
export PublicProtocol.HadMidCycleJoin[S: sync.Sync](&self, s: mut S, cycle: u32): bool {
    // acquire; pairs with the release in Join and StartCycle
    return cycle != 0 && sync.Load32(mut *s, &self.mid_cycle_join, atomic.Acquire) == cycle
}

/// Records that an agent entered or ran a mutator job during the currently active public cycle.
export PublicProtocol.NoteMutatorActive[S: sync.Sync](&self, s: mut S) {
    // acquire; pairs with the release/seq_cst stores in StartCycle/EnterSweep/FinishCycle
    fw := sync.Load32(mut *s, &self.flag_word, atomic.Acquire)
    if (fw & 1) != 0 {
        c := fw >> 1
        // release; pairs with the acquire in HadMutatorActivity
        sync.Store32(mut *s, &self.mutated_in_cycle, c, atomic.Release)
    }
}

/// Returns true if any mutator job ran during `cycle` (deferring cluster shape sweep until a quiescent cycle).
export PublicProtocol.HadMutatorActivity[S: sync.Sync](&self, s: mut S, cycle: u32): bool {
    // acquire; pairs with the release in NoteMutatorActive and StartCycle
    return cycle != 0 && sync.Load32(mut *s, &self.mutated_in_cycle, atomic.Acquire) == cycle
}

/// Loads `flag_word` (`Acquire`): bit 0 is active marking, bits 1..31 hold `cycle`.
export PublicProtocol.FlagWord[S: sync.Sync](&self, s: mut S): u32 {
    // acquire; pairs with the release/seq_cst stores in StartCycle/EnterSweep/FinishCycle
    return sync.Load32(mut *s, &self.flag_word, atomic.Acquire)
}

/// Returns active public cycle number (`> 0`) if public marking is active, else `0`.
export PublicProtocol.ActiveCycle[S: sync.Sync](&self, s: mut S): u32 {
    fw := self.FlagWord(mut *s)
    return if (fw & 1) != 0 { fw >> 1 } else { 0 }
}

/// Current protocol phase (`PubPhase*`).
export PublicProtocol.Phase[S: sync.Sync](&self, s: mut S): u32 {
    // seq_cst; pairs with the seq_cst phase transitions in StartCycle/StartDrainRound/EnterSweep/FinishCycle
    return sync.Load32(mut *s, &self.phase, atomic.SeqCst)
}

/// Current cycle number (`0` before first cycle).
export PublicProtocol.Cycle[S: sync.Sync](&self, s: mut S): u32 {
    // acquire; pairs with the release in StartCycle
    return sync.Load32(mut *s, &self.cycle, atomic.Acquire)
}

/// Current PC4 drain round within the active cycle.
export PublicProtocol.DrainRound[S: sync.Sync](&self, s: mut S): u32 {
    // acquire; pairs with the acq_rel in StartDrainRound
    return sync.Load32(mut *s, &self.drain_round, atomic.Acquire)
}

/// Current `BlockStatePublic` sweep epoch (`1..255`).
export PublicProtocol.SweepEpoch(&self): u8 {
    // acquire; pairs with the release in StartCycle.
    return Trunc[u8](self.sweep_epoch.Load(atomic.Acquire) & 0xFF)
}

/// PC3 helper announcement (`SeqCst` pairs with `BusyHelpers` / `StorePhase` in Dekker order).
export PublicProtocol.HelperAnnounce[S: sync.Sync](&self, s: mut S) {
    // seq_cst; pairs with the seq_cst load in BusyHelpers and StartDrainRound/EnterWeakWait/EnterSweep
    _ = sync.FetchAdd32(mut *s, &self.busy_helpers, 1, atomic.SeqCst)
}

/// Single-op `Store32` on `phase` (`SeqCst`), exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.StorePhase[S: sync.Sync](&self, s: mut S, ph: u32) {
    // seq_cst; pairs with the seq_cst load in Phase and HelperEnter
    sync.Store32(mut *s, &self.phase, ph, atomic.SeqCst)
}

/// Single-op `Store32` on `flag_word` (`SeqCst`), exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.StoreFlagWordSeqCst[S: sync.Sync](&self, s: mut S, val: u32) {
    // seq_cst; pairs with the seq_cst load in Join
    sync.Store32(mut *s, &self.flag_word, val, atomic.SeqCst)
}

/// Single-op `Store32` on `flag_word` (`Release`), exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.StoreFlagWordRelease[S: sync.Sync](&self, s: mut S, val: u32) {
    // release; pairs with the acquire in FlagWord
    sync.Store32(mut *s, &self.flag_word, val, atomic.Release)
}

/// Single-op `Store32` on `cycle`, exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.StoreCycle[S: sync.Sync](&self, s: mut S, c: u32) {
    // release; pairs with the acquire in Cycle
    sync.Store32(mut *s, &self.cycle, c, atomic.Release)
}

/// Single-op `Store32` on slot `active` (`SeqCst`), exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.SlotStoreActiveSeqCst[S: sync.Sync](&self, s: mut S, slot: u32, val: u32) {
    if Cast[int](slot) < MaxPublicProtocolSlots {
        // seq_cst; pairs with the seq_cst load in SlotLoadActiveSeqCst and AllReported
        sync.Store32(mut *s, &self.slots[Cast[int](slot)].active, val, atomic.SeqCst)
    }
}

/// Single-op `Store32` on slot `active` (`Release`), exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.SlotStoreActiveRelease[S: sync.Sync](&self, s: mut S, slot: u32, val: u32) {
    if Cast[int](slot) < MaxPublicProtocolSlots {
        // release; pairs with the acquire/seq_cst load in AllReported
        sync.Store32(mut *s, &self.slots[Cast[int](slot)].active, val, atomic.Release)
    }
}

/// Single-op `Load32` on slot `active` (`SeqCst`), exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.SlotLoadActiveSeqCst[S: sync.Sync](&self, s: mut S, slot: u32): u32 {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return 0
    }
    // seq_cst; pairs with the seq_cst store in Join and SlotStoreActiveSeqCst
    return sync.Load32(mut *s, &self.slots[Cast[int](slot)].active, atomic.SeqCst)
}

/// Single-op `Load32` on slot `reported_cycle`, exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.SlotLoadReported[S: sync.Sync](&self, s: mut S, slot: u32): u32 {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return 0
    }
    // acquire; pairs with the release in MarkReported and SlotStoreReported
    return sync.Load32(mut *s, &self.slots[Cast[int](slot)].reported_cycle, atomic.Acquire)
}

/// Single-op `Store32` on slot `reported_cycle`, exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.SlotStoreReported[S: sync.Sync](&self, s: mut S, slot: u32, c: u32) {
    if Cast[int](slot) < MaxPublicProtocolSlots {
        // release; pairs with the acquire in SlotLoadReported and AllReported
        sync.Store32(mut *s, &self.slots[Cast[int](slot)].reported_cycle, c, atomic.Release)
    }
}

/// Single-op `Load32` on slot `ack_round`, exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.SlotLoadAck[S: sync.Sync](&self, s: mut S, slot: u32): u32 {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return 0
    }
    // acquire; pairs with the release in AckDrainRound and SlotStoreAck
    return sync.Load32(mut *s, &self.slots[Cast[int](slot)].ack_round, atomic.Acquire)
}

/// Single-op `Store32` on slot `ack_round`, exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.SlotStoreAck[S: sync.Sync](&self, s: mut S, slot: u32, val: u32) {
    if Cast[int](slot) < MaxPublicProtocolSlots {
        // release; pairs with the acquire in SlotLoadAck and AllAcked
        sync.Store32(mut *s, &self.slots[Cast[int](slot)].ack_round, val, atomic.Release)
    }
}

/// Single-op `FetchAdd32` on `drain_round`, returning the new round number.
export PublicProtocol.BumpDrainRound[S: sync.Sync](&self, s: mut S): u32 {
    // acq_rel; pairs with the acquire in DrainRound
    return sync.FetchAdd32(mut *s, &self.drain_round, 1, atomic.AcqRel) +% 1
}

/// Single-op `FetchAdd32` on `weak_wake_round`, returning the new round number.
export PublicProtocol.BumpWeakWakeRound[S: sync.Sync](&self, s: mut S): u32 {
    // acq_rel; pairs with the acquire in WeakWakeRound
    return sync.FetchAdd32(mut *s, &self.weak_wake_round, 1, atomic.AcqRel) +% 1
}

/// Single-op `Load32` on slot `weak_wake_ack`, exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.SlotLoadWeakWake[S: sync.Sync](&self, s: mut S, slot: u32): u32 {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return 0
    }
    // acquire; pairs with the release in AckWeakWakeRound and SlotStoreWeakWake
    return sync.Load32(mut *s, &self.slots[Cast[int](slot)].weak_wake_ack, atomic.Acquire)
}

/// Single-op `Store32` on slot `weak_wake_ack`, exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.SlotStoreWeakWake[S: sync.Sync](&self, s: mut S, slot: u32, val: u32) {
    if Cast[int](slot) < MaxPublicProtocolSlots {
        // release; pairs with the acquire in SlotLoadWeakWake and AllWeakWakeAcked
        sync.Store32(mut *s, &self.slots[Cast[int](slot)].weak_wake_ack, val, atomic.Release)
    }
}

/// Single-op `Load32` on slot `weak_cycle`, exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.SlotLoadWeakCycle[S: sync.Sync](&self, s: mut S, slot: u32): u32 {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return 0
    }
    // acquire; pairs with the release in AckWeakClear and SlotStoreWeakCycle
    return sync.Load32(mut *s, &self.slots[Cast[int](slot)].weak_cycle, atomic.Acquire)
}

/// Single-op `Store32` on slot `weak_cycle`, exported for fine-grained protocol simulations (`HV3`).
export PublicProtocol.SlotStoreWeakCycle[S: sync.Sync](&self, s: mut S, slot: u32, c: u32) {
    if Cast[int](slot) < MaxPublicProtocolSlots {
        // release; pairs with the acquire in SlotLoadWeakCycle and AllWeakCleared
        sync.Store32(mut *s, &self.slots[Cast[int](slot)].weak_cycle, c, atomic.Release)
    }
}

/// PC3 helper entry (Dekker with `EnterWeakWait`/`StartDrainRound`/`EnterSweep`): returns true while helpers may trace.
export PublicProtocol.HelperEnter[S: sync.Sync](&self, s: mut S): bool {
    // seq_cst; pairs with the seq_cst load in BusyHelpers
    _ = sync.FetchAdd32(mut *s, &self.busy_helpers, 1, atomic.SeqCst)
    // seq_cst; pairs with the seq_cst stores in StartCycle/StartDrainRound/EnterWeakWait/EnterSweep
    p := sync.Load32(mut *s, &self.phase, atomic.SeqCst)
    if p == PubPhaseMarking || p == PubPhaseWeakWait {
        return true
    }
    // release; pairs with the seq_cst load in BusyHelpers
    _ = sync.FetchSub32(mut *s, &self.busy_helpers, 1, atomic.Release)
    return false
}

/// PC3 helper exit (`Release` pairs with `BusyHelpers`).
export PublicProtocol.HelperExit[S: sync.Sync](&self, s: mut S) {
    // release; pairs with the seq_cst load in BusyHelpers
    _ = sync.FetchSub32(mut *s, &self.busy_helpers, 1, atomic.Release)
}

/// Number of helpers currently inside a trace step (`SeqCst`).
export PublicProtocol.BusyHelpers[S: sync.Sync](&self, s: mut S): u32 {
    // seq_cst; pairs with the seq_cst increment in HelperEnter and release decrement in HelperExit
    return sync.Load32(mut *s, &self.busy_helpers, atomic.SeqCst)
}

/// PC6 Dekker entry before checking `PubPhaseSweeping` so `BeginPublicCycle` drains in-flight
/// `SweepUnmarkedPublic` callers before wiping public block mark bitmaps (`B-1`).
PublicProtocol.LargeSweepEnter[S: sync.Sync](&self, s: mut S) {
    // seq_cst; pairs with the seq_cst load in BusyLargeSweepers
    _ = sync.FetchAdd32(mut *s, &self.busy_large_sweepers, 1, atomic.SeqCst)
}

/// PC6 Dekker exit after `SweepUnmarkedPublic` completes (`B-1`).
PublicProtocol.LargeSweepExit[S: sync.Sync](&self, s: mut S) {
    // release; pairs with the seq_cst load in BusyLargeSweepers
    _ = sync.FetchSub32(mut *s, &self.busy_large_sweepers, 1, atomic.Release)
}

/// Number of agents currently inside `SweepUnmarkedPublic` (`SeqCst` Dekker with `BeginPublicCycle`, `B-1`).
export PublicProtocol.BusyLargeSweepers[S: sync.Sync](&self, s: mut S): u32 {
    // seq_cst; pairs with the seq_cst increment in LargeSweepEnter and release decrement in LargeSweepExit
    return sync.Load32(mut *s, &self.busy_large_sweepers, atomic.SeqCst)
}

/// Records new work pushed to `PublicWorklist` or flagged via `BlockFlagRescan` (`PC4` change detection).
export PublicProtocol.NoteWork[S: sync.Sync](&self, s: mut S) {
    // acq_rel; pairs with the seq_cst load in WorkSeq
    _ = sync.FetchAdd32(mut *s, &self.work_seq, 1, atomic.AcqRel)
}

/// Loads `work_seq` (`SeqCst`).
export PublicProtocol.WorkSeq[S: sync.Sync](&self, s: mut S): u32 {
    // seq_cst; pairs with the acq_rel increment in NoteWork
    return sync.Load32(mut *s, &self.work_seq, atomic.SeqCst)
}

/// Records a newly marked public cell (`WK7` fixed-point wake check).
export PublicProtocol.NotePubMark[S: sync.Sync](&self, s: mut S) {
    // acq_rel; pairs with the seq_cst load in PubMarkSeq
    _ = sync.FetchAdd32(mut *s, &self.pub_mark_seq, 1, atomic.AcqRel)
}

/// Loads `pub_mark_seq` (`SeqCst`).
export PublicProtocol.PubMarkSeq[S: sync.Sync](&self, s: mut S): u32 {
    // seq_cst; pairs with the acq_rel increment in NotePubMark
    return sync.Load32(mut *s, &self.pub_mark_seq, atomic.SeqCst)
}

/// PC1: Marks agent `slot` as having completed its local mark report for `cycle`.
export PublicProtocol.MarkReported[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32) {
    if Cast[int](slot) >= MaxPublicProtocolSlots || cycle == 0 {
        return
    }
    SlotMarkReportedAt(mut *s, &self.slots[Cast[int](slot)], cycle)
}

/// True when agent `slot` is active and has not yet reported for active `cycle`.
export PublicProtocol.NeedsReport[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32): bool {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return false
    }
    return SlotNeedsReportAt(mut *s, &self.slots[Cast[int](slot)], cycle)
}

/// PC1: True when every currently active agent has reported for `cycle`.
export PublicProtocol.AllReported[S: sync.Sync](&self, s: mut S, cycle: u32): bool {
    // acquire; pairs with the acq_rel in NoteSlotBound
    hwm := sync.Load32(mut *s, &self.slot_hwm, atomic.Acquire)
    lim := if Cast[int](hwm) > MaxPublicProtocolSlots { MaxPublicProtocolSlots } else { Cast[int](hwm) }
    for i in 0..lim {
        if SlotNeedsReportAt(mut *s, &self.slots[i], cycle) {
            return false
        }
    }
    return true
}

/// PC4: Begins a SATB flush handshake round (`drain_round += 1`, `phase = PubPhaseDrainRound`).
export PublicProtocol.StartDrainRound[S: sync.Sync](&self, s: mut S): u32 {
    // acq_rel; pairs with the acquire in DrainRound/Join/Leave
    next_r := sync.FetchAdd32(mut *s, &self.drain_round, 1, atomic.AcqRel) +% 1
    // seq_cst; pairs with the seq_cst load in Phase and HelperEnter
    sync.Store32(mut *s, &self.phase, PubPhaseDrainRound, atomic.SeqCst)
    return next_r
}

/// PC4: Returns to `PubPhaseMarking` when a drain round produced new work.
export PublicProtocol.ResumeMarking[S: sync.Sync](&self, s: mut S) {
    // seq_cst; pairs with the seq_cst load in Phase and HelperEnter
    sync.Store32(mut *s, &self.phase, PubPhaseMarking, atomic.SeqCst)
}

/// PC4: Agent (or parked-agent helper) acknowledges flush round `(cycle, round)`.
export PublicProtocol.AckDrainRound[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32, round: u32) {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return
    }
    SlotAckDrainAt(mut *s, &self.slots[Cast[int](slot)], cycle, round)
}

/// True when active agent `slot` still owes an acknowledgement for `(cycle, round)`.
export PublicProtocol.NeedsAck[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32, round: u32): bool {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return false
    }
    return SlotNeedsAckAt(mut *s, &self.slots[Cast[int](slot)], cycle, round)
}

/// PC4: True when all active agents acknowledged `(cycle, round)`.
export PublicProtocol.AllAcked[S: sync.Sync](&self, s: mut S, cycle: u32, round: u32): bool {
    // acquire; pairs with the acq_rel in NoteSlotBound
    hwm := sync.Load32(mut *s, &self.slot_hwm, atomic.Acquire)
    lim := if Cast[int](hwm) > MaxPublicProtocolSlots { MaxPublicProtocolSlots } else { Cast[int](hwm) }
    for i in 0..lim {
        if SlotNeedsAckAt(mut *s, &self.slots[i], cycle, round) {
            return false
        }
    }
    return true
}

/// WK7: Transitions from PC4 empty drain into ephemeron wake handshake round.
export PublicProtocol.EnterWeakWait[S: sync.Sync](&self, s: mut S): u32 {
    // acq_rel; pairs with the acquire in WeakWakeRound/Join/Leave
    next_r := sync.FetchAdd32(mut *s, &self.weak_wake_round, 1, atomic.AcqRel) +% 1
    // seq_cst; pairs with the seq_cst load in Phase and HelperEnter
    sync.Store32(mut *s, &self.phase, PubPhaseWeakWait, atomic.SeqCst)
    return next_r
}

/// Current WK7 ephemeron wake round.
export PublicProtocol.WeakWakeRound[S: sync.Sync](&self, s: mut S): u32 {
    // acquire; pairs with the acq_rel in EnterWeakWait
    return sync.Load32(mut *s, &self.weak_wake_round, atomic.Acquire)
}

/// WK7: Agent (or parked-agent helper) acknowledges checking deferred WeakMap keys for `(cycle, wround)`.
export PublicProtocol.AckWeakWakeRound[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32, wround: u32) {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return
    }
    SlotAckWeakWakeAt(mut *s, &self.slots[Cast[int](slot)], cycle, wround)
}

/// True when active agent `slot` still owes WK7 wake acknowledgement for `(cycle, wround)`.
export PublicProtocol.NeedsWeakWakeAck[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32, wround: u32): bool {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return false
    }
    return SlotNeedsWeakWakeAt(mut *s, &self.slots[Cast[int](slot)], cycle, wround)
}

/// WK7: True when all active agents checked deferred WeakMap keys for `(cycle, wround)`.
export PublicProtocol.AllWeakWakeAcked[S: sync.Sync](&self, s: mut S, cycle: u32, wround: u32): bool {
    // acquire; pairs with the acq_rel in NoteSlotBound
    hwm := sync.Load32(mut *s, &self.slot_hwm, atomic.Acquire)
    lim := if Cast[int](hwm) > MaxPublicProtocolSlots { MaxPublicProtocolSlots } else { Cast[int](hwm) }
    for i in 0..lim {
        if SlotNeedsWeakWakeAt(mut *s, &self.slots[i], cycle, wround) {
            return false
        }
    }
    return true
}

/// WK7: Transitions from ephemeron fixpoint into final weak-clearing handshake (`PubPhaseWeakClear`).
export PublicProtocol.EnterWeakClear[S: sync.Sync](&self, s: mut S) {
    // seq_cst; pairs with the seq_cst load in Phase and HelperEnter
    sync.Store32(mut *s, &self.phase, PubPhaseWeakClear, atomic.SeqCst)
}

/// WK7: Acknowledges that agent `slot` completed final public weak clearing for `cycle`.
export PublicProtocol.AckWeakClear[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32) {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return
    }
    SlotAckWeakClearAt(mut *s, &self.slots[Cast[int](slot)], cycle)
}

/// True when active agent `slot` still owes final weak clearing for `cycle`.
export PublicProtocol.NeedsWeakClear[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32): bool {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return false
    }
    return SlotNeedsWeakClearAt(mut *s, &self.slots[Cast[int](slot)], cycle)
}

/// WK7: True when all active agents finished final public weak clearing for `cycle`.
export PublicProtocol.AllWeakCleared[S: sync.Sync](&self, s: mut S, cycle: u32): bool {
    // acquire; pairs with the acq_rel in NoteSlotBound
    hwm := sync.Load32(mut *s, &self.slot_hwm, atomic.Acquire)
    lim := if Cast[int](hwm) > MaxPublicProtocolSlots { MaxPublicProtocolSlots } else { Cast[int](hwm) }
    for i in 0..lim {
        if SlotNeedsWeakClearAt(mut *s, &self.slots[i], cycle) {
            return false
        }
    }
    return true
}

/// PC6 / H8: Acknowledges that agent `slot` completed `SweepMixedPublicCells` for `cycle`.
export PublicProtocol.AckMixedSweep[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32) {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return
    }
    SlotAckMixedSweepAt(mut *s, &self.slots[Cast[int](slot)], cycle)
}

/// True when active agent `slot` still owes `H8` mixed-block public-start sweeping for `cycle`.
export PublicProtocol.NeedsMixedSweep[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32): bool {
    if Cast[int](slot) >= MaxPublicProtocolSlots {
        return false
    }
    return SlotNeedsMixedSweepAt(mut *s, &self.slots[Cast[int](slot)], cycle)
}

/// PC6 / H8: True when all active agents completed `H8` mixed-block public-start sweeping for `cycle`.
export PublicProtocol.AllMixedSwept[S: sync.Sync](&self, s: mut S, cycle: u32): bool {
    // acquire; pairs with the acq_rel in NoteSlotBound
    hwm := sync.Load32(mut *s, &self.slot_hwm, atomic.Acquire)
    lim := if Cast[int](hwm) > MaxPublicProtocolSlots { MaxPublicProtocolSlots } else { Cast[int](hwm) }
    for i in 0..lim {
        if SlotNeedsMixedSweepAt(mut *s, &self.slots[i], cycle) {
            return false
        }
    }
    return true
}

/// PC6: Lowers `flag_word`'s active bit (`SeqCst` for Dekker with `SlotJoinAt`) and enters `PubPhaseSweeping`.
export PublicProtocol.EnterSweep[S: sync.Sync](&self, s: mut S) {
    // acquire; pairs with the release in StartCycle
    c := sync.Load32(mut *s, &self.cycle, atomic.Acquire)
    // seq_cst; pairs with SlotJoinAt's seq_cst load of flag_word
    sync.Store32(mut *s, &self.flag_word, c << 1, atomic.SeqCst)
    // seq_cst; pairs with the seq_cst load in Phase and HelperEnter
    sync.Store32(mut *s, &self.phase, PubPhaseSweeping, atomic.SeqCst)
}

/// Ends the public cycle, returning `phase` to `PubPhaseIdle`.
export PublicProtocol.FinishCycle[S: sync.Sync](&self, s: mut S) {
    // acquire; pairs with the release in StartCycle
    c := sync.Load32(mut *s, &self.cycle, atomic.Acquire)
    // release; pairs with the acquire in FlagWord
    sync.Store32(mut *s, &self.flag_word, c << 1, atomic.Release)
    // seq_cst; pairs with the seq_cst load in Phase and StartCycle
    sync.Store32(mut *s, &self.phase, PubPhaseIdle, atomic.SeqCst)
}

// ---- Multi-waiter CollectPublic request queue (fixes single-slot pub_req.Swap hang) ----

const PubReqMaxEntries: u32 = 65_536
const PubReqInitEntries: u32 = 64

/// Multi-waiter FIFO batch queue of pending `CollectPublic` request IDs (`Send + Share`, zero `unsafe`).
/// Never overwrites or drops concurrent caller `req_id`s when multiple callers request public GC concurrently.
export linear view struct PublicRequestQueue {
    ids: vm.TrustedTable[u64]
    count: atomic.Atomic[u32]
    // lock PublicRequestQueue state lock
    lock: atomic.Spin[u32]
}

/// Creates a `PublicRequestQueue` with lazy growth up to 65,536 concurrent waiters (4 KiB initial commit).
export PublicRequestQueue.New(): vm.Error!PublicRequestQueue {
    t := try vm.TrustedTable[u64].New(PubReqMaxEntries, PubReqInitEntries, 0)
    return PublicRequestQueue(
        ids: t,
        count: atomic.Atomic[u32].New(0),
        lock: atomic.Spin[u32].New(0),
    )
}

/// Enqueues a non-zero `req_id` waiting on completion of the next public GC cycle.
export PublicRequestQueue.Enqueue(&self, req_id: u64): bool {
    if req_id == 0 {
        return false
    }
    var g := self.lock.Lock()
    n := *g.Ref()
    if n >= self.ids.MaxLen() {
        g.Unlock()
        return false
    }
    for n >= self.ids.CommittedLen() {
        _ = self.ids.GrowZeroed() else {
            g.Unlock()
            return false
        }
    }
    _ = self.ids.Set(n, req_id)
    next := n +% 1
    *g.Mut() = next
    // release; pairs with acquire load in HasPending/Len
    self.count.Store(next, atomic.Release)
    g.Unlock()
    return true
}

/// Drains all currently queued request IDs into `out` in FIFO order and returns the count drained.
export PublicRequestQueue.DrainInto(&self, out: mut List[u64]): int {
    // acquire; pairs with the release store in Enqueue
    if self.count.Load(atomic.Acquire) == 0 {
        return 0
    }
    var g := self.lock.Lock()
    n := *g.Ref()
    var drained := 0
    var i: u32 = 0
    for i < n {
        id := self.ids.Get(i)
        if id != 0 {
            out.Push(id) else {
                // Keep remaining undrained items compacted at the front so nothing is lost on OOM.
                var dst: u32 = 0
                var src := i
                for src < n {
                    _ = self.ids.Set(dst, self.ids.Get(src))
                    dst = dst +% 1
                    src = src +% 1
                }
                *g.Mut() = dst
                // release; pairs with acquire load in HasPending/Len
                self.count.Store(dst, atomic.Release)
                g.Unlock()
                return drained
            }
            drained += 1
        }
        i = i +% 1
    }
    *g.Mut() = 0
    // release; pairs with acquire load in HasPending/Len
    self.count.Store(0, atomic.Release)
    g.Unlock()
    return drained
}

/// True when at least one `CollectPublic` waiter is queued.
export PublicRequestQueue.HasPending(&self): bool {
    // acquire; pairs with release in Enqueue/DrainInto
    return self.count.Load(atomic.Acquire) != 0
}

/// Returns current number of queued `CollectPublic` waiters.
export PublicRequestQueue.Len(&self): u32 {
    // acquire; pairs with release in Enqueue/DrainInto
    return self.count.Load(atomic.Acquire)
}

/// Releases trusted memory owned by `PublicRequestQueue`.
export PublicRequestQueue.Release(self) {
    PublicRequestQueue(ids, count, lock) := self
    _ = count
    _ = lock
    ids.Release()
}
