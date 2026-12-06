// Why: an agent's old-space collection cycle needs lock-free phase transitions and helper-busy synchronization verifiable by deterministic interleaving.
// What: CyclePhases and phase constants PhaseIdle, PhaseMarking, PhaseFinal, PhaseEvacuating, PhaseSweeping, and PhaseWk7Wait.
// How: generic over oct_base.sync so the final pause and concurrent helpers synchronize via Dekker SeqCst store/load pairs on the phase word and busy-helper counter.

import oct_base.sync
import std.atomic

// Old-space cycle phases as a state machine generic over `oct_base.sync`, so both production atomics
// cycle and the count of marking helpers inside a packet, written generic over `oct_base.sync` so the engine runs
// and deterministic scheduler tests interleave the exact same single-operation shared-memory steps.
// shared-memory operation, so each is one interleaving point.
//
// Orderings: the final pause and a helper meet in Dekker's pattern. The agent stores the phase, then
// loads the busy count; a helper adds itself to the busy count, then loads the phase. All four are SeqCst, so in the
// one total order either the helper's load sees the final phase (it leaves without marking) or the agent's load sees
// the helper busy (the pause waits for its packet to end). A helper's exit is a release that pairs with that acquire
// side of the agent's SeqCst load, so the packet's marks happen before the pause reads the worklist.
//
// With single-agent marking, no helper enters so the busy count is 0 immediately.

/// No cycle runs: the barrier's SATB branch is off for this agent.
export const PhaseIdle: u32 = 0
/// OS2 step 2: concurrent marking; helpers may take packets.
export const PhaseMarking: u32 = 1
/// OS2 step 3: the final pause has begun; no helper starts a packet.
export const PhaseFinal: u32 = 2
/// Phase 3: evacuation slices.
export const PhaseEvacuating: u32 = 3
/// Phase 4: sweeping (performed on demand by the allocator).
export const PhaseSweeping: u32 = 4
/// WK7: local marking finished, holding private sweep until public cycle resolves deferred `WeakMap` keys.
export const PhaseWk7Wait: u32 = 5

/// The cycle's shared words (OS2): the phase, and the helpers inside a marking packet (OS3).
export view struct CyclePhases {
    word: atomic.Atomic[u32]
    helpers: atomic.Atomic[u32]
}

/// Idle, no helper busy.
export CyclePhases.New(): CyclePhases {
    return CyclePhases(word: atomic.Atomic[u32].New(PhaseIdle), helpers: atomic.Atomic[u32].New(0))
}

/// The agent moves the cycle to phase `p` (OS2): one store.
export CyclePhases.Set[S: sync.Sync](&self, s: mut S, p: u32) {
    // seq_cst; pairs with the helper's seq_cst load in `Phase` (Dekker, above): a helper that loads after this store
    // sees `p`.
    sync.Store32(mut *s, &self.word, p, atomic.SeqCst)
}

/// The cycle's phase: one load, by the agent or a helper.
export CyclePhases.Phase[S: sync.Sync](&self, s: mut S): u32 {
    // seq_cst; pairs with the agent's seq_cst store in `Set`.
    return sync.Load32(mut *s, &self.word, atomic.SeqCst)
}

/// A helper announces it may start a packet (OS3); it must then read `Phase` and leave unless it is still marking.
export CyclePhases.Enter[S: sync.Sync](&self, s: mut S) {
    // seq_cst; pairs with the agent's seq_cst load in `Busy` (Dekker, above).
    _ = sync.FetchAdd32(mut *s, &self.helpers, 1, atomic.SeqCst)
}

/// A helper leaves, its packet's marks done.
export CyclePhases.Exit[S: sync.Sync](&self, s: mut S) {
    // release; pairs with the agent's load in `Busy`: the packet's marks and pushes happen before the pause reads them.
    _ = sync.FetchSub32(mut *s, &self.helpers, 1, atomic.Release)
}

/// The helpers inside a packet, which the final pause waits to see 0 before it finishes marking (OS2 step 3).
export CyclePhases.Busy[S: sync.Sync](&self, s: mut S): u32 {
    // seq_cst; pairs with the helpers' seq_cst `Enter` and release `Exit`.
    return sync.Load32(mut *s, &self.helpers, atomic.SeqCst)
}

/// The phase read by the agent, which alone writes it, so a relaxed read in place suffices (no other task orders by
/// it); the agent's own fast checks use it.
export CyclePhases.Current(&self): u32 {
    // relaxed; the agent reads its own last store (program order).
    return self.word.Load(atomic.Relaxed)
}
