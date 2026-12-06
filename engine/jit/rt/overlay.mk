// Why: Per-agent Helios specialization needs lock-free agent-local entry-point overrides without modifying shared cluster CodeTable entries.
// What: AgentBudgetRefill, AgentOverlayWrite, AgentOverlayRead, AgentOverlayClearAll, and AgentOverlayCollectCx.
// How: Accesses the 16-byte slots following the 64-byte TierBudgetTable header via Acquire/Release atomic operations for thread-safe overlay dispatch and code GC scanning.

import oct_heap.cx
import oct_heap.trusted
import std.atomic

// TierBudgetTable lays out a 64-byte header before `cx.tier_budget` whose first u32 is the release-published
// committed entry count.
const OverlayHeaderBytes: uint = 64
const OverlayEntryBytes: u64 = 16

OverlayWordFromBase(base: uint, fn_index: u32): (committed: u32, word: ?&atomic.Atomic[u64]) {
    if base == 0 || (base & (OverlayHeaderBytes - 1)) != 0 {
        return (committed: 0, word: none)
    }
    // Acquire; pairs with the Release stores in TierBudgetTable.New and CommitTo.
    committed := RtRef[atomic.Atomic[u32]](base - OverlayHeaderBytes).Load(atomic.Acquire)
    if fn_index >= committed {
        return (committed: committed, word: none)
    }
    word_addr := base +% Trunc[uint](u64(fn_index) *% OverlayEntryBytes +% u64(trusted.OffOverlay))
    return (committed: committed, word: some(RtRef[atomic.Atomic[u64]](word_addr)))
}

// Validates `pk.Pairs(c)`, `c.tier_budget` alignment, and `fn_index < committed_entries`, returning the atomic
// overlay word (`&atomic.Atomic[u64]`) at `c.tier_budget + fn_index * 16 + OffOverlay`, or `none`.
AgentOverlaySlot(c: &cx.Cx, pk: trusted.AgentPoke, fn_index: u32): ?&atomic.Atomic[u64] {
    if !pk.Pairs(c) {
        return none
    }
    return OverlayWordFromBase(c.tier_budget, fn_index).word
}

/// Refills `c`'s agent-local budget entry for `fn_index` to `refill` without modifying its overlay word.
export AgentBudgetRefill(c: &cx.Cx, pk: trusted.AgentPoke, fn_index: u32, refill: i32): bool {
    if !pk.Pairs(c) {
        return false
    }
    base := c.tier_budget
    if base == 0 || (base & (OverlayHeaderBytes - 1)) != 0 {
        return false
    }
    // acquire; pairs with the release stores in TierBudgetTable.New and CommitTo
    committed := RtRef[atomic.Atomic[u32]](base - OverlayHeaderBytes).Load(atomic.Acquire)
    if fn_index >= committed {
        return false
    }
    budget_addr := base +% Trunc[uint](u64(fn_index) *% OverlayEntryBytes +% u64(trusted.OffBudget))
    // release; pairs with the acquire/ray budget checks over cx.tier_budget
    RtRef[atomic.Atomic[u32]](budget_addr).Store(Trunc[u32](refill), atomic.Release)
    return true
}

/// Writes `addr` (or `0` to clear) into `c`'s agent-local overlay word for `fn_index` using Release ordering.
export AgentOverlayWrite(c: &cx.Cx, pk: trusted.AgentPoke, fn_index: u32, addr: u64): bool {
    slot := AgentOverlaySlot(c, pk, fn_index) else { return false }
    // Release; pairs with Acquire loads in AgentOverlayRead and AgentOverlayCollectCx.
    slot.Store(addr, atomic.Release)
    return true
}

/// Reads `c`'s agent-local overlay word for `fn_index` using Acquire ordering (`0` if absent or out of range).
export AgentOverlayRead(c: &cx.Cx, pk: trusted.AgentPoke, fn_index: u32): u64 {
    slot := AgentOverlaySlot(c, pk, fn_index) else { return 0 }
    // Acquire; pairs with Release store in AgentOverlayWrite.
    return slot.Load(atomic.Acquire)
}

/// Clears all overlay words in `c` up to `max_fn` (typically `code_table.AllocatedCount()`) on agent exit.
export AgentOverlayClearAll(c: &cx.Cx, pk: trusted.AgentPoke, max_fn: u32) {
    var i: u32 = 0
    for i < max_fn {
        slot := AgentOverlaySlot(c, pk, i) else { break }
        // Release; pairs with the Acquire in AgentOverlayRead and AgentOverlayCollectCx.
        slot.Store(0, atomic.Release)
        i += 1
    }
}

// Reads `(committed, overlay_addr)` for `fn_index` from a registered live agent's `cx_addr` under `LiveTierState.state_lock`.
AgentOverlayReadLiveAt(cx_addr: uint, fn_index: u32): (committed: u32, addr: u64) {
    if cx_addr == 0 || (cx_addr & 7) != 0 {
        return (committed: 0, addr: 0)
    }
    c := RtRef[cx.Cx](cx_addr)
    res := OverlayWordFromBase(c.tier_budget, fn_index)
    slot := res.word else {
        return (committed: res.committed, addr: 0)
    }
    // Acquire; pairs with the Release stores in AgentOverlayWrite and AgentOverlayClearAll.
    return (committed: res.committed, addr: slot.Load(atomic.Acquire))
}

/// Scans all committed overlay words up to `max_fn` from live agent `cx_addr`, appending non-zero entry addresses
/// to `out`. Returns `false` on OOM so code GC fails closed without freeing live entries.
export AgentOverlayCollectCx(cx_addr: uint, max_fn: u32, out: mut List[u64]): bool {
    if max_fn == 0 {
        return true
    }
    first := AgentOverlayReadLiveAt(cx_addr, 0)
    if first.committed == 0 {
        return true
    }
    if first.addr != 0 {
        out.Push(first.addr) else { return false }
    }
    limit := if max_fn < first.committed { max_fn } else { first.committed }
    var i: u32 = 1
    for i < limit {
        step := AgentOverlayReadLiveAt(cx_addr, i)
        if step.addr != 0 {
            out.Push(step.addr) else { return false }
        }
        i += 1
    }
    return true
}
