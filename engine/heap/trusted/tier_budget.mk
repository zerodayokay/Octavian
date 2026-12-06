// Why: Ray, Glint, and Helios O1 need a per-agent, demand-committed table of 16-byte function budget and overlay entries at Cx.tier_budget.
// What: BudgetEntry, BudgetEntryBytes, OffBudget, OffQuickFails, OffOverlay, TierBudgetTable, BudgetSlot, and NoBudgetSlot.
// How: reserves the maximum entry range up front, commits blocks explicitly via CommitBlock before code-table index publication, pairs every Mk lookup with Cx ownership, and publishes committed lengths via release/acquire.

import cx
import oct_base.bits
import oct_platform.vm
import std.atomic
import std.mem

// The agent's tier-budget table: one 16-byte entry per function index, private to its agent, reached from
// `cx.tier_budget`. Ray spends an entry at every function entry and `Loop` (one subtract and a not-taken branch)
// and calls `TierHooks.OnBudget` when it goes negative; Glint and Helios O1 spend the same entry with one
// memory `sub`, so the layout below is a contract with `oct_jit.layout`. The table's address range is
// reserved at the code table's maximum and committed by block explicitly, never on touch; a freshly committed
// entry reads 0 (budget 0, no `quick_fails`, no overlay), so a function's first call goes negative and the
// policy sets the real budget.
//
//   [base, base + 64)          header: the committed entry count, a power of two (release-published)
//   [base + 64, ...)           the entries; `cx.tier_budget` is base + 64
//
// Mk readers must present the live, owned table. The Cx word is only a mirror for generated code.
// Before generated execution, the code table must commit each agent's budget block before publishing any of its
// indexes (`CommitBlock`). Mk readers also refuse indexes past the committed count.

/// One function's entry: the signed budget, Ray's `quick_fails` in the spare bytes after
/// it, and the agent-local overlay word (zero until tiered, never read by Ray).
export struct BudgetEntry {
    /// The signed 32-bit budget; negative means spent.
    export budget: i32
    /// Quickened-site guard failures in this agent since the last copy.
    export quick_fails: u16
    /// Zero; no reader.
    export reserved: u16
    /// This agent's code address for the function, or 0.
    export overlay: u64
}

/// Bytes of an entry (16).
export const BudgetEntryBytes: int = SizeOf[BudgetEntry]()

/// Byte offset of the budget in an entry (0).
export const OffBudget: int = mem.OffsetOf[BudgetEntry]("budget")

/// Byte offset of `quick_fails` in an entry (4).
export const OffQuickFails: int = mem.OffsetOf[BudgetEntry]("quick_fails")

/// Byte offset of the overlay word in an entry (8).
export const OffOverlay: int = mem.OffsetOf[BudgetEntry]("overlay")

// The header before the entries: the committed count at its first word.
const HeaderBytes: u64 = 64

// The entry bytes as a u64.
const EntryBytes: u64 = 16

/// An agent-local reservation that borrows its agent's block. Its slots borrow the reservation.
export linear view struct TierBudgetTable {
    res: vm.Reservation
    max_entries: u32
    committed_bytes: u64
    owner: AgentPoke
}

/// Reserves a table for `max_entries` function indexes (a power of two: the code table's maximum) and commits the
/// first `init_entries` (a power of two at most `max_entries`), which read 0.
export TierBudgetTable.New(owner: AgentPoke, max_entries: u32, init_entries: u32): vm.Error!TierBudgetTable from owner {
    if !bits.IsPowerOfTwo(u64(max_entries)) || !bits.IsPowerOfTwo(u64(init_entries)) || init_entries > max_entries {
        fail vm.Misaligned
    }
    reserve := bits.AlignUpU64(HeaderBytes +% u64(max_entries) *% EntryBytes, vm.GranuleAlign) else {
        fail vm.RangeError
    }
    res := try vm.Reservation.ReserveRegion(reserve)
    var t := TierBudgetTable(res: res, max_entries: max_entries, committed_bytes: 0, owner: owner)
    t.CommitTo(init_entries) else err {
        t.Release()
        fail err
    }
    return t
}

/// The value `cx.tier_budget` holds for this table: the first entry's address.
TierBudgetTable.Entries(&self): u64 {
    return self.res.Base() +% HeaderBytes
}

/// Publishes the generated-code mirror into this table's own Cx. An existing mirror must be uninstalled first.
export TierBudgetTable.Install(&self, c: mut cx.Cx): bool {
    if !self.owner.Pairs(&*c) || c.tier_budget != 0 {
        return false
    }
    c.tier_budget = Trunc[uint](self.Entries())
    return true
}

/// Clears this table's mirror before releasing it. Foreign Cx values and mirrors are untouched.
export TierBudgetTable.Uninstall(&self, c: mut cx.Cx): bool {
    if !self.InstalledIn(&*c) {
        return false
    }
    c.tier_budget = 0
    return true
}

TierBudgetTable.InstalledIn(&self, c: &cx.Cx): bool {
    return self.owner.Pairs(c) && u64(c.tier_budget) == self.Entries()
}

/// The committed entry count, a power of two.
export TierBudgetTable.CommittedLen(&self): u32 {
    return LoadCommitted(self.res.Base())
}

/// The committer the code table's index allocator calls when it commits index block `block`: commits entries
/// up to the block's end before any index in it is published, and answers false when the reservation cannot hold them
/// or the commit fails, so the allocation fails and publishes nothing.
export TierBudgetTable.CommitBlock(mut self, block: u32, block_entries: u32): bool {
    end := (u64(block) +% 1) *% u64(block_entries)
    if block_entries == 0 || end > u64(self.max_entries) {
        return false
    }
    var want := self.CommittedLen()
    for u64(want) < end {
        want <<= 1
    }
    self.CommitTo(want) else {
        return false
    }
    return true
}

// Commits the pages `count` entries need (a power of two at most the maximum) and publishes the count. Pages past the
// old commit read 0, so a new entry is free without a write (`doc/std/vm.md:38`@0373fed2).
TierBudgetTable.CommitTo(mut self, count: u32): vm.Error!void {
    bytes := bits.AlignUpU64(HeaderBytes +% u64(count) *% EntryBytes, vm.PageBytes) else {
        fail vm.RangeError
    }
    if bytes > self.committed_bytes {
        try self.res.Commit(self.committed_bytes, bytes -% self.committed_bytes)
        self.committed_bytes = bytes
    }
    if count > LoadCommitted(self.res.Base()) {
        StoreCommitted(self.res.Base(), count)
    }
}

/// Releases the reservation; the agent's Cx must no longer name it (`Uninstall`).
export TierBudgetTable.Release(self) {
    TierBudgetTable(res, max_entries, committed_bytes, owner) := self
    _ = max_entries
    _ = committed_bytes
    _ = owner
    res.Release()
}

// The committed count in the header at `base`, the table's reservation base.
LoadCommitted(base: u64): u32 {
    // acquire; pairs with the release in StoreCommitted, so the entries below the count are committed
    return RawAtomicU32(base).Load(atomic.Acquire)
}

// Publishes `count` in the header at `base`.
StoreCommitted(base: u64, count: u32) {
    // release; pairs with the acquire in LoadCommitted and SlotOf
    RawAtomicU32(base).Store(count, atomic.Release)
}

/// One committed entry lent by its owning table. The private loan keeps the reservation live and the slot on the
/// owning agent's task.
export plain view struct BudgetSlot {
    table: ?&TierBudgetTable
    at: u64
}

/// An empty slot. Spending or resetting it has no effect.
export const NoBudgetSlot: BudgetSlot = BudgetSlot(table: none, at: 0)

/// Lends the exact committed entry from this table for its owning, installed Cx. No address is derived from Cx.
export TierBudgetTable.SlotOf(&self, c: &cx.Cx, fn_index: u32): BudgetSlot from self {
    if !self.InstalledIn(c) || fn_index >= self.CommittedLen() {
        return NoBudgetSlot
    }
    return BudgetSlot(table: some(self), at: self.Entries() +% u64(fn_index) *% EntryBytes)
}

/// True when this slot names an entry.
export BudgetSlot.IsSome(&self): bool {
    return self.at != 0
}

/// Spends `w` from the entry's budget (8.1: 1 at a call, the loop's weight at a back-edge) and answers true when it
/// went negative, so the caller runs `TierHooks.OnBudget`. Nothing for NoBudgetSlot. One subtract on the entry and a
/// branch; the entry is the agent's own (8.1), so a plain access.
export BudgetSlot.Spend(self, w: i32): bool {
    if self.at == 0 {
        return false
    }
    b := RawRead[i32](self.at) -% w
    RawWrite[i32](self.at, b)
    return b < 0
}

/// The entry this slot names; a zero entry for NoBudgetSlot.
export BudgetSlot.Load(self): BudgetEntry {
    if self.at == 0 {
        return BudgetEntry(budget: 0, quick_fails: 0, reserved: 0, overlay: 0)
    }
    return RawRead[BudgetEntry](self.at)
}

/// Sets the entry's budget and `quick_fails`, keeping its overlay word (the policy's reset, 8.1 step 5, and the
/// quickener's count). Nothing for NoBudgetSlot.
export BudgetSlot.Reset(self, budget: i32, quick_fails: u16) {
    if self.at == 0 {
        return
    }
    RawWrite[u64](self.at, u64(bits.I32Bits(budget)) | (u64(quick_fails) << 32))
}
