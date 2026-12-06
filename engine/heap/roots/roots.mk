// Why: engine code operating inside the heap needs compile-time loan-tracked capabilities, unrooted views, scoped `Local` handles, and linear `Global` handles to prevent raw pointer misuse across GC.
// What: `Layer`, `MaxRootSlots`, `MaxGlobalSlots`, tag types, `Heap`, `NoScript`, `Ref`, `RefValue`, `Local`, `Roots`, `Global`, `GlobalTable`, `SplitValuesAt`, and `ValueChunksMut`.
// How: binds `Heap` to one task via `!Share` `Cell[u8]` and `NoSend` after checking `AgentPoke.Pairs`, uses Mk lifetime borrows (`from`) for `Ref`/`Local`, and makes `Global` linear.

import cage
import cx
import stack
import trusted
import word

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cage.Layer() + stack.Layer() + trusted.Layer() + cx.Layer() + word.Layer()
}

/// Maximum number of rooted handle slots in one `Roots` frame.
export const MaxRootSlots: u32 = 64

/// Maximum number of persistent handle slots in one `GlobalTable`.
export const MaxGlobalSlots: u32 = 64

/// Marker tag type for generic cell handles in tests and low-level heap code.
export struct CellTag {}

/// Marker tag type for string cell handles.
export struct StrTag {}

/// Marker tag type for object cell handles.
export struct ObjTag {}

/// Per-agent inside heap capability.
/// Holds a non-carrier `Cell[u8]` marker (`!Share`, `!Freeze`, `LoanInterior = false`)
/// so &Heap cannot cross a task boundary while staying read-only for loan tracking, a mutable reference to the agent's
/// `Cx` through which Halo's per-agent state is reached, the agent's poke token that the polls read,
/// and, for a running agent, the cluster's shared code table, through which a call reaches its callee's
/// function entry and verified code with no unsafe read of `cx.code_table`. It holds references, not the agent's views
/// (`trusted.Agent`): the environment's string heap holds the Cx `mut` for the environment's life, so a Heap made there
/// has only that Cx and the token the views gave beside it (`Agent.AgentPoke`). A Heap made from a Cx and a token is
/// checked to pair them (`trusted.AgentPoke.Pairs`, one address compare per mint, none per poll).
export view struct Heap {
    marker_cell: Cell[u8]
    cx_ref: mut cx.Cx
    ap: trusted.AgentPoke
    code_table: ?&trusted.CodeTable
    budget: ?&trusted.TierBudgetTable
    // Not Send (K6): the Cx and the poke record are the agent's own task's.
    ns: trusted.NoSend
}

/// Creates a `Heap` capability over the agent's `Cx` `c` and its poke token `ap`, with no code
/// table; returns `none` when `c` is not the `Cx` of `ap`'s block (a forged pair).
export Heap.New(c: mut cx.Cx, ap: trusted.AgentPoke): ?Heap from c, ap {
    if !ap.Pairs(&*c) {
        return none
    }
    return some(Heap(marker_cell: Cell.New(0), cx_ref: c, ap: ap, code_table: none, budget: none, ns: trusted.NoSend.New()))
}

/// Lends a table to a Ray fixture. The slot lookup still checks that the table owns this Heap's Cx.
export Heap.WithBudget(c: mut cx.Cx, ap: trusted.AgentPoke, table: &trusted.TierBudgetTable): ?Heap from c, ap, table {
    if !ap.Pairs(&*c) {
        return none
    }
    return some(Heap(marker_cell: Cell.New(0), cx_ref: c, ap: ap, code_table: none, budget: some(table), ns: trusted.NoSend.New()))
}

/// Creates a Heap capability over the agent's views, for a caller holding them (the agent loop, tests): the views are
/// one block's by construction, so nothing is checked.
export Heap.Of(a: mut trusted.Agent): Heap from a {
    ap := a.AgentPoke()
    return Heap(marker_cell: Cell.New(0), cx_ref: a.CxMut(), ap: ap, code_table: none, budget: none, ns: trusted.NoSend.New())
}

/// Creates the Heap capability of a running agent: over its Cx, its poke token and the cluster's code table `ct`
/// code table, which `Call` and `Construct` read; Ray's entry makes one for the frames it runs. `none` for a forged pair,
/// as `New`.
export Heap.NewRunning(c: mut cx.Cx, ap: trusted.AgentPoke, ct: &trusted.CodeTable): ?Heap from c, ap, ct {
    if !ap.Pairs(&*c) {
        return none
    }
    return some(Heap(marker_cell: Cell.New(0), cx_ref: c, ap: ap, code_table: some(ct), budget: none, ns: trusted.NoSend.New()))
}

/// The cluster's code table of a running agent's Heap (NewRunning), or none for one made by New.
export Heap.Code(&self): ?&trusted.CodeTable from self {
    return self.code_table
}

/// Returns a shared borrow of the agent's Cx (cannot collect).
export Heap.Cx(&self): &cx.Cx from self {
    return &*self.cx_ref
}

/// Returns an exclusive borrow of the agent's Cx (may collect or allocate).
export Heap.CxMut(mut self): mut cx.Cx from self {
    return mut *self.cx_ref
}

/// The agent's poke token, which the polls read (CT11.1). `from self.ap`: the copy borrows the agent's block, not the
/// Heap, so a poll loop takes it once and still lends `mut` the Heap between polls (K1).
export Heap.AgentPoke(&self): trusted.AgentPoke from self.ap {
    return self.ap
}

/// Lends the exact committed slot, when an owned table has been supplied and installed.
export Heap.BudgetSlot(&self, fn_index: u32): trusted.BudgetSlot from self.budget {
    if table := self.budget {
        return table.SlotOf(&*self.cx_ref, fn_index)
    }
    return trusted.NoBudgetSlot
}

/// Exercises non-carrier Cell[u8] interior mutation through &Heap without requiring mut view (PR #13).
export Heap.TouchMarker(&self): u8 {
    next := self.marker_cell.Load() +% 1
    self.marker_cell.Store(next)
    return next
}

/// Reads the current non-carrier marker counter on &Heap.
export Heap.Marker(&self): u8 {
    return self.marker_cell.Load()
}

/// Reborrows `mut Heap` into a `NoScript` capability.
/// Conflicting with any live Ref[T] (E0501), while forbidding script execution.
export Heap.NoScript(mut self): NoScript from self {
    return NoScript(marker_cell: Cell.New(0), cx_ref: mut *self.cx_ref)
}

/// Heap capability for operations that may allocate or collect but cannot run script.
/// Holds a non-carrier Cell[u8] marker (!Share) and an exclusive borrow of Cx, with no path back to mut Heap.
export view struct NoScript {
    marker_cell: Cell[u8]
    cx_ref: mut cx.Cx
}

/// Returns a shared borrow of the agent's Cx from NoScript.
export NoScript.Cx(&self): &cx.Cx from self {
    return &*self.cx_ref
}

/// Returns an exclusive borrow of the agent's Cx from NoScript (allocation/collection only, no script).
export NoScript.CxMut(mut self): mut cx.Cx from self {
    return mut *self.cx_ref
}

/// Exercises non-carrier Cell[u8] interior mutation through &NoScript without requiring mut view.
export NoScript.TouchMarker(&self): u8 {
    next := self.marker_cell.Load() +% 1
    self.marker_cell.Store(next)
    return next
}

/// Four-byte copyable unrooted cell reference carrying a shared loan on `&Heap`.
/// Valid only until the next safepoint (mut Heap or mut NoScript call fails with E0501).
export plain view struct Ref[T] {
    idx: u32
}

/// Constructs a 4-byte `Ref[T]` tied to a shared borrow of `Heap`.
export MakeRef[T](h: &Heap, idx: u32): Ref[T] from h {
    _ = h
    return Ref[T](idx: idx)
}

/// Constructs a 4-byte Ref[T] tied to a shared borrow of NoScript (A-39).
export MakeRefNoScript[T](ns: &NoScript, idx: u32): Ref[T] from ns {
    _ = ns
    return Ref[T](idx: idx)
}

/// Returns the raw 32-bit cage index carried by this Ref[T].
export Ref.Index(self): u32 {
    return self.idx
}

/// Eight-byte copyable unrooted value word carrying a shared loan on `&Heap`.
/// Enforces the same E0501 rule as Ref[T] so a raw value word cannot survive a mut Heap call.
export plain view struct RefValue {
    w: word.Value
}

/// Constructs an 8-byte `RefValue` tied to a shared borrow of `Heap`.
export MakeRefValue(h: &Heap, w: word.Value): RefValue from h {
    _ = h
    return RefValue(w: w)
}

/// Constructs an 8-byte RefValue tied to a shared borrow of NoScript (A-39).
export MakeRefValueNoScript(ns: &NoScript, w: word.Value): RefValue from ns {
    _ = ns
    return RefValue(w: w)
}

/// Returns the underlying 64-bit NaN-boxed value word.
export RefValue.Word(self): word.Value {
    return self.w
}

/// Four-byte copyable rooted handle carrying a shared loan on `&Roots`.
/// Survives mut Heap calls and cannot escape its enclosing Roots scope (E0603).
export plain view struct Local[T] {
    slot_idx: u32
}

/// Returns the slot index of this rooted Local[T] handle inside its Roots scope.
export Local.Slot(self): u32 {
    return self.slot_idx
}

/// Scoped handle region backing `Local[T]` and `Local[word.Value]` handles.
/// Uses non-carrier Cell[u32] / Cell[u64] storage so pushing a new root through &Roots never conflicts
/// with existing Local[T] handles borrowed from the same scope (two-signature rule).
export view struct Roots {
    count: Cell[u32]
    slots: [64]Cell[u64]
}

/// Creates an empty Roots handle scope.
export Roots.New(): Roots {
    return Roots(
        count: Cell.New(0),
        slots: [
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
            Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined), Cell.New(word.Undefined),
        ],
    )
}

/// Returns the number of currently rooted slots in this Roots scope.
export Roots.Len(&self): u32 {
    return self.count.Load()
}

/// Roots a cell `Ref[T]` in this scope and returns a 4-byte `Local[T]` borrowed from `&Roots`.
export Roots.Root[T](&self, r: Ref[T]): ?Local[T] from self {
    cur := self.count.Load()
    if cur >= MaxRootSlots {
        return none
    }
    self.slots[Cast[int](cur)].Store(u64(r.idx))
    self.count.Store(cur +% 1)
    return some(Local[T](slot_idx: cur))
}

/// Roots a raw cage index in this scope and returns a 4-byte Local[T] borrowed from &Roots.
export Roots.RootIndex[T](&self, idx: u32): ?Local[T] from self {
    cur := self.count.Load()
    if cur >= MaxRootSlots {
        return none
    }
    self.slots[Cast[int](cur)].Store(u64(idx))
    self.count.Store(cur +% 1)
    return some(Local[T](slot_idx: cur))
}

/// Roots a 64-bit RefValue in this scope and returns a 4-byte Local[word.Value] borrowed from &Roots.
export Roots.RootValue(&self, v: RefValue): ?Local[word.Value] from self {
    cur := self.count.Load()
    if cur >= MaxRootSlots {
        return none
    }
    self.slots[Cast[int](cur)].Store(v.w)
    self.count.Store(cur +% 1)
    return some(Local[word.Value](slot_idx: cur))
}

/// Roots a raw word.Value in this scope and returns a 4-byte Local[word.Value] borrowed from &Roots.
export Roots.RootWord(&self, w: word.Value): ?Local[word.Value] from self {
    cur := self.count.Load()
    if cur >= MaxRootSlots {
        return none
    }
    self.slots[Cast[int](cur)].Store(w)
    self.count.Store(cur +% 1)
    return some(Local[word.Value](slot_idx: cur))
}

/// Unroots a Local[T] into a 4-byte Ref[T] tied to &Heap (valid until the next safepoint).
export Roots.Deref[T](&self, h: &Heap, loc: Local[T]): Ref[T] from h {
    _ = h
    if loc.slot_idx >= MaxRootSlots {
        return Ref[T](idx: 0)
    }
    raw_idx := Trunc[u32](self.slots[Cast[int](loc.slot_idx)].Load())
    return Ref[T](idx: raw_idx)
}

/// Unroots a Local[word.Value] into an 8-byte RefValue tied to &Heap (valid until the next safepoint).
export Roots.DerefValue(&self, h: &Heap, loc: Local[word.Value]): RefValue from h {
    _ = h
    if loc.slot_idx >= MaxRootSlots {
        return RefValue(w: word.Undefined)
    }
    return RefValue(w: self.slots[Cast[int](loc.slot_idx)].Load())
}

/// Unroots a Local[T] into a 4-byte Ref[T] tied to &NoScript (A-39, valid until the next mut NoScript call).
export Roots.DerefNoScript[T](&self, ns: &NoScript, loc: Local[T]): Ref[T] from ns {
    _ = ns
    if loc.slot_idx >= MaxRootSlots {
        return Ref[T](idx: 0)
    }
    raw_idx := Trunc[u32](self.slots[Cast[int](loc.slot_idx)].Load())
    return Ref[T](idx: raw_idx)
}

/// Unroots a Local[word.Value] into an 8-byte RefValue tied to &NoScript (A-39).
export Roots.DerefValueNoScript(&self, ns: &NoScript, loc: Local[word.Value]): RefValue from ns {
    _ = ns
    if loc.slot_idx >= MaxRootSlots {
        return RefValue(w: word.Undefined)
    }
    return RefValue(w: self.slots[Cast[int](loc.slot_idx)].Load())
}

/// Updates the cage index stored in a rooted slot (used by moving collectors during root rewriting).
export Roots.RewriteSlot(&self, slot: u32, new_word: u64): bool {
    if slot >= self.count.Load() || slot >= MaxRootSlots {
        return false
    }
    self.slots[Cast[int](slot)].Store(new_word)
    return true
}

/// Four-byte linear persistent handle that must be explicitly released via `GlobalTable.Release`.
export linear struct Global[T] {
    slot_idx: u32
}

/// Returns the global-table slot index of this linear Global[T].
export Global.Slot(&self): u32 {
    return self.slot_idx
}

/// Per-agent persistent handle table owning `Global[T]` slot storage.
export struct GlobalTable {
    count: u32
    used: [64]bool
    slots: [64]u64
}

/// Creates an empty GlobalTable.
export GlobalTable.New(): GlobalTable {
    return GlobalTable(count: 0, used: [false; 64], slots: [word.Undefined; 64])
}

/// Returns the number of live Global[T] handles in this table.
export GlobalTable.Len(&self): u32 {
    return self.count
}

/// Allocates a new linear Global[T] holding cage index idx.
export GlobalTable.Insert[T](mut self, idx: u32): ?Global[T] {
    var i: u32 = 0
    for i < MaxGlobalSlots {
        ii := Cast[int](i)
        if !self.used[ii] {
            self.used[ii] = true
            self.slots[ii] = u64(idx)
            self.count = self.count +% 1
            return some(Global[T](slot_idx: i))
        }
        i = i +% 1
    }
    return none
}

/// Allocates a new linear Global[word.Value] holding a 64-bit NaN-boxed value word.
export GlobalTable.InsertWord(mut self, w: word.Value): ?Global[word.Value] {
    var i: u32 = 0
    for i < MaxGlobalSlots {
        ii := Cast[int](i)
        if !self.used[ii] {
            self.used[ii] = true
            self.slots[ii] = w
            self.count = self.count +% 1
            return some(Global[word.Value](slot_idx: i))
        }
        i = i +% 1
    }
    return none
}

/// Reads the cage index stored for a live Global[T] as a Ref[T] tied to &Heap.
export GlobalTable.Deref[T](&self, h: &Heap, g: &Global[T]): Ref[T] from h {
    _ = h
    if g.slot_idx >= MaxGlobalSlots || !self.used[Cast[int](g.slot_idx)] {
        return Ref[T](idx: 0)
    }
    return Ref[T](idx: Trunc[u32](self.slots[Cast[int](g.slot_idx)]))
}

/// Reads the 64-bit value word stored for a live Global[word.Value] as a RefValue tied to &Heap.
export GlobalTable.DerefValue(&self, h: &Heap, g: &Global[word.Value]): RefValue from h {
    _ = h
    if g.slot_idx >= MaxGlobalSlots || !self.used[Cast[int](g.slot_idx)] {
        return RefValue(w: word.Undefined)
    }
    return RefValue(w: self.slots[Cast[int](g.slot_idx)])
}

/// Consumes a linear Global[T] and frees its table slot for reuse.
export GlobalTable.Release[T](mut self, g: Global[T]) {
    Global(slot_idx) := g
    if slot_idx < MaxGlobalSlots {
        ii := Cast[int](slot_idx)
        if self.used[ii] {
            self.used[ii] = false
            self.slots[ii] = word.Undefined
            self.count = self.count -% 1
        }
    }
}

/// Splits a mutable slice of value words at `mid` via `Slice.SplitAt` into two disjoint mutable halves.
export SplitValuesAt(s: mut []word.Value, mid: int): ?(left: mut []word.Value, right: mut []word.Value) from s {
    if mid < 0 || mid > s.Len() {
        return none
    }
    return some(s.SplitAt(mid))
}

/// Splits a mutable slice of value words into disjoint mutable chunks of size `chunk_size` via `Slice.ChunksMut`.
export ValueChunksMut(s: mut []word.Value, chunk_size: int): ?ChunksMut[word.Value] from s {
    if chunk_size <= 0 {
        return none
    }
    return some(s.ChunksMut(chunk_size))
}
