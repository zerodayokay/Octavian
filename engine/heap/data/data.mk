// Why: ArrayBuffer, SharedArrayBuffer, and string backing stores need stable, non-moving allocations in the data cage coordinated safely across agents in a cluster.
// What: `Layer`, `MaxStoreBytes`, `AllocatableFlags`, and `Stores` (`New`, `NewCluster`, `NewClusterFromUsable`, `NewRange`, `Allocate`, `AllocateWith`, `Resize`, `Detach`, `Transfer`, `Retain`, `ReleaseShared`, `AgentEnded`).
// How: serializes mutations through an internal spin lock in `Stores`, keeps detached/transferred entries live at length 0 until sweep, and accesses bytes solely via `cage` data accessors.

import cage
import oct_platform.vm
import std.atomic
import trusted

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cage.Layer() + trusted.Layer()
}

/// A single store's reservation cap (4 GiB, a target; XM1): larger buffers are a RangeError at construction.
export const MaxStoreBytes: u64 = 4_294_967_296

/// The flags a caller may ask for when allocating (XM1, XM2, XM6, 01 T11).
export const AllocatableFlags: u8 = trusted.StoreFlagShared | trusted.StoreFlagResizable | trusted.StoreFlagHost | trusted.StoreFlagString

/// The cluster's thread-safe (`Send + Share`) data-cage allocator, backing-store table, accounts and pressure counters (XM1 to XM6).
export linear view struct Stores {
    // lock data.Stores backing-store lock
    state: atomic.Spin[StoresState]
}

/// Makes the stores of the data cage of `c`, with a backing-store table of `max_entries` entries (a power of two).
export Stores.New(a: &Arena, c: &cage.Cage, max_entries: u32): vm.Error!Stores from a {
    _ = a
    return try Stores.NewClusterFromUsable(c.DataUsableSize(), max_entries)
}

/// Makes a cluster-wide `Send + Share` `Stores` over the full data cage of `c` without requiring an `&Arena`.
export Stores.NewCluster(c: &cage.Cage, max_entries: u32): vm.Error!Stores from c {
    return try Stores.NewClusterFromUsable(c.DataUsableSize(), max_entries)
}

/// Makes a cluster-wide `Send + Share` `Stores` given `usable_bytes` (no reference borrows held by `Stores`).
export Stores.NewClusterFromUsable(usable_bytes: u64, max_entries: u32): vm.Error!Stores {
    pages := usable_bytes >> 12
    limit := if pages > 0xFFFF_FFFF { 0xFFFF_FFFF } else { Trunc[u32](pages) }
    window := if limit > DataLowGuardPages { limit -% DataLowGuardPages } else { 0 }
    return try Stores.NewWindowWithMax(usable_bytes, DataLowGuardPages, window, max_entries, usable_bytes >> 3)
}

/// Makes an isolated data-cage `Stores` bounded to disjoint pages `[start_page, start_page + window_pages)`.
export Stores.NewRange(
    a: &Arena,
    c: &cage.Cage,
    start_page: u32,
    window_pages: u32,
    max_entries: u32,
): vm.Error!Stores from a {
    _ = a
    window_bytes := u64(window_pages) *% DataPageBytes
    return try Stores.NewWindowWithMax(c.DataUsableSize(), start_page, window_pages, max_entries, window_bytes >> 3)
}

Stores.NewWindowWithMax(
    usable: u64,
    start_page: u32,
    window_pages: u32,
    max_entries: u32,
    max_uncommitted: u64,
): vm.Error!Stores {
    max_pages := usable >> 12
    if start_page < DataLowGuardPages || u64(start_page) +% u64(window_pages) > max_pages {
        fail vm.RangeError
    }
    init := if max_entries < trusted.DefaultInitStores { max_entries } else { trusted.DefaultInitStores }
    table := try trusted.BackingStoreTable.New(max_entries, init)
    runs := SharedRunAlloc.NewRange(start_page, start_page +% window_pages) else err {
        table.Release()
        fail err
    }
    slabs := SharedSlabs.New() else err {
        runs.Release()
        table.Release()
        fail err
    }
    accounts := SharedAccounts.New() else err {
        slabs.Release()
        runs.Release()
        table.Release()
        fail err
    }
    return Stores(
        state: atomic.Spin[StoresState].New(StoresState(
            table: table,
            runs: runs,
            slabs: slabs,
            accounts: accounts,
            max_uncommitted: max_uncommitted,
        )),
    )
}

/// Releases and decommits all non-shared live stores and slabs held by this `Stores` window before closing.
/// Returns `true` iff no live `StoreFlagShared` store remained, making the page window safe to recycle.
export Stores.ReleaseAll(&self, c: &cage.Cage, rt: &vm.ReservationTable): bool {
    var has_live_shared: bool
    {
        var g := self.state.Lock()
        defer g.Unlock()
        st := g.Mut()
        has_live_shared = false
        n := st.table.CommittedLen()
        var i: u32 = 1
        for i < n {
            idx := trusted.StoreIndex(raw: i)
            e := st.table.Get(idx)
            if (e.flags & trusted.StoreFlagLive) != 0 {
                if (e.flags & trusted.StoreFlagShared) != 0 && e.refs > 0 {
                    has_live_shared = true
                } else {
                    _ = FreeEntryLocked(st, c, rt, idx, e)
                }
            }
            i = i +% 1
        }
        if !has_live_shared {
            st.slabs.DecommitAll(c, rt)
        }
    }
    return !has_live_shared
}

/// Releases the backing-store table and allocator metadata. The data cage's pages go with the cage's own release (C10).
export Stores.Close(self) {
    Stores(state) := self
    state.Into().Close()
}

/// The backing-store table reader view: typed arrays and DataView read offset and length here (01 TA3).
export Stores.Table(&self): StoreTableView from self {
    return StoreTableView(state: &self.state)
}

/// The data-cage page-run allocator statistics view, for tests and statistics.
export Stores.Runs(&self): RunAllocView from self {
    return RunAllocView(state: &self.state)
}

/// The size-class slot allocator statistics view, for tests and statistics.
export Stores.Slots(&self): SlabsView from self {
    return SlabsView(state: &self.state)
}

// ---- allocation (XM1) ----

/// Allocates a fixed store of `byte_len` zero bytes owned by agent `owner` (`new ArrayBuffer(n)`).
export Stores.Allocate(&self, c: &cage.Cage, rt: &vm.ReservationTable, owner: u32, byte_len: u64): vm.Error!trusted.StoreIndex {
    return try self.AllocateWith(c, rt, owner, byte_len, byte_len, 0)
}

/// Allocates a store of `byte_len` zero bytes owned by `owner`, with `flags` a subset of AllocatableFlags: Resizable
/// reserves `max_len` and commits `byte_len` (XM1), Shared makes a reference-counted SharedArrayBuffer store (XM2),
/// Host one accounted to the host (XM6), String an external string's bytes (01 T11). Without Resizable, `max_len`
/// must equal `byte_len`. RangeError for a length past the maximum, a maximum past the 4 GiB cap, or a reservation
/// past the agent's 1/8-of-the-cage cap of reserved, uncommitted space (XM1); OutOfMemory when the data cage, the
/// table or the commit is exhausted. A failed call changes nothing.
export Stores.AllocateWith(
    &self,
    c: &cage.Cage,
    rt: &vm.ReservationTable,
    owner: u32,
    byte_len: u64,
    max_len: u64,
    flags: u8,
): vm.Error!trusted.StoreIndex {
    if (flags & ~AllocatableFlags) != 0 || byte_len > max_len || max_len > MaxStoreBytes {
        fail vm.RangeError
    }
    if (flags & trusted.StoreFlagResizable) == 0 && max_len != byte_len {
        fail vm.RangeError
    }
    var g := self.state.Lock()
    res := AllocateWithLocked(g.Mut(), c, rt, owner, byte_len, max_len, flags) else err {
        g.Unlock()
        fail err
    }
    g.Unlock()
    return res
}

AllocateWithLocked(
    st: mut StoresState,
    c: &cage.Cage,
    rt: &vm.ReservationTable,
    owner: u32,
    byte_len: u64,
    max_len: u64,
    flags: u8,
): vm.Error!trusted.StoreIndex {
    refs: u32 = if (flags & trusted.StoreFlagShared) != 0 { 1 } else { 0 }
    var e := trusted.EmptyBackingStore
    e.byte_len = byte_len
    e.max_len = max_len
    e.owner = owner
    e.refs = refs
    e.flags = trusted.StoreFlagLive | flags
    e.mark = st.accounts.Of(owner).epoch
    e.class = trusted.StoreClassNone
    if max_len != 0 {
        e = try TakeBytesLocked(st, c, rt, e)
    }
    st.accounts.Charge(owner, e.committed, e.reserved -% e.committed) else {
        GiveBytesLocked(st, c, rt, e)
        fail OutOfMemory
    }
    idx := st.table.Insert(e) else err {
        st.accounts.Uncharge(owner, e.committed, e.reserved -% e.committed)
        GiveBytesLocked(st, c, rt, e)
        fail err
    }
    return idx
}

// Takes data-cage bytes for `e`'s maximum: a slot for 4 KiB or less, else a page run reserved at the maximum and
// committed to the length. Returns `e` with offset, reserved, committed and class filled in.
TakeBytesLocked(st: mut StoresState, c: &cage.Cage, rt: &vm.ReservationTable, e: trusted.BackingStore): vm.Error!trusted.BackingStore {
    var out := e
    if e.max_len <= MaxClassBytes {
        k := ClassFor(e.max_len)
        slot := try st.slabs.Take(k, mut st.runs, c, rt)
        if slot.reused {
            // A reused slot holds a freed store's bytes; every byte the store can expose is zeroed.
            _ = c.DataFill(slot.offset, 0, e.max_len)
        }
        out.offset = slot.offset
        out.reserved = ClassBytes(k)
        out.committed = ClassBytes(k)
        out.class = k
        return out
    }
    reserved := PageRound(e.max_len)
    committed := PageRound(e.byte_len)
    uncommitted := reserved -% committed
    if st.accounts.Of(e.owner).reserved_uncommitted +% uncommitted > st.max_uncommitted {
        fail vm.RangeError
    }
    start := st.runs.Take(Trunc[u32](reserved >> 12)) else {
        fail OutOfMemory
    }
    off := u64(start) *% DataPageBytes
    if committed != 0 {
        // Freshly committed pages read zero (doc/std/vm.md), and a freed run was decommitted, so no zeroing.
        c.CommitDataRange(rt, off, committed) else err {
            _ = st.runs.Give(start, Trunc[u32](reserved >> 12))
            fail err
        }
    }
    out.offset = off
    out.reserved = reserved
    out.committed = committed
    out.class = trusted.StoreClassPageRun
    return out
}

// Returns `e`'s data-cage bytes: a slot to its class, a page run decommitted to the run allocator. A run whose
// decommit fails is never reused, since its pages would not read zero.
GiveBytesLocked(st: mut StoresState, c: &cage.Cage, rt: &vm.ReservationTable, e: trusted.BackingStore) {
    if e.class == trusted.StoreClassNone {
        return
    }
    if e.class != trusted.StoreClassPageRun {
        _ = st.slabs.Give(e.class, e.offset)
        return
    }
    if e.committed != 0 {
        c.DecommitDataRange(rt, e.offset, e.committed) else {
            return
        }
    }
    _ = st.runs.Give(Trunc[u32](e.offset >> 12), Trunc[u32](e.reserved >> 12))
}

// `n` rounded up to whole data-cage pages; n is at most MaxStoreBytes, so the sum cannot wrap.
PageRound(n: u64): u64 {
    return (n +% (DataPageBytes -% 1)) & ~(DataPageBytes -% 1)
}

// ---- growth in place (XM1) ----

/// Sets resizable store `idx`'s byte length to `new_len` in place (`ArrayBuffer.prototype.resize`,
/// `SharedArrayBuffer.prototype.grow`): the store never moves. Growing commits pages up to the new length and makes
/// every byte past the old length read zero; shrinking only lowers the length. RangeError for a store that is not
/// live, detached, not resizable, a length past its maximum, or a shared store shrinking; OutOfMemory when the commit
/// fails. A failed call changes nothing.
export Stores.Resize(&self, c: &cage.Cage, rt: &vm.ReservationTable, idx: trusted.StoreIndex, new_len: u64): vm.Error!void {
    var g := self.state.Lock()
    ResizeLocked(g.Mut(), c, rt, idx, new_len) else err {
        g.Unlock()
        fail err
    }
    g.Unlock()
}

ResizeLocked(st: mut StoresState, c: &cage.Cage, rt: &vm.ReservationTable, idx: trusted.StoreIndex, new_len: u64): vm.Error!void {
    var e := st.table.GetExact(idx) else {
        fail vm.RangeError
    }
    if !IsLiveStore(e) || (e.flags & trusted.StoreFlagResizable) == 0 || new_len > e.max_len {
        fail vm.RangeError
    }
    shared := (e.flags & trusted.StoreFlagShared) != 0
    if shared && new_len < e.byte_len {
        fail vm.RangeError
    }
    if new_len > e.byte_len {
        e = try GrowCommitLocked(st, c, rt, e, new_len)
    }
    e.byte_len = new_len
    // INVARIANT C13: idx names a committed live entry (GetExact and the check above, under the writers' lock), so
    // Update succeeds.
    _ = st.table.Update(idx, e)
}

// Commits `e`'s pages up to `new_len` and, for a store that is not shared, zeroes the bytes from its old length to what
// was committed before (a shrink left them dirty; newly committed pages read zero). A shared store never shrinks, so
// its bytes past its length were never exposed and read zero (a reused slot is zeroed when taken, a page run's pages
// are fresh); they are also shared_mem's alone (04 A31), so no plain fill touches them. Returns `e` with its committed
// bytes updated.
GrowCommitLocked(st: mut StoresState, c: &cage.Cage, rt: &vm.ReservationTable, e: trusted.BackingStore, new_len: u64): vm.Error!trusted.BackingStore {
    var out := e
    old_committed := if e.class == trusted.StoreClassPageRun { e.committed } else { e.max_len }
    need := PageRound(new_len)
    if e.class == trusted.StoreClassPageRun && need > e.committed {
        delta := need -% e.committed
        try c.CommitDataRange(rt, e.offset +% e.committed, delta)
        st.accounts.Commit(e.owner, delta) else {
            c.DecommitDataRange(rt, e.offset +% e.committed, delta) else {}
            fail OutOfMemory
        }
        out.committed = need
    }
    dirty_end := if new_len < old_committed { new_len } else { old_committed }
    if dirty_end > e.byte_len && (e.flags & trusted.StoreFlagShared) == 0 {
        _ = c.DataFill(e.offset +% e.byte_len, 0, dirty_end -% e.byte_len)
    }
    return out
}

// True iff `e` is a live store that was not detached.
IsLiveStore(e: trusted.BackingStore): bool {
    return (e.flags & trusted.StoreFlagLive) != 0 && (e.flags & trusted.StoreFlagDetached) == 0
}

// The entry a detached or transferred-away store leaves: live, length 0, no bytes, its owner kept so that agent's
// sweep frees it (XM2, XM4, 01 TA4).
DetachedEntry(e: trusted.BackingStore): trusted.BackingStore {
    var out := trusted.EmptyBackingStore
    out.flags = trusted.StoreFlagLive | trusted.StoreFlagDetached
    out.class = trusted.StoreClassNone
    out.owner = e.owner
    out.mark = e.mark
    return out
}

// ---- ownership, transfer and detach (XM2) ----

/// Detaches store `idx` (`DetachArrayBuffer`, ECMA-262 25.1.3.5): frees its bytes and uncharges its owner; the entry
/// stays live with length 0 until the sweep frees it, so the buffer's views read length 0 (01 TA4). The caller clears
/// the buffer's own field to trusted.NoStore. False, changing nothing, for a shared store or one not live or already
/// detached.
export Stores.Detach(&self, c: &cage.Cage, rt: &vm.ReservationTable, idx: trusted.StoreIndex): bool {
    var g := self.state.Lock()
    st := g.Mut()
    e := st.table.GetExact(idx) else {
        g.Unlock()
        return false
    }
    if !IsLiveStore(e) || (e.flags & trusted.StoreFlagShared) != 0 {
        g.Unlock()
        return false
    }
    // Length 0 first, so no view reaches the bytes after they are freed.
    if !st.table.Update(idx, DetachedEntry(e)) {
        g.Unlock()
        return false
    }
    GiveBytesLocked(st, c, rt, e)
    st.accounts.Uncharge(e.owner, e.committed, e.reserved -% e.committed)
    g.Unlock()
    return true
}

/// Transfers store `idx` to agent `to` (`ArrayBuffer.prototype.transfer` at the same length, a `postMessage`
/// transfer; XM2): a new entry names the same bytes, charged to `to`, and the old entry is left detached with length
/// 0, so the sender's views are out of bounds (01 TA4). Returns the new index; the caller stores it in the receiving
/// buffer and clears the sender's field to trusted.NoStore. A transfer to another length is Allocate, DataCopy and
/// Detach. RangeError for a shared store or one not live or detached; OutOfMemory when the table is full. A failed
/// call changes nothing.
export Stores.Transfer(&self, idx: trusted.StoreIndex, to: u32): vm.Error!trusted.StoreIndex {
    var g := self.state.Lock()
    res := TransferLocked(g.Mut(), idx, to) else err {
        g.Unlock()
        fail err
    }
    g.Unlock()
    return res
}

TransferLocked(st: mut StoresState, idx: trusted.StoreIndex, to: u32): vm.Error!trusted.StoreIndex {
    e := st.table.GetExact(idx) else {
        fail vm.RangeError
    }
    if !IsLiveStore(e) || (e.flags & trusted.StoreFlagShared) != 0 {
        fail vm.RangeError
    }
    var moved := e
    moved.owner = to
    moved.mark = st.accounts.Of(to).epoch
    uncommitted := e.reserved -% e.committed
    try st.accounts.Move(e.owner, to, e.committed, uncommitted)
    nidx := st.table.Insert(moved) else err {
        // The source account exists now (Move made `to`'s), so moving back allocates nothing.
        st.accounts.Move(to, e.owner, e.committed, uncommitted) else {}
        fail err
    }
    // INVARIANT C13: idx names a committed live entry (GetExact and the check above, under the writers' lock), so
    // Update succeeds.
    _ = st.table.Update(idx, DetachedEntry(e))
    return nidx
}

/// Counts one more agent whose objects name shared store `idx` (XM2). False for a store not shared and live.
export Stores.Retain(&self, idx: trusted.StoreIndex): bool {
    var g := self.state.Lock()
    st := g.Mut()
    var e := st.table.GetExact(idx) else {
        g.Unlock()
        return false
    }
    if !IsLiveStore(e) || (e.flags & trusted.StoreFlagShared) == 0 || e.refs == 0xFFFF_FFFF {
        g.Unlock()
        return false
    }
    e.refs = e.refs +% 1
    ok := st.table.Update(idx, e)
    g.Unlock()
    return ok
}

/// Drops one agent's reference to shared store `idx`, freeing the store and its entry when the count reaches 0
/// (XM2). False for a store not shared and live.
export Stores.ReleaseShared(&self, c: &cage.Cage, rt: &vm.ReservationTable, idx: trusted.StoreIndex): bool {
    var g := self.state.Lock()
    st := g.Mut()
    var e := st.table.GetExact(idx) else {
        g.Unlock()
        return false
    }
    if !IsLiveStore(e) || (e.flags & trusted.StoreFlagShared) == 0 {
        g.Unlock()
        return false
    }
    var ok := false
    if e.refs > 1 {
        e.refs = e.refs -% 1
        ok = st.table.Update(idx, e)
    } else {
        ok = FreeEntryLocked(st, c, rt, idx, e)
    }
    g.Unlock()
    return ok
}

// Frees entry `idx`, whose contents are `e`, with its bytes and its owner's charge. Only an entry Remove freed gives
// its bytes back, so no store's bytes are given twice. False when `idx` was not a live entry.
FreeEntryLocked(st: mut StoresState, c: &cage.Cage, rt: &vm.ReservationTable, idx: trusted.StoreIndex, e: trusted.BackingStore): bool {
    if !st.table.Remove(idx) {
        return false
    }
    GiveBytesLocked(st, c, rt, e)
    st.accounts.Uncharge(e.owner, e.committed, e.reserved -% e.committed)
    return true
}

/// Moves agent `agent`'s charge for the shared stores it allocated to the cluster (owner 0), as it ends (XM3).
/// Returns how many stores moved. O(table entries), once per agent's end.
export Stores.AgentEnded(&self, agent: u32): vm.Error!u32 {
    var g := self.state.Lock()
    res := AgentEndedLocked(g.Mut(), agent) else err {
        g.Unlock()
        fail err
    }
    g.Unlock()
    return res
}

AgentEndedLocked(st: mut StoresState, agent: u32): vm.Error!u32 {
    var moved: u32 = 0
    n := st.table.CommittedLen()
    var i: u32 = 1
    for i < n {
        idx := trusted.StoreIndex(raw: i)
        var e := st.table.Get(idx)
        if IsLiveStore(e) && (e.flags & trusted.StoreFlagShared) != 0 && e.owner == agent {
            try st.accounts.Move(agent, 0, e.committed, e.reserved -% e.committed)
            e.owner = 0
            _ = st.table.Update(idx, e)
            moved = moved +% 1
        }
        i = i +% 1
    }
    return moved
}
