// Why: cluster-wide `Stores` must be `Send + Share` and borrow-free across agents without holding `&Arena` or `&Heap` references.
// What: `StoreTableView`, `RunAllocView`, `SlabsView`, and internal `TrustedTable`-backed run, slab, and account allocators used by `Stores`.
// How: stores run-allocator entries, slab free nodes, and per-agent accounts in `vm.TrustedTable` buffers released explicitly on `Stores.Close`.

import cage
import oct_platform.vm
import std.atomic
import trusted

const SharedRunsMax: u32 = 65_536
const SharedRunsInit: u32 = 64

const SharedSlabNodesMax: u32 = 1_048_576
const SharedSlabNodesInit: u32 = 64

const SharedSlabBasesMax: u32 = 65_536
const SharedSlabBasesInit: u32 = 64

const SharedExtraAccountsMax: u32 = 65_536
const SharedExtraAccountsInit: u32 = 64

struct RunRange {
    start: u32
    pages: u32
}

const EmptyRunRange: RunRange = RunRange(start: 0, pages: 0)

linear struct SharedRunAlloc {
    run_tbl: vm.TrustedTable[RunRange]
    free_len: u32
    bump: u32
    limit: u32
}

SharedRunAlloc.NewRange(start_page: u32, limit_page: u32): vm.Error!SharedRunAlloc {
    s := if start_page < DataLowGuardPages { DataLowGuardPages } else { start_page }
    l := if limit_page < s { s } else { limit_page }
    t := try vm.TrustedTable[RunRange].New(SharedRunsMax, SharedRunsInit, EmptyRunRange)
    return SharedRunAlloc(run_tbl: t, free_len: 0, bump: s, limit: l)
}

SharedRunAlloc.Release(self) {
    SharedRunAlloc(run_tbl, free_len: _, bump: _, limit: _) := self
    run_tbl.Release()
}

SharedRunAlloc.FreeRunCount(&self): int {
    return Cast[int](self.free_len)
}

SharedRunAlloc.BumpPage(&self): u32 {
    return self.bump
}

SharedRunAlloc.RemoveAt(mut self, idx: u32) {
    var i := idx
    for i +% 1 < self.free_len {
        next := self.run_tbl.Get(i +% 1)
        _ = self.run_tbl.Set(i, next)
        i = i +% 1
    }
    if self.free_len > 0 {
        self.free_len = self.free_len -% 1
        _ = self.run_tbl.Set(self.free_len, EmptyRunRange)
    }
}

SharedRunAlloc.InsertAt(mut self, pos: u32, r: RunRange): bool {
    if self.free_len >= self.run_tbl.CommittedLen() {
        _ = self.run_tbl.GrowZeroed() else {
            return false
        }
    }
    var i := self.free_len
    for i > pos {
        prev := self.run_tbl.Get(i -% 1)
        _ = self.run_tbl.Set(i, prev)
        i = i -% 1
    }
    _ = self.run_tbl.Set(pos, r)
    self.free_len = self.free_len +% 1
    return true
}

SharedRunAlloc.FindInsertPos(&self, start: u32): u32 {
    var lo: u32 = 0
    var hi := self.free_len
    for lo < hi {
        mid := lo +% ((hi -% lo) >> 1)
        if self.run_tbl.Get(mid).start < start {
            lo = mid +% 1
        } else {
            hi = mid
        }
    }
    return lo
}

SharedRunAlloc.Take(mut self, pages: u32): ?u32 {
    if pages == 0 {
        return none
    }
    var best_idx: u32 = 0xFFFF_FFFF
    var best_pages: u32 = 0xFFFF_FFFF
    var best_start: u32 = 0xFFFF_FFFF
    var i: u32 = 0
    for i < self.free_len {
        r := self.run_tbl.Get(i)
        if r.pages >= pages {
            if r.pages < best_pages || (r.pages == best_pages && r.start < best_start) {
                best_idx = i
                best_pages = r.pages
                best_start = r.start
                if r.pages == pages {
                    break
                }
            }
        }
        i = i +% 1
    }
    if best_idx != 0xFFFF_FFFF {
        if best_pages == pages {
            self.RemoveAt(best_idx)
        } else {
            _ = self.run_tbl.Set(best_idx, RunRange(start: best_start +% pages, pages: best_pages -% pages))
        }
        return some(best_start)
    }
    if self.bump > self.limit || self.limit -% self.bump < pages {
        return none
    }
    start := self.bump
    self.bump = start +% pages
    return some(start)
}

SharedRunAlloc.Give(mut self, start: u32, pages: u32): bool {
    if pages == 0 {
        return true
    }
    pos := self.FindInsertPos(start)
    var s := start
    var n := pages
    var merge_left := false
    var merge_right := false
    if pos > 0 {
        left := self.run_tbl.Get(pos -% 1)
        if left.start +% left.pages == s {
            merge_left = true
            s = left.start
            n = n +% left.pages
        }
    }
    if pos < self.free_len {
        right := self.run_tbl.Get(pos)
        if s +% n == right.start {
            merge_right = true
            n = n +% right.pages
        }
    }
    if s +% n == self.bump {
        if merge_right {
            self.RemoveAt(pos)
        }
        if merge_left {
            self.RemoveAt(pos -% 1)
        }
        self.bump = s
        return true
    }
    if merge_left && merge_right {
        _ = self.run_tbl.Set(pos -% 1, RunRange(start: s, pages: n))
        self.RemoveAt(pos)
        return true
    }
    if merge_left {
        _ = self.run_tbl.Set(pos -% 1, RunRange(start: s, pages: n))
        return true
    }
    if merge_right {
        _ = self.run_tbl.Set(pos, RunRange(start: s, pages: n))
        return true
    }
    return self.InsertAt(pos, RunRange(start: s, pages: n))
}

struct SlabFreeNode {
    offset: u64
    next: u32
    pad: u32
}

const EmptySlabFreeNode: SlabFreeNode = SlabFreeNode(offset: 0, next: 0, pad: 0)

linear struct SharedSlabs {
    bump: [9]u64
    end: [9]u64
    free_head: [9]u32
    node_tbl: vm.TrustedTable[SlabFreeNode]
    free_nodes_used: u32
    free_nodes_reuse: u32
    base_tbl: vm.TrustedTable[u64]
    slabs: u32
}

SharedSlabs.New(): vm.Error!SharedSlabs {
    fnodes := try vm.TrustedTable[SlabFreeNode].New(SharedSlabNodesMax, SharedSlabNodesInit, EmptySlabFreeNode)
    sbases := vm.TrustedTable[u64].New(SharedSlabBasesMax, SharedSlabBasesInit, 0) else err {
        fnodes.Release()
        fail err
    }
    return SharedSlabs(
        bump: [0; 9],
        end: [0; 9],
        free_head: [0; 9],
        node_tbl: fnodes,
        free_nodes_used: 0,
        free_nodes_reuse: 0,
        base_tbl: sbases,
        slabs: 0,
    )
}

SharedSlabs.Release(self) {
    SharedSlabs(
        bump: _,
        end: _,
        free_head: _,
        node_tbl,
        free_nodes_used: _,
        free_nodes_reuse: _,
        base_tbl,
        slabs: _,
    ) := self
    node_tbl.Release()
    base_tbl.Release()
}

SharedSlabs.SlabCount(&self): u32 {
    return self.slabs
}

SharedSlabs.Take(mut self, k: u8, runs: mut SharedRunAlloc, c: &cage.Cage, rt: &vm.ReservationTable): vm.Error!Slot {
    i := Cast[int](k)
    head := self.free_head[i]
    if head != 0 {
        node_idx := head -% 1
        node := self.node_tbl.Get(node_idx)
        self.free_head[i] = node.next
        _ = self.node_tbl.Set(node_idx, SlabFreeNode(offset: 0, next: self.free_nodes_reuse, pad: 0))
        self.free_nodes_reuse = head
        return Slot(offset: node.offset, reused: true)
    }
    if self.bump[i] >= self.end[i] {
        start := runs.Take(SlabPages) else {
            fail OutOfMemory
        }
        base := u64(start) *% DataPageBytes
        c.CommitDataRange(rt, base, SlabBytes) else err {
            _ = runs.Give(start, SlabPages)
            fail err
        }
        if self.slabs >= self.base_tbl.CommittedLen() {
            _ = self.base_tbl.GrowZeroed() else err {
                c.DecommitDataRange(rt, base, SlabBytes) else {}
                _ = runs.Give(start, SlabPages)
                fail err
            }
        }
        _ = self.base_tbl.Set(self.slabs, base)
        self.bump[i] = base
        self.end[i] = base +% SlabBytes
        self.slabs = self.slabs +% 1
    }
    off := self.bump[i]
    self.bump[i] = off +% ClassBytes(k)
    return Slot(offset: off, reused: false)
}

SharedSlabs.Give(mut self, k: u8, offset: u64): bool {
    i := Cast[int](k)
    var slot_one: u32 = 0
    if self.free_nodes_reuse != 0 {
        slot_one = self.free_nodes_reuse
        rec := self.node_tbl.Get(slot_one -% 1)
        self.free_nodes_reuse = rec.next
    } else {
        if self.free_nodes_used >= self.node_tbl.CommittedLen() {
            _ = self.node_tbl.GrowZeroed() else {
                return false
            }
        }
        slot_one = self.free_nodes_used +% 1
        self.free_nodes_used = slot_one
    }
    _ = self.node_tbl.Set(slot_one -% 1, SlabFreeNode(offset: offset, next: self.free_head[i], pad: 0))
    self.free_head[i] = slot_one
    return true
}

SharedSlabs.DecommitAll(mut self, c: &cage.Cage, rt: &vm.ReservationTable) {
    var i: u32 = 0
    for i < self.slabs {
        base := self.base_tbl.Get(i)
        c.DecommitDataRange(rt, base, SlabBytes) else {}
        _ = self.base_tbl.Set(i, 0)
        i = i +% 1
    }
    for k in 0..SizeClassCount {
        self.bump[k] = 0
        self.end[k] = 0
        self.free_head[k] = 0
    }
    self.free_nodes_used = 0
    self.free_nodes_reuse = 0
    self.slabs = 0
}

struct AccountEntry {
    agent: u32
    used: u32
    acc: Account
}

const EmptyAccountEntry: AccountEntry = AccountEntry(agent: 0, used: 0, acc: EmptyAccount)

linear struct SharedAccounts {
    direct: [64]Account
    extra_tbl: vm.TrustedTable[AccountEntry]
    extra_len: u32
}

SharedAccounts.New(): vm.Error!SharedAccounts {
    ext := try vm.TrustedTable[AccountEntry].New(SharedExtraAccountsMax, SharedExtraAccountsInit, EmptyAccountEntry)
    return SharedAccounts(
        direct: [EmptyAccount; 64],
        extra_tbl: ext,
        extra_len: 0,
    )
}

SharedAccounts.Release(self) {
    SharedAccounts(direct: _, extra_tbl, extra_len: _) := self
    extra_tbl.Release()
}

SharedAccounts.FindExtra(&self, agent: u32): ?u32 {
    var i: u32 = 0
    for i < self.extra_len {
        e := self.extra_tbl.Get(i)
        if e.used != 0 && e.agent == agent {
            return some(i)
        }
        i = i +% 1
    }
    return none
}

SharedAccounts.Of(&self, agent: u32): Account {
    if agent < 64 {
        return self.direct[Cast[int](agent)]
    }
    if idx := self.FindExtra(agent) {
        return self.extra_tbl.Get(idx).acc
    }
    return EmptyAccount
}

SharedAccounts.Set(mut self, agent: u32, acc: Account): OutOfMemory!void {
    if agent < 64 {
        self.direct[Cast[int](agent)] = acc
        return
    }
    if idx := self.FindExtra(agent) {
        _ = self.extra_tbl.Set(idx, AccountEntry(agent: agent, used: 1, acc: acc))
        return
    }
    if self.extra_len >= self.extra_tbl.CommittedLen() {
        _ = self.extra_tbl.GrowZeroed() else {
            fail OutOfMemory
        }
    }
    _ = self.extra_tbl.Set(self.extra_len, AccountEntry(agent: agent, used: 1, acc: acc))
    self.extra_len = self.extra_len +% 1
}

SharedAccounts.Charge(mut self, agent: u32, committed: u64, uncommitted: u64): OutOfMemory!void {
    var acc := self.Of(agent)
    acc.committed = acc.committed +% committed
    acc.reserved_uncommitted = acc.reserved_uncommitted +% uncommitted
    acc.since_cycle = acc.since_cycle +% committed
    try self.Set(agent, acc)
}

SharedAccounts.Uncharge(mut self, agent: u32, committed: u64, uncommitted: u64) {
    if agent < 64 {
        idx := Cast[int](agent)
        var acc := self.direct[idx]
        acc.committed = if acc.committed > committed { acc.committed -% committed } else { 0 }
        acc.reserved_uncommitted = if acc.reserved_uncommitted > uncommitted { acc.reserved_uncommitted -% uncommitted } else { 0 }
        self.direct[idx] = acc
        return
    }
    if idx := self.FindExtra(agent) {
        var e := self.extra_tbl.Get(idx)
        e.acc.committed = if e.acc.committed > committed { e.acc.committed -% committed } else { 0 }
        e.acc.reserved_uncommitted = if e.acc.reserved_uncommitted > uncommitted { e.acc.reserved_uncommitted -% uncommitted } else { 0 }
        _ = self.extra_tbl.Set(idx, e)
    }
}

SharedAccounts.Commit(mut self, agent: u32, bytes: u64): OutOfMemory!void {
    var acc := self.Of(agent)
    acc.reserved_uncommitted = if acc.reserved_uncommitted > bytes { acc.reserved_uncommitted -% bytes } else { 0 }
    acc.committed = acc.committed +% bytes
    acc.since_cycle = acc.since_cycle +% bytes
    try self.Set(agent, acc)
}

SharedAccounts.ChargeHost(mut self, agent: u32, bytes: u64): OutOfMemory!void {
    var acc := self.Of(agent)
    acc.committed = acc.committed +% bytes
    acc.host = acc.host +% bytes
    acc.since_cycle = acc.since_cycle +% bytes
    try self.Set(agent, acc)
}

SharedAccounts.UnchargeHost(mut self, agent: u32, bytes: u64) {
    if agent < 64 {
        idx := Cast[int](agent)
        var acc := self.direct[idx]
        taken := if acc.host > bytes { bytes } else { acc.host }
        acc.host = acc.host -% taken
        acc.committed = if acc.committed > taken { acc.committed -% taken } else { 0 }
        self.direct[idx] = acc
        return
    }
    if idx := self.FindExtra(agent) {
        var e := self.extra_tbl.Get(idx)
        taken := if e.acc.host > bytes { bytes } else { e.acc.host }
        e.acc.host = e.acc.host -% taken
        e.acc.committed = if e.acc.committed > taken { e.acc.committed -% taken } else { 0 }
        _ = self.extra_tbl.Set(idx, e)
    }
}

SharedAccounts.PressureDue(&self, agent: u32, old_live_bytes: u64): bool {
    since := self.Of(agent).since_cycle
    return since > old_live_bytes || since >= PressureFloorBytes
}

SharedAccounts.SetEpoch(mut self, agent: u32, epoch: u8): OutOfMemory!void {
    var acc := self.Of(agent)
    acc.epoch = epoch
    try self.Set(agent, acc)
}

SharedAccounts.CycleStarted(mut self, agent: u32) {
    if agent < 64 {
        self.direct[Cast[int](agent)].since_cycle = 0
        return
    }
    if idx := self.FindExtra(agent) {
        var e := self.extra_tbl.Get(idx)
        e.acc.since_cycle = 0
        _ = self.extra_tbl.Set(idx, e)
    }
}

SharedAccounts.Move(mut self, from: u32, to: u32, committed: u64, uncommitted: u64): OutOfMemory!void {
    var dst := self.Of(to)
    dst.committed = dst.committed +% committed
    dst.reserved_uncommitted = dst.reserved_uncommitted +% uncommitted
    try self.Set(to, dst)
    self.Uncharge(from, committed, uncommitted)
}

linear struct StoresState {
    table: trusted.BackingStoreTable
    runs: SharedRunAlloc
    slabs: SharedSlabs
    accounts: SharedAccounts
    max_uncommitted: u64
}

StoresState.Close(self) {
    StoresState(table, runs, slabs, accounts, max_uncommitted: _) := self
    table.Release()
    runs.Release()
    slabs.Release()
    accounts.Release()
}

/// Thread-safe reader view over a cluster's `BackingStoreTable` returned by `Stores.Table()`.
export view struct StoreTableView {
    // lock data.Stores backing-store lock
    state: &atomic.Spin[StoresState]
}

/// The data-cage offset and byte length of `idx`'s store.
export StoreTableView.View(&self, idx: trusted.StoreIndex): trusted.StoreView {
    var g := self.state.Lock()
    v := g.Ref().table.View(idx)
    g.Unlock()
    return v
}

/// The byte length of `idx`'s store (SeqCst).
export StoreTableView.ByteLength(&self, idx: trusted.StoreIndex): u64 {
    var g := self.state.Lock()
    v := g.Ref().table.ByteLength(idx)
    g.Unlock()
    return v
}

/// The data-cage offset of `idx`'s store's first byte.
export StoreTableView.Offset(&self, idx: trusted.StoreIndex): u64 {
    var g := self.state.Lock()
    v := g.Ref().table.Offset(idx)
    g.Unlock()
    return v
}

/// The maximum byte length of `idx`'s store.
export StoreTableView.MaxByteLength(&self, idx: trusted.StoreIndex): u64 {
    var g := self.state.Lock()
    v := g.Ref().table.MaxByteLength(idx)
    g.Unlock()
    return v
}

/// The StoreFlag bits of `idx`'s entry.
export StoreTableView.Flags(&self, idx: trusted.StoreIndex): u8 {
    var g := self.state.Lock()
    v := g.Ref().table.Flags(idx)
    g.Unlock()
    return v
}

/// True iff `idx` names a detached, transferred-away, or empty store.
export StoreTableView.IsDetached(&self, idx: trusted.StoreIndex): bool {
    var g := self.state.Lock()
    v := g.Ref().table.IsDetached(idx)
    g.Unlock()
    return v
}

/// The owner agent of `idx`'s store.
export StoreTableView.Owner(&self, idx: trusted.StoreIndex): u32 {
    var g := self.state.Lock()
    v := g.Ref().table.Owner(idx)
    g.Unlock()
    return v
}

/// The generation of `idx`'s entry.
export StoreTableView.Generation(&self, idx: trusted.StoreIndex): u32 {
    var g := self.state.Lock()
    v := g.Ref().table.Generation(idx)
    g.Unlock()
    return v
}

/// The reference count of `idx`'s shared store.
export StoreTableView.Refs(&self, idx: trusted.StoreIndex): u32 {
    var g := self.state.Lock()
    v := g.Ref().table.Refs(idx)
    g.Unlock()
    return v
}

/// The whole entry of `idx` (masked).
export StoreTableView.Get(&self, idx: trusted.StoreIndex): trusted.BackingStore {
    var g := self.state.Lock()
    v := g.Ref().table.Get(idx)
    g.Unlock()
    return v
}

/// The whole entry of `idx` if `idx` names a committed non-zero entry, else `none`.
export StoreTableView.GetExact(&self, idx: trusted.StoreIndex): ?trusted.BackingStore {
    var g := self.state.Lock()
    v := g.Ref().table.GetExact(idx)
    g.Unlock()
    return v
}

/// Marks `idx`'s entry for the cycle of `epoch`.
export StoreTableView.Mark(&self, idx: trusted.StoreIndex, epoch: u8) {
    var g := self.state.Lock()
    g.Ref().table.Mark(idx, epoch)
    g.Unlock()
}

/// The mark epoch of `idx`'s entry.
export StoreTableView.MarkEpoch(&self, idx: trusted.StoreIndex): u8 {
    var g := self.state.Lock()
    v := g.Ref().table.MarkEpoch(idx)
    g.Unlock()
    return v
}

/// The committed entry count of the underlying table.
export StoreTableView.CommittedLen(&self): u32 {
    var g := self.state.Lock()
    v := g.Ref().table.CommittedLen()
    g.Unlock()
    return v
}

/// The number of live entries in the underlying table.
export StoreTableView.LiveCount(&self): u32 {
    var g := self.state.Lock()
    v := g.Ref().table.LiveCount()
    g.Unlock()
    return v
}

/// The page-aligned base address of the underlying backing-store table.
export StoreTableView.EntryBase(&self): u64 {
    var g := self.state.Lock()
    v := g.Ref().table.EntryBase()
    g.Unlock()
    return v
}

/// Thread-safe statistics view over `Stores`'s page-run allocator.
export view struct RunAllocView {
    // lock data.Stores backing-store lock
    state: &atomic.Spin[StoresState]
}

/// The number of free runs below the bump page.
export RunAllocView.FreeRunCount(&self): int {
    var g := self.state.Lock()
    v := g.Ref().runs.FreeRunCount()
    g.Unlock()
    return v
}

/// The first page never handed out.
export RunAllocView.BumpPage(&self): u32 {
    var g := self.state.Lock()
    v := g.Ref().runs.BumpPage()
    g.Unlock()
    return v
}

/// Thread-safe statistics view over `Stores`'s size-class slab allocator.
export view struct SlabsView {
    // lock data.Stores backing-store lock
    state: &atomic.Spin[StoresState]
}

/// The number of slabs committed.
export SlabsView.SlabCount(&self): u32 {
    var g := self.state.Lock()
    v := g.Ref().slabs.SlabCount()
    g.Unlock()
    return v
}
