// Why: public GC needs per-shape mark stamps, sparse on-demand mark bitmaps for mixed blocks, and dynamic per-slot protocol extension beyond 64 agents.
// What: ShapeMarkState, PublicMixedMap, and PublicGC slot-scaling methods (SlotJoin, SlotLeave, and barrier/sweep acknowledgments).
// How: ShapeMarkState stores one atomic u32 cycle stamp per shape id; PublicMixedMap commits zero memory until a mixed-block mark arrives and then allocates sparse 32,768-block bitmap slabs; PublicGC dynamically allocates extra PublicSlotBlock slabs past slot 64.

import cage
import oct_base.sync
import oct_platform.vm
import std.atomic
import trusted

// Public collector mark and tracking tables:
//
// 1. `ShapeMarkState`: per-shape atomic cycle-stamp table (`S20`).
// 2. `PublicMixedMap`: on-demand lazy mark bitmaps for `GcPublic` cells inside `BlockStateMixed`
//    blocks (`H8`). Reserves and commits ZERO bytes at `New()` until the first mixed-block public
//    mark arrives, then uses a sparse open-addressed hash table + chunked 32,768-block bitmap slabs
//    (32 KiB initial commit per active chunk) instead of eagerly reserving 520 MiB up front.
// 3. `OrphanLargeTable`: dynamically growable table of orphaned public large allocations handed off
//    by exiting agents, replacing the old fixed `MaxOrphanLargeRecs = 2048` ceiling.

/// Per-shape cycle mark table using one atomic `u32` cycle stamp per shape id (`0` unsafe).
export linear view struct ShapeMarkState {
    marks: vm.TrustedTable[u32]
    cur_cycle: atomic.Atomic[u32]
    // lock ShapeMarkState growth lock
    grow: atomic.Spin[u32]
}

/// Allocates a `ShapeMarkState` covering cluster shapes up to `DefaultShapeTableMaxEntries`.
export ShapeMarkState.New(): vm.Error!ShapeMarkState {
    t := try vm.TrustedTable[u32].New(trusted.DefaultShapeTableMaxEntries, 4096, 0)
    return ShapeMarkState(marks: t, cur_cycle: atomic.Atomic[u32].New(0), grow: atomic.Spin[u32].New(0))
}

ShapeMarkState.SetActiveCycle(&self, cycle: u32) {
    // release; pairs with acquire in Mark
    self.cur_cycle.Store(cycle, atomic.Release)
}

ShapeMarkState.EnsureLocked(&self, id: u32): bool {
    if id >= self.marks.MaxLen() {
        return false
    }
    for id >= self.marks.CommittedLen() {
        _ = self.marks.GrowZeroed() else {
            return false
        }
    }
    return true
}

/// Marks `id` for `cycle`; returns true if this call newly stamped `id` (race-free and serialized under `grow`).
export ShapeMarkState.Mark(&self, id: u32, cycle: u32): bool {
    if id < trusted.FirstDynamicShapeId || cycle == 0 || id >= self.marks.MaxLen() {
        return false
    }
    // acquire; pairs with release in SetActiveCycle
    active := self.cur_cycle.Load(atomic.Acquire)
    if active != 0 && cycle != active {
        return false
    }
    if id < self.marks.CommittedLen() && self.marks.Get(id) == cycle {
        return false
    }
    var g := self.grow.Lock()
    // acquire; pairs with release in SetActiveCycle
    active_locked := self.cur_cycle.Load(atomic.Acquire)
    if active_locked != 0 && cycle != active_locked {
        g.Unlock()
        return false
    }
    if !self.EnsureLocked(id) {
        g.Unlock()
        return false
    }
    if self.marks.Get(id) == cycle {
        g.Unlock()
        return false
    }
    ok := self.marks.Set(id, cycle)
    g.Unlock()
    return ok
}

/// Returns true iff `id` is marked for `cycle`.
export ShapeMarkState.IsMarked(&self, id: u32, cycle: u32): bool {
    if id < trusted.FirstDynamicShapeId || cycle == 0 || id >= self.marks.CommittedLen() {
        return false
    }
    return self.marks.Get(id) == cycle
}

/// Clears all shape cycle stamps when `PublicProtocol.cycle` wraps.
export ShapeMarkState.Clear(&self) {
    var g := self.grow.Lock()
    // release; pairs with acquire in Mark
    self.cur_cycle.Store(0, atomic.Release)
    len := self.marks.CommittedLen()
    var i: u32 = 0
    for i < len {
        _ = self.marks.Set(i, 0)
        i = i +% 1
    }
    g.Unlock()
}

/// Releases trusted memory owned by `ShapeMarkState`.
export ShapeMarkState.Release(self) {
    ShapeMarkState(marks, cur_cycle, grow) := self
    _ = cur_cycle
    _ = grow
    marks.Release()
}

// ---- On-demand PublicMixedMap (0 bytes committed until first mixed-block mark) ----

const MixedHashMaxEntries: u32 = 2_097_152
const MixedHashInitEntries: u32 = 128
const MixedInitTrackedBlocks: u32 = 64
const MixedBitmapChunkCount: int = 32
const MixedSlotsPerChunk: u32 = 32_768
const MixedChunkWords: u32 = MixedSlotsPerChunk *% 64
const MixedInitChunkWords: u32 = MixedInitTrackedBlocks *% 64

MixedHashBlock(blk: u32): u32 {
    x := (blk ^ (blk >> 16)) *% 0x45D9_F3B
    return x ^ (x >> 16)
}

linear struct MixedBitmapSlab {
    table: ?vm.TrustedTable[u64]
}

EmptyMixedSlab(): MixedBitmapSlab {
    return MixedBitmapSlab(table: none)
}

linear struct PublicMixedTables {
    hash_keys: vm.TrustedTable[u32]
    hash_vals: vm.TrustedTable[u32]
    slot_cycle: vm.TrustedTable[u32]
    bitmap_chunks: [32]MixedBitmapSlab
    next_slot: u32
    hash_count: u32
}

PublicMixedTables.New(): vm.Error!PublicMixedTables {
    max_blocks := trusted.DefaultMaxBlocks
    hk := try vm.TrustedTable[u32].New(MixedHashMaxEntries, MixedHashInitEntries, 0)
    hv := vm.TrustedTable[u32].New(MixedHashMaxEntries, MixedHashInitEntries, 0) else err {
        hk.Release()
        fail err
    }
    cyc := vm.TrustedTable[u32].New(max_blocks, MixedInitTrackedBlocks, 0) else err {
        hv.Release()
        hk.Release()
        fail err
    }
    return PublicMixedTables(
        hash_keys: hk,
        hash_vals: hv,
        slot_cycle: cyc,
        bitmap_chunks: [
            EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(),
            EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(),
            EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(),
            EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(),
            EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(),
            EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(),
            EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(),
            EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(), EmptyMixedSlab(),
        ],
        next_slot: 0,
        hash_count: 0,
    )
}

PublicMixedTables.LookupSlot(&self, blk: u32): u32 {
    cap := self.hash_keys.CommittedLen()
    if cap == 0 || self.hash_count == 0 {
        return 0
    }
    key := blk +% 1
    mask := cap -% 1
    var pos := MixedHashBlock(blk) & mask
    var step: u32 = 0
    for step < cap {
        k := self.hash_keys.Get(pos)
        if k == key {
            return self.hash_vals.Get(pos)
        }
        if k == 0 {
            return 0
        }
        pos = (pos +% 1) & mask
        step = step +% 1
    }
    return 0
}

PublicMixedTables.GrowHash(mut self): bool {
    old_cap := self.hash_keys.CommittedLen()
    if old_cap >= self.hash_keys.MaxLen() {
        return false
    }
    new_cap := old_cap << 1
    if new_cap == 0 || new_cap > self.hash_keys.MaxLen() {
        return false
    }
    nk := vm.TrustedTable[u32].New(MixedHashMaxEntries, new_cap, 0) else {
        return false
    }
    nv := vm.TrustedTable[u32].New(MixedHashMaxEntries, new_cap, 0) else {
        nk.Release()
        return false
    }
    mask := new_cap -% 1
    var i: u32 = 0
    for i < old_cap {
        k := self.hash_keys.Get(i)
        if k != 0 {
            v := self.hash_vals.Get(i)
            var pos := MixedHashBlock(k -% 1) & mask
            for nk.Get(pos) != 0 {
                pos = (pos +% 1) & mask
            }
            _ = nk.Set(pos, k)
            _ = nv.Set(pos, v)
        }
        i = i +% 1
    }
    old_k := Replace(mut self.hash_keys, nk)
    old_v := Replace(mut self.hash_vals, nv)
    old_k.Release()
    old_v.Release()
    return true
}

PublicMixedTables.InsertHash(mut self, blk: u32, one_based_slot: u32): bool {
    cap := self.hash_keys.CommittedLen()
    if u64(self.hash_count +% 1) *% 10 >= u64(cap) *% 7 {
        if !self.GrowHash() {
            return false
        }
    }
    cur_cap := self.hash_keys.CommittedLen()
    mask := cur_cap -% 1
    key := blk +% 1
    var pos := MixedHashBlock(blk) & mask
    var step: u32 = 0
    for step < cur_cap {
        k := self.hash_keys.Get(pos)
        if k == 0 || k == key {
            _ = self.hash_keys.Set(pos, key)
            _ = self.hash_vals.Set(pos, one_based_slot)
            if k == 0 {
                self.hash_count = self.hash_count +% 1
            }
            return true
        }
        pos = (pos +% 1) & mask
        step = step +% 1
    }
    return false
}

PublicMixedTables.EnsureChunkWord(mut self, slot: u32): bool {
    ci := Cast[int](slot / MixedSlotsPerChunk)
    if ci < 0 || ci >= MixedBitmapChunkCount {
        return false
    }
    var has_tbl := false
    if cur := &self.bitmap_chunks[ci].table {
        _ = cur
        has_tbl = true
    }
    if !has_tbl {
        t := vm.TrustedTable[u64].New(MixedChunkWords, MixedInitChunkWords, 0) else {
            return false
        }
        prev := Replace(mut self.bitmap_chunks[ci].table, some(t))
        if old := prev {
            old.Release()
        }
    }
    local_slot := slot % MixedSlotsPerChunk
    need_word := (local_slot *% 64) +% 63
    if tbl := mut self.bitmap_chunks[ci].table {
        if need_word >= tbl.MaxLen() {
            return false
        }
        for need_word >= tbl.CommittedLen() {
            _ = tbl.GrowZeroed() else {
                return false
            }
        }
        return true
    }
    return false
}

PublicMixedTables.EnsureSlot(mut self, blk: u32): u32 {
    if blk >= trusted.DefaultMaxBlocks {
        return 0
    }
    existing := self.LookupSlot(blk)
    var slot: u32 = 0
    var one_based := existing
    if existing != 0 {
        slot = existing -% 1
    } else {
        slot = self.next_slot
        if slot >= self.slot_cycle.MaxLen() {
            return 0
        }
        one_based = slot +% 1
    }
    for slot >= self.slot_cycle.CommittedLen() {
        _ = self.slot_cycle.GrowZeroed() else {
            return 0
        }
    }
    if !self.EnsureChunkWord(slot) {
        return 0
    }
    if existing == 0 {
        if !self.InsertHash(blk, one_based) {
            return 0
        }
        self.next_slot = slot +% 1
    }
    return one_based
}

PublicMixedTables.GetWord(&self, slot: u32, w: u32): u64 {
    ci := Cast[int](slot / MixedSlotsPerChunk)
    if ci < 0 || ci >= MixedBitmapChunkCount {
        return 0
    }
    local_slot := slot % MixedSlotsPerChunk
    idx := (local_slot *% 64) +% w
    if tbl := &self.bitmap_chunks[ci].table {
        if idx < tbl.CommittedLen() {
            return tbl.Get(idx)
        }
    }
    return 0
}

PublicMixedTables.SetWord(mut self, slot: u32, w: u32, val: u64) {
    ci := Cast[int](slot / MixedSlotsPerChunk)
    if ci < 0 || ci >= MixedBitmapChunkCount {
        return
    }
    local_slot := slot % MixedSlotsPerChunk
    idx := (local_slot *% 64) +% w
    if tbl := mut self.bitmap_chunks[ci].table {
        _ = tbl.Set(idx, val)
    }
}

PublicMixedTables.CommittedBytes(&self): u64 {
    var total := (u64(self.hash_keys.CommittedLen()) *% 4) +% (u64(self.hash_vals.CommittedLen()) *% 4) +% (u64(self.slot_cycle.CommittedLen()) *% 4)
    for i in 0..MixedBitmapChunkCount {
        if tbl := &self.bitmap_chunks[i].table {
            total = total +% (u64(tbl.CommittedLen()) *% 8)
        }
    }
    return total
}

ReleaseMixedChunk(slot: MixedBitmapSlab) {
    MixedBitmapSlab(table) := slot
    if tbl := table {
        tbl.Release()
    }
}

PublicMixedTables.Release(self) {
    PublicMixedTables(hash_keys, hash_vals, slot_cycle, bitmap_chunks, next_slot, hash_count) := self
    _ = next_slot
    _ = hash_count
    hash_keys.Release()
    hash_vals.Release()
    slot_cycle.Release()
    [
        c0, c1, c2, c3, c4, c5, c6, c7,
        c8, c9, c10, c11, c12, c13, c14, c15,
        c16, c17, c18, c19, c20, c21, c22, c23,
        c24, c25, c26, c27, c28, c29, c30, c31,
    ] := bitmap_chunks
    ReleaseMixedChunk(c0)
    ReleaseMixedChunk(c1)
    ReleaseMixedChunk(c2)
    ReleaseMixedChunk(c3)
    ReleaseMixedChunk(c4)
    ReleaseMixedChunk(c5)
    ReleaseMixedChunk(c6)
    ReleaseMixedChunk(c7)
    ReleaseMixedChunk(c8)
    ReleaseMixedChunk(c9)
    ReleaseMixedChunk(c10)
    ReleaseMixedChunk(c11)
    ReleaseMixedChunk(c12)
    ReleaseMixedChunk(c13)
    ReleaseMixedChunk(c14)
    ReleaseMixedChunk(c15)
    ReleaseMixedChunk(c16)
    ReleaseMixedChunk(c17)
    ReleaseMixedChunk(c18)
    ReleaseMixedChunk(c19)
    ReleaseMixedChunk(c20)
    ReleaseMixedChunk(c21)
    ReleaseMixedChunk(c22)
    ReleaseMixedChunk(c23)
    ReleaseMixedChunk(c24)
    ReleaseMixedChunk(c25)
    ReleaseMixedChunk(c26)
    ReleaseMixedChunk(c27)
    ReleaseMixedChunk(c28)
    ReleaseMixedChunk(c29)
    ReleaseMixedChunk(c30)
    ReleaseMixedChunk(c31)
}

/// Separate public mark bitmap for `GcPublic` cells inside `BlockStateMixed` blocks,
/// committed lazily on demand so programs without mixed blocks pay 0 bytes of reservation and RSS.
export linear view struct PublicMixedMap {
    cur_cycle: atomic.Atomic[u32]
    has_tables: atomic.Atomic[u32]
    // lock PublicMixedMap bitmap lock
    inner: atomic.Spin[?PublicMixedTables]
}

/// Allocates an empty `PublicMixedMap` with zero OS virtual reservation or commit until first `Mark`.
export PublicMixedMap.New(): vm.Error!PublicMixedMap {
    return PublicMixedMap(
        cur_cycle: atomic.Atomic[u32].New(0),
        has_tables: atomic.Atomic[u32].New(0),
        inner: atomic.Spin[?PublicMixedTables].New(none),
    )
}

/// Returns true iff backing tables have been lazily allocated by at least one mixed-block mark.
export PublicMixedMap.IsAllocated(&self): bool {
    // acquire; pairs with release in Mark
    return self.has_tables.Load(atomic.Acquire) != 0
}

/// Returns total committed table bytes currently backing this `PublicMixedMap` (0 before first mark).
export PublicMixedMap.CommittedBytes(&self): u64 {
    // acquire; pairs with release in Mark
    if self.has_tables.Load(atomic.Acquire) == 0 {
        return 0
    }
    var bytes: u64
    {
        var g := self.inner.Lock()
        defer g.Unlock()
        bytes = 0
        if tbls := &*g.Ref() {
            bytes = tbls.CommittedBytes()
        }
    }
    return bytes
}

PublicMixedMap.SetActiveCycle(&self, cycle: u32) {
    // release; pairs with acquire in Mark
    self.cur_cycle.Store(cycle, atomic.Release)
}

/// Atomically marks mixed-block public cell `cage_idx` for `cycle`. Returns `(ok, newly_marked)`.
export PublicMixedMap.Mark(&self, cage_idx: u32, cycle: u32): (ok: bool, newly_marked: bool) {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) || cycle == 0 {
        return (ok: false, newly_marked: false)
    }
    blk := cage_idx >> 12
    gran := cage_idx & (trusted.GranulesPerBlock -% 1)
    w := gran >> 6
    bit := u64(1) << u64(gran & 63)
    var g := self.inner.Lock()
    // acquire; pairs with release in SetActiveCycle
    active_locked := self.cur_cycle.Load(atomic.Acquire)
    if active_locked != 0 && cycle != active_locked {
        g.Unlock()
        return (ok: true, newly_marked: false)
    }
    if g.Ref().IsNone() {
        fresh := PublicMixedTables.New() else {
            g.Unlock()
            return (ok: false, newly_marked: false)
        }
        prev := Replace(g.Mut(), some(fresh))
        if old := prev {
            old.Release()
        }
        // release; pairs with acquire in IsAllocated/IsMarked/ClearBlock/Clear
        self.has_tables.Store(1, atomic.Release)
    }
    if tbls := mut *g.Mut() {
        one_based := tbls.EnsureSlot(blk)
        if one_based == 0 {
            g.Unlock()
            return (ok: false, newly_marked: false)
        }
        slot := one_based -% 1
        if tbls.slot_cycle.Get(slot) != cycle {
            for wi in 0..64 {
                tbls.SetWord(slot, Trunc[u32](wi), 0)
            }
            _ = tbls.slot_cycle.Set(slot, cycle)
        }
        old_w := tbls.GetWord(slot, w)
        if (old_w & bit) != 0 {
            g.Unlock()
            return (ok: true, newly_marked: false)
        }
        tbls.SetWord(slot, w, old_w | bit)
        g.Unlock()
        return (ok: true, newly_marked: true)
    }
    g.Unlock()
    return (ok: false, newly_marked: false)
}

/// Returns true iff mixed-block public cell `cage_idx` was marked during `cycle`.
export PublicMixedMap.IsMarked(&self, cage_idx: u32, cycle: u32): bool {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) || cycle == 0 {
        return false
    }
    // acquire; pairs with release in Mark when lazy tables are initialized
    if self.has_tables.Load(atomic.Acquire) == 0 {
        return false
    }
    blk := cage_idx >> 12
    gran := cage_idx & (trusted.GranulesPerBlock -% 1)
    w := gran >> 6
    bit := u64(1) << u64(gran & 63)
    var res: bool
    {
        var g := self.inner.Lock()
        defer g.Unlock()
        res = false
        if tbls := &*g.Ref() {
            one_based := tbls.LookupSlot(blk)
            if one_based != 0 {
                slot := one_based -% 1
                if slot < tbls.slot_cycle.CommittedLen() && tbls.slot_cycle.Get(slot) == cycle {
                    res = (tbls.GetWord(slot, w) & bit) != 0
                }
            }
        }
    }
    return res
}

/// Resets per-block mark state for `blk` after handing off `BlockStateMixed -> BlockStatePublic`.
PublicMixedMap.ClearBlock(&self, blk: u32) {
    // acquire; pairs with release in Mark when lazy tables are initialized
    if self.has_tables.Load(atomic.Acquire) == 0 {
        return
    }
    var g := self.inner.Lock()
    if tbls := &*g.Ref() {
        one_based := tbls.LookupSlot(blk)
        if one_based != 0 {
            slot := one_based -% 1
            if slot < tbls.slot_cycle.CommittedLen() {
                _ = tbls.slot_cycle.Set(slot, 0)
            }
        }
    }
    g.Unlock()
}

/// Clears all mixed-block cycle stamps when `PublicProtocol.cycle` wraps.
export PublicMixedMap.Clear(&self) {
    // release; pairs with acquire in Mark
    self.cur_cycle.Store(0, atomic.Release)
    // acquire; pairs with release in Mark when lazy tables are initialized
    if self.has_tables.Load(atomic.Acquire) == 0 {
        return
    }
    var g := self.inner.Lock()
    if tbls := &*g.Ref() {
        var i: u32 = 0
        for i < tbls.next_slot {
            _ = tbls.slot_cycle.Set(i, 0)
            i = i +% 1
        }
    }
    g.Unlock()
}

/// Releases trusted memory owned by `PublicMixedMap`.
export PublicMixedMap.Release(self) {
    PublicMixedMap(cur_cycle, has_tables, inner) := self
    _ = cur_cycle
    _ = has_tables
    if tbls := inner.Into() {
        tbls.Release()
    }
}

// ---- Dynamic OrphanLargeTable (replaces fixed MaxOrphanLargeRecs = 2048 cap) ----

// 524,288 records (1,048,576 u64 words) covers more large cells than can fit in the 32 GiB object cage.
const OrphanLargeMaxWords: u32 = 1_048_576
const OrphanLargeInitWords: u32 = 64

/// Dynamically growable storage for orphaned `is_public` large allocations inherited from exiting agents.
/// Commits only 4 KiB initially and grows automatically via `GrowZeroed` (no 2048-record drop ceiling).
linear view struct OrphanLargeTable {
    words: vm.TrustedTable[u64]
}

OrphanLargeTable.New(): vm.Error!OrphanLargeTable {
    w := try vm.TrustedTable[u64].New(OrphanLargeMaxWords, OrphanLargeInitWords, 0)
    return OrphanLargeTable(words: w)
}

OrphanLargeTable.Push(&self, len: mut u32, w0: u64, w1: u64): bool {
    idx0 := (*len) *% 2
    idx1 := idx0 +% 1
    if idx1 >= self.words.MaxLen() {
        return false
    }
    for idx1 >= self.words.CommittedLen() {
        _ = self.words.GrowZeroed() else {
            return false
        }
    }
    _ = self.words.Set(idx0, w0)
    _ = self.words.Set(idx1, w1)
    *len = (*len) +% 1
    return true
}

OrphanLargeTable.GetW0(&self, rec_idx: u32): u64 {
    return self.words.Get(rec_idx *% 2)
}

OrphanLargeTable.GetW1(&self, rec_idx: u32): u64 {
    return self.words.Get((rec_idx *% 2) +% 1)
}

OrphanLargeTable.SetPair(&self, rec_idx: u32, w0: u64, w1: u64) {
    _ = self.words.Set(rec_idx *% 2, w0)
    _ = self.words.Set((rec_idx *% 2) +% 1, w1)
}

OrphanLargeTable.Release(self) {
    OrphanLargeTable(words) := self
    words.Release()
}

// ---- Per-agent PublicGC slot slab (> 64 agents, up to 65,536 AgentRegistry slots) ----

const PublicSlotBlockLen: u32 = 32
const PublicExtraMaxBlocks: u32 = 2046

view struct PublicSlotBlock {
    slots: [32]PublicAgentSlot
}

MakePublicSlotBlock(): PublicSlotBlock {
    return PublicSlotBlock(
        slots: [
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

PublicGC.EnsureExtraSlot(&self, slot: u32): ?&PublicAgentSlot from self {
    if Cast[int](slot) < MaxPublicProtocolSlots {
        return some(&self.proto.slots[Cast[int](slot)])
    }
    rel := slot -% Trunc[u32](MaxPublicProtocolSlots)
    blk := rel >> 5
    off := rel & (PublicSlotBlockLen -% 1)
    if blk >= self.extra_slots.MaxBlocks() {
        return none
    }
    for blk >= self.extra_slots.CommittedBlocks() {
        res := self.extra_slots.CommitNext(MakePublicSlotBlock) else {
            return none
        }
        if !res.committed {
            break
        }
    }
    bref := self.extra_slots.At(blk) else {
        return none
    }
    return some(&bref.slots[Cast[int](off)])
}

PublicGC.GetSlot(&self, slot: u32): ?&PublicAgentSlot from self {
    if Cast[int](slot) < MaxPublicProtocolSlots {
        return some(&self.proto.slots[Cast[int](slot)])
    }
    rel := slot -% Trunc[u32](MaxPublicProtocolSlots)
    blk := rel >> 5
    off := rel & (PublicSlotBlockLen -% 1)
    bref := self.extra_slots.At(blk) else {
        return none
    }
    return some(&bref.slots[Cast[int](off)])
}

/// PC5: Registers `slot` (supporting full 65,536 `AgentRegistry` slots) and returns `BarrierStatePublicMark` if active.
export PublicGC.SlotJoin[S: sync.Sync](&self, s: mut S, slot: u32): u32 {
    sl := self.EnsureExtraSlot(slot) else {
        return 0
    }
    self.proto.NoteSlotBound(mut *s, slot)
    return self.proto.SlotJoinAt(mut *s, sl)
}

/// PC5: Leaves `slot` across full 65,536 slot range so cycles never stall on departing agents.
export PublicGC.SlotLeave[S: sync.Sync](&self, s: mut S, slot: u32) {
    if sl := self.GetSlot(slot) {
        self.proto.SlotLeaveAt(mut *s, sl)
    }
}

/// PC1: Marks `slot` as having completed its local mark report for `cycle`.
export PublicGC.SlotMarkReported[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32) {
    if sl := self.GetSlot(slot) {
        SlotMarkReportedAt(mut *s, sl, cycle)
    }
}

/// True when active agent `slot` still owes PC1 report for `cycle`.
export PublicGC.SlotNeedsReport[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32): bool {
    sl := self.GetSlot(slot) else { return false }
    return SlotNeedsReportAt(mut *s, sl, cycle)
}

/// PC1: True when every active agent (`0..slot_hwm`) reported for `cycle`.
export PublicGC.AllActiveReported[S: sync.Sync](&self, s: mut S, cycle: u32): bool {
    // acquire; pairs with the acq_rel in NoteSlotBound
    hwm := sync.Load32(mut *s, &self.proto.slot_hwm, atomic.Acquire)
    var i: u32 = 0
    for i < hwm {
        if sl := self.GetSlot(i) {
            if SlotNeedsReportAt(mut *s, sl, cycle) {
                return false
            }
        }
        i = i +% 1
    }
    return true
}

/// PC4: Acknowledges SATB drain round `(cycle, round)` on `slot`.
export PublicGC.SlotAckDrainRound[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32, round: u32) {
    if sl := self.GetSlot(slot) {
        SlotAckDrainAt(mut *s, sl, cycle, round)
    }
}

/// True when active `slot` owes SATB drain ack for `(cycle, round)`.
export PublicGC.SlotNeedsAck[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32, round: u32): bool {
    sl := self.GetSlot(slot) else { return false }
    return SlotNeedsAckAt(mut *s, sl, cycle, round)
}

/// PC4: True when all active agents acknowledged `(cycle, round)`.
export PublicGC.AllActiveAcked[S: sync.Sync](&self, s: mut S, cycle: u32, round: u32): bool {
    // acquire; pairs with the acq_rel in NoteSlotBound
    hwm := sync.Load32(mut *s, &self.proto.slot_hwm, atomic.Acquire)
    var i: u32 = 0
    for i < hwm {
        if sl := self.GetSlot(i) {
            if SlotNeedsAckAt(mut *s, sl, cycle, round) {
                return false
            }
        }
        i = i +% 1
    }
    return true
}

/// WK7: Acknowledges ephemeron wake round `(cycle, wround)` on `slot`.
export PublicGC.SlotAckWeakWakeRound[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32, wround: u32) {
    if sl := self.GetSlot(slot) {
        SlotAckWeakWakeAt(mut *s, sl, cycle, wround)
    }
}

/// True when active `slot` owes WK7 wake ack for `(cycle, wround)`.
export PublicGC.SlotNeedsWeakWakeAck[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32, wround: u32): bool {
    sl := self.GetSlot(slot) else { return false }
    return SlotNeedsWeakWakeAt(mut *s, sl, cycle, wround)
}

/// WK7: True when all active agents checked deferred WeakMap keys for `(cycle, wround)`.
export PublicGC.AllActiveWeakWakeAcked[S: sync.Sync](&self, s: mut S, cycle: u32, wround: u32): bool {
    // acquire; pairs with the acq_rel in NoteSlotBound
    hwm := sync.Load32(mut *s, &self.proto.slot_hwm, atomic.Acquire)
    var i: u32 = 0
    for i < hwm {
        if sl := self.GetSlot(i) {
            if SlotNeedsWeakWakeAt(mut *s, sl, cycle, wround) {
                return false
            }
        }
        i = i +% 1
    }
    return true
}

/// WK7: Acknowledges final weak clearing for `cycle` on `slot`.
export PublicGC.SlotAckWeakClear[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32) {
    if sl := self.GetSlot(slot) {
        SlotAckWeakClearAt(mut *s, sl, cycle)
    }
}

/// True when active `slot` owes final weak clear for `cycle`.
export PublicGC.SlotNeedsWeakClear[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32): bool {
    sl := self.GetSlot(slot) else { return false }
    return SlotNeedsWeakClearAt(mut *s, sl, cycle)
}

/// WK7: True when all active agents completed final public weak clearing for `cycle`.
export PublicGC.AllActiveWeakCleared[S: sync.Sync](&self, s: mut S, cycle: u32): bool {
    // acquire; pairs with the acq_rel in NoteSlotBound
    hwm := sync.Load32(mut *s, &self.proto.slot_hwm, atomic.Acquire)
    var i: u32 = 0
    for i < hwm {
        if sl := self.GetSlot(i) {
            if SlotNeedsWeakClearAt(mut *s, sl, cycle) {
                return false
            }
        }
        i = i +% 1
    }
    return true
}

/// PC6 / H8: Acknowledges `SweepMixedPublicCells` for `cycle` on `slot`.
export PublicGC.SlotAckMixedSweep[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32) {
    if sl := self.GetSlot(slot) {
        SlotAckMixedSweepAt(mut *s, sl, cycle)
    }
}

/// True when active `slot` owes `H8` mixed-block sweep for `cycle`.
export PublicGC.SlotNeedsMixedSweep[S: sync.Sync](&self, s: mut S, slot: u32, cycle: u32): bool {
    sl := self.GetSlot(slot) else { return false }
    return SlotNeedsMixedSweepAt(mut *s, sl, cycle)
}

/// PC6 / H8: True when all active agents finished `H8` mixed-block public-start sweeping for `cycle`.
export PublicGC.AllActiveMixedSwept[S: sync.Sync](&self, s: mut S, cycle: u32): bool {
    // acquire; pairs with the acq_rel in NoteSlotBound
    hwm := sync.Load32(mut *s, &self.proto.slot_hwm, atomic.Acquire)
    var i: u32 = 0
    for i < hwm {
        if sl := self.GetSlot(i) {
            if SlotNeedsMixedSweepAt(mut *s, sl, cycle) {
                return false
            }
        }
        i = i +% 1
    }
    return true
}

/// PC6: Claims the one-shot per-cycle public-large sweep for `slot` ONLY while `PubPhaseSweeping && cycle == sw_c`.
/// Enters the Dekker `busy_large_sweepers` section BEFORE checking phase/cycle; when returning non-zero, the
/// caller MUST invoke `FinishLargeSweep` once `SweepUnmarkedPublic` completes so `BeginPublicCycle` can drain (`B-1`).
export PublicGC.TryClaimLargeSweep[S: sync.Sync](&self, s: mut S, slot: u32): u32 {
    self.proto.LargeSweepEnter(mut *s)
    if self.proto.Phase(mut *s) != PubPhaseSweeping {
        self.proto.LargeSweepExit(mut *s)
        return 0
    }
    sw_c := self.proto.Cycle(mut *s)
    if sw_c == 0 {
        self.proto.LargeSweepExit(mut *s)
        return 0
    }
    sl := self.GetSlot(slot) else {
        self.proto.LargeSweepExit(mut *s)
        return 0
    }
    // Re-check phase & cycle so we never claim across a sweep->idle->next-cycle wrap.
    if self.proto.Phase(mut *s) != PubPhaseSweeping || self.proto.Cycle(mut *s) != sw_c {
        self.proto.LargeSweepExit(mut *s)
        return 0
    }
    if SlotTryClaimLargeSweepAt(mut *s, sl, sw_c) {
        return sw_c
    }
    self.proto.LargeSweepExit(mut *s)
    return 0
}

/// PC6: Releases the Dekker `busy_large_sweepers` hold acquired by a non-zero `TryClaimLargeSweep` (`B-1`).
export PublicGC.FinishLargeSweep[S: sync.Sync](&self, s: mut S) {
    self.proto.LargeSweepExit(mut *s)
}

PublicGC.ResetExtraSlotsWrap[S: sync.Sync](&self, s: mut S) {
    cblks := self.extra_slots.CommittedBlocks()
    var b: u32 = 0
    for b < cblks {
        if blk := self.extra_slots.At(b) {
            for i in 0..Cast[int](PublicSlotBlockLen) {
                ResetSlotStampsAt(mut *s, &blk.slots[i])
            }
        }
        b = b +% 1
    }
}
