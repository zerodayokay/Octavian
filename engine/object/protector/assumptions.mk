// Why: speculative fast paths and JIT code depend on validity cells whose invalidation must atomically mark dependent code objects without dangling numbers.
// What: AssumptionTable, NoStamp, and lifecycle methods (New, CommittedLen, StatesBase, ReadWord, IsValid, RetainStub, ReleaseStub, AllocCell, Stamp, IsValidStamp, AddDependent, ValidateCode, RemoveCodeDependents, InvalidateCell, ReplaceCell, ReclaimRetired, Release).
// How: stores 32-bit state words in a grow-in-place TrustedTable, links cells to (code_index, realm_id) edges via doubly linked lists, and retires cell numbers behind stub refcounts and GC epochs.

import oct_base.hash
import oct_platform.vm

/// A validity cell's bookkeeping beside its state word.
struct CellMeta {
    allocated: bool
    live_stubs: u32
    broken_epoch: u64
    /// First edge of the cell's dependents list, plus one (0: empty).
    head: u32
    /// How many times the number was given out again: a cache entry stamped with an older generation names a cell
    /// that died, whatever the number's state word says now (S15).
    generation: u32
}

/// One dependent of one cell: a code object, validated in a realm (CT12.2). An edge is on its cell's doubly linked list
/// while `on_cell` holds, and on its code object's list until that code's dependents are removed.
struct DepEdge {
    cell: u32
    code: u32
    realm: u32
    prev_in_cell: u32
    next_in_cell: u32
    next_in_code: u32
    on_cell: bool
}

const EmptyEdge: DepEdge = DepEdge(cell: 0, code: 0, realm: 0, prev_in_cell: 0, next_in_cell: 0, next_in_code: 0, on_cell: false)

const MaxDepEdges: u32 = 65536
const InitDepEdges: u32 = 64
const MaxCodeHeads: u32 = 65536
const InitCodeHeads: u32 = 64

const MapSlotEmpty: u8 = 0
const MapSlotLive: u8 = 1
const MapSlotTomb: u8 = 2

struct U32MapSlot {
    key: u32
    val: u32
    state: u8
}

const EmptyU32MapSlot: U32MapSlot = U32MapSlot(key: 0, val: 0, state: MapSlotEmpty)

/// Open-addressed `u32 -> u32` hash map backed by `vm.TrustedTable` (`linear struct`, zero arena/heap view borrow).
linear struct TrustedMapU32 {
    buckets: vm.TrustedTable[U32MapSlot]
    live: u32
    tombstones: u32
    secret: hash.Secret
}

TrustedMapU32.New(max_entries: u32, init_entries: u32, secret: hash.Secret): vm.Error!TrustedMapU32 {
    buckets := try vm.TrustedTable[U32MapSlot].New(max_entries, init_entries, EmptyU32MapSlot)
    return TrustedMapU32(buckets: buckets, live: 0, tombstones: 0, secret: secret)
}

TrustedMapU32.FindSlot(&self, key: u32): (found: bool, slot: u32) {
    cap := self.buckets.CommittedLen()
    mask := cap -% 1
    var idx := hash.MixU32(key, self.secret) & mask
    var first_tomb: ?u32 = none
    for _ in 0..Cast[int](cap) {
        ent := self.buckets.Get(idx)
        if ent.state == MapSlotEmpty {
            return (found: false, slot: first_tomb else { idx })
        }
        if ent.state == MapSlotTomb {
            if first_tomb.IsNone() {
                first_tomb = some(idx)
            }
        } else {
            if ent.key == key {
                return (found: true, slot: idx)
            }
        }
        idx = (idx +% 1) & mask
    }
    return (found: false, slot: first_tomb else { 0 })
}

TrustedMapU32.Get(&self, key: u32): ?u32 {
    res := self.FindSlot(key)
    if !res.found {
        return none
    }
    return some(self.buckets.Get(res.slot).val)
}

TrustedMapU32.Has(&self, key: u32): bool {
    return self.FindSlot(key).found
}

TrustedMapU32.Rehash(mut self, target_cap: u32): vm.Error!void {
    max_cap := self.buckets.MaxLen()
    if target_cap > max_cap {
        fail OutOfMemory
    }
    new_tbl := try vm.TrustedTable[U32MapSlot].New(max_cap, target_cap, EmptyU32MapSlot)
    old_cap := self.buckets.CommittedLen()
    mask := target_cap -% 1
    for i in 0..Cast[int](old_cap) {
        ent := self.buckets.Get(Trunc[u32](i))
        if ent.state == MapSlotLive {
            var idx := hash.MixU32(ent.key, self.secret) & mask
            for {
                cur := new_tbl.Get(idx)
                if cur.state == MapSlotEmpty {
                    _ = new_tbl.Set(idx, ent)
                    break
                }
                idx = (idx +% 1) & mask
            }
        }
    }
    old := Replace(mut self.buckets, new_tbl)
    old.Release()
    self.tombstones = 0
}

TrustedMapU32.MaybeGrow(mut self): vm.Error!void {
    cap := self.buckets.CommittedLen()
    if u64(self.live +% self.tombstones +% 1) *% 4 >= u64(cap) *% 3 {
        if u64(self.live +% 1) *% 2 < u64(cap) {
            try self.Rehash(cap)
        } else {
            next_cap := cap << 1
            if next_cap == 0 {
                fail OutOfMemory
            }
            try self.Rehash(next_cap)
        }
    }
}

TrustedMapU32.Set(mut self, key: u32, val: u32): vm.Error!void {
    res := self.FindSlot(key)
    if res.found {
        _ = self.buckets.Set(res.slot, U32MapSlot(key: key, val: val, state: MapSlotLive))
        return
    }
    try self.MaybeGrow()
    res2 := self.FindSlot(key)
    prev := self.buckets.Get(res2.slot)
    if prev.state == MapSlotTomb {
        self.tombstones = self.tombstones -% 1
    }
    self.live = self.live +% 1
    _ = self.buckets.Set(res2.slot, U32MapSlot(key: key, val: val, state: MapSlotLive))
}

TrustedMapU32.SetExisting(mut self, key: u32, val: u32): bool {
    res := self.FindSlot(key)
    if !res.found {
        return false
    }
    return self.buckets.Set(res.slot, U32MapSlot(key: key, val: val, state: MapSlotLive))
}

TrustedMapU32.Ensure(mut self, key: u32, default_val: u32): vm.Error!u32 {
    res := self.FindSlot(key)
    if res.found {
        return self.buckets.Get(res.slot).val
    }
    try self.Set(key, default_val)
    return default_val
}

TrustedMapU32.Remove(mut self, key: u32): ?u32 {
    res := self.FindSlot(key)
    if !res.found {
        return none
    }
    old := self.buckets.Get(res.slot)
    _ = self.buckets.Set(res.slot, U32MapSlot(key: 0, val: 0, state: MapSlotTomb))
    self.live = self.live -% 1
    self.tombstones = self.tombstones +% 1
    return some(old.val)
}

TrustedMapU32.Release(self) {
    TrustedMapU32(buckets, live: _, tombstones: _, secret: _) := self
    buckets.Release()
}

/// An assumption table of either scope: a 32-bit state word per validity cell in a
/// `TrustedTable[u32]` (0 valid, nonzero once broken, masked on every read), and each cell's dependents. Dependents are
/// listed per cell and per code object, so adding, breaking and removing touch only the lists involved. Each edge
/// records the realm that validated it, and a break sets each edge's byte through a `DepRouter`: a realm's table is
/// broken through its own `DepTable`, the cluster's (field feedback, no-subclass, no-debug cells) through a router over
/// every realm of the cluster, so its break marks every realm it lists (CT12.4, A-21). The cluster's table leaves the
/// fixed numbers below `DynamicCellBase` unused; they are realm facts (VC6, VC2).
export linear struct AssumptionTable {
    states: vm.TrustedTable[u32]
    metas: vm.TrustedTable[CellMeta]
    metas_len: u32
    edges: vm.TrustedTable[DepEdge]
    edges_len: u32
    /// Code index to its first edge, plus one.
    code_heads: TrustedMapU32
    free_edges: vm.TrustedTable[u32]
    free_edges_len: u32
    free_slots: vm.TrustedTable[u32]
    free_slots_len: u32
    next_dynamic_id: u32
}

/// A stamp naming no cell: its number, `InvalidCellId`, is past every table (a table holds at most 2^31 cells).
export const NoStamp: u64 = 0xFFFF_FFFF_FFFF_FFFF

NewMeta(allocated: bool, generation: u32): CellMeta {
    return CellMeta(allocated: allocated, live_stubs: 0, broken_epoch: 0, head: 0, generation: generation)
}

const EmptyMeta: CellMeta = CellMeta(allocated: false, live_stubs: 0, broken_epoch: 0, head: 0, generation: 0)

/// Creates a table of `max_cells` reserved state words (a power of two) with `init_cells` committed (`vm.TrustedTable`
/// backed, zero arena borrow). Cells below `DynamicCellBase` are the fixed ones: protectors (VC6) and intrinsic chain cells (VC2, VC3).
export AssumptionTable.New(a: &Arena, max_cells: u32, init_cells: u32): vm.Error!AssumptionTable {
    _ = a
    if max_cells < DynamicCellBase || init_cells < DynamicCellBase {
        fail vm.RangeError
    }
    states := try vm.TrustedTable[u32].New(max_cells, init_cells, CellValid)
    onerr states.Release()
    metas := try vm.TrustedTable[CellMeta].New(max_cells, init_cells, EmptyMeta)
    onerr metas.Release()
    var i: u32 = 0
    for i < DynamicCellBase {
        _ = metas.Set(i, NewMeta(true, 0))
        i = i +% 1
    }
    edges := try vm.TrustedTable[DepEdge].New(MaxDepEdges, InitDepEdges, EmptyEdge)
    onerr edges.Release()
    code_heads := try TrustedMapU32.New(MaxCodeHeads, InitCodeHeads, hash.Secret.New(0x9E37_79B9_7F4A_7C15, 0xBF58_476D_1CE4_E5B9))
    onerr code_heads.Release()
    free_edges := try vm.TrustedTable[u32].New(MaxDepEdges, InitDepEdges, 0)
    onerr free_edges.Release()
    free_slots := try vm.TrustedTable[u32].New(max_cells, init_cells, 0)
    return AssumptionTable(
        states: states,
        metas: metas,
        metas_len: DynamicCellBase,
        edges: edges,
        edges_len: 0,
        code_heads: code_heads,
        free_edges: free_edges,
        free_edges_len: 0,
        free_slots: free_slots,
        free_slots_len: 0,
        next_dynamic_id: DynamicCellBase,
    )
}

/// Returns the committed state-word count, a power of two (CT7.4's mask).
export AssumptionTable.CommittedLen(&self): u32 {
    return self.states.CommittedLen()
}

/// Returns the address of cell 0's state word, the base generated code indexes with a masked cell number (VC1, VC5;
/// the realm record's `cells_base`). Fixed for the table's life: it is reserved at its maximum and commits in place.
export AssumptionTable.StatesBase(&self): u64 {
    return self.states.EntryAddr(0)
}

/// Reads `cell_id`'s state word after the mask: 0 valid, nonzero broken (VC1, CT7.4).
export AssumptionTable.ReadWord(&self, cell_id: u32): u32 {
    return self.states.Get(cell_id)
}

/// Returns true iff `cell_id` is allocated and its state word is still valid (VC1).
export AssumptionTable.IsValid(&self, cell_id: u32): bool {
    if cell_id >= self.metas_len || !self.metas.Get(cell_id).allocated {
        return false
    }
    return self.states.Get(cell_id) == CellValid
}

/// Returns the number of live stubs that name `cell_id` (VC1).
export AssumptionTable.LiveStubCount(&self, cell_id: u32): u32 {
    if cell_id >= self.metas_len {
        return 0
    }
    return self.metas.Get(cell_id).live_stubs
}

/// Notes a stub naming `cell_id`, so its number is not reused while the stub lives (VC1).
export AssumptionTable.RetainStub(mut self, cell_id: u32): bool {
    if cell_id >= self.metas_len {
        return false
    }
    var m := self.metas.Get(cell_id)
    if !m.allocated {
        return false
    }
    m.live_stubs += 1
    _ = self.metas.Set(cell_id, m)
    return true
}

/// Drops a stub noted by RetainStub (VC1).
export AssumptionTable.ReleaseStub(mut self, cell_id: u32) {
    if cell_id < self.metas_len {
        var m := self.metas.Get(cell_id)
        if m.live_stubs > 0 {
            m.live_stubs -= 1
            _ = self.metas.Set(cell_id, m)
        }
    }
}

/// Allocates a fresh valid cell (`>= DynamicCellBase`), reusing a number ReclaimRetired gave back (VC1).
export AssumptionTable.AllocCell(mut self): vm.Error!u32 {
    var slot := self.next_dynamic_id
    if self.free_slots_len > 0 {
        self.free_slots_len = self.free_slots_len -% 1
        slot = self.free_slots.Get(self.free_slots_len)
    } else {
        if slot >= self.states.MaxLen() {
            fail OutOfMemory
        }
        for slot >= self.states.CommittedLen() {
            _ = try self.states.Grow(CellValid)
        }
        for self.metas_len >= self.metas.CommittedLen() {
            _ = try self.metas.Grow(EmptyMeta)
        }
        _ = self.metas.Set(self.metas_len, NewMeta(false, u32(0) -% 1))
        self.metas_len = self.metas_len +% 1
        self.next_dynamic_id = slot +% 1
    }
    _ = self.states.Set(slot, CellValid)
    next_gen := self.metas.Get(slot).generation +% 1
    _ = self.metas.Set(slot, NewMeta(true, next_gen))
    return slot
}

/// Returns `cell_id`'s stamp, its number and its generation, for a cache entry that must die with the cell even after
/// its number is given out again (S15); `NoStamp` for a number past the table.
export AssumptionTable.Stamp(&self, cell_id: u32): u64 {
    if cell_id >= self.metas_len {
        return NoStamp
    }
    return (u64(self.metas.Get(cell_id).generation) << 32) | u64(cell_id)
}

/// Returns true iff the cell `stamp` was taken from (Stamp) is still allocated, in the same generation, and valid.
export AssumptionTable.IsValidStamp(&self, stamp: u64): bool {
    cell_id := Trunc[u32](stamp)
    if cell_id >= self.metas_len {
        return false
    }
    meta := self.metas.Get(cell_id)
    return meta.allocated && meta.generation == Trunc[u32](stamp >> 32) && self.states.Get(cell_id) == CellValid
}

AssumptionTable.PushFreeEdge(mut self, idx: u32): vm.Error!void {
    for self.free_edges_len >= self.free_edges.CommittedLen() {
        _ = try self.free_edges.GrowZeroed()
    }
    _ = self.free_edges.Set(self.free_edges_len, idx)
    self.free_edges_len = self.free_edges_len +% 1
}

/// Lists `(code_index, realm_id)` as a dependent of `cell_id` if the cell is valid (CT12.2). A repeat is found on the
/// code object's own list, which is short: one edge per assumption that code makes.
export AssumptionTable.AddDependent(mut self, cell_id: u32, code_index: u32, realm_id: u32): vm.Error!bool {
    if !self.IsValid(cell_id) {
        return false
    }
    code_head := self.code_heads.Get(code_index) else { u32(0) }
    var cur := code_head
    for cur != 0 {
        e := self.edges.Get(cur -% 1)
        if e.on_cell && e.cell == cell_id && e.realm == realm_id {
            return true
        }
        cur = e.next_in_code
    }
    cell_head := self.metas.Get(cell_id).head
    edge := DepEdge(
        cell: cell_id,
        code: code_index,
        realm: realm_id,
        prev_in_cell: 0,
        next_in_cell: cell_head,
        next_in_code: code_head,
        on_cell: true,
    )
    var idx := self.edges_len
    if self.free_edges_len > 0 {
        self.free_edges_len = self.free_edges_len -% 1
        idx = self.free_edges.Get(self.free_edges_len)
        _ = self.edges.Set(idx, edge)
    } else {
        for idx >= self.edges.CommittedLen() {
            _ = try self.edges.Grow(EmptyEdge)
        }
        _ = self.edges.Set(idx, edge)
        self.edges_len = idx +% 1
    }
    if cell_head != 0 {
        var prev_e := self.edges.Get(cell_head -% 1)
        prev_e.prev_in_cell = idx +% 1
        _ = self.edges.Set(cell_head -% 1, prev_e)
    }
    var cm := self.metas.Get(cell_id)
    cm.head = idx +% 1
    _ = self.metas.Set(cell_id, cm)
    try self.code_heads.Set(code_index, idx +% 1)
    return true
}

/// Validates `code_index` against `cell_ids` (CT12.2): when every cell holds, lists the code as each cell's dependent
/// and writes `DepValid`; when one is broken, writes `DepInvalid` and returns false.
export AssumptionTable.ValidateCode(
    mut self,
    deps: mut DepTable,
    code_index: u32,
    realm_id: u32,
    cell_ids: []u32,
): vm.Error!bool {
    try deps.EnsureCommitted(code_index)
    for cid in cell_ids {
        if !self.IsValid(cid) {
            _ = deps.Set(code_index, DepInvalid)
            return false
        }
    }
    for cid in cell_ids {
        _ = try self.AddDependent(cid, code_index, realm_id)
    }
    _ = deps.Set(code_index, DepValid)
    return true
}

/// Unlinks edge `idx` from its cell's dependents list.
AssumptionTable.UnlinkFromCell(mut self, idx: u32) {
    var e := self.edges.Get(idx)
    if e.prev_in_cell != 0 {
        var pe := self.edges.Get(e.prev_in_cell -% 1)
        pe.next_in_cell = e.next_in_cell
        _ = self.edges.Set(e.prev_in_cell -% 1, pe)
    } else {
        var cm := self.metas.Get(e.cell)
        cm.head = e.next_in_cell
        _ = self.metas.Set(e.cell, cm)
    }
    if e.next_in_cell != 0 {
        var ne := self.edges.Get(e.next_in_cell -% 1)
        ne.prev_in_cell = e.prev_in_cell
        _ = self.edges.Set(e.next_in_cell -% 1, ne)
    }
    e.on_cell = false
    _ = self.edges.Set(idx, e)
}

/// Removes every dependent edge of `code_index` before its index is reused by code GC (CT12.2, A-20).
export AssumptionTable.RemoveCodeDependents(mut self, code_index: u32): vm.Error!void {
    var cur := self.code_heads.Remove(code_index) else {
        return
    }
    for cur != 0 {
        idx := cur -% 1
        e := self.edges.Get(idx)
        if e.on_cell {
            self.UnlinkFromCell(idx)
        }
        cur = e.next_in_code
        try self.PushFreeEdge(idx)
    }
}

/// Breaks `cell_id` once, for good: sets its state word nonzero, writes `DepInvalid` for every dependent in the realm
/// that validated it, through `router` (a realm's own `DepTable`, or the cluster's router over every realm, A-21), and
/// empties its list. `current_epoch` gates the number's reuse (VC1, CT12.2). Returns true iff this call broke it.
export AssumptionTable.InvalidateCell[R: DepRouter](mut self, cell_id: u32, router: &R, current_epoch: u64): bool {
    if !self.IsValid(cell_id) {
        return false
    }
    _ = self.states.Set(cell_id, 1)
    var meta := self.metas.Get(cell_id)
    var cur := meta.head
    for cur != 0 {
        var e := self.edges.Get(cur -% 1)
        router.MarkInvalid(e.realm, e.code)
        // The edge stays on its code object's list, which RemoveCodeDependents frees.
        e.on_cell = false
        _ = self.edges.Set(cur -% 1, e)
        cur = e.next_in_cell
    }
    meta.head = 0
    meta.broken_epoch = current_epoch
    _ = self.metas.Set(cell_id, meta)
    return true
}

/// Breaks `old_cell_id` and allocates the fresh cell that takes its place (VC1).
export AssumptionTable.ReplaceCell[R: DepRouter](mut self, old_cell_id: u32, router: &R, current_epoch: u64): vm.Error!u32 {
    _ = self.InvalidateCell(old_cell_id, router, current_epoch)
    return try self.AllocCell()
}

/// Gives back the numbers of broken dynamic cells that no stub names, once `completed_epoch` has passed the epoch they
/// broke in (VC1, CT8.5). Their dependents lists were emptied when they broke. Returns how many it gave back.
export AssumptionTable.ReclaimRetired(mut self, completed_epoch: u64): vm.Error!u32 {
    var count: u32 = 0
    var id := DynamicCellBase
    for id < self.next_dynamic_id {
        var meta := self.metas.Get(id)
        if meta.allocated && meta.live_stubs == 0 && completed_epoch > meta.broken_epoch && self.states.Get(id) != CellValid {
            meta.allocated = false
            _ = self.metas.Set(id, meta)
            for self.free_slots_len >= self.free_slots.CommittedLen() {
                _ = try self.free_slots.GrowZeroed()
            }
            _ = self.free_slots.Set(self.free_slots_len, id)
            self.free_slots_len = self.free_slots_len +% 1
            count = count +% 1
        }
        id = id +% 1
    }
    return count
}

/// Releases all trusted-space tables back to the OS.
export AssumptionTable.Release(self) {
    AssumptionTable(
        states,
        metas,
        metas_len: _,
        edges,
        edges_len: _,
        code_heads,
        free_edges,
        free_edges_len: _,
        free_slots,
        free_slots_len: _,
        next_dynamic_id: _,
    ) := self
    free_slots.Release()
    free_edges.Release()
    code_heads.Release()
    edges.Release()
    metas.Release()
    states.Release()
}
