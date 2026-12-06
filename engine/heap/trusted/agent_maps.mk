// Why: each agent needs fast, lock-free local lookup tables for root shapes and shape transition overlays in agent-owned trusted memory.
// What: AgentShapeMaps (New, AgentId, FindRoot, AddRoot, FindEdge, AddEdge, RootTableAddr, EdgeTableAddr, Release).
// How: uses two open-addressed 24-byte-slot hash tables allocated via AgentTrustedAlloc, growing by doubling without atomics or locks because only the owning agent accesses them.

/// One slot of an agent map: a two-word key and its id (0 marks an empty slot; shape ids are never 0).
struct WordSlot {
    k0: u64
    k1: u64
    val: u32
    reserved: u32
}

const WordSlotBytes: u64 = 24
const InitialWordSlots: u32 = 16

/// An open-addressing map from a two-word key to a nonzero u32, in one block of agent-owned trusted memory.
/// Only its agent's task reads or writes it, so it takes no lock and no atomics.
struct WordMap {
    addr: u64
    mask: u32
    count: u32
}

const EmptyWordMap: WordMap = WordMap(addr: 0, mask: 0, count: 0)

WordMap.SlotAddr(&self, s: u64): u64 {
    return self.addr +% (s *% WordSlotBytes)
}

WordMap.Read(&self, s: u64): WordSlot {
    return RawRead[WordSlot](self.SlotAddr(s))
}

WordMap.Write(&self, s: u64, slot: WordSlot) {
    RawWrite[WordSlot](self.SlotAddr(s), slot)
}

WordMap.Alloc(alloc: &AgentTrustedAlloc, slots: u32): OutOfMemory!WordMap {
    m := WordMap(addr: try alloc.AllocBytes(u64(slots) *% WordSlotBytes, 8), mask: slots -% 1, count: 0)
    var s: u64 = 0
    for s < u64(slots) {
        m.Write(s, WordSlot(k0: 0, k1: 0, val: 0, reserved: 0))
        s = s +% 1
    }
    return m
}

WordMap.Find(&self, k0: u64, k1: u64): ?u32 {
    if self.addr == 0 {
        return none
    }
    mask := u64(self.mask)
    var s := Mix64(k0 ^ Mix64(k1)) & mask
    for {
        slot := self.Read(s)
        if slot.val == 0 {
            return none
        }
        if slot.k0 == k0 && slot.k1 == k1 {
            return some(slot.val)
        }
        s = (s +% 1) & mask
    }
}

/// Puts a key known to be absent into a map with room.
WordMap.Put(mut self, k0: u64, k1: u64, val: u32) {
    mask := u64(self.mask)
    var s := Mix64(k0 ^ Mix64(k1)) & mask
    for self.Read(s).val != 0 {
        s = (s +% 1) & mask
    }
    self.Write(s, WordSlot(k0: k0, k1: k1, val: val, reserved: 0))
    self.count = self.count +% 1
}

/// Returns the map with `(k0, k1) -> val` added, grown to twice its size at half load. The old block is freed at once:
/// no other task reads an agent's maps.
WordMap.With(&self, alloc: &AgentTrustedAlloc, k0: u64, k1: u64, val: u32): OutOfMemory!WordMap {
    slots := self.mask +% 1
    if self.addr != 0 && (u64(self.count) +% 1) *% 2 <= u64(slots) {
        var m := *self
        m.Put(k0, k1, val)
        return m
    }
    var m := try WordMap.Alloc(alloc, if self.addr == 0 { InitialWordSlots } else { slots << 1 })
    if self.addr != 0 {
        var s: u64 = 0
        for s <= u64(self.mask) {
            old := self.Read(s)
            if old.val != 0 {
                m.Put(old.k0, old.k1, old.val)
            }
            s = s +% 1
        }
        _ = alloc.FreeBytes(self.addr, u64(slots) *% WordSlotBytes, 8)
    }
    m.Put(k0, k1, val)
    return m
}

/// An agent's root-shape table and transition overlay in its own trusted memory.
/// The owner mirrors the tables' addresses into its object-state record; the agent reaches them through this handle.
export linear view struct AgentShapeMaps {
    alloc: &AgentTrustedAlloc
    owner: u32
    roots: Cell[WordMap]
    edges: Cell[WordMap]
}

/// Creates the empty maps of agent `agent_id` (never 0, S12); their tables are allocated on first insert.
export AgentShapeMaps.New(alloc: &AgentTrustedAlloc, agent_id: u32): AgentShapeMaps from alloc {
    return AgentShapeMaps(
        alloc: alloc,
        owner: agent_id,
        roots: Cell.New(EmptyWordMap),
        edges: Cell.New(EmptyWordMap),
    )
}

/// Returns the owning agent's slot index.
export AgentShapeMaps.AgentId(&self): u32 {
    return self.owner
}

/// Returns the root shape of key `(k0, k1)`, or none.
export AgentShapeMaps.FindRoot(&self, k0: u64, k1: u64): ?u32 {
    return self.roots.Load().Find(k0, k1)
}

/// Adds root shape `id` for the absent key `(k0, k1)`.
export AgentShapeMaps.AddRoot(&self, k0: u64, k1: u64, id: u32): OutOfMemory!void {
    self.roots.Store(try self.roots.Load().With(self.alloc, k0, k1, id))
}

/// Returns the overlay child of edge key `(k0, k1)`, or none.
export AgentShapeMaps.FindEdge(&self, k0: u64, k1: u64): ?u32 {
    return self.edges.Load().Find(k0, k1)
}

/// Adds overlay child `id` for the absent edge key `(k0, k1)`.
export AgentShapeMaps.AddEdge(&self, k0: u64, k1: u64, id: u32): OutOfMemory!void {
    self.edges.Store(try self.edges.Load().With(self.alloc, k0, k1, id))
}

/// Returns the root-shape table's trusted address (0 before the first root), for the object-state record.
export AgentShapeMaps.RootTableAddr(&self): u64 {
    return self.roots.Load().addr
}

/// Returns the transition overlay's trusted address (0 before the first edge), for the object-state record.
export AgentShapeMaps.EdgeTableAddr(&self): u64 {
    return self.edges.Load().addr
}

/// Frees both tables.
export AgentShapeMaps.Release(self) {
    AgentShapeMaps(alloc, owner, roots, edges) := self
    _ = owner
    for m in [roots.Load(), edges.Load()] {
        if m.addr != 0 {
            _ = alloc.FreeBytes(m.addr, (u64(m.mask) +% 1) *% WordSlotBytes, 8)
        }
    }
}
