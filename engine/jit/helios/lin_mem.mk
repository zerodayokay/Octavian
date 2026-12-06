// Why: Provides the small fixed-capacity memory-fact table used by `LinRedundancy` for load forwarding and mutable-header checks.
// What: Internal `LinMemSlots`, `LinFact`, `LinMemEntry`, and `LinMem` (`New`, `Put`, `PutFact`, `PutLoad`, `FindLoad`, `FindFact`, `KillLoads`, `KillGcLoads`, `KillFacts`, `KillShared`).
// How: Maintains an 8-slot round-robin table of recent loads and shape/kind/attachment facts so snapshots on single-predecessor blocks and invalidations on writes, safepoints, calls, and atomics run in O(1).

import helios_ir

// Fixed small-table slot capacity.
const LinMemSlots: int = 8

// What a memory-table entry records.
enum LinFact: u8 {
    // The value at a (base, index, offset) of an alias class: `val` (a load's result or a store's value).
    Load
    // Object `a`'s shape is one of a set: the extra run `imm` (`run`), or the one shape `imm`.
    Shape
    // Object `a`'s elements kind is `imm`.
    Kind
    // Typed array `a`'s buffer is attached and its length unchanged.
    Attached
}

// One entry; `live` says whether the slot holds one.
struct LinMemEntry {
    live: bool
    fact: LinFact
    // The load op a `Load` entry answers (a store records the load it forwards to).
    op: helios_ir.Op
    imm: u64
    run: bool
    a: helios_ir.NodeId
    b: helios_ir.NodeId
    val: helios_ir.NodeId
    locs: helios_ir.LocSet
}

const LinEmptyEntry: LinMemEntry = LinMemEntry(
    live: false,
    fact: LinFact.Load,
    op: helios_ir.Op.Copy,
    imm: 0,
    run: false,
    a: helios_ir.NoNode,
    b: helios_ir.NoNode,
    val: helios_ir.NoNode,
    locs: helios_ir.LocSet(bits: 0),
)

// The memory table of one point in the code.
struct LinMem {
    slots: [LinMemSlots]LinMemEntry
    victim: int
}

// An empty table.
LinMem.New(): LinMem {
    return LinMem(slots: [LinEmptyEntry; LinMemSlots], victim: 0)
}

// Puts `e` in a free slot, or over the round-robin victim.
LinMem.Put(mut self, e: LinMemEntry) {
    for i in 0..LinMemSlots {
        if !self.slots[i].live {
            self.slots[i] = e
            return
        }
    }
    self.slots[self.victim] = e
    self.victim = (self.victim + 1) % LinMemSlots
}

// Puts fact `e` over the entry of the same fact on the same object, or in a new slot.
LinMem.PutFact(mut self, e: LinMemEntry) {
    for i in 0..LinMemSlots {
        s := &self.slots[i]
        if s.live && s.fact == e.fact && s.a == e.a {
            self.slots[i] = e
            return
        }
    }
    self.Put(e)
}

// Records that load op `op` at (`a`, `b`, `imm`) in class `locs` gives `val`.
LinMem.PutLoad(mut self, op: helios_ir.Op, imm: u64, a: helios_ir.NodeId, b: helios_ir.NodeId, val: helios_ir.NodeId, locs: helios_ir.LocSet) {
    for i in 0..LinMemSlots {
        s := &self.slots[i]
        if s.live && s.fact == LinFact.Load && s.op == op && s.imm == imm && s.a == a && s.b == b && s.locs.bits == locs.bits {
            self.slots[i].val = val
            return
        }
    }
    self.Put(LinMemEntry(live: true, fact: LinFact.Load, op: op, imm: imm, run: false, a: a, b: b, val: val, locs: locs))
}

// The value a load op `op` at (`a`, `b`, `imm`) in class `locs` is known to give, or none.
LinMem.FindLoad(&self, op: helios_ir.Op, imm: u64, a: helios_ir.NodeId, b: helios_ir.NodeId, locs: helios_ir.LocSet): ?helios_ir.NodeId {
    for i in 0..LinMemSlots {
        s := &self.slots[i]
        if s.live && s.fact == LinFact.Load && s.op == op && s.imm == imm && s.a == a && s.b == b && s.locs.bits == locs.bits {
            return some(s.val)
        }
    }
    return none
}

// The entry of fact `fact` on object `a`, or none.
LinMem.FindFact(&self, fact: LinFact, a: helios_ir.NodeId): ?LinMemEntry {
    for i in 0..LinMemSlots {
        s := &self.slots[i]
        if s.live && s.fact == fact && s.a == a {
            return some(*s)
        }
    }
    return none
}

// Clears the loads whose class may alias `locs`.
LinMem.KillLoads(mut self, locs: helios_ir.LocSet) {
    for i in 0..LinMemSlots {
        s := &self.slots[i]
        if s.live && s.fact == LinFact.Load && s.locs.MayAlias(locs) {
            self.slots[i].live = false
        }
    }
}

// Clears word 0 header reads and the backing-store index that E7 requires code to reload after a safepoint.
LinMem.KillGcLoads(mut self, g: &helios_ir.Graph) {
    for i in 0..LinMemSlots {
        s := &self.slots[i]
        if s.live && s.fact == LinFact.Load && s.op == helios_ir.Op.LoadField && (s.imm < LinHeaderBytes || (s.imm == LinElementsOffset && g.RepOf(s.val) == helios_ir.Rep.Index32)) {
            self.slots[i].live = false
        }
    }
}

// Clears every entry of fact `fact` (never `Load`).
LinMem.KillFacts(mut self, fact: LinFact) {
    for i in 0..LinMemSlots {
        if self.slots[i].live && self.slots[i].fact == fact {
            self.slots[i].live = false
        }
    }
}

// What an `Atomic` node and every `Call` do to the table: every typed-array load is invalidated, since no buffer
// is proved unshared.
LinMem.KillShared(mut self) {
    self.KillLoads(helios_ir.LocSet.TypedArrays())
}
