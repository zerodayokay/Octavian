// Why: deoptimization guards and lazy exits need a compact, shareable record of
// every live JS frame's values at a bytecode resume offset.
// What: FsCallee..FsRegs, NoReg, FrameState, and Graph frame-state accessors and
// interning methods (FrameStateCount, FrameStateAt, FrameStateValue, InternFrameState).
// How: frame states are arena-allocated and deduplicated per compile so guards at the
// same resume point share one chain, ordered from header cells through VM registers.

import layout

/// Index of `callee` among a frame state's values.
export const FsCallee: int = 0
/// Index of `argc`.
export const FsArgc: int = 1
/// Index of `new_target`.
export const FsNewTarget: int = 2
/// Index of `this`.
export const FsThis: int = 3
/// Index of the first register cell after `this` (frame cell 8): Lumen register r >= 1 (sem's numbering, 0 is
/// `this`) is `FsRegs + r - 1` (`helios.BuildFsSlot`); `this` is `FsThis`.
export const FsRegs: int = 4

/// No register: a frame state with no pending call result.
export const NoReg: u32 = 0xFFFF_FFFF

/// One JavaScript frame's state at a resume point.
export struct FrameState {
    /// The code record's index in the compile's table (0 the compiled function, then each inlined callee).
    export code: u32
    /// The bytecode offset the baseline resumes at.
    export offset: u32
    /// The caller's frame state when this frame is inlined, or `NoFrameState`.
    export parent: FrameStateId
    /// The register a pending call result goes to: an inlined callee's caller frame names the call's destination
    /// or a lazy exit after a call; `NoReg` for none; a register number (frame cell
    /// 7 + pending, value `FsThis + pending`).
    export pending: u32
    /// The first value's index in the graph's frame-state value list.
    export values_at: u32
    /// The value count: `FsRegs` plus A + R (the registers after `this`).
    export nvalues: u32
}

/// The number of interned frame states: ids are `0..FrameStateCount()`.
export Graph.FrameStateCount(&self): int {
    return self.states.Len()
}

/// Frame state `fs`.
export Graph.FrameStateAt(&self, fs: FrameStateId): &FrameState from self {
    return &self.states[int(fs)]
}

/// Value `i` of frame state `fs`, resolved (`ReplaceUses`); `NoNode` for a dead register.
export Graph.FrameStateValue(&self, fs: FrameStateId, i: int): NodeId {
    st := &self.states[int(fs)]
    return self.Resolve(self.state_values[int(st.values_at) + i])
}

// FNV-1a over the frame state's words; wrapping by design.
IrStateHash(code: u32, offset: u32, parent: u32, pending: u32, values: []NodeId): u32 {
    var h: u32 = 2166136261
    h = (h ^ code) *% 16777619
    h = (h ^ offset) *% 16777619
    h = (h ^ parent) *% 16777619
    h = (h ^ pending) *% 16777619
    for v in values {
        h = (h ^ v) *% 16777619
    }
    return h
}

// True when frame state `id` has exactly these fields and values (raw, as interned).
Graph.StateEquals(&self, id: u32, code: u32, offset: u32, parent: u32, pending: u32, values: []NodeId): bool {
    st := &self.states[int(id)]
    if st.code != code || st.offset != offset || st.parent != parent || st.pending != pending {
        return false
    }
    if int(st.nvalues) != values.Len() {
        return false
    }
    at := int(st.values_at)
    for i, v in values {
        if self.state_values[at + i] != v {
            return false
        }
    }
    return true
}

// Rebuilds the open-addressed intern table at `size` slots (a power of two), each slot a frame state id plus 1.
Graph.RehashStates(mut self, size: int): layout.CompileError!void {
    self.state_table.Clear()
    self.state_table.Resize(size, 0) else { fail IrOom() }
    for id in 0..self.states.Len() {
        st := self.states[id]
        at := int(st.values_at)
        vals := self.state_values.Items()[at..at + int(st.nvalues)]
        h := IrStateHash(st.code, st.offset, st.parent, st.pending, vals)
        var slot := int(h) & (size - 1)
        for self.state_table[slot] != 0 {
            slot = (slot + 1) & (size - 1)
        }
        self.state_table[slot] = Trunc[u32](id + 1)
    }
}

/// The frame state with these fields and `values` (`FsRegs` header values, then one per register after `this`),
/// made once per compile: an equal one already interned is returned. O(values) amortized, one hash probe sequence.
export Graph.InternFrameState(mut self, code: u32, offset: u32, parent: FrameStateId, pending: u32, values: []NodeId): layout.CompileError!FrameStateId {
    if values.Len() < FsRegs || values.Len() > 0xFFFF_FFFF || (parent != NoFrameState && int(parent) >= self.states.Len()) {
        fail IrBad()
    }
    for v in values {
        if !self.Storable(v) {
            fail IrBad()
        }
    }
    // Keep the table at most half full.
    if (self.states.Len() + 1) * 2 > self.state_table.Len() {
        size := if self.state_table.Len() == 0 { 16 } else { self.state_table.Len() * 2 }
        try self.RehashStates(size)
    }
    mask := self.state_table.Len() - 1
    h := IrStateHash(code, offset, parent, pending, values)
    var slot := int(h) & mask
    for self.state_table[slot] != 0 {
        id := self.state_table[slot] - 1
        if self.StateEquals(id, code, offset, parent, pending, values) {
            return id
        }
        slot = (slot + 1) & mask
    }
    id := Trunc[u32](self.states.Len())
    at := Trunc[u32](self.state_values.Len())
    for v in values {
        self.state_values.Push(v) else { fail IrOom() }
    }
    st := FrameState(code: code, offset: offset, parent: parent, pending: pending, values_at: at, nvalues: Trunc[u32](values.Len()))
    self.states.Push(st) else { fail IrOom() }
    self.state_table[slot] = id + 1
    return id
}

/// Sets value `i` of frame state `fs` to `v` (a builder filling a loop phi it made after interning). Changes the
/// state for every node naming it, which is what interning means; the intern table keeps the old key, so a later
/// equal request may make a second, equal state, which is harmless.
export Graph.SetFrameStateValue(mut self, fs: FrameStateId, i: int, v: NodeId): layout.CompileError!void {
    if int(fs) >= self.states.Len() || i < 0 || i >= int(self.states[int(fs)].nvalues) || !self.Storable(v) {
        fail IrBad()
    }
    self.state_values[int(self.states[int(fs)].values_at) + i] = v
}
