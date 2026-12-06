// Why: lowered safepoint stack maps must match allocation reference slots and stay sorted for binary search.
//
// What: SpRow, SpFinding, SpFirstFinding, VerifySp, and SpCheckTable.
//
// How: runs verify_rel's allocation checks on the selected MachFunc, then verifies encoded stack-map
// PCs are strictly ascending, contain SlotClosure, and match each safepoint's tagged/index reference slots.

import helios_ir
import layout
import oct_heap.stack
import verify_rel

/// What a safepoint finding is about.
export enum SpRow: u8 {
    /// J26 (after selection): `verify_rel`'s row found a reference or an `Addr` across a safepoint (`alloc` says which).
    J26
    /// CT3.2: the table's record count is not the number of safepoints, or a safepoint's pc has no map.
    Ct32Missing
    /// CT3.2: the table's pcs are not strictly ascending.
    Ct32Order
    /// CT3.2: a map does not name the closure slot `[rbp-24]` as a tagged word.
    Ct32Closure
    /// CT3.2: a map names a place that is not a native-frame slot below the fixed slots, or one its safepoint's
    /// allocation map does not name.
    Ct32Slot
    /// CT3.3: a map's tagged-or-index bit disagrees with the allocation's for that slot.
    Ct33Bit
}

/// One safepoint finding: the row, the safepoint instruction (or record index for an order finding), and the slot's
/// byte offset from `rbp` (0 when none).
export struct SpFinding {
    /// The row that failed.
    export row: SpRow
    /// The instruction (`Ct32Order`: the record).
    export inst: u32
    /// The slot's offset from `rbp` in bytes, or 0.
    export slot: i64
    /// For `J26`, `verify_rel`'s finding.
    export alloc: ?verify_rel.AllocFinding
}

// A finding.
SpAt(row: SpRow, i: u32, slot: i64): ?SpFinding {
    return some(SpFinding(row: row, inst: i, slot: slot, alloc: none))
}

/// The first finding of the safepoint rows over the selected form `f`, its allocation and the stack-map table
/// `words`, whose records are the safepoints of `f` in instruction order at return-pc offsets `pcs` (one per
/// selected safepoint, in ascending code layout order). Scratch memory comes from `a`.
export SpFirstFinding(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, words: []u32, pcs: []u32, a: &Arena): layout.CompileError!?SpFinding {
    if x := try verify_rel.CheckJ26(f, alloc, a) {
        return some(SpFinding(row: SpRow.J26, inst: x.inst, slot: 0, alloc: some(x)))
    }
    return SpCheckTable(f, alloc, words, pcs)
}

/// Runs the safepoint rows and fails with `CompileError.Verify` at the first finding.
export VerifySp(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, words: []u32, pcs: []u32, a: &Arena): layout.CompileError!void {
    if (try SpFirstFinding(f, alloc, words, pcs, a)).IsSome() {
        fail layout.CompileError.Verify()
    }
}

/// CT3.2's and CT3.3's rows over the table alone (see the file comment). O(safepoints x map size).
export SpCheckTable(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, words: []u32, pcs: []u32): ?SpFinding {
    t := stack.StackMaps.Of(words)
    n := t.Count()
    if words.Len() == 0 || n != int(words[0]) {
        return SpAt(SpRow.Ct32Missing, helios_ir.NoMachIndex, 0)
    }
    for k in 1..n {
        if words[k] >= words[k + 1] {
            return SpAt(SpRow.Ct32Order, Trunc[u32](k), 0)
        }
    }
    var at := 0
    for ii in 0..f.InstCount() {
        i := Trunc[u32](ii)
        flags := f.InstAt(i).flags
        is_sp := (flags & (helios_ir.InstSafepoint | helios_ir.InstCallJs)) != 0
        if is_sp != alloc.HasStackMap(i) {
            return SpAt(SpRow.Ct32Missing, i, 0)
        }
        if !is_sp {
            continue
        }
        if at >= pcs.Len() || at >= n {
            return SpAt(SpRow.Ct32Missing, i, 0)
        }
        if at > 0 && pcs[at - 1] >= pcs[at] {
            return SpAt(SpRow.Ct32Order, i, 0)
        }
        // A map index must point into the map pool, not into the header or pc/index tables.
        if int(words[1 + n + at]) < 1 + 2 * n {
            return SpAt(SpRow.Ct32Missing, i, 0)
        }
        m := t.Lookup(pcs[at]) else {
            return SpAt(SpRow.Ct32Missing, i, 0)
        }
        at += 1
        if x := SpCheckMap(i, &m, alloc.StackMap(i), alloc.FrameSlots()) {
            return some(x)
        }
    }
    if at != n || at != pcs.Len() {
        return SpAt(SpRow.Ct32Missing, helios_ir.NoMachIndex, 0)
    }
    return none
}

// One map against its safepoint's allocation map `want` (8-byte units): the closure slot, then every entry a slot of
// the frame that `want` names with the same bit, and every entry of `want` present.
SpCheckMap(i: u32, m: &stack.StackMap, want: []helios_ir.MachMapSlot, frame_slots: u32): ?SpFinding {
    closure := i64(layout.HeliosClosure)
    word := i64(layout.FrameWordBytes)
    lowest := (i64(helios_ir.SlotFirstSpill) - i64(frame_slots) + 1) * word
    var has_closure := false
    var prev: i64 = 0
    for k in 0..m.Len() {
        s := m.Slot(k)
        if k > 0 && s.rbp_offset <= prev {
            return SpAt(SpRow.Ct32Slot, i, s.rbp_offset)
        }
        prev = s.rbp_offset
        if s.rbp_offset == closure {
            if !s.tagged {
                return SpAt(SpRow.Ct33Bit, i, s.rbp_offset)
            }
            has_closure = true
            continue
        }
        if s.rbp_offset > closure || s.rbp_offset < lowest {
            return SpAt(SpRow.Ct32Slot, i, s.rbp_offset)
        }
        var named := false
        for w in want {
            if i64(w.slot) * word == s.rbp_offset {
                named = true
                if w.index == s.tagged {
                    return SpAt(SpRow.Ct33Bit, i, s.rbp_offset)
                }
            }
        }
        if !named {
            return SpAt(SpRow.Ct32Slot, i, s.rbp_offset)
        }
    }
    if !has_closure {
        return SpAt(SpRow.Ct32Closure, i, closure)
    }
    for w in want {
        var found := false
        for k in 0..m.Len() {
            if m.Slot(k).rbp_offset == i64(w.slot) * word {
                found = true
            }
        }
        if !found {
            return SpAt(SpRow.Ct32Missing, i, i64(w.slot) * word)
        }
    }
    return none
}
