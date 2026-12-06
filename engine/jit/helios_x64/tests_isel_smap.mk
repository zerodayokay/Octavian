// Why: verifies stack-map construction, canonical deduplication, PC sorting, and
// binary-search lookup via oct_heap.stack.StackMaps.
// What: 2 tests plus IselTSlot, IselTMapIs, and IselTHas test helpers.
// How: inserts out-of-order safepoints, duplicate slot sets, and conflicting/duplicate
// PCs into SmapBuild and verifies lookup hits, misses, and error returns.

import helios_ir
import layout
import oct_heap.stack

// A slot in 8-byte units as the allocation names it.
IselTSlot(slot: i32, index: bool): helios_ir.MachMapSlot {
    return helios_ir.MachMapSlot(slot: slot, index: index)
}

// True when map `m` holds exactly the byte offsets `offs` with the tagged bits `tagged`, in ascending word order.
IselTMapIs(m: &stack.StackMap, offs: []i64, tagged: []bool): bool {
    if m.Len() != offs.Len() {
        return false
    }
    for i in 0..m.Len() {
        s := m.Slot(i)
        var found := false
        for k in 0..offs.Len() {
            if offs[k] == s.rbp_offset && tagged[k] == s.tagged {
                found = true
            }
        }
        if !found {
            return false
        }
    }
    return true
}

// True when table `t` has a map at `pc` that IselTMapIs accepts.
IselTHas(t: &stack.StackMaps, pc: u32, offs: []i64, tagged: []bool): bool {
    m := t.Lookup(pc) else {
        return false
    }
    return IselTMapIs(&m, offs, tagged)
}

test "smap 5.13: maps name [rbp-24], identical maps are stored once, lookup by pc finds each" (sys: &System) {
    a := sys.arena
    empty := List[helios_ir.MachMapSlot].New(a)
    var b := try SmapBuild.New(a)
    spill := layout.FrameWordBytes
    // Added out of pc order, as a test may; two pairs of identical maps, one listing its slots in another order and
    // one naming the closure slot itself.
    try b.Add(a, 0x40, [IselTSlot(-4, false), IselTSlot(-5, true)][..])
    try b.Add(a, 0x10, empty.Items())
    try b.Add(a, 0x30, [IselTSlot(-5, true), IselTSlot(-4, false)][..])
    try b.Add(a, 0x20, [IselTSlot(helios_ir.SlotClosure, false)][..])
    try b.Add(a, 0x50, [IselTSlot(-4, false)][..])
    Assert(b.Count() == 5)
    Assert(b.MapCount() == 3)
    words := try b.Finish(a)
    t := stack.StackMaps.Of(words)
    Assert(t.Count() == 5)
    closure := i64(layout.HeliosClosure)
    Assert(IselTHas(&t, 0x10, [closure][..], [true][..]))
    Assert(IselTHas(&t, 0x20, [closure][..], [true][..]))
    Assert(IselTHas(&t, 0x30, [closure, -4 * i64(spill), -5 * i64(spill)][..], [true, true, false][..]))
    Assert(IselTHas(&t, 0x40, [closure, -4 * i64(spill), -5 * i64(spill)][..], [true, true, false][..]))
    Assert(IselTHas(&t, 0x50, [closure, -4 * i64(spill)][..], [true, true][..]))
    // Shared maps are one stored map: the two pcs' map indexes are equal.
    Assert(words[1 + 5 + 0] == words[1 + 5 + 1])
    Assert(words[1 + 5 + 2] == words[1 + 5 + 3])
    // The pcs are ascending, and a pc with no safepoint has no map.
    for i in 1..5 {
        Assert(words[i] < words[i + 1])
    }
    Assert(t.Lookup(0x11).IsNone())
    Assert(t.Lookup(0).IsNone())
    Assert(t.Lookup(0x60).IsNone())
}

test "smap 5.13: many distinct maps grow the set; a repeated pc fails, never panics" (sys: &System) {
    a := sys.arena
    var b := try SmapBuild.New(a)
    for i in 0..100 {
        // Map i names the slots -4 .. -4 - (i % 40): 40 distinct maps over 100 safepoints.
        var slots := List[helios_ir.MachMapSlot].New(a)
        for k in 0..(i % 40) {
            try slots.Push(IselTSlot(Trunc[i32](-4 - k), (k & 1) == 0))
        }
        try b.Add(a, Trunc[u32](1000 - i * 8), slots.Items())
    }
    Assert(b.MapCount() == 40)
    words := try b.Finish(a)
    t := stack.StackMaps.Of(words)
    Assert(t.Count() == 100)
    m := t.Lookup(Trunc[u32](1000 - 45 * 8))
    Assert(m.IsSome())
    if x := m {
        Assert(x.Len() == 1 + 5)
    }
    empty := List[helios_ir.MachMapSlot].New(a)
    var d := try SmapBuild.New(a)
    try d.Add(a, 8, empty.Items())
    try d.Add(a, 8, [IselTSlot(-4, false)][..])
    var failed := false
    _ = d.Finish(a) else { failed = true }
    Assert(failed)
    var conflict := try SmapBuild.New(a)
    failed = false
    _ = conflict.Add(a, 8, [IselTSlot(-4, false), IselTSlot(-4, true)][..]) else { failed = true }
    Assert(failed && conflict.Count() == 0)
}
