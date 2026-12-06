// Why: Converts allocated bundle pieces into per-vreg segments and assigns reused 8-byte stack spill slots.
// What: Internal `BtaSeg` and `BacktrackAlloc` slot-assignment methods (`SlotsStep`, `BuildSegments`, `SegAt`, `SlotLifetimes`, `SortSets`, `AssignSlot`).
// How: Builds sorted segment runs per vreg, computes contiguous slot-lifetime hulls per spill set (starting at the even store point before odd call crossings), and greedily reuses slots in non-overlapping linear-scan order while keeping vectors out of spill slots.

import helios_ir
import layout

// One segment of a vreg: it lives in `loc` over [from, to); `set` is its spill set, `spilled` says `loc` is that
// set's slot (filled in once slots are assigned).
struct BtaSeg {
    from: u32
    to: u32
    vreg: u32
    set: u32
    spilled: bool
    loc: helios_ir.Location
}

// One unit of slot assignment: first the segments and the slot lifetimes, then one spill set per unit, then the
// segments' slot locations.
BacktrackAlloc.SlotsStep(mut self, a: &Arena into self, f: &helios_ir.MachFunc): layout.CompileError!void {
    if self.cursor == 0 {
        try self.BuildSegments(a)
        try self.SlotLifetimes(f)
        try self.SortSets()
        self.cursor = 1
        return
    }
    k := self.cursor - 1
    if k < self.emit.order.Len() {
        s := self.emit.order[k]
        try self.AssignSlot(s)
        self.cursor += 1
        return
    }
    for x in 0..self.emit.segs.Len() {
        if self.emit.segs[x].spilled {
            self.emit.segs[x].loc = helios_ir.Location.InSlot(self.spillsets[int(self.emit.segs[x].set)].slot)
        }
    }
    self.out.SetFrameSlots(Trunc[u32](self.emit.slot_end.Len()))
    self.Next(BtaPhase.Emit)
}

// Every placed bundle's ranges, grouped by vreg in point order.
BacktrackAlloc.BuildSegments(mut self, a: &Arena into self): layout.CompileError!void {
    var list := List[BtaSeg].New(a)
    for bd in self.bundles.Items() {
        if bd.state != BtaState.Assigned && bd.state != BtaState.Spilled {
            if bd.state == BtaState.Queued {
                fail BtaBad()
            }
            continue
        }
        spilled := bd.state == BtaState.Spilled
        loc := if spilled { helios_ir.Location.InSlot(0) } else { BtaRegLoc(bd.reg) }
        for k in 0..bd.n {
            r := self.lrs[int(bd.at + k)]
            list.Push(BtaSeg(from: r.from, to: r.to, vreg: r.vreg, set: bd.spillset, spilled: spilled, loc: loc)) else { fail BtaOom() }
        }
    }
    try self.Spend(list.Len())
    var at := a.Slice[u32](self.nv + 1) else { fail BtaOom() }
    for s in list.Items() {
        at[int(s.vreg) + 1] += 1
    }
    for v in 0..self.nv {
        at[v + 1] += at[v]
    }
    var fill := a.Slice[u32](self.nv) else { fail BtaOom() }
    for v in 0..self.nv {
        fill[v] = at[v]
    }
    var segs := a.Slice[BtaSeg](list.Len()) else { fail BtaOom() }
    for s in list.Items() {
        segs[int(fill[int(s.vreg)])] = s
        fill[int(s.vreg)] += 1
    }
    for v in 0..self.nv {
        lo := int(at[v])
        hi := int(at[v + 1])
        if hi - lo > 1 {
            (mut segs[lo..hi]).Sort(fn(x: &BtaSeg, y: &BtaSeg): bool { return x.from < y.from })
            for x in lo + 1..hi {
                if segs[x - 1].to > segs[x].from {
                    fail BtaBad()
                }
            }
        }
    }
    self.emit.seg_at = at
    self.emit.segs = segs
}

// The segment index of vreg `v` covering point `p`, or -1.
BacktrackAlloc.SegAt(&self, v: u32, p: u32): int {
    var lo := int(self.emit.seg_at[int(v)])
    var hi := int(self.emit.seg_at[int(v) + 1])
    end := hi
    for lo < hi {
        mid := (lo + hi) / 2
        if self.emit.segs[mid].to <= p {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    if lo < end && self.emit.segs[lo].from <= p {
        return lo
    }
    return -1
}

// Widens spill set `set`'s slot lifetime to cover [from, to).
BacktrackAlloc.Widen(mut self, set: u32, from: u32, to: u32) {
    if from < self.spillsets[int(set)].start {
        self.spillsets[int(set)].start = from
    }
    if to > self.spillsets[int(set)].end {
        self.spillsets[int(set)].end = to
    }
}

// The slot lifetimes: every spilled segment (from its store's even point), and every `Stack` operand whose vreg is
// not in its slot there (an overlay copies it into its spill set's slot; a constant gets a spill set for it).
BacktrackAlloc.SlotLifetimes(mut self, f: &helios_ir.MachFunc): layout.CompileError!void {
    for x in 0..self.emit.segs.Len() {
        s := self.emit.segs[x]
        if s.spilled {
            if f.VregAt(s.vreg).rep == helios_ir.Rep.Vec {
                fail BtaUnsupported()
            }
            self.Widen(s.set, s.from & ~u32(1), s.to)
        }
    }
    for x in 0..self.uses.Len() {
        u := self.uses[x]
        if u.req != BtaReq.Stack {
            continue
        }
        if f.VregAt(u.vreg).rep == helios_ir.Rep.Vec {
            fail BtaUnsupported()
        }
        i := u.point >> 1
        sp := BtaFixedSpan(f.Operands(i)[int(u.k)], i)
        set := try self.StackSet(f, u.vreg, u.point)
        if set != BtaNone {
            self.Widen(set, sp.from, sp.to)
        }
    }
}

// The spill set a `Stack` operand of `v` at point `p` overlays into, or BtaNone when `v` is in its slot there.
BacktrackAlloc.StackSet(mut self, f: &helios_ir.MachFunc, v: u32, p: u32): layout.CompileError!u32 {
    if self.IsRemat(v) {
        if self.const_set[int(v)] == BtaNone {
            self.const_set[int(v)] = Trunc[u32](self.spillsets.Len())
            self.spillsets.Push(BtaSpillset(slot: 0, start: BtaNone, end: 0, rep: f.VregAt(v).rep)) else { fail BtaOom() }
        }
        return self.const_set[int(v)]
    }
    x := self.SegAt(v, p)
    if x < 0 {
        fail BtaBad()
    }
    if self.emit.segs[x].spilled {
        return BtaNone
    }
    return self.emit.segs[x].set
}

// The spill sets that need a slot, in the order their lifetimes start.
BacktrackAlloc.SortSets(mut self): layout.CompileError!void {
    self.emit.order.Clear()
    for s in 0..self.spillsets.Len() {
        if self.spillsets[s].start != BtaNone {
            self.emit.order.Push(Trunc[u32](s)) else { fail BtaOom() }
        }
    }
    sets := self.spillsets.Items()
    self.emit.order.Sort(fn(x: &u32, y: &u32): bool {
        sx := sets[int(*x)].start
        sy := sets[int(*y)].start
        return sx < sy || (sx == sy && *x < *y)
    })
}

// Gives spill set `s` the first slot free over its lifetime (a new one when none is).
BacktrackAlloc.AssignSlot(mut self, s: u32): layout.CompileError!void {
    st := self.spillsets[int(s)]
    var k := 0
    for k < self.emit.slot_end.Len() && self.emit.slot_end[k] > st.start {
        k += 1
    }
    try self.Spend(1 + k)
    if k == self.emit.slot_end.Len() {
        self.emit.slot_end.Push(st.end) else { fail BtaOom() }
    } else {
        self.emit.slot_end[k] = st.end
    }
    self.spillsets[int(s)].slot = helios_ir.SlotFirstSpill - Cast[i32](Trunc[u32](k))
}
