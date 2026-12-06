// Why: After piece assignment, linear scan must pack spill slots, materialize boundary/edge moves, and emit the final MachAlloc.
// What: LsraSlots, LsraPointMove, LsraOut, and Lsra methods SlotsUnit, SlotEvents, Home, LocOf, LocAt, RangesUnit, MovesUnit, SortMoves, OperandsUnit, MapsUnit, EdgesUnit, and EdgeMove.
// How: Assigns reusable spill slots by a second linear scan, emits slot-invariant stores right after defs, translates piece boundaries and phi/live-in edge mismatches into sequenced moves via PmoveResolver, and records safepoint stack maps.

import helios_ir
import layout

// ---- Step 5: spill slots ----

// The slot of each vreg that needs one, and the second scan's state.
view struct LsraSlots {
    // Per vreg: its slot's offset from `rbp` in 8-byte units, or 0 for none.
    slot: List[i32]
    // The scan's events, by point: `vreg << 1`, plus one for the start of its lifetime (a release sorts first).
    events: List[u32]
    built: bool
    free: List[i32]
    count: u32
}

// Empty lists in `a`.
LsraSlots.New(a: &Arena): LsraSlots from a {
    return LsraSlots(slot: List[i32].New(a), events: List[u32].New(a), built: false, free: List[i32].New(a), count: 0)
}

// Sizes the per-vreg list for `f`.
LsraSlots.Size(mut self, f: &helios_ir.MachFunc): layout.CompileError!void {
    self.slot.Resize(f.VregCount(), 0) else { fail LsraOom() }
}

// True when vreg `v` is in its slot somewhere (a constant's "slot" is its constant, which needs none).
Lsra.NeedsSlot(&self, v: u32): bool {
    if self.ps.konst_home[int(v)] {
        return false
    }
    for p in self.ps.Of(v) {
        if p.kind == LsraKind.Slot || p.spilled {
            return true
        }
    }
    return false
}

// One unit of step 5: first the events (each needing vreg's lifetime, its first point to its last, by a counting
// sort over points), then one event per unit: a lifetime's end frees its slot, a start takes a free slot or a new one
// (5.12 step 5: a slot is reused when lifetimes do not overlap).
Lsra.SlotsUnit(mut self): layout.CompileError!void {
    if !self.slots.built {
        try self.SlotEvents()
        return
    }
    if self.cursor >= self.slots.events.Len() {
        self.build = try helios_ir.MachAllocBuild.New(self.a, &self.f)
        self.Next(LsraPhase.Ranges)
        return
    }
    ev := self.slots.events[self.cursor]
    self.cursor += 1
    v := int(ev >> 1)
    if (ev & 1) == 0 {
        self.slots.free.Push(self.slots.slot[v]) else { fail LsraOom() }
        return
    }
    if s := self.slots.free.Pop() {
        self.slots.slot[v] = s
        return
    }
    self.slots.slot[v] = helios_ir.SlotFirstSpill - Cast[i32](self.slots.count)
    self.slots.count += 1
}

// The slot events, sorted.
// OCT: one unit of O(vregs + points) work.
Lsra.SlotEvents(mut self): layout.CompileError!void {
    nv := self.f.VregCount()
    nkeys := (self.f.InstCount() * 2 + 2) * 2
    var count := self.a.Slice[u32](nkeys + 1) else { fail LsraOom() }
    var n := 0
    for vi in 0..nv {
        v := Trunc[u32](vi)
        if !self.NeedsSlot(v) {
            continue
        }
        pcs := self.ps.Of(v)
        count[int(pcs[0].from) * 2 + 2] += 1
        count[int(pcs[pcs.Len() - 1].to) * 2 + 1] += 1
        n += 2
    }
    for i in 0..nkeys {
        count[i + 1] += count[i]
    }
    self.slots.events.Resize(n, 0) else { fail LsraOom() }
    for vi in 0..nv {
        v := Trunc[u32](vi)
        if !self.NeedsSlot(v) {
            continue
        }
        pcs := self.ps.Of(v)
        start := int(pcs[0].from) * 2 + 1
        end := int(pcs[pcs.Len() - 1].to) * 2
        self.slots.events[int(count[start])] = (v << 1) | 1
        count[start] += 1
        self.slots.events[int(count[end])] = v << 1
        count[end] += 1
    }
    self.slots.built = true
}

// ---- Step 6: the allocation result ----

// One move at a point, before sequencing.
struct LsraPointMove {
    point: u32
    m: helios_ir.MachMove
}

// Step 6's lists.
view struct LsraOut {
    moves: List[LsraPointMove]
    // The moves by point (indices into `moves`), and whether they are sorted yet.
    sorted: List[u32]
    is_sorted: bool
    run: List[helios_ir.MachMove]
    seq: List[helios_ir.MachMove]
    resolver: PmoveResolver
    map_slots: List[helios_ir.MachMapSlot]
}

// Empty lists in `a`.
LsraOut.New(a: &Arena): LsraOut from a {
    return LsraOut(
        moves: List[LsraPointMove].New(a),
        sorted: List[u32].New(a),
        is_sorted: false,
        run: List[helios_ir.MachMove].New(a),
        seq: List[helios_ir.MachMove].New(a),
        resolver: PmoveResolver.New(a),
        map_slots: List[helios_ir.MachMapSlot].New(a),
    )
}

// Where vreg `v` lives when it is not in a register: its constant, its slot, or nowhere.
Lsra.Home(&self, v: u32): helios_ir.Location {
    if self.ps.konst_home[int(v)] {
        return helios_ir.Location.OfConst(self.f.VregAt(v).konst)
    }
    s := self.slots.slot[int(v)]
    return if s == 0 { helios_ir.Location.None() } else { helios_ir.Location.InSlot(s) }
}

// The location of piece `p`.
Lsra.LocOf(&self, p: &LsraPiece): helios_ir.Location {
    if p.kind == LsraKind.Slot || p.spilled {
        return self.Home(p.vreg)
    }
    return p.loc
}

// Where vreg `v` is at point `pt`, or none.
Lsra.LocAt(&self, v: u32, pt: u32): helios_ir.Location {
    k := self.ps.At(v, pt)
    return if k < 0 { helios_ir.Location.None() } else { self.LocOf(&self.ps.pieces[k]) }
}

// Queues a move of `v`'s value (representation `rep`) from `src` to `dst` at point `pt`.
LsraOut.Queue(mut self, pt: u32, src: helios_ir.Location, dst: helios_ir.Location, rep: helios_ir.Rep): layout.CompileError!void {
    self.moves.Push(LsraPointMove(point: pt, m: helios_ir.MachMove(src: src, dst: dst, rep: rep))) else { fail LsraOom() }
}

// One unit: vreg `cursor`'s ranges (adjacent runs at one location merged), the moves at its piece boundaries inside
// blocks, and its store after its def when it needs its slot.
Lsra.RangesUnit(mut self): layout.CompileError!void {
    nv := self.f.VregCount()
    if self.cursor >= nv {
        self.Next(LsraPhase.Moves)
        return
    }
    v := Trunc[u32](self.cursor)
    self.cursor += 1
    pcs := self.ps.Of(v)
    if pcs.Len() == 0 {
        return
    }
    rep := self.f.VregAt(v).rep
    home := self.Home(v)
    var run := LsraSpan(from: 0, to: 0)
    var run_loc := helios_ir.Location.None()
    for k, p in pcs {
        loc := self.LocOf(&p)
        for s in self.ps.spans.Items()[int(p.ranges_at)..int(p.ranges_at + p.nranges)] {
            if run.to == s.from && run_loc.Same(loc) {
                run.to = s.to
                continue
            }
            if run.to > run.from {
                try self.build.AddRange(v, run.from, run.to, run_loc)
            }
            run = s
            run_loc = loc
        }
        if k == 0 {
            continue
        }
        prev := pcs[k - 1]
        ploc := self.LocOf(&prev)
        if prev.to != p.from || self.IsBlockStart(p.from) || loc.Same(ploc) || loc.Same(home) {
            continue
        }
        if (p.from & 1) != 0 {
            // INVARIANT LSRA1: a boundary into a register falls on an even point (lsra_piece.mk's file comment).
            fail LsraBad()
        }
        try self.out.Queue(p.from, ploc, loc, rep)
    }
    if run.to > run.from {
        try self.build.AddRange(v, run.from, run.to, run_loc)
    }
    // The slot invariant's store: after the def, or at a parameter's block entry unless the edges fill the slot.
    first := pcs[0]
    floc := self.LocOf(&first)
    if home.kind == helios_ir.LocKind.Slot && !floc.Same(home) {
        try self.out.Queue(first.from, floc, home, rep)
    }
}

// One unit: first the queued moves sorted by point, then one point's moves per unit, sequenced as one parallel move.
Lsra.MovesUnit(mut self): layout.CompileError!void {
    if !self.out.is_sorted {
        try self.SortMoves()
        return
    }
    n := self.out.sorted.Len()
    if self.cursor >= n {
        self.Next(LsraPhase.Operands)
        return
    }
    pt := self.out.moves[int(self.out.sorted[self.cursor])].point
    self.out.run.Clear()
    for self.cursor < n && self.out.moves[int(self.out.sorted[self.cursor])].point == pt {
        self.out.run.Push(self.out.moves[int(self.out.sorted[self.cursor])].m) else { fail LsraOom() }
        self.cursor += 1
    }
    self.out.seq.Clear()
    try self.out.resolver.Resolve(self.out.run.Items(), mut self.out.seq)
    for m in self.out.seq.Items() {
        try self.build.AddMove(pt, m)
    }
}

// The queued moves by point (a counting sort).
// OCT: one unit of O(moves + points) work.
Lsra.SortMoves(mut self): layout.CompileError!void {
    npoints := self.f.InstCount() * 2 + 2
    var count := self.a.Slice[u32](npoints + 1) else { fail LsraOom() }
    for m in self.out.moves.Items() {
        count[int(m.point) + 1] += 1
    }
    for i in 0..npoints {
        count[i + 1] += count[i]
    }
    self.out.sorted.Resize(self.out.moves.Len(), 0) else { fail LsraOom() }
    for k, m in self.out.moves.Items() {
        self.out.sorted[int(count[int(m.point)])] = Trunc[u32](k)
        count[int(m.point)] += 1
    }
    self.out.is_sorted = true
}

// One unit: instruction `cursor`'s operand locations (an early operand's at `2i`, a late one's at `2i + 1`).
Lsra.OperandsUnit(mut self): layout.CompileError!void {
    if self.cursor >= self.f.InstCount() {
        self.Next(LsraPhase.Maps)
        return
    }
    i := Trunc[u32](self.cursor)
    self.cursor += 1
    for k, o in self.f.Operands(i) {
        pt := if o.pos == helios_ir.OperandPos.Early { i * 2 } else { i * 2 + 1 }
        loc := self.LocAt(o.vreg, pt)
        if loc.IsNone() {
            fail LsraBad()
        }
        try self.build.SetOperandLoc(&self.f, i, k, loc)
    }
}

// One unit: one safepoint's stack map, the slot of every reference live across it (5.13; J26). A reference there is
// always in its slot (a barrier) or a constant (no entry); the fixed slots of 5.13 (`[rbp-24]`) are the selector's.
Lsra.MapsUnit(mut self): layout.CompileError!void {
    if self.cursor >= self.iv.maps.Len() {
        self.Next(LsraPhase.Edges)
        return
    }
    m := self.iv.maps[self.cursor]
    self.cursor += 1
    self.out.map_slots.Clear()
    for v in self.iv.map_vregs.Items()[int(m.at)..int(m.at + m.n)] {
        loc := self.LocAt(v, m.inst * 2 + 1)
        if loc.kind == helios_ir.LocKind.Const {
            continue
        }
        if loc.kind != helios_ir.LocKind.Slot {
            fail LsraBad()
        }
        slot := helios_ir.MachMapSlot(slot: loc.at, index: self.f.VregAt(v).rep == helios_ir.Rep.Index32)
        self.out.map_slots.Push(slot) else { fail LsraOom() }
    }
    try self.build.AddStackMap(m.inst, self.out.map_slots.Items())
}

// One unit: edge `cursor`'s moves (5.12 step 6), one parallel move: each argument to its parameter's entry location,
// and each value live into the target from where it is at the source's end to where it is at the target's start
// (unless that is its slot or constant, which holds it already). The last unit finishes the result.
Lsra.EdgesUnit(mut self): layout.CompileError!void {
    if self.cursor >= self.f.EdgeCount() {
        self.build.SetFrameSlots(self.slots.count)
        self.alloc = try self.build.Finish(self.a)
        self.Next(LsraPhase.Done)
        return
    }
    e := Trunc[u32](self.cursor)
    self.cursor += 1
    ed := *self.f.EdgeAt(e)
    from := *self.f.BlockAt(ed.from)
    to := *self.f.BlockAt(ed.to)
    pend := (from.insts_at + from.ninsts) * 2 - 1
    bf := to.insts_at * 2
    self.out.run.Clear()
    args := self.f.EdgeArgs(e)
    for k, p in self.f.Params(ed.to) {
        rep := self.f.VregAt(p).rep
        if self.f.VregAt(args[k]).rep != rep {
            fail LsraBad()
        }
        try self.out.EdgeMove(self.LocAt(args[k], pend), self.LocAt(p, bf), rep)
    }
    for v in self.live.LiveIn(ed.to) {
        dst := self.LocAt(v, bf)
        if dst.Same(self.Home(v)) {
            continue
        }
        try self.out.EdgeMove(self.LocAt(v, pend), dst, self.f.VregAt(v).rep)
    }
    self.out.seq.Clear()
    try self.out.resolver.Resolve(self.out.run.Items(), mut self.out.seq)
    for m in self.out.seq.Items() {
        try self.build.AddEdgeMove(e, m)
    }
}

// Adds a move from `src` to `dst` to the edge's run, unless they are one place.
LsraOut.EdgeMove(mut self, src: helios_ir.Location, dst: helios_ir.Location, rep: helios_ir.Rep): layout.CompileError!void {
    if src.IsNone() || dst.IsNone() {
        fail LsraBad()
    }
    if src.Same(dst) {
        return
    }
    self.run.Push(helios_ir.MachMove(src: src, dst: dst, rep: rep)) else { fail LsraOom() }
}
