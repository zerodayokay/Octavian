// Why: SSA linear scan needs per-vreg live ranges with holes, ordered use/def events, and per-safepoint live reference sets in linear time.
// What: LsraUseLink, LsraLive, LsraEv, LsraNeed, LsraEvent, LsraNoReg, LsraRegOf, LsraRange, LsraMap, LsraIntervals, and Lsra.UsesUnit / LiveUnit / LiveSortUnit / IntervalsUnit.
// How: Computes SSA live-in sets per variable via predecessor walks, transposes them into sorted per-block lists via counting sort, and sweeps each block backward to build increasing ranges, merged events, and sparse safepoint reference maps.

import helios_ir
import layout

// ---- Liveness ----

// One non-local use of a vreg: the block using it, in the vreg's list through `next`.
struct LsraUseLink {
    block: u32
    next: u32
}

// The live-in sets and what computing them needs.
view struct LsraLive {
    // The block defining each vreg (a parameter's block), or `LsraNone`.
    def_block: List[u32]
    // Each vreg's non-local uses: the head of its list in `links`.
    use_head: List[u32]
    links: List[LsraUseLink]
    // Per block, the vreg (plus one) whose walk reached it last; the transpose's fill cursor afterwards.
    stamp: List[u32]
    stack: List[u32]
    // Each vreg's live-in blocks, vreg by vreg: `in_blocks[in_from[v]..in_from[v + 1]]`.
    in_blocks: List[u32]
    in_from: List[u32]
    // Each block's live-in vregs, increasing: `in_vregs[in_at[b]..in_at[b + 1]]`.
    in_vregs: List[u32]
    in_at: List[u32]
}

// Empty sets in `a`.
LsraLive.New(a: &Arena): LsraLive from a {
    return LsraLive(
        def_block: List[u32].New(a),
        use_head: List[u32].New(a),
        links: List[LsraUseLink].New(a),
        stamp: List[u32].New(a),
        stack: List[u32].New(a),
        in_blocks: List[u32].New(a),
        in_from: List[u32].New(a),
        in_vregs: List[u32].New(a),
        in_at: List[u32].New(a),
    )
}

// Sizes the per-block and per-vreg lists for `f`.
LsraLive.Size(mut self, f: &helios_ir.MachFunc): layout.CompileError!void {
    self.def_block.Resize(f.VregCount(), LsraNone) else { fail LsraOom() }
    self.use_head.Resize(f.VregCount(), LsraNone) else { fail LsraOom() }
    self.stamp.Resize(f.BlockCount(), 0) else { fail LsraOom() }
    self.in_from.Push(0) else { fail LsraOom() }
}

// The vregs live into block `b`, increasing.
LsraLive.LiveIn(&self, b: u32): []u32 from self {
    return self.in_vregs.Items()[int(self.in_at[int(b)])..int(self.in_at[int(b) + 1])]
}

// Records a use of `v` in block `b` outside its definition's block (so far: a later def there is no valid one).
LsraLive.NonLocal(mut self, v: u32, b: u32): layout.CompileError!void {
    if self.def_block[int(v)] == b {
        return
    }
    at := Trunc[u32](self.links.Len())
    self.links.Push(LsraUseLink(block: b, next: self.use_head[int(v)])) else { fail LsraOom() }
    self.use_head[int(v)] = at
}

// One unit: block `cursor`'s definitions (parameters, then each instruction's defs after its uses) and its
// non-local uses, an operand or edge argument whose vreg the block has not defined before it. The block order puts a
// definition before every block it dominates (lsra_order.mk), so a use is local exactly when its def came first in
// its own block.
Lsra.UsesUnit(mut self): layout.CompileError!void {
    if self.cursor >= self.f.BlockCount() {
        self.Next(LsraPhase.Live)
        return
    }
    b := Trunc[u32](self.cursor)
    self.cursor += 1
    for p in self.f.Params(b) {
        self.live.def_block[int(p)] = b
    }
    blk := *self.f.BlockAt(b)
    for ii in 0..int(blk.ninsts) {
        i := blk.insts_at + Trunc[u32](ii)
        for o in self.f.Operands(i) {
            if o.kind != helios_ir.OperandKind.Def {
                try self.live.NonLocal(o.vreg, b)
            }
        }
        for o in self.f.Operands(i) {
            if o.kind != helios_ir.OperandKind.Use {
                self.live.def_block[int(o.vreg)] = b
            }
        }
    }
    for k in 0..int(blk.nsuccs) {
        e := blk.succs_at + Trunc[u32](k)
        for v in self.f.EdgeArgs(e) {
            try self.live.NonLocal(v, b)
        }
        self.scan.HintEdge(&self.f, e)
    }
}

// One unit: vreg `cursor`'s live-in blocks.
// OCT: computes SSA live-in sets via a per-value walk (the fixed point of backward dataflow) in time and memory
// linear in the live-in sizes rather than blocks x vregs.
Lsra.LiveUnit(mut self): layout.CompileError!void {
    if self.cursor >= self.f.VregCount() {
        self.Next(LsraPhase.LiveSort)
        return
    }
    v := Trunc[u32](self.cursor)
    self.cursor += 1
    try self.live.Reach(&self.f, v)
    self.live.in_from.Push(Trunc[u32](self.live.in_blocks.Len())) else { fail LsraOom() }
}

// Marks `v` live into every block from which a path reaches one of its non-local uses without passing its
// definition's own block (a use before the def) or a path reaching the entry is a use no definition reaches.
// definition's own block (a use before the def) or a path reaching the entry is a use no definition reaches.
LsraLive.Reach(mut self, f: &helios_ir.MachFunc, v: u32): layout.CompileError!void {
    d := self.def_block[int(v)]
    mark := v + 1
    var u := self.use_head[int(v)]
    for u != LsraNone {
        link := self.links[int(u)]
        u = link.next
        if link.block == d {
            fail LsraBad()
        }
        try self.Mark(link.block, mark)
        for self.stack.Len() > 0 {
            x := self.stack[self.stack.Len() - 1]
            _ = self.stack.Pop()
            for e in f.Preds(x) {
                p := f.EdgeAt(e).from
                if p != d {
                    try self.Mark(p, mark)
                }
            }
        }
    }
}

// Marks the vreg stamped `mark` live into block `b`, once; the entry has no live-in value.
LsraLive.Mark(mut self, b: u32, mark: u32): layout.CompileError!void {
    if self.stamp[int(b)] == mark {
        return
    }
    if b == 0 {
        fail LsraBad()
    }
    self.stamp[int(b)] = mark
    self.in_blocks.Push(b) else { fail LsraOom() }
    self.stack.Push(b) else { fail LsraOom() }
}

// One unit: the live-in sets turned from per vreg to per block by a counting sort, so each block's list is
// increasing.
// OCT: one unit of O(blocks + vregs + live-in entries) work.
Lsra.LiveSortUnit(mut self): layout.CompileError!void {
    try self.live.Transpose(self.f.BlockCount(), self.f.VregCount())
    self.Next(LsraPhase.Facts)
}

// Turns the per-vreg live-in blocks of `nv` vregs into per-block lists over `nb` blocks.
LsraLive.Transpose(mut self, nb: int, nv: int): layout.CompileError!void {
    self.in_at.Resize(nb + 1, 0) else { fail LsraOom() }
    for b in self.in_blocks.Items() {
        self.in_at[int(b) + 1] += 1
    }
    for b in 0..nb {
        self.in_at[b + 1] += self.in_at[b]
        self.stamp[b] = self.in_at[b]
    }
    self.in_vregs.Resize(self.in_blocks.Len(), 0) else { fail LsraOom() }
    for vi in 0..nv {
        for k in int(self.in_from[vi])..int(self.in_from[vi + 1]) {
            b := int(self.in_blocks[k])
            self.in_vregs[int(self.stamp[b])] = Trunc[u32](vi)
            self.stamp[b] += 1
        }
    }
}

// ---- Intervals and events ----

// What an event is.
enum LsraEv: u8 {
    // The vreg's def by an instruction (at its late point).
    Def
    // The vreg's def as a block parameter (at the block's first point).
    Param
    // A use (the constraints of every operand reading the vreg at that point, merged).
    Use
}

// Where a use or def needs its value.
enum LsraNeed: u8 {
    // Anywhere (a def: any register).
    Any
    // Exactly the register `LsraEvent.reg` names.
    Fixed
    // In a spill slot.
    Stack
    // In a register prepared before the instruction and held through its late point.
    LateReg
    LateFixed
}

// One event of a vreg (see the file comment): 12 bytes, in a per-vreg list through `next`.
struct LsraEvent {
    point: u32
    next: u32
    // A fixed def's or use's register (its register-set bit), or `LsraNoReg`.
    reg: u8
    kind: LsraEv
    need: LsraNeed
    // A use that only names the value in a frame state.
    state: bool
}

// No fixed register.
const LsraNoReg: u8 = 0xFF

// The register-set bit of fixed location `loc` (a register), or `LsraNoReg` for none.
LsraRegOf(loc: helios_ir.Location): u8 {
    return if loc.IsNone() { LsraNoReg } else { Trunc[u8](LsraBit(loc)) }
}

// One live range `[from, to)` of a vreg, in its list through `next`.
struct LsraRange {
    from: u32
    to: u32
    next: u32
}

// The stack-map candidates of one safepoint: `map_vregs[at..at + n]`.
struct LsraMap {
    inst: u32
    at: u32
    n: u32
}

// The walk's output and state.
view struct LsraIntervals {
    ranges: List[LsraRange]
    range_head: List[u32]
    // The end of the vreg's last range (its first one opened: the walk goes backward).
    range_end: List[u32]
    // The block (plus one) whose range of the vreg is `blk_range`, so the walk finds it in O(1).
    blk_stamp: List[u32]
    blk_range: List[u32]
    events: List[LsraEvent]
    event_head: List[u32]
    // The point (plus one) of the vreg's latest use event, so one point gets one merged event.
    use_stamp: List[u32]
    use_event: List[u32]
    // The vreg has a `Stack` use (a constant then needs a real slot).
    has_stack: List[bool]
    maps: List[LsraMap]
    map_vregs: List[u32]
    // The walk's live set: a bitset over vregs, its size, and the live references and `Addr` values as a sparse set
    // (`refs`, each one's index in it in `ref_pos`).
    cur: List[u64]
    nlive: int
    refs: List[u32]
    ref_pos: List[u32]
    // Per instruction, the index of its first frame-state operand (mach_func.mk: an exit's values come last).
    state_at: List[u16]
}

// Empty lists in `a`.
LsraIntervals.New(a: &Arena): LsraIntervals from a {
    return LsraIntervals(
        ranges: List[LsraRange].New(a),
        range_head: List[u32].New(a),
        range_end: List[u32].New(a),
        blk_stamp: List[u32].New(a),
        blk_range: List[u32].New(a),
        events: List[LsraEvent].New(a),
        event_head: List[u32].New(a),
        use_stamp: List[u32].New(a),
        use_event: List[u32].New(a),
        has_stack: List[bool].New(a),
        maps: List[LsraMap].New(a),
        map_vregs: List[u32].New(a),
        cur: List[u64].New(a),
        nlive: 0,
        refs: List[u32].New(a),
        ref_pos: List[u32].New(a),
        state_at: List[u16].New(a),
    )
}

// Sizes the per-vreg lists for `f`.
LsraIntervals.Size(mut self, f: &helios_ir.MachFunc): layout.CompileError!void {
    nv := f.VregCount()
    self.range_head.Resize(nv, LsraNone) else { fail LsraOom() }
    self.range_end.Resize(nv, 0) else { fail LsraOom() }
    self.blk_stamp.Resize(nv, 0) else { fail LsraOom() }
    self.blk_range.Resize(nv, 0) else { fail LsraOom() }
    self.event_head.Resize(nv, LsraNone) else { fail LsraOom() }
    self.use_stamp.Resize(nv, 0) else { fail LsraOom() }
    self.use_event.Resize(nv, 0) else { fail LsraOom() }
    self.has_stack.Resize(nv, false) else { fail LsraOom() }
    self.ref_pos.Resize(nv, 0) else { fail LsraOom() }
    self.cur.Resize((nv + 63) / 64, 0) else { fail LsraOom() }
}

// True for a value the walk's sparse set tracks: a reference (a stack map's candidate) or an `Addr` (which no
// safepoint may see live, J26).
LsraTracked(rep: helios_ir.Rep): bool {
    return rep.IsReference() || rep == helios_ir.Rep.Addr
}

// A fixed location must belong to the value's allocatable class, including for dead operands.
Lsra.ValidFixed(&self, o: helios_ir.MachOperand): bool {
    return o.loc.IsReg() && LsraClassRegs(self.f.VregAt(o.vreg).class).Covers(o.loc.Regs())
}

// Prepends range `[from, to)` to `v`'s list as its range in the block stamped `stamp`.
LsraIntervals.Open(mut self, v: u32, from: u32, to: u32, stamp: u32): layout.CompileError!void {
    at := Trunc[u32](self.ranges.Len())
    if self.range_head[int(v)] == LsraNone {
        self.range_end[int(v)] = to
    }
    self.ranges.Push(LsraRange(from: from, to: to, next: self.range_head[int(v)])) else { fail LsraOom() }
    self.range_head[int(v)] = at
    self.blk_stamp[int(v)] = stamp
    self.blk_range[int(v)] = at
}

// True when `v` is in the walk's live set.
LsraIntervals.IsLive(&self, v: u32): bool {
    return (self.cur[int(v >> 6)] & (u64(1) << u64(v & 63))) != 0
}

// Adds `v` (not live) to the walk's live set.
LsraIntervals.SetLive(mut self, v: u32, track: bool): layout.CompileError!void {
    self.cur[int(v >> 6)] |= u64(1) << u64(v & 63)
    self.nlive += 1
    if track {
        self.ref_pos[int(v)] = Trunc[u32](self.refs.Len())
        self.refs.Push(v) else { fail LsraOom() }
    }
}

// Removes `v` from the walk's live set, if it is there.
LsraIntervals.ClearLive(mut self, v: u32, track: bool) {
    if !self.IsLive(v) {
        return
    }
    self.cur[int(v >> 6)] &= ~(u64(1) << u64(v & 63))
    self.nlive -= 1
    if track {
        k := int(self.ref_pos[int(v)])
        last := self.refs[self.refs.Len() - 1]
        self.refs[k] = last
        self.ref_pos[int(last)] = Trunc[u32](k)
        _ = self.refs.Pop()
    }
}

// `v` is live out of the block `[bf, bt)` stamped `stamp`: its range there reaches the block's end, merged with its
// range in the next block when it starts at this block's end.
LsraIntervals.LiveOut(mut self, v: u32, bf: u32, bt: u32, stamp: u32, track: bool): layout.CompileError!void {
    if self.IsLive(v) {
        return
    }
    h := self.range_head[int(v)]
    if h != LsraNone && self.ranges[int(h)].from == bt {
        self.ranges[int(h)].from = bf
        self.blk_stamp[int(v)] = stamp
        self.blk_range[int(v)] = h
    } else {
        try self.Open(v, bf, bt, stamp)
    }
    try self.SetLive(v, track)
}

// A use of `v` at `point` in the block starting at `bf`: when `v` is not live after it, its range here is
// `[bf, point + 1)` and it becomes live.
LsraIntervals.Touch(mut self, v: u32, bf: u32, point: u32, stamp: u32, track: bool): layout.CompileError!void {
    if self.IsLive(v) {
        return
    }
    try self.Open(v, bf, point + 1, stamp)
    try self.SetLive(v, track)
}

// Prepends event `ev` to `v`'s list.
LsraIntervals.Push(mut self, v: u32, ev: LsraEvent): layout.CompileError!void {
    at := Trunc[u32](self.events.Len())
    var e := ev
    e.next = self.event_head[int(v)]
    self.events.Push(e) else { fail LsraOom() }
    self.event_head[int(v)] = at
}

// The def of `v` at `point` (`kind` Def or Param; `loc` its fixed register or none): its range in this block starts
// there (a dead def gets `[point, point + 1)`), and it is not live before.
LsraIntervals.DefAt(mut self, v: u32, point: u32, stamp: u32, kind: LsraEv, loc: helios_ir.Location, track: bool): layout.CompileError!void {
    if self.blk_stamp[int(v)] == stamp {
        self.ranges[int(self.blk_range[int(v)])].from = point
    } else {
        try self.Open(v, point, point + 1, stamp)
    }
    need := if loc.IsNone() { LsraNeed.Any } else { LsraNeed.Fixed }
    try self.Push(v, LsraEvent(point: point, next: LsraNone, reg: LsraRegOf(loc), kind: kind, need: need, state: false))
    self.ClearLive(v, track)
}

// A use of `v` at `point` needing `need` (`loc` for `Fixed`; `state` for a frame-state mention): merged into the
// event of an earlier operand reading `v` at the same point. Two different fixed places, or a fixed place and a slot,
// are no location one vreg can be in at once.
LsraIntervals.UseAt(mut self, v: u32, point: u32, need: LsraNeed, loc: helios_ir.Location, state: bool): layout.CompileError!void {
    if need == LsraNeed.Stack {
        self.has_stack[int(v)] = true
    }
    reg := LsraRegOf(loc)
    if self.use_stamp[int(v)] != point + 1 {
        self.use_stamp[int(v)] = point + 1
        self.use_event[int(v)] = Trunc[u32](self.events.Len())
        try self.Push(v, LsraEvent(point: point, next: LsraNone, reg: reg, kind: LsraEv.Use, need: need, state: state))
        return
    }
    if state {
        return
    }
    k := int(self.use_event[int(v)])
    var e := self.events[k]
    if !e.state && (need == LsraNeed.Any || (need == e.need && reg == e.reg)) {
        return
    }
    if !e.state && e.need != LsraNeed.Any {
        // OCT: Unsupported: the lifted form would need a copy (a fast-path call passing one value twice).
        fail LsraUnsupported()
    }
    e.state = false
    e.need = need
    e.reg = reg
    self.events[k] = e
}

// The registers of class `c` the allocator hands out.
LsraClassRegs(c: helios_ir.RegClass): helios_ir.RegSet {
    return match c {
        .General { helios_ir.AllocatableRegs().Gprs() }
        .Xmm { helios_ir.AllocatableRegs().Xmms() }
        .None { helios_ir.RegSet.None() }
    }
}

// One unit of the walk: block `nb - 1 - cursor` (blocks last to first, so every per-vreg list ends up in increasing
// point order). The values live at the block's start must be its live-in set, else a use precedes its def.
Lsra.WalkUnit(mut self): layout.CompileError!void {
    nb := self.f.BlockCount()
    if self.cursor >= nb {
        self.Next(LsraPhase.Pieces)
        return
    }
    b := Trunc[u32](nb - 1 - self.cursor)
    self.cursor += 1
    blk := *self.f.BlockAt(b)
    bf := blk.insts_at * 2
    bt := (blk.insts_at + blk.ninsts) * 2
    stamp := b + 1
    // Every value live into a successor or passed on an edge lives to the block's end.
    for k in 0..int(blk.nsuccs) {
        e := blk.succs_at + Trunc[u32](k)
        for v in self.live.LiveIn(self.f.EdgeAt(e).to) {
            try self.iv.LiveOut(v, bf, bt, stamp, LsraTracked(self.f.VregAt(v).rep))
        }
        for v in self.f.EdgeArgs(e) {
            try self.iv.LiveOut(v, bf, bt, stamp, LsraTracked(self.f.VregAt(v).rep))
        }
    }
    var ii := blk.ninsts
    for ii > 0 {
        ii -= 1
        try self.WalkInst(blk.insts_at + ii, bf, stamp)
    }
    for p in self.f.Params(b) {
        try self.iv.DefAt(p, bf, stamp, LsraEv.Param, helios_ir.Location.None(), LsraTracked(self.f.VregAt(p).rep))
    }
    live_in := self.live.LiveIn(b)
    if self.iv.nlive != live_in.Len() {
        fail LsraBad()
    }
    for v in live_in {
        if !self.iv.IsLive(v) {
            fail LsraBad()
        }
        self.iv.cur[int(v >> 6)] &= ~(u64(1) << u64(v & 63))
    }
    self.iv.nlive = 0
    self.iv.refs.Clear()
}

// Instruction `i` of the block starting at point `bf`, backward: its defs, its late uses, a safepoint's map, its
// early uses. Events go out in decreasing point order, so each vreg's list reads early use, late use.
Lsra.WalkInst(mut self, i: u32, bf: u32, stamp: u32): layout.CompileError!void {
    late := i * 2 + 1
    early := i * 2
    state_at := int(self.iv.state_at[int(i)])
    for o in self.f.Operands(i) {
        if o.kind == helios_ir.OperandKind.Use {
            continue
        }
        fixed_reg := o.constraint == helios_ir.Constraint.Fixed && self.ValidFixed(o)
        if o.kind == helios_ir.OperandKind.UseDef || o.pos == helios_ir.OperandPos.Early || (o.constraint != helios_ir.Constraint.Reg && !fixed_reg) {
            fail LsraUnsupported()
        }
        loc := if o.constraint == helios_ir.Constraint.Fixed { o.loc } else { helios_ir.Location.None() }
        try self.iv.DefAt(o.vreg, late, stamp, LsraEv.Def, loc, LsraTracked(self.f.VregAt(o.vreg).rep))
    }
    for k, o in self.f.Operands(i) {
        if o.kind == helios_ir.OperandKind.Use && o.pos == helios_ir.OperandPos.Late {
            try self.iv.Touch(o.vreg, bf, late, stamp, LsraTracked(self.f.VregAt(o.vreg).rep))
            match o.constraint {
                .Any { try self.iv.UseAt(o.vreg, late, LsraNeed.Any, o.loc, k >= state_at) }
                .Stack { try self.iv.UseAt(o.vreg, late, LsraNeed.Stack, o.loc, false) }
                .Reg | .Fixed {}
                _ { fail LsraUnsupported() }
            }
        }
    }
    if (self.f.InstAt(i).flags & helios_ir.InstSafepoint) != 0 {
        try self.SafepointMap(i)
    }
    for k, o in self.f.Operands(i) {
        if o.kind != helios_ir.OperandKind.Use {
            continue
        }
        if o.pos == helios_ir.OperandPos.Late {
            // The last opportunity for a register move is before the instruction.
            if o.constraint == helios_ir.Constraint.Reg {
                try self.iv.UseAt(o.vreg, early, LsraNeed.LateReg, o.loc, false)
            } else if o.constraint == helios_ir.Constraint.Fixed {
                if !self.ValidFixed(o) {
                    fail LsraUnsupported()
                }
                try self.iv.UseAt(o.vreg, early, LsraNeed.LateFixed, o.loc, false)
            }
            continue
        }
        need := match o.constraint {
            .Any { LsraNeed.Any }
            .Fixed { LsraNeed.Fixed }
            .Stack { LsraNeed.Stack }
            _ { fail LsraUnsupported() }
        }
        if need == LsraNeed.Fixed && !self.ValidFixed(o) {
            fail LsraUnsupported()
        }
        try self.iv.Touch(o.vreg, bf, early, stamp, LsraTracked(self.f.VregAt(o.vreg).rep))
        try self.iv.UseAt(o.vreg, early, need, o.loc, k >= state_at && need == LsraNeed.Any)
    }
}

// Safepoint `i`'s stack-map candidates: the references live across it (live after it and not defined by it, or read
// late by it). An `Addr` live across a safepoint breaks J26's pre-allocation form.
Lsra.SafepointMap(mut self, i: u32): layout.CompileError!void {
    at := Trunc[u32](self.iv.map_vregs.Len())
    for v in self.iv.refs.Items() {
        if self.f.VregAt(v).rep == helios_ir.Rep.Addr {
            fail LsraBad()
        }
        self.iv.map_vregs.Push(v) else { fail LsraOom() }
    }
    n := Trunc[u32](self.iv.map_vregs.Len()) - at
    self.iv.maps.Push(LsraMap(inst: i, at: at, n: n)) else { fail LsraOom() }
}
