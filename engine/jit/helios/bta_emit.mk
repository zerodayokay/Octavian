// Why: Materializes `MachAlloc` ranges, operand locations, sequenced parallel moves, edge moves, stack maps, and exit recipes from allocated segments.
// What: Internal `BtaStage`, `BtaPiece`, `BtaPointMove`, `BtaMapEntry`, `BtaEmit`, and `BacktrackAlloc` emission stage methods.
// How: Processes instructions, vregs, and edges in stepped units: inserts `Fixed`/`Stack`/two-address overlays, resolves parallel move cycles via `MachAllocBuild` scratch registers, records reference stack slots across safepoints, and builds exit recipes.

import helios_ir
import layout

// The emit stages, in order.
enum BtaStage: u8 {
    Overlays
    Ranges
    Operands
    Moves
    Edges
    Maps
    Exits
}

// A place a vreg is in over [from, to): an overlay, or a reported range.
struct BtaPiece {
    from: u32
    to: u32
    vreg: u32
    loc: helios_ir.Location
}

// A move at a point.
struct BtaPointMove {
    point: u32
    m: helios_ir.MachMove
}

// A stack-map entry of the safepoint at index `sp` of the safepoint list.
struct BtaMapEntry {
    sp: u32
    slot: helios_ir.MachMapSlot
}

// The emit phase's state (see the file comment).
view struct BtaEmit {
    stage: BtaStage
    seg_at: mut []u32
    segs: mut []BtaSeg
    order: List[u32]
    slot_end: List[u32]
    ov_list: List[BtaPiece]
    ov_at: mut []u32
    ovs: mut []BtaPiece
    rep_at: mut []u32
    reps: List[BtaPiece]
    entry: mut []helios_ir.Location
    op_locs: mut []helios_ir.Location
    pm_list: List[BtaPointMove]
    set: List[helios_ir.MachMove]
    seq: List[helios_ir.MachMove]
    maps: List[BtaMapEntry]
    node_vreg: mut []u32
    chain: List[helios_ir.FrameStateId]
    recipes: List[helios_ir.Recipe]
    frame_ops: List[u32]
    numbered: List[u32]
    field_recipes: List[helios_ir.Recipe]
    nobjs: u32
    obj_of: mut []u32
}

// The emit state for `f`, in `a`.
BtaEmit.New(a: &Arena, f: &helios_ir.MachFunc): layout.CompileError!BtaEmit from a {
    nv := f.VregCount()
    var entry := a.Slice[helios_ir.Location](nv) else { fail BtaOom() }
    entry.Fill(helios_ir.Location.None())
    var op_locs := a.Slice[helios_ir.Location](f.OperandCount()) else { fail BtaOom() }
    op_locs.Fill(helios_ir.Location.None())
    seg_at := a.Slice[u32](nv + 1) else { fail BtaOom() }
    segs := a.Slice[BtaSeg](0) else { fail BtaOom() }
    ov_at := a.Slice[u32](nv + 1) else { fail BtaOom() }
    ovs := a.Slice[BtaPiece](0) else { fail BtaOom() }
    rep_at := a.Slice[u32](nv + 1) else { fail BtaOom() }
    node_vreg := a.Slice[u32](0) else { fail BtaOom() }
    obj_of := a.Slice[u32](0) else { fail BtaOom() }
    return BtaEmit(
        stage: BtaStage.Overlays,
        seg_at: seg_at,
        segs: segs,
        order: List[u32].New(a),
        slot_end: List[u32].New(a),
        ov_list: List[BtaPiece].New(a),
        ov_at: ov_at,
        ovs: ovs,
        rep_at: rep_at,
        reps: List[BtaPiece].New(a),
        entry: entry,
        op_locs: op_locs,
        pm_list: List[BtaPointMove].New(a),
        set: List[helios_ir.MachMove].New(a),
        seq: List[helios_ir.MachMove].New(a),
        maps: List[BtaMapEntry].New(a),
        node_vreg: node_vreg,
        chain: List[helios_ir.FrameStateId].New(a),
        recipes: List[helios_ir.Recipe].New(a),
        frame_ops: List[u32].New(a),
        numbered: List[u32].New(a),
        field_recipes: List[helios_ir.Recipe].New(a),
        nobjs: 0,
        obj_of: obj_of,
    )
}

// One unit of the emit phase (see the file comment).
BacktrackAlloc.EmitStep(mut self, a: &Arena into self, f: &helios_ir.MachFunc, g: &helios_ir.Graph): layout.CompileError!void {
    c := self.cursor
    self.cursor += 1
    match self.emit.stage {
        .Overlays {
            if c < self.ni {
                try self.OverlayInst(f, Trunc[u32](c))
                return
            }
            try self.GroupOverlays(a)
            self.Stage(BtaStage.Ranges)
        }
        .Ranges {
            if c < self.nv {
                try self.ReportVreg(f, Trunc[u32](c))
                return
            }
            self.emit.rep_at[self.nv] = Trunc[u32](self.emit.reps.Len())
            self.Stage(BtaStage.Operands)
        }
        .Operands {
            if c < self.ni {
                try self.OperandLocs(f, Trunc[u32](c))
                return
            }
            self.Stage(BtaStage.Moves)
        }
        .Moves {
            try self.PointMoves(a)
            self.Stage(BtaStage.Edges)
        }
        .Edges {
            if c < f.EdgeCount() {
                try self.EdgeMoves(f, Trunc[u32](c))
                return
            }
            self.Stage(BtaStage.Maps)
        }
        .Maps {
            try self.StackMaps(a, f)
            self.Stage(BtaStage.Exits)
        }
        .Exits {
            if c < self.ni {
                try self.ExitOf(a, f, g, Trunc[u32](c))
                return
            }
            self.Next(BtaPhase.Done)
        }
    }
}

// Moves to emit stage `s`.
BacktrackAlloc.Stage(mut self, s: BtaStage) {
    self.emit.stage = s
    self.cursor = 0
}

// ---- Places ----

// Where vreg `v`'s home (its bundle piece) is at point `p`: its segment's place, the constant for a rematerialized
// constant outside its pieces, or none.
BacktrackAlloc.Home(&self, f: &helios_ir.MachFunc, v: u32, p: u32): helios_ir.Location {
    x := self.SegAt(v, p)
    if x >= 0 {
        return self.emit.segs[x].loc
    }
    if self.IsRemat(v) {
        return helios_ir.Location.OfConst(f.VregAt(v).konst)
    }
    return helios_ir.Location.None()
}

// The first point of the block holding instruction `i`.
BacktrackAlloc.BlockStart(&self, f: &helios_ir.MachFunc, i: u32): u32 {
    return f.BlockAt(self.inst_block[int(i)]).insts_at * 2
}

// Where vreg `v` is just before the moves at even point `p` run: its home at `p - 1`, or at a block start its entry
// place (the overlay place of a parameter of that block, else its home there).
BacktrackAlloc.Before(&self, f: &helios_ir.MachFunc, v: u32, p: u32): helios_ir.Location {
    if self.IsRemat(v) {
        return helios_ir.Location.OfConst(f.VregAt(v).konst)
    }
    if p == self.BlockStart(f, p >> 1) {
        // A parameter's entry place applies only at its own block start; at any other block start it is elsewhere.
        if !self.emit.entry[int(v)].IsNone() && self.IsParamOf(f, v, self.inst_block[int(p >> 1)]) {
            return self.emit.entry[int(v)]
        }
        return self.Home(f, v, p)
    }
    h := self.Home(f, v, p - 1)
    return if h.IsNone() { self.Home(f, v, p) } else { h }
}

// Records a move at point `p` of a value of vreg `v` from `src` to `dst` (a constant destination needs none).
BacktrackAlloc.MoveAt(mut self, f: &helios_ir.MachFunc, p: u32, v: u32, src: helios_ir.Location, dst: helios_ir.Location): layout.CompileError!void {
    if src.IsNone() || dst.IsNone() {
        fail BtaBad()
    }
    if src.Same(dst) || dst.kind == helios_ir.LocKind.Const {
        return
    }
    m := helios_ir.MachMove(src: src, dst: dst, rep: f.VregAt(v).rep)
    self.emit.pm_list.Push(BtaPointMove(point: p, m: m)) else { fail BtaOom() }
}

// The slot of the spill set an operand of `v` at point `p` overlays into (`Stack`).
BacktrackAlloc.StackSlot(&self, v: u32, p: u32): layout.CompileError!helios_ir.Location {
    var set := self.const_set[int(v)]
    if !self.IsRemat(v) {
        x := self.SegAt(v, p)
        if x < 0 {
            fail BtaBad()
        }
        set = self.emit.segs[x].set
    }
    if set == BtaNone {
        fail BtaBad()
    }
    return helios_ir.Location.InSlot(self.spillsets[int(set)].slot)
}

// ---- Overlays ----

// The overlays of instruction `i`'s operands (see the file comment).
BacktrackAlloc.OverlayInst(mut self, f: &helios_ir.MachFunc, i: u32): layout.CompileError!void {
    ops := f.Operands(i)
    for k, o in ops {
        v := o.vreg
        var place := helios_ir.Location.None()
        if o.constraint == helios_ir.Constraint.Fixed {
            place = o.loc
        } else if o.constraint == helios_ir.Constraint.Reuse && ops[int(o.aux)].constraint == helios_ir.Constraint.Fixed {
            place = ops[int(o.aux)].loc
        } else if o.constraint == helios_ir.Constraint.Stack {
            here := if o.kind == helios_ir.OperandKind.Def && o.pos == helios_ir.OperandPos.Early { i * 2 } else if o.kind == helios_ir.OperandKind.Def { i * 2 + 1 } else { i * 2 }
            if self.Home(f, v, here).kind != helios_ir.LocKind.Slot {
                place = try self.StackSlot(v, here)
            }
        } else if self.op_reuse_in[int(f.InstAt(i).ops_at) + k] {
            place = try self.ReuseRegister(f, i, k)
        }
        if place.IsNone() {
            continue
        }
        if o.kind == helios_ir.OperandKind.UseDef {
            // A use-and-def in a fixed place would leave its new value there, not home: no selector writes one.
            fail BtaUnsupported()
        }
        sp := BtaFixedSpan(o, i)
        if place.kind == helios_ir.LocKind.Slot && self.NeedsRegAt(v, sp.from, sp.to) {
            fail BtaUnsupported()
        }
        if o.kind == helios_ir.OperandKind.Def {
            try self.OverlayDef(f, i, o, place)
        } else if !self.Home(f, v, i * 2).Same(place) {
            try self.OverlayUse(f, i, v, sp.to, place)
        }
    }
}

// The register the early two-address def reading operand `k` of instruction `i` is in at `2i`.
BacktrackAlloc.ReuseRegister(&self, f: &helios_ir.MachFunc, i: u32, k: int): layout.CompileError!helios_ir.Location {
    for o in f.Operands(i) {
        if o.constraint == helios_ir.Constraint.Reuse && int(o.aux) == k {
            r := self.Home(f, o.vreg, i * 2)
            if !r.IsReg() {
                fail BtaBad()
            }
            return r
        }
    }
    fail BtaBad()
}

// An overlay of a use of `v` at instruction `i` in `place` over [2i, to), and its copy at `2i`.
BacktrackAlloc.OverlayUse(mut self, f: &helios_ir.MachFunc, i: u32, v: u32, to: u32, place: helios_ir.Location): layout.CompileError!void {
    p := i * 2
    self.emit.ov_list.Push(BtaPiece(from: p, to: to, vreg: v, loc: place)) else { fail BtaOom() }
    if p == self.BlockStart(f, i) && self.IsParamOf(f, v, self.inst_block[int(i)]) {
        // The parameter enters in `place`; its home is filled from there when it lives on.
        e := self.emit.entry[int(v)]
        if !e.IsNone() && !e.Same(place) {
            fail BtaUnsupported()
        }
        self.emit.entry[int(v)] = place
        home := self.Home(f, v, p)
        if !self.Home(f, v, to).IsNone() {
            try self.MoveAt(f, p, v, place, home)
        }
        return
    }
    try self.MoveAt(f, p, v, try self.BeforeChecked(f, v, p), place)
}

// `Before`, failing when `v` has no place there.
BacktrackAlloc.BeforeChecked(&self, f: &helios_ir.MachFunc, v: u32, p: u32): layout.CompileError!helios_ir.Location {
    b := self.Before(f, v, p)
    if b.IsNone() {
        fail BtaBad()
    }
    return b
}

// True when `v` is a parameter of block `b`.
BacktrackAlloc.IsParamOf(&self, f: &helios_ir.MachFunc, v: u32, b: u32): bool {
    if (self.vflags[int(v)] & BtaVParam) == 0 {
        return false
    }
    for p in f.Params(b) {
        if p == v {
            return true
        }
    }
    return false
}

// An overlay of def operand `o` of instruction `i` written in `place`, and its copy home after `i` when it lives on.
BacktrackAlloc.OverlayDef(mut self, f: &helios_ir.MachFunc, i: u32, o: helios_ir.MachOperand, place: helios_ir.Location): layout.CompileError!void {
    v := o.vreg
    def_pt := if o.pos == helios_ir.OperandPos.Early { i * 2 } else { i * 2 + 1 }
    if self.Home(f, v, def_pt).Same(place) {
        return
    }
    sp := BtaFixedSpan(o, i)
    self.emit.ov_list.Push(BtaPiece(from: sp.from, to: sp.to, vreg: v, loc: place)) else { fail BtaOom() }
    if (f.InstAt(i).flags & helios_ir.InstTerminator) != 0 || self.Home(f, v, i * 2 + 2).IsNone() || self.IsRemat(v) {
        return
    }
    if o.pos == helios_ir.OperandPos.Early && BtaClobbers(f.Abi(), f.InstAt(i)).Covers(place.Regs()) {
        fail BtaUnsupported()
    }
    // Into the def's own segment: when the next point starts another segment, its move reads this one.
    try self.MoveAt(f, i * 2 + 1, v, place, self.Home(f, v, i * 2 + 1))
}

// Groups the overlays by vreg in point order; two overlays of one vreg at once must agree on the place.
BacktrackAlloc.GroupOverlays(mut self, a: &Arena into self): layout.CompileError!void {
    n := self.emit.ov_list.Len()
    for o in self.emit.ov_list.Items() {
        self.emit.ov_at[int(o.vreg) + 1] += 1
    }
    for v in 0..self.nv {
        self.emit.ov_at[v + 1] += self.emit.ov_at[v]
    }
    var fill := a.Slice[u32](self.nv) else { fail BtaOom() }
    for v in 0..self.nv {
        fill[v] = self.emit.ov_at[v]
    }
    var ovs := a.Slice[BtaPiece](n) else { fail BtaOom() }
    for o in self.emit.ov_list.Items() {
        ovs[int(fill[int(o.vreg)])] = o
        fill[int(o.vreg)] += 1
    }
    for v in 0..self.nv {
        lo := int(self.emit.ov_at[v])
        hi := int(self.emit.ov_at[v + 1])
        if hi - lo > 1 {
            (mut ovs[lo..hi]).Sort(fn(x: &BtaPiece, y: &BtaPiece): bool {
                return x.from < y.from || (x.from == y.from && x.to < y.to)
            })
        }
    }
    for x in 1..n {
        if ovs[x - 1].vreg != ovs[x].vreg || ovs[x - 1].to <= ovs[x].from {
            continue
        }
        if !ovs[x - 1].loc.Same(ovs[x].loc) {
            // One vreg needed in two distinct fixed places at one point is unsupported.
            fail BtaUnsupported()
        }
        // The same place twice: one overlay covers both.
        if ovs[x].to < ovs[x - 1].to {
            ovs[x].to = ovs[x - 1].to
        }
        ovs[x].from = ovs[x - 1].from
        ovs[x - 1].to = ovs[x - 1].from
    }
    self.emit.ovs = ovs
}

// ---- Reported ranges and in-block moves ----

// Appends [from, to) in `loc` to vreg `v`'s reported ranges, after the last one (a part before it is dropped), merged
// with it when they touch in one place.
BacktrackAlloc.Report(mut self, v: u32, from: u32, to: u32, loc: helios_ir.Location): layout.CompileError!void {
    var lo := from
    n := self.emit.reps.Len()
    first := int(self.emit.rep_at[int(v)])
    if n > first {
        last := self.emit.reps[n - 1]
        if last.to > lo {
            lo = last.to
        }
        if lo >= to {
            return
        }
        if last.to == lo && last.loc.Same(loc) {
            self.emit.reps[n - 1].to = to
            return
        }
    }
    if lo >= to {
        return
    }
    self.emit.reps.Push(BtaPiece(from: lo, to: to, vreg: v, loc: loc)) else { fail BtaOom() }
}

// Vreg `v`'s reported ranges (segments with overlays laid over them) and its in-block moves.
BacktrackAlloc.ReportVreg(mut self, f: &helios_ir.MachFunc, v: u32): layout.CompileError!void {
    self.emit.rep_at[int(v)] = Trunc[u32](self.emit.reps.Len())
    s0 := int(self.emit.seg_at[int(v)])
    s1 := int(self.emit.seg_at[int(v) + 1])
    o1 := int(self.emit.ov_at[int(v) + 1])
    var oi := int(self.emit.ov_at[int(v)])
    for x in s0..s1 {
        s := self.emit.segs[x]
        var cur := s.from
        for oi < o1 && self.emit.ovs[oi].from < s.to {
            o := self.emit.ovs[oi]
            oi += 1
            if o.from >= o.to {
                continue
            }
            if o.from > cur {
                try self.Report(v, cur, o.from, s.loc)
            }
            try self.Report(v, o.from, o.to, o.loc)
            if o.to > cur {
                cur = o.to
            }
        }
        if cur < s.to {
            try self.Report(v, cur, s.to, s.loc)
        }
    }
    for oi < o1 {
        o := self.emit.ovs[oi]
        oi += 1
        if o.from < o.to {
            try self.Report(v, o.from, o.to, o.loc)
        }
    }
    try self.TrimEarlyReuse(v)
    for r in self.emit.reps.Items()[int(self.emit.rep_at[int(v)])..] {
        try self.out.AddRange(v, r.from, r.to, r.loc)
    }
    try self.SegmentMoves(f, v, s0, s1)
}

// An early two-address def is reported from its def point `2i + 1` (at `2i` its register holds the input's overlay).
BacktrackAlloc.TrimEarlyReuse(mut self, v: u32): layout.CompileError!void {
    if (self.vflags[int(v)] & BtaVEarlyReuse) == 0 {
        return
    }
    d := self.def_inst[int(v)] * 2
    x := int(self.emit.rep_at[int(v)])
    if x < self.emit.reps.Len() && self.emit.reps[x].from == d {
        if self.emit.reps[x].to <= d + 1 {
            fail BtaBad()
        }
        self.emit.reps[x].from = d + 1
    }
}

// The moves where vreg `v`'s segments `[s0, s1)` change place inside a block, or a constant's piece is loaded.
BacktrackAlloc.SegmentMoves(mut self, f: &helios_ir.MachFunc, v: u32, s0: int, s1: int): layout.CompileError!void {
    if self.IsRemat(v) {
        k := helios_ir.Location.OfConst(f.VregAt(v).konst)
        for x in s0..s1 {
            s := self.emit.segs[x]
            if s.from >> 1 != self.def_inst[int(v)] {
                try self.MoveAt(f, s.from, v, k, s.loc)
            }
        }
        return
    }
    for x in s0 + 1..s1 {
        prev := self.emit.segs[x - 1]
        s := self.emit.segs[x]
        if prev.to != s.from || prev.loc.Same(s.loc) {
            continue
        }
        b := s.from
        if (b & 1) == 0 {
            if b != self.BlockStart(f, b >> 1) {
                try self.MoveAt(f, b, v, prev.loc, s.loc)
            }
        } else {
            try self.MoveAt(f, b - 1, v, try self.BeforeChecked(f, v, b - 1), s.loc)
        }
    }
}

// The reported place of vreg `v` at point `p`, or none.
BacktrackAlloc.ReportedAt(&self, v: u32, p: u32): helios_ir.Location {
    var lo := int(self.emit.rep_at[int(v)])
    var hi := int(self.emit.rep_at[int(v) + 1])
    end := hi
    for lo < hi {
        mid := (lo + hi) / 2
        if self.emit.reps[mid].to <= p {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    if lo < end && self.emit.reps[lo].from <= p {
        return self.emit.reps[lo].loc
    }
    return helios_ir.Location.None()
}

// ---- Operands ----

// The locations of instruction `i`'s operands: each its vreg's reported place at its point.
BacktrackAlloc.OperandLocs(mut self, f: &helios_ir.MachFunc, i: u32): layout.CompileError!void {
    base := int(f.InstAt(i).ops_at)
    for k, o in f.Operands(i) {
        p := if o.pos == helios_ir.OperandPos.Early { i * 2 } else { i * 2 + 1 }
        var loc := self.ReportedAt(o.vreg, p)
        if loc.IsNone() && (self.vflags[int(o.vreg)] & BtaVVirtual) != 0 {
            // A frame-state-only object's operand has no place (its recipe is `Remat`).
            continue
        }
        if loc.IsNone() && o.kind == helios_ir.OperandKind.Use && self.IsRemat(o.vreg) {
            loc = helios_ir.Location.OfConst(f.VregAt(o.vreg).konst)
        }
        if loc.IsNone() || (o.constraint == helios_ir.Constraint.Reg && !loc.IsReg()) {
            fail BtaBad()
        }
        // One vreg wanted in two places at one point (passed twice in two fixed registers, or fixed and on the stack)
        // has only one reported place, so reject it.
        if (o.constraint == helios_ir.Constraint.Fixed && !loc.Same(o.loc)) || (o.constraint == helios_ir.Constraint.Stack && loc.kind != helios_ir.LocKind.Slot) {
            fail BtaUnsupported()
        }
        self.emit.op_locs[base + k] = loc
        try self.out.SetOperandLoc(f, i, k, loc)
    }
}

// ---- Moves ----

// Every point's moves, grouped by point, each group resolved as one parallel move.
BacktrackAlloc.PointMoves(mut self, a: &Arena): layout.CompileError!void {
    n := self.emit.pm_list.Len()
    try self.Spend(n)
    var at := a.Slice[u32](self.ni * 2 + 1) else { fail BtaOom() }
    for pm in self.emit.pm_list.Items() {
        at[int(pm.point) + 1] += 1
    }
    for p in 0..self.ni * 2 {
        at[p + 1] += at[p]
    }
    var fill := a.Slice[u32](self.ni * 2) else { fail BtaOom() }
    for p in 0..self.ni * 2 {
        fill[p] = at[p]
    }
    var sorted := a.Slice[helios_ir.MachMove](n) else { fail BtaOom() }
    for pm in self.emit.pm_list.Items() {
        sorted[int(fill[int(pm.point)])] = pm.m
        fill[int(pm.point)] += 1
    }
    for p in 0..self.ni * 2 {
        lo := int(at[p])
        hi := int(at[p + 1])
        if lo == hi {
            continue
        }
        try self.Sequence(sorted[lo..hi])
        for m in self.emit.seq.Items() {
            try self.out.AddMove(Trunc[u32](p), m)
        }
    }
}

// Resolves one parallel move set into `emit.seq`, dropping exact duplicates first.
BacktrackAlloc.Sequence(mut self, moves: []helios_ir.MachMove): layout.CompileError!void {
    self.emit.set.Clear()
    for m in moves {
        var dup := false
        for d in self.emit.set.Items() {
            if d.src.Same(m.src) && d.dst.Same(m.dst) && d.rep == m.rep {
                dup = true
            }
        }
        if !dup {
            self.emit.set.Push(m) else { fail BtaOom() }
        }
    }
    self.emit.seq.Clear()
    try self.pmove.Resolve(self.emit.set.Items(), mut self.emit.seq)
}

// Edge `e`'s moves: each value live into its target from its place at the source's end to its entry place, and each
// parameter from its argument's place (a constant from the constant).
BacktrackAlloc.EdgeMoves(mut self, f: &helios_ir.MachFunc, e: u32): layout.CompileError!void {
    ed := f.EdgeAt(e)
    src_blk := f.BlockAt(ed.from)
    end := (src_blk.insts_at + src_blk.ninsts) * 2 - 1
    start := f.BlockAt(ed.to).insts_at * 2
    self.emit.seq.Clear()
    self.emit.set.Clear()
    w := self.words
    o := int(ed.to) * w
    if w > 0 {
        try self.Spend(w)
    }
    for x in 0..w {
        var word := self.live_in[o + x]
        for word != 0 {
            bit := BtaLowBit(word)
            word &= word - 1
            v := Trunc[u32](x * 64 + bit)
            src := if self.IsRemat(v) { helios_ir.Location.OfConst(f.VregAt(v).konst) } else { self.ReportedAt(v, end) }
            dst := self.Home(f, v, start)
            if src.IsNone() || dst.IsNone() {
                fail BtaBad()
            }
            try self.EdgeMove(f, v, src, dst)
        }
    }
    params := f.Params(ed.to)
    for k, arg in f.EdgeArgs(e) {
        p := params[k]
        var dst := self.emit.entry[int(p)]
        if dst.IsNone() {
            dst = self.Home(f, p, start)
        }
        src := if self.IsRemat(arg) { helios_ir.Location.OfConst(f.VregAt(arg).konst) } else { self.ReportedAt(arg, end) }
        if src.IsNone() || dst.IsNone() {
            fail BtaBad()
        }
        try self.EdgeMove(f, p, src, dst)
    }
    self.emit.seq.Clear()
    try self.pmove.Resolve(self.emit.set.Items(), mut self.emit.seq)
    if self.emit.seq.Len() > 0 && src_blk.nsuccs > 1 && f.BlockAt(ed.to).npreds > 1 {
        fail BtaUnsupported()
    }
    for m in self.emit.seq.Items() {
        try self.out.AddEdgeMove(e, m)
    }
}

// Adds one move of a value of vreg `v` to the edge's parallel set.
BacktrackAlloc.EdgeMove(mut self, f: &helios_ir.MachFunc, v: u32, src: helios_ir.Location, dst: helios_ir.Location): layout.CompileError!void {
    if src.Same(dst) {
        return
    }
    self.emit.set.Push(helios_ir.MachMove(src: src, dst: dst, rep: f.VregAt(v).rep)) else { fail BtaOom() }
}

// ---- Stack maps ----

// Each safepoint's stack map: the slot of every reference live across it (in a range covering
// `2i + 1` that i does not define), tagged or a cage index; every safepoint gets one, empty or not.
BacktrackAlloc.StackMaps(mut self, a: &Arena, f: &helios_ir.MachFunc): layout.CompileError!void {
    try self.Spend(self.safepoints.Len())
    sps := self.safepoints.Items()
    self.emit.maps.Clear()
    for v in 0..self.nv {
        vr := f.VregAt(Trunc[u32](v))
        if !vr.rep.IsReference() || (self.vflags[v] & BtaVVirtual) != 0 {
            continue
        }
        for r in self.emit.reps.Items()[int(self.emit.rep_at[v])..int(self.emit.rep_at[v + 1])] {
            if r.loc.kind != helios_ir.LocKind.Slot {
                continue
            }
            // Safepoints i with r.from <= 2i + 1 < r.to.
            var s := BtaFirstInst(sps, r.from / 2)
            for s < sps.Len() && sps[s] * 2 + 1 < r.to {
                i := sps[s]
                if i * 2 + 1 >= r.from && self.def_inst[v] != i {
                    if r.loc.at != helios_ir.SlotClosure && r.loc.at > helios_ir.SlotFirstSpill {
                        fail BtaUnsupported()
                    }
                    if r.loc.at == helios_ir.SlotClosure && vr.rep == helios_ir.Rep.Index32 {
                        fail BtaUnsupported()
                    }
                    slot := helios_ir.MachMapSlot(slot: r.loc.at, index: vr.rep == helios_ir.Rep.Index32)
                    self.emit.maps.Push(BtaMapEntry(sp: Trunc[u32](s), slot: slot)) else { fail BtaOom() }
                }
                s += 1
            }
        }
    }
    var at := a.Slice[u32](sps.Len() + 1) else { fail BtaOom() }
    for m in self.emit.maps.Items() {
        at[int(m.sp) + 1] += 1
    }
    for s in 0..sps.Len() {
        at[s + 1] += at[s]
    }
    var fill := a.Slice[u32](sps.Len()) else { fail BtaOom() }
    for s in 0..sps.Len() {
        fill[s] = at[s]
    }
    var sorted := a.Slice[helios_ir.MachMapSlot](self.emit.maps.Len()) else { fail BtaOom() }
    for m in self.emit.maps.Items() {
        sorted[int(fill[int(m.sp)])] = m.slot
        fill[int(m.sp)] += 1
    }
    for s in 0..sps.Len() {
        lo := int(at[s])
        hi := int(at[s + 1])
        var write := lo
        for k in lo..hi {
            m := sorted[k]
            var seen := false
            for j in lo..write {
                if sorted[j].slot == m.slot && sorted[j].index == m.index {
                    seen = true
                    break
                }
            }
            if !seen {
                sorted[write] = m
                write += 1
            }
        }
        try self.out.AddStackMap(sps[s], sorted[lo..write])
    }
}
