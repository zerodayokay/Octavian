// Why: Performs operand scanning, backward bitset liveness analysis, and live-range construction for `BacktrackAlloc`.
// What: Internal `BtaClobbers`, `BtaLowBit`, `BtaHas`, `BtaSet`, `BtaFixedSpan`, and `BacktrackAlloc` scan/liveness/range methods.
// How: Collects fixed reservations, register clobbers, call/safepoint barriers, and two-address hints, solves block live-in sets to a fixed point, and builds half-open `2i`/`2i+1` instruction-point intervals backward per block while assigning one-point ranges to dead defs.

import helios_ir
import layout

// The clobber set of instruction `ins` under `abi`: its own and its call's, allocatable registers only.
BtaClobbers(abi: helios_ir.Abi, ins: &helios_ir.MachInst): helios_ir.RegSet {
    var c := ins.clobbers
    if (ins.flags & helios_ir.InstCallJs) != 0 {
        c = c.Union(helios_ir.JsCallClobbers())
    }
    if (ins.flags & helios_ir.InstCallShim) != 0 {
        c = c.Union(helios_ir.ShimCallClobbers(abi))
    }
    return c.Intersect(helios_ir.AllocatableRegs())
}

// The index of the lowest set bit of a nonzero word.
BtaLowBit(word: u64): int {
    var n := 0
    var x := word
    if (x & 0xFFFF_FFFF) == 0 {
        n += 32
        x >>= 32
    }
    if (x & 0xFFFF) == 0 {
        n += 16
        x >>= 16
    }
    if (x & 0xFF) == 0 {
        n += 8
        x >>= 8
    }
    if (x & 0xF) == 0 {
        n += 4
        x >>= 4
    }
    if (x & 0x3) == 0 {
        n += 2
        x >>= 2
    }
    if (x & 0x1) == 0 {
        n += 1
    }
    return n
}

// True when bit `v` of the set at word `at` is set.
BtaHas(set: []u64, at: int, v: u32): bool {
    return (set[at + int(v >> 6)] & (u64(1) << u64(v & 63))) != 0
}

// Sets bit `v` of the set at word `at`.
BtaSet(set: mut []u64, at: int, v: u32) {
    set[at + int(v >> 6)] |= u64(1) << u64(v & 63)
}

// True when vreg `v` is a rematerialized constant.
BacktrackAlloc.IsRemat(&self, v: u32): bool {
    return (self.vflags[int(v)] & BtaVRemat) != 0
}

// True when vreg `v` gets no ranges: a rematerialized constant, or a frame-state-only object (`RematObject`,
// `RematArguments`), which no instruction defines and whose recipe reads no location.
BacktrackAlloc.Unplaced(&self, v: u32): bool {
    return (self.vflags[int(v)] & (BtaVRemat | BtaVVirtual)) != 0
}

// ---- Scan ----

// One block of the scan; past the last block, the scan's results are indexed.
BacktrackAlloc.ScanStep(mut self, a: &Arena into self, f: &helios_ir.MachFunc, g: &helios_ir.Graph): layout.CompileError!void {
    if self.cursor == self.nb {
        try self.ScanFinish(a, f, g)
        self.Next(BtaPhase.Local)
        return
    }
    b := Trunc[u32](self.cursor)
    for p in f.Params(b) {
        if (self.vflags[int(p)] & BtaVParam) != 0 || self.def_inst[int(p)] != BtaNone {
            fail BtaBad()
        }
        self.vflags[int(p)] |= BtaVParam
    }
    blk := f.BlockAt(b)
    for ii in 0..int(blk.ninsts) {
        i := blk.insts_at + Trunc[u32](ii)
        self.inst_block[int(i)] = b
        try self.ScanInst(f, i)
    }
    self.cursor += 1
}

// The uses, reservations, clobbers, barriers and two-address defs of instruction `i`.
BacktrackAlloc.ScanInst(mut self, f: &helios_ir.MachFunc, i: u32): layout.CompileError!void {
    ins := f.InstAt(i)
    var bits := BtaClobbers(f.Abi(), ins).bits
    for bits != 0 {
        r := BtaLowBit(u64(bits))
        bits &= bits - 1
        self.clob[r].Push(i) else { fail BtaOom() }
    }
    if (ins.flags & helios_ir.InstCallJs) != 0 {
        self.js_calls.Push(i) else { fail BtaOom() }
    }
    if (ins.flags & (helios_ir.InstSafepoint | helios_ir.InstCallJs)) != 0 {
        self.safepoints.Push(i) else { fail BtaOom() }
    }
    if (ins.flags & (helios_ir.InstCallJs | helios_ir.InstCallShim | helios_ir.InstSafepoint)) != 0 || !ins.clobbers.Xmms().IsEmpty() {
        self.vec_barriers.Push(i) else { fail BtaOom() }
    }
    ops := f.Operands(i)
    try self.Spend(1 + ops.Len())
    for k, o in ops {
        v := o.vreg
        point := if o.pos == helios_ir.OperandPos.Early { i * 2 } else { i * 2 + 1 }
        if o.kind == helios_ir.OperandKind.Def {
            if (self.vflags[int(v)] & BtaVParam) != 0 || self.def_inst[int(v)] != BtaNone {
                fail BtaBad()
            }
            self.def_inst[int(v)] = i
            if o.pos == helios_ir.OperandPos.Early {
                self.vflags[int(v)] |= BtaVEarlyDef
            }
        }
        if o.kind == helios_ir.OperandKind.UseDef {
            self.vflags[int(v)] |= BtaVUseDef
            // A UseDef writes its new value after the point where a slot store before a barrier would run.
            if (ins.flags & helios_ir.InstCallJs) != 0 || ((ins.flags & helios_ir.InstSafepoint) != 0 && f.VregAt(v).rep.IsReference()) {
                fail BtaUnsupported()
            }
        }
        req := match o.constraint {
            .Any { BtaReq.Any }
            .Reg | .Reuse { BtaReq.Reg }
            .Fixed { BtaReq.Fixed }
            .Stack { BtaReq.Stack }
        }
        u := BtaUse(point: point, vreg: v, k: Trunc[u16](k), req: req, def: o.kind != helios_ir.OperandKind.Use)
        self.use_list.Push(u) else { fail BtaOom() }
        if o.constraint == helios_ir.Constraint.Fixed {
            try self.Reserve(f, o, i)
        }
        if o.constraint == helios_ir.Constraint.Reuse {
            if o.kind != helios_ir.OperandKind.Def || int(o.aux) >= ops.Len() || ops[int(o.aux)].kind != helios_ir.OperandKind.Use {
                fail BtaBad()
            }
            in_op := ops[int(o.aux)]
            if in_op.constraint == helios_ir.Constraint.Stack || (in_op.pos == helios_ir.OperandPos.Late && in_op.vreg != v) || (o.pos == helios_ir.OperandPos.Early && in_op.vreg != v) {
                fail BtaUnsupported()
            }
            // Two Reuse defs at one instruction reading the same input vreg cannot both match it while remaining distinct.
            var dup := self.reuses.Len()
            for dup > 0 && self.reuses[dup - 1].inst == i {
                dup -= 1
                if self.reuses[dup].in_k == u16(o.aux) || ops[int(self.reuses[dup].in_k)].vreg == in_op.vreg {
                    fail BtaUnsupported()
                }
            }
            if in_op.constraint == helios_ir.Constraint.Fixed {
                if in_op.loc.kind == helios_ir.LocKind.Slot {
                    fail BtaUnsupported()
                }
                fixed_def := helios_ir.MachOperand(vreg: v, kind: o.kind, pos: o.pos, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: in_op.loc)
                try self.Reserve(f, fixed_def, i)
            }
            self.reuses.Push(BtaReuse(inst: i, def_k: Trunc[u16](k), in_k: u16(o.aux))) else { fail BtaOom() }
        }
    }
}

// The points a fixed operand holds its register over: an early use `2i`, a late use or a use-and-def both points,
// a late def `2i + 1`, an early def both.
BtaFixedSpan(o: helios_ir.MachOperand, i: u32): BtaRes {
    from := if o.kind == helios_ir.OperandKind.Def && o.pos == helios_ir.OperandPos.Late { i * 2 + 1 } else { i * 2 }
    var to := i * 2 + 2
    if o.kind == helios_ir.OperandKind.Use && o.pos == helios_ir.OperandPos.Early {
        to = i * 2 + 1
    }
    return BtaRes(from: from, to: to, vreg: o.vreg)
}

// Reserves fixed operand `o` of instruction `i`'s register for its vreg over its points, and validates fixed slot
// operands.
BacktrackAlloc.Reserve(mut self, f: &helios_ir.MachFunc, o: helios_ir.MachOperand, i: u32): layout.CompileError!void {
    ins := f.InstAt(i)
    vr := f.VregAt(o.vreg)
    if o.loc.kind == helios_ir.LocKind.Slot {
        if vr.rep == helios_ir.Rep.Vec || o.loc.at <= helios_ir.SlotFirstSpill || o.kind != helios_ir.OperandKind.Use {
            fail BtaUnsupported()
        }
        if o.loc.at != helios_ir.SlotClosure && o.loc.at < 2 {
            fail BtaBad()
        }
        if o.pos == helios_ir.OperandPos.Late && (ins.flags & (helios_ir.InstSafepoint | helios_ir.InstCallJs)) != 0 && vr.rep.IsReference() {
            if o.loc.at >= 2 || (o.loc.at == helios_ir.SlotClosure && vr.rep == helios_ir.Rep.Index32) {
                fail BtaUnsupported()
            }
        }
        return
    }
    r := BtaLocReg(o.loc)
    if r == BtaNoReg {
        fail BtaBad()
    }
    reg_class := if o.loc.kind == helios_ir.LocKind.Xmm { helios_ir.RegClass.Xmm } else { helios_ir.RegClass.General }
    if vr.class != reg_class {
        fail BtaBad()
    }
    if !helios_ir.AllocatableRegs().Covers(BtaRegLoc(r).Regs()) {
        fail BtaUnsupported()
    }
    if o.kind != helios_ir.OperandKind.Def && (o.pos == helios_ir.OperandPos.Late || o.kind == helios_ir.OperandKind.UseDef) {
        if BtaClobbers(f.Abi(), ins).Covers(o.loc.Regs()) {
            fail BtaUnsupported()
        }
        if (ins.flags & (helios_ir.InstSafepoint | helios_ir.InstCallJs)) != 0 && vr.rep.IsReference() {
            fail BtaUnsupported()
        }
        if vr.rep == helios_ir.Rep.Vec && ((ins.flags & (helios_ir.InstCallJs | helios_ir.InstCallShim | helios_ir.InstSafepoint)) != 0 || !ins.clobbers.Xmms().IsEmpty()) {
            fail BtaUnsupported()
        }
    }
    var x := BtaFixedSpan(o, i)
    list := &self.res[int(r)]
    // Operands of one instruction arrive in any order: scan the full overlapping window and keep `res[r]` disjoint.
    var at := list.Len()
    for at > 0 && list[at - 1].to > x.from {
        at -= 1
    }
    var end := at
    for end < list.Len() && list[end].from < x.to {
        if list[end].vreg != x.vreg {
            fail BtaUnsupported()
        }
        if list[end].from < x.from {
            x.from = list[end].from
        }
        if list[end].to > x.to {
            x.to = list[end].to
        }
        end += 1
    }
    if end == at {
        self.res[int(r)].Insert(at, x) else { fail BtaOom() }
        return
    }
    self.res[int(r)][at] = x
    drop := end - at - 1
    if drop > 0 {
        for p in end..self.res[int(r)].Len() {
            self.res[int(r)][p - drop] = self.res[int(r)][p]
        }
        self.res[int(r)].Truncate(self.res[int(r)].Len() - drop)
    }
}

// Indexes the scan: which vregs are rematerialized constants, loop depths, and the uses grouped by vreg.
BacktrackAlloc.ScanFinish(mut self, a: &Arena into self, f: &helios_ir.MachFunc, g: &helios_ir.Graph): layout.CompileError!void {
    try self.LoopDepths(a, f)
    var used_in_loop := a.Slice[bool](self.nv) else { fail BtaOom() }
    for u in self.use_list.Items() {
        if !u.def && self.depth[int(self.inst_block[int(u.point >> 1)])] > 0 {
            used_in_loop[int(u.vreg)] = true
        }
    }
    for v in 0..self.nv {
        vr := f.VregAt(Trunc[u32](v))
        self.vclass[v] = vr.class
        if vr.node != helios_ir.NoNode && int(vr.node) < g.NodeCount() && self.def_inst[v] == BtaNone && (self.vflags[v] & (BtaVParam | BtaVUseDef)) == 0 {
            op := g.Op(vr.node)
            if op == helios_ir.Op.RematObject || op == helios_ir.Op.RematArguments {
                self.vflags[v] |= BtaVVirtual
            }
        }
        // Keep loop-used `Float64` constants defined outside the loop in allocated XMM registers (hoisted to
        // entry/preheader) instead of rematerializing them on every loop iteration.
        keep_f64_reg := vr.rep == helios_ir.Rep.Float64 && self.def_inst[v] != BtaNone && used_in_loop[v] &&
            self.depth[int(self.inst_block[int(self.def_inst[v])])] == 0
        if vr.konst != helios_ir.NoConst && (self.vflags[v] & (BtaVParam | BtaVUseDef)) == 0 && !keep_f64_reg {
            self.vflags[v] |= BtaVRemat
        }
    }
    n := self.use_list.Len()
    try self.Spend(n)
    for v in 0..self.nv {
        if self.vclass[v] == helios_ir.RegClass.None && ((self.vflags[v] & BtaVParam) != 0 || self.def_inst[v] != BtaNone) {
            fail BtaBad()
        }
    }
    for u in self.use_list.Items() {
        if self.vclass[int(u.vreg)] == helios_ir.RegClass.None {
            fail BtaBad()
        }
    }
    var at := a.Slice[u32](self.nv + 1) else { fail BtaOom() }
    for u in self.use_list.Items() {
        at[int(u.vreg) + 1] += 1
    }
    for v in 0..self.nv {
        at[v + 1] += at[v]
    }
    var fill := a.Slice[u32](self.nv) else { fail BtaOom() }
    for v in 0..self.nv {
        fill[v] = at[v]
    }
    var uses := a.Slice[BtaUse](n) else { fail BtaOom() }
    for u in self.use_list.Items() {
        uses[int(fill[int(u.vreg)])] = u
        fill[int(u.vreg)] += 1
    }
    // One instruction's operands of one vreg may come in any order: an insertion sort puts each run in point order.
    for x in 1..n {
        var y := x
        for y > 0 && uses[y - 1].vreg == uses[y].vreg && uses[y - 1].point > uses[y].point {
            t := uses[y - 1]
            uses[y - 1] = uses[y]
            uses[y] = t
            y -= 1
        }
    }
    self.use_at = at
    self.uses = uses
}

// Loop depths over the machine CFG: an edge to a block at or before its source in emission order is a back edge, and
// the blocks from its target to its source are that loop's body (the emission order lays loops out contiguously; a
// depth only weighs uses, so an approximation costs quality, never correctness).
BacktrackAlloc.LoopDepths(mut self, a: &Arena, f: &helios_ir.MachFunc): layout.CompileError!void {
    nb := self.nb
    var latch := a.Slice[u32](nb) else { fail BtaOom() }
    latch.Fill(BtaNone)
    for e in 0..f.EdgeCount() {
        ed := f.EdgeAt(Trunc[u32](e))
        if ed.to <= ed.from && (latch[int(ed.to)] == BtaNone || latch[int(ed.to)] < ed.from) {
            latch[int(ed.to)] = ed.from
        }
    }
    var diff := a.Slice[i32](nb + 1) else { fail BtaOom() }
    for h in 0..nb {
        if latch[h] != BtaNone {
            diff[h] += 1
            diff[int(latch[h]) + 1] -= 1
        }
    }
    var d: i32 = 0
    for b in 0..nb {
        d += diff[b]
        self.depth[b] = if d > i32(BtaMaxDepth) { BtaMaxDepth } else if d < 0 { 0 } else { Trunc[u8](d) }
    }
}

// ---- Liveness ----

// One block's upward-exposed uses and defs (its parameters included), constants left out.
BacktrackAlloc.LocalStep(mut self, f: &helios_ir.MachFunc): layout.CompileError!void {
    if self.cursor == self.nb {
        self.Next(BtaPhase.Live)
        self.cursor = self.nb
        return
    }
    b := Trunc[u32](self.cursor)
    at := self.cursor * self.words
    for p in f.Params(b) {
        BtaSet(mut self.kill[..], at, p)
    }
    blk := f.BlockAt(b)
    for ii in 0..int(blk.ninsts) {
        i := blk.insts_at + Trunc[u32](ii)
        ops := f.Operands(i)
        for o in ops {
            if o.kind != helios_ir.OperandKind.Def && !self.Unplaced(o.vreg) && !BtaHas(self.kill[..], at, o.vreg) {
                BtaSet(mut self.used[..], at, o.vreg)
            }
        }
        for o in ops {
            if o.kind != helios_ir.OperandKind.Use && !self.Unplaced(o.vreg) {
                BtaSet(mut self.kill[..], at, o.vreg)
            }
        }
    }
    self.cursor += 1
}

// One block of a backward dataflow pass (blocks last to first); a pass that changed nothing ends the phase.
BacktrackAlloc.LiveStep(mut self, f: &helios_ir.MachFunc): layout.CompileError!void {
    if self.cursor == 0 {
        if !self.changed {
            self.Next(BtaPhase.Ranges)
            return
        }
        self.changed = false
        self.cursor = self.nb
    }
    self.cursor -= 1
    w := self.words
    bi := self.cursor
    o := bi * w
    blk := f.BlockAt(Trunc[u32](bi))
    if w > 0 {
        try self.Spend(w * (1 + int(blk.nsuccs)))
    }
    for k in 0..int(blk.nsuccs) {
        e := blk.succs_at + Trunc[u32](k)
        t := int(f.EdgeAt(e).to) * w
        for x in 0..w {
            self.live_out[o + x] |= self.live_in[t + x]
        }
        for v in f.EdgeArgs(e) {
            if !self.Unplaced(v) {
                BtaSet(mut self.live_out[..], o, v)
            }
        }
    }
    for x in 0..w {
        n := self.used[o + x] | (self.live_out[o + x] & ~self.kill[o + x])
        if n != self.live_in[o + x] {
            self.live_in[o + x] = n
            self.changed = true
        }
    }
}

// ---- Ranges ----

// One block's ranges, last block first; past the first block, the ranges are grouped by vreg.
BacktrackAlloc.RangesStep(mut self, a: &Arena into self, f: &helios_ir.MachFunc): layout.CompileError!void {
    if self.cursor == self.nb {
        try self.RangesFinish(a)
        self.Next(BtaPhase.Merge)
        return
    }
    b := Trunc[u32](self.nb - 1 - self.cursor)
    try self.RangesBlock(f, b)
    self.cursor += 1
}

// Adds [from, to) to vreg `v`'s ranges, merging with the range added last when they touch (the build goes backward,
// so a new range never starts after the last one).
BacktrackAlloc.AddRange(mut self, v: u32, from: u32, to: u32): layout.CompileError!void {
    idx := self.last[int(v)]
    if idx != BtaNone && self.build_lrs[int(idx)].from <= to {
        if from < self.build_lrs[int(idx)].from {
            self.build_lrs[int(idx)].from = from
        }
        if to > self.build_lrs[int(idx)].to {
            self.build_lrs[int(idx)].to = to
        }
        return
    }
    self.last[int(v)] = Trunc[u32](self.build_lrs.Len())
    self.build_lrs.Push(BtaLR(from: from, to: to, vreg: v)) else { fail BtaOom() }
}

// Starts vreg `v`'s range at its def point `d`, or gives a dead def one point.
BacktrackAlloc.DefAt(mut self, v: u32, d: u32): layout.CompileError!void {
    idx := self.last[int(v)]
    if idx != BtaNone && self.build_lrs[int(idx)].from <= d && d < self.build_lrs[int(idx)].to {
        self.build_lrs[int(idx)].from = d
        return
    }
    self.last[int(v)] = Trunc[u32](self.build_lrs.Len())
    self.build_lrs.Push(BtaLR(from: d, to: d + 1, vreg: v)) else { fail BtaOom() }
}

// The ranges of block `b`: its live-out vregs cover it, then its instructions last to first shorten and extend them.
BacktrackAlloc.RangesBlock(mut self, f: &helios_ir.MachFunc, b: u32): layout.CompileError!void {
    blk := f.BlockAt(b)
    start := blk.insts_at * 2
    end := (blk.insts_at + blk.ninsts) * 2
    w := self.words
    o := int(b) * w
    if w > 0 {
        try self.Spend(w)
    }
    for x in 0..w {
        var word := self.live_out[o + x]
        for word != 0 {
            bit := BtaLowBit(word)
            word &= word - 1
            try self.AddRange(Trunc[u32](x * 64 + bit), start, end)
        }
    }
    var ii := int(blk.ninsts)
    for ii > 0 {
        ii -= 1
        i := blk.insts_at + Trunc[u32](ii)
        ops := f.Operands(i)
        for o2 in ops {
            if o2.kind != helios_ir.OperandKind.Def || self.Unplaced(o2.vreg) {
                continue
            }
            d := if o2.pos == helios_ir.OperandPos.Early { i * 2 } else { i * 2 + 1 }
            try self.DefAt(o2.vreg, d)
        }
        for o2 in ops {
            if o2.kind == helios_ir.OperandKind.Def || self.Unplaced(o2.vreg) {
                continue
            }
            late := o2.pos == helios_ir.OperandPos.Late || o2.kind == helios_ir.OperandKind.UseDef
            try self.AddRange(o2.vreg, start, if late { i * 2 + 2 } else { i * 2 + 1 })
        }
    }
    for p in f.Params(b) {
        idx := self.last[int(p)]
        if idx == BtaNone || self.build_lrs[int(idx)].from != start {
            try self.DefAt(p, start)
        }
    }
}

// Groups the built ranges by vreg in increasing order (they were built in decreasing order).
BacktrackAlloc.RangesFinish(mut self, a: &Arena into self): layout.CompileError!void {
    n := self.build_lrs.Len()
    try self.Spend(n)
    for r in self.build_lrs.Items() {
        self.init_at[int(r.vreg) + 1] += 1
    }
    for v in 0..self.nv {
        self.init_at[v + 1] += self.init_at[v]
    }
    var init := a.Slice[BtaLR](n) else { fail BtaOom() }
    // Each vreg's run is filled from its end, which reverses the build's decreasing order.
    var fill := a.Slice[u32](self.nv) else { fail BtaOom() }
    for v in 0..self.nv {
        fill[v] = self.init_at[v + 1]
    }
    for r in self.build_lrs.Items() {
        fill[int(r.vreg)] -= 1
        init[int(fill[int(r.vreg)])] = r
    }
    for x in 1..n {
        if init[x - 1].vreg == init[x].vreg && init[x - 1].to > init[x].from {
            fail BtaBad()
        }
    }
    self.init = init
}
