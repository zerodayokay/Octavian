// Why: Builds, merges, pre-splits around calls, weighs, splits, and queues live-range bundles for `BacktrackAlloc`.
// What: Internal `BtaState`, `BtaBundle`, `BtaOccNode`, `BtaRes`, `BtaSpillset`, `BtaCut`, `BtaSpan`, and `BacktrackAlloc` merge/prepare/heap methods.
// How: Coalesces non-overlapping two-address defs, block parameters, and moves into shared spill sets, cuts bundles across JS calls and reference-clobbering safepoints, prioritizes longest and highest-weight bundles in a binary heap, and refuses spilling `Addr` or `Vec` bundles.

import helios_ir
import layout

// A bundle's state.
enum BtaState: u8 {
    // In the queue (or waiting to be put back).
    Queued
    // In register `reg`.
    Assigned
    // In its spill set's slot.
    Spilled
    // Replaced by its pieces or merged into another bundle.
    Dead
}

// One bundle (see the file comment).
struct BtaBundle {
    at: u32
    n: u32
    spillset: u32
    weight: u32
    prio: u32
    reg: u8
    hint: u8
    state: BtaState
    evicted: u8
    class: helios_ir.RegClass
    needs_reg: bool
    minimal: bool
    no_spill: bool
}

// One assigned range of a register: [from, to) of bundle `bundle`, in a threaded treap ordered by `from`.
struct BtaOccNode {
    from: u32
    to: u32
    bundle: u32
    prio: u32
    left: u32
    right: u32
    prev: u32
    next: u32
}

// One fixed-register reservation: [from, to) held for vreg `vreg`.
struct BtaRes {
    from: u32
    to: u32
    vreg: u32
}

// One spill set: its slot once assigned, and the hull of the points its slot holds a value at.
struct BtaSpillset {
    slot: i32
    start: u32
    end: u32
    rep: helios_ir.Rep
}

// A piece of a range cut by the pre-split, and whether it is the crossing point of a call.
struct BtaCut {
    lr: BtaLR
    crossing: bool
}

// ---- Merging ----

// One unit of merging: a vreg's initial bundle, then a two-address pair, an edge, an instruction (a move).
BacktrackAlloc.MergeStep(mut self, f: &helios_ir.MachFunc): layout.CompileError!void {
    var c := self.cursor
    self.cursor += 1
    if c < self.nv {
        try self.InitialBundle(Trunc[u32](c))
        return
    }
    c -= self.nv
    if c < self.reuses.Len() {
        r := self.reuses[c]
        try self.MergeReuse(f, r)
        return
    }
    c -= self.reuses.Len()
    if c < f.EdgeCount() {
        e := Trunc[u32](c)
        params := f.Params(f.EdgeAt(e).to)
        for k, v in f.EdgeArgs(e) {
            if f.VregAt(params[k]).rep != f.VregAt(v).rep {
                fail BtaBad()
            }
            _ = try self.MergeVregs(params[k], v)
        }
        return
    }
    c -= f.EdgeCount()
    if c < self.ni {
        i := Trunc[u32](c)
        if (f.InstAt(i).flags & helios_ir.InstMove) != 0 {
            ops := f.Operands(i)
            if ops.Len() == 2 && ops[0].kind != ops[1].kind && f.VregAt(ops[0].vreg).rep == f.VregAt(ops[1].vreg).rep {
                _ = try self.MergeVregs(ops[0].vreg, ops[1].vreg)
            }
        }
        return
    }
    self.Next(BtaPhase.Prepare)
    self.prep_end = self.bundles.Len()
}

// Vreg `v`'s own bundle, a copy of its ranges, when it has ranges and is no constant.
BacktrackAlloc.InitialBundle(mut self, v: u32): layout.CompileError!void {
    from := int(self.init_at[int(v)])
    to := int(self.init_at[int(v) + 1])
    if from == to || self.Unplaced(v) {
        return
    }
    at := Trunc[u32](self.lrs.Len())
    for x in from..to {
        self.lrs.Push(self.init[x]) else { fail BtaOom() }
    }
    self.bundle_of[int(v)] = try self.AddBundle(at, Trunc[u32](to - from), BtaNone)
}

// Appends a bundle over `lrs[at..at + n]` in spill set `set`, queued, with no properties yet.
BacktrackAlloc.AddBundle(mut self, at: u32, n: u32, set: u32): layout.CompileError!u32 {
    b := Trunc[u32](self.bundles.Len())
    bd := BtaBundle(
        at: at,
        n: n,
        spillset: set,
        weight: 0,
        prio: 0,
        reg: BtaNoReg,
        hint: BtaNoReg,
        state: BtaState.Queued,
        evicted: 0,
        class: helios_ir.RegClass.General,
        needs_reg: false,
        minimal: false,
        no_spill: false,
    )
    self.bundles.Push(bd) else { fail BtaOom() }
    self.marks.Push(0) else { fail BtaOom() }
    return b
}

// Merges the bundles of vregs `x` and `y` when both have one, of one class, and their ranges do not overlap. Says
// whether they now share a bundle.
BacktrackAlloc.MergeVregs(mut self, x: u32, y: u32): layout.CompileError!bool {
    bx := self.bundle_of[int(x)]
    by := self.bundle_of[int(y)]
    if bx == BtaNone || by == BtaNone {
        return false
    }
    if bx == by {
        return true
    }
    return try self.MergeBundles(bx, by)
}

// Merges bundles `bx` and `by` into a new one (see `MergeVregs`); O(ranges of both).
BacktrackAlloc.MergeBundles(mut self, bx: u32, by: u32): layout.CompileError!bool {
    x := self.bundles[int(bx)]
    y := self.bundles[int(by)]
    if x.n + y.n > BtaMergeLimit {
        return false
    }
    if self.ClassOf(bx) != self.ClassOf(by) {
        return false
    }
    // Overlap test and merged order in one walk.
    var i: u32 = 0
    var j: u32 = 0
    for i < x.n && j < y.n {
        a := self.lrs[int(x.at + i)]
        b := self.lrs[int(y.at + j)]
        if a.from < b.to && b.from < a.to {
            return false
        }
        if a.from < b.from {
            i += 1
        } else {
            j += 1
        }
    }
    at := Trunc[u32](self.lrs.Len())
    i = 0
    j = 0
    for i < x.n || j < y.n {
        take_x := j == y.n || (i < x.n && self.lrs[int(x.at + i)].from < self.lrs[int(y.at + j)].from)
        r := if take_x { self.lrs[int(x.at + i)] } else { self.lrs[int(y.at + j)] }
        if take_x {
            i += 1
        } else {
            j += 1
        }
        self.lrs.Push(r) else { fail BtaOom() }
    }
    m := try self.AddBundle(at, x.n + y.n, BtaNone)
    self.bundles[int(bx)].state = BtaState.Dead
    self.bundles[int(by)].state = BtaState.Dead
    for k in 0..int(x.n + y.n) {
        self.bundle_of[int(self.lrs[int(at) + k].vreg)] = m
    }
    return true
}

// The register class of bundle `b` (its first vreg's).
BacktrackAlloc.ClassOf(&self, b: u32): helios_ir.RegClass {
    return self.vclass[int(self.lrs[int(self.bundles[int(b)].at)].vreg)]
}

// A two-address def at `r.inst`: shares a bundle with its input when the input dies there and they merge; otherwise
// the def is made early (its range starts at `2i`) and the input operand becomes an overlay copied into the def's
// register.
BacktrackAlloc.MergeReuse(mut self, f: &helios_ir.MachFunc, r: BtaReuse): layout.CompileError!void {
    i := r.inst
    ops := f.Operands(i)
    v := ops[int(r.def_k)].vreg
    u := ops[int(r.in_k)].vreg
    if self.Unplaced(v) {
        // A constant defined by a two-address instruction: no selector writes one.
        fail BtaUnsupported()
    }
    in_fixed := ops[int(r.in_k)].constraint == helios_ir.Constraint.Fixed
    if !self.IsRemat(u) && self.DiesAt(u, i) && (try self.MergeVregs(u, v)) {
        if !in_fixed {
            // Keep the merged input in the same register piece as `v` even if `in_k` was `Any` and splits minimally.
            for x in int(self.use_at[int(u)])..int(self.use_at[int(u) + 1]) {
                if self.uses[x].point >> 1 == i && u32(self.uses[x].k) == u32(r.in_k) {
                    self.uses[x].req = BtaReq.Reg
                }
            }
        }
        return
    }
    if in_fixed {
        // `in_k` and `def_k` both already reserve `in_op.loc`; `OverlayDef` restores `v`'s home after `i`.
        return
    }
    // Early def: v's bundle is still its own (pairs come in instruction order, so v has merged with nothing).
    b := self.bundle_of[int(v)]
    if b == BtaNone || self.bundles[int(b)].n == 0 {
        fail BtaBad()
    }
    first := int(self.bundles[int(b)].at)
    if self.lrs[first].vreg != v || self.lrs[first].from != i * 2 + 1 {
        fail BtaBad()
    }
    self.lrs[first].from = i * 2
    self.vflags[int(v)] |= BtaVEarlyReuse
    self.op_reuse_in[int(f.InstAt(i).ops_at) + int(r.in_k)] = true
    // The input asks nothing of its own place there; the def asks a register from `2i`.
    for x in int(self.use_at[int(u)])..int(self.use_at[int(u) + 1]) {
        if self.uses[x].point >> 1 == i && u32(self.uses[x].k) == u32(r.in_k) {
            self.uses[x].req = BtaReq.Any
        }
    }
    for x in int(self.use_at[int(v)])..int(self.use_at[int(v) + 1]) {
        if self.uses[x].point >> 1 == i && u32(self.uses[x].k) == u32(r.def_k) {
            self.uses[x].point = i * 2
        }
    }
}

// True when vreg `u`'s range through `2i` ends at `2i + 1` (its last use in that stretch is early at i).
BacktrackAlloc.DiesAt(&self, u: u32, i: u32): bool {
    var lo := int(self.init_at[int(u)])
    var hi := int(self.init_at[int(u) + 1])
    end := hi
    target := i * 2
    for lo < hi {
        mid := (lo + hi) / 2
        if self.init[mid].to <= target {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    if lo < end {
        r := self.init[lo]
        if r.from <= target && target < r.to {
            return r.to == target + 1
        }
    }
    return false
}

// ---- Prepare: the call pre-split, weights, the queue ----

// One unit of preparation: a merged bundle cut around its calls and queued, then a constant's pieces.
BacktrackAlloc.PrepareStep(mut self, f: &helios_ir.MachFunc): layout.CompileError!void {
    c := self.cursor
    self.cursor += 1
    if c < self.prep_end {
        b := Trunc[u32](c)
        if self.bundles[c].state != BtaState.Dead {
            try self.PreSplit(f, b)
        }
        return
    }
    if c - self.prep_end < self.nv {
        v := Trunc[u32](c - self.prep_end)
        if self.IsRemat(v) {
            try self.ConstPieces(f, v)
        }
        return
    }
    self.Next(BtaPhase.Queue)
}

// The first index of a sorted instruction list at or after instruction `i`.
BtaFirstInst(list: []u32, i: u32): int {
    var lo := 0
    var hi := list.Len()
    for lo < hi {
        mid := (lo + hi) / 2
        if list[mid] < i {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return lo
}

// Cuts bundle `b` around the calls it crosses (see the file comment), gives it a spill set, and queues what needs
// a place.
BacktrackAlloc.PreSplit(mut self, f: &helios_ir.MachFunc, b: u32): layout.CompileError!void {
    set := Trunc[u32](self.spillsets.Len())
    rep := f.VregAt(self.lrs[int(self.bundles[int(b)].at)].vreg).rep
    self.spillsets.Push(BtaSpillset(slot: 0, start: BtaNone, end: 0, rep: rep)) else { fail BtaOom() }
    self.bundles[int(b)].spillset = set
    self.cuts.Clear()
    bd := self.bundles[int(b)]
    var crossed := 0
    for k in 0..bd.n {
        r := self.lrs[int(bd.at + k)]
        crossed += try self.CutRange(f, r)
    }
    if crossed == 0 {
        try self.Enqueue(f, b)
        return
    }
    self.stats.call_splits += crossed
    self.bundles[int(b)].state = BtaState.Dead
    // Runs of uncrossed pieces between crossings become bundles; crossings, and runs with no use, go to the slot.
    self.pieces.Clear()
    var x := 0
    for x < self.cuts.Len() {
        if self.cuts[x].crossing {
            self.pieces.Push(self.cuts[x].lr) else { fail BtaOom() }
            x += 1
            continue
        }
        var y := x
        for y < self.cuts.Len() && !self.cuts[y].crossing {
            y += 1
        }
        if !self.CutsHaveUses(x, y) {
            for z in x..y {
                self.pieces.Push(self.cuts[z].lr) else { fail BtaOom() }
            }
        } else {
            at := Trunc[u32](self.lrs.Len())
            for z in x..y {
                self.lrs.Push(self.cuts[z].lr) else { fail BtaOom() }
            }
            nb := try self.AddBundle(at, Trunc[u32](y - x), set)
            try self.Enqueue(f, nb)
        }
        x = y
    }
    try self.SpillPieces(f, set)
}

// Appends range `r`'s pieces to `cuts`, cut at each call it crosses, and returns the number of crossings.
BacktrackAlloc.CutRange(mut self, f: &helios_ir.MachFunc, r: BtaLR): layout.CompileError!int {
    rep := f.VregAt(r.vreg).rep
    first := (r.from + 1) / 2
    if rep == helios_ir.Rep.Vec {
        // OCT: Unsupported (Win64 saves only 128 bits across calls and `Vec` cannot spill to 8-byte slots).
        vb := self.vec_barriers.Items()
        var vk := BtaFirstInst(vb, first)
        for vk < vb.Len() && vb[vk] * 2 + 2 <= r.to {
            vi := vb[vk]
            vk += 1
            if self.def_inst[int(r.vreg)] == vi && (self.vflags[int(r.vreg)] & BtaVEarlyDef) == 0 {
                continue
            }
            fail BtaUnsupported()
        }
    }
    if rep == helios_ir.Rep.Addr {
        // An `Addr` value may not live across any safepoint (not in a register and never spilled).
        sps := self.safepoints.Items()
        var sk := BtaFirstInst(sps, first)
        for sk < sps.Len() && sps[sk] * 2 + 2 <= r.to {
            si := sps[sk]
            sk += 1
            if self.def_inst[int(r.vreg)] == si && (self.vflags[int(r.vreg)] & BtaVEarlyDef) == 0 {
                continue
            }
            fail BtaUnsupported()
        }
    }
    is_ref := rep.IsReference()
    var j := BtaFirstInst(self.js_calls.Items(), first)
    var s := if is_ref { BtaFirstInst(self.safepoints.Items(), first) } else { self.safepoints.Len() }
    var pos := r.from
    var n := 0
    for {
        // The next barrier instruction of either list.
        var i := BtaNone
        if j < self.js_calls.Len() {
            i = self.js_calls[j]
        }
        if s < self.safepoints.Len() && self.safepoints[s] < i {
            i = self.safepoints[s]
        }
        if i == BtaNone || i * 2 + 2 > r.to {
            break
        }
        if j < self.js_calls.Len() && self.js_calls[j] == i {
            j += 1
        }
        if s < self.safepoints.Len() && self.safepoints[s] == i {
            s += 1
        }
        if self.def_inst[int(r.vreg)] == i {
            if (self.vflags[int(r.vreg)] & BtaVEarlyDef) != 0 {
                fail BtaUnsupported()
            }
            continue
        }
        if self.NeedsRegAt(r.vreg, i * 2 + 1, i * 2 + 2) {
            // A late use in a register at a call it must cross in a slot cannot be placed.
            fail BtaUnsupported()
        }
        if pos < i * 2 + 1 {
            self.cuts.Push(BtaCut(lr: BtaLR(from: pos, to: i * 2 + 1, vreg: r.vreg), crossing: false)) else { fail BtaOom() }
        }
        self.cuts.Push(BtaCut(lr: BtaLR(from: i * 2 + 1, to: i * 2 + 2, vreg: r.vreg), crossing: true)) else { fail BtaOom() }
        pos = i * 2 + 2
        n += 1
    }
    if pos < r.to {
        self.cuts.Push(BtaCut(lr: BtaLR(from: pos, to: r.to, vreg: r.vreg), crossing: false)) else { fail BtaOom() }
    }
    return n
}

// The uses of vreg `v` in [from, to), as an index range of `uses`.
BacktrackAlloc.UsesIn(&self, v: u32, from: u32, to: u32): BtaSpan {
    var lo := int(self.use_at[int(v)])
    var hi := int(self.use_at[int(v) + 1])
    end := hi
    for lo < hi {
        mid := (lo + hi) / 2
        if self.uses[mid].point < from {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    var e := lo
    for e < end && self.uses[e].point < to {
        e += 1
    }
    return BtaSpan(lo: lo, hi: e)
}

// An index range.
struct BtaSpan {
    lo: int
    hi: int
}

// True when a use of `v` in [from, to) needs a register.
BacktrackAlloc.NeedsRegAt(&self, v: u32, from: u32, to: u32): bool {
    sp := self.UsesIn(v, from, to)
    for x in sp.lo..sp.hi {
        if self.uses[x].req == BtaReq.Reg {
            return true
        }
    }
    return false
}

// True when the cuts `[x, y)` hold a use.
BacktrackAlloc.CutsHaveUses(&self, x: int, y: int): bool {
    for z in x..y {
        r := self.cuts[z].lr
        sp := self.UsesIn(r.vreg, r.from, r.to)
        if sp.hi > sp.lo {
            return true
        }
    }
    return false
}

// Puts the ranges in `pieces` (sorted) in a spilled bundle of spill set `set`.
BacktrackAlloc.SpillPieces(mut self, f: &helios_ir.MachFunc, set: u32): layout.CompileError!void {
    if self.pieces.Len() == 0 {
        return
    }
    at := Trunc[u32](self.lrs.Len())
    for x in 0..self.pieces.Len() {
        self.lrs.Push(self.pieces[x]) else { fail BtaOom() }
    }
    b := try self.AddBundle(at, Trunc[u32](self.pieces.Len()), set)
    try self.Weigh(f, b)
    try self.SpillWhole(b)
}

// Computes bundle `b`'s class, needs, hint, weight and priority (see the file comment).
BacktrackAlloc.Weigh(mut self, f: &helios_ir.MachFunc, b: u32): layout.CompileError!void {
    bd := self.bundles[int(b)]
    if bd.n == 0 {
        fail BtaBad()
    }
    var len: u64 = 0
    var sum: u64 = 0
    sum_cap := u64(1) << 47
    var needs := false
    var hint := BtaNoReg
    var no_spill := false
    for k in 0..bd.n {
        r := self.lrs[int(bd.at + k)]
        len += u64(r.to - r.from)
        rep := f.VregAt(r.vreg).rep
        if rep == helios_ir.Rep.Addr || rep == helios_ir.Rep.Vec {
            no_spill = true
        }
        sp := self.UsesIn(r.vreg, r.from, r.to)
        for x in sp.lo..sp.hi {
            u := self.uses[x]
            w_use := u64(1) << (2 * u64(self.depth[int(self.inst_block[int(u.point >> 1)])]))
            if sum <= sum_cap - w_use {
                sum += w_use
            } else {
                sum = sum_cap
            }
            if u.req == BtaReq.Reg {
                needs = true
            }
            if hint == BtaNoReg {
                op := f.Operands(u.point >> 1)[int(u.k)]
                if u.req == BtaReq.Fixed {
                    hint = BtaLocReg(op.loc)
                } else if op.constraint == helios_ir.Constraint.Reuse {
                    in_op := f.Operands(u.point >> 1)[int(op.aux)]
                    if in_op.constraint == helios_ir.Constraint.Fixed {
                        hint = BtaLocReg(in_op.loc)
                    }
                }
            }
        }
    }
    first := self.lrs[int(bd.at)]
    last := self.lrs[int(bd.at + bd.n - 1)]
    // A constant's piece always needs its register (it exists for a register use or the def).
    if self.IsRemat(first.vreg) {
        needs = true
    }
    minimal := last.to <= (first.from & ~u32(1)) + 2
    var weight := BtaMinimal
    if !minimal || !needs {
        weight = BtaNoSpill
        if !no_spill {
            w := sum * 65536 / (if len == 0 { u64(1) } else { len })
            weight = if w > u64(BtaMaxNormal) { BtaMaxNormal } else { Trunc[u32](w) }
        }
    }
    self.bundles[int(b)].class = f.VregAt(first.vreg).class
    self.bundles[int(b)].needs_reg = needs
    self.bundles[int(b)].minimal = minimal
    self.bundles[int(b)].no_spill = no_spill
    self.bundles[int(b)].hint = hint
    self.bundles[int(b)].weight = weight
    self.bundles[int(b)].prio = if len > 0xFFFF_FFFF { 0xFFFF_FFFF } else { Trunc[u32](len) }
}

// Weighs bundle `b` and puts it in the queue.
BacktrackAlloc.Enqueue(mut self, f: &helios_ir.MachFunc, b: u32): layout.CompileError!void {
    try self.Weigh(f, b)
    self.bundles[int(b)].state = BtaState.Queued
    try self.HeapPush(b)
}

// Puts bundle `b` in its spill set's slot (an `Addr` or `Vec` bundle cannot be spilled, and no slot is 32 bytes).
BacktrackAlloc.SpillWhole(mut self, b: u32): layout.CompileError!void {
    bd := self.bundles[int(b)]
    if bd.no_spill {
        // OCT: Unsupported (an Addr must be recomputed from its index rather than spilled).
        fail BtaUnsupported()
    }
    if bd.needs_reg || bd.spillset == BtaNone {
        fail BtaBad()
    }
    self.bundles[int(b)].state = BtaState.Spilled
    self.stats.spills += 1
}

// The pieces of rematerialized constant `v`: one minimal bundle per instruction where it is defined
// or needs a register, loaded from the constant at that point (its other uses read the constant itself).
BacktrackAlloc.ConstPieces(mut self, f: &helios_ir.MachFunc, v: u32): layout.CompileError!void {
    sp := BtaSpan(lo: int(self.use_at[int(v)]), hi: int(self.use_at[int(v) + 1]))
    var x := sp.lo
    for x < sp.hi {
        i := self.uses[x].point >> 1
        var lo := BtaNone
        var hi: u32 = 0
        for x < sp.hi && self.uses[x].point >> 1 == i {
            u := self.uses[x]
            x += 1
            // A fixed or stack def or use is an overlay; any other def needs a register, as does a `Reg` use.
            if u.req == BtaReq.Fixed || u.req == BtaReq.Stack || (!u.def && u.req != BtaReq.Reg) {
                continue
            }
            from := if u.def && (u.point & 1) == 1 { i * 2 + 1 } else { i * 2 }
            to := if u.def || (u.point & 1) == 1 { i * 2 + 2 } else { i * 2 + 1 }
            if from < lo {
                lo = from
            }
            if to > hi {
                hi = to
            }
        }
        if lo == BtaNone {
            continue
        }
        at := Trunc[u32](self.lrs.Len())
        self.lrs.Push(BtaLR(from: lo, to: hi, vreg: v)) else { fail BtaOom() }
        b := try self.AddBundle(at, 1, BtaNone)
        try self.Enqueue(f, b)
    }
}

// ---- The queue: a binary heap of bundle ids, longest first, then lowest id ----

// True when bundle `x` comes before bundle `y`.
BacktrackAlloc.QueuedBefore(&self, x: u32, y: u32): bool {
    px := self.bundles[int(x)].prio
    py := self.bundles[int(y)].prio
    return px > py || (px == py && x < y)
}

// Pushes bundle `b`.
BacktrackAlloc.HeapPush(mut self, b: u32): layout.CompileError!void {
    self.heap.Push(b) else { fail BtaOom() }
    var k := self.heap.Len() - 1
    for k > 0 {
        p := (k - 1) / 2
        if !self.QueuedBefore(self.heap[k], self.heap[p]) {
            break
        }
        t := self.heap[k]
        self.heap[k] = self.heap[p]
        self.heap[p] = t
        k = p
    }
}

// Pops the first bundle, or none.
BacktrackAlloc.HeapPop(mut self): ?u32 {
    n := self.heap.Len()
    if n == 0 {
        return none
    }
    top := self.heap[0]
    last := self.heap.Pop() else { return none }
    if n == 1 {
        return some(top)
    }
    self.heap[0] = last
    var k := 0
    m := n - 1
    for {
        l := 2 * k + 1
        if l >= m {
            break
        }
        var c := l
        if l + 1 < m && self.QueuedBefore(self.heap[l + 1], self.heap[l]) {
            c = l + 1
        }
        if !self.QueuedBefore(self.heap[c], self.heap[k]) {
            break
        }
        t := self.heap[k]
        self.heap[k] = self.heap[c]
        self.heap[c] = t
        k = c
    }
    return some(top)
}

// ---- Splitting ----

// True when bundle `b` may be split at point `p` (see `bta.mk`'s first rule): strictly inside its span, inside a
// range at an even point, or in a real gap between two ranges (touching ranges of two vregs, a move's or a
// two-address def's, stay together).
BacktrackAlloc.CanSplitAt(&self, b: u32, p: u32): bool {
    bd := self.bundles[int(b)]
    at := int(bd.at)
    n := int(bd.n)
    if p <= self.lrs[at].from || p >= self.lrs[at + n - 1].to {
        return false
    }
    var lo := 0
    var hi := n
    for lo < hi {
        mid := (lo + hi) / 2
        if self.lrs[at + mid].to <= p {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    r := self.lrs[at + lo]
    if r.from < p {
        // Only an even point: a piece placed from an odd point `2i + 1` would be probed from there, missing a
        // clobber at i and a value still read from its register at `2i`, where its copy runs. Odd starts come only
        // from the call pre-split and minimal-split remainders, which go to slots.
        return (p & 1) == 0
    }
    return self.lrs[at + lo - 1].to < r.from
}

// A legal split point of bundle `b` at `want` or just before it, leaving a first piece with room (more than one
// point: a smaller step would creep forward a point per split), or BtaNone.
BacktrackAlloc.SplitPoint(&self, b: u32, want: u32): u32 {
    from := self.lrs[int(self.bundles[int(b)].at)].from
    if want == BtaNone || want <= from + 1 {
        return BtaNone
    }
    if self.CanSplitAt(b, want) {
        return want
    }
    if want - 1 > from + 1 && self.CanSplitAt(b, want - 1) {
        return want - 1
    }
    return BtaNone
}

// Splits bundle `b` at legal point `p` into two bundles of its spill set, both queued.
BacktrackAlloc.SplitAt(mut self, f: &helios_ir.MachFunc, b: u32, p: u32): layout.CompileError!void {
    bd := self.bundles[int(b)]
    self.bundles[int(b)].state = BtaState.Dead
    self.stats.splits += 1
    at1 := Trunc[u32](self.lrs.Len())
    var k: u32 = 0
    for k < bd.n && self.lrs[int(bd.at + k)].from < p {
        r := self.lrs[int(bd.at + k)]
        self.lrs.Push(BtaLR(from: r.from, to: if r.to > p { p } else { r.to }, vreg: r.vreg)) else { fail BtaOom() }
        k += 1
    }
    n1 := Trunc[u32](self.lrs.Len()) - at1
    at2 := Trunc[u32](self.lrs.Len())
    if k > 0 && self.lrs[int(bd.at + k - 1)].to > p {
        r := self.lrs[int(bd.at + k - 1)]
        self.lrs.Push(BtaLR(from: p, to: r.to, vreg: r.vreg)) else { fail BtaOom() }
    }
    for k < bd.n {
        r := self.lrs[int(bd.at + k)]
        self.lrs.Push(r) else { fail BtaOom() }
        k += 1
    }
    n2 := Trunc[u32](self.lrs.Len()) - at2
    b1 := try self.AddBundle(at1, n1, bd.spillset)
    b2 := try self.AddBundle(at2, n2, bd.spillset)
    try self.Enqueue(f, b1)
    try self.Enqueue(f, b2)
}

// Splits bundle `b` into one minimal bundle per instruction where it needs a register (queued), and puts the rest in
// its slot (what cannot be split further gets a stack slot).
BacktrackAlloc.SplitMinimal(mut self, f: &helios_ir.MachFunc, b: u32): layout.CompileError!void {
    bd := self.bundles[int(b)]
    try self.Spend(int(bd.n))
    self.bundles[int(b)].state = BtaState.Dead
    self.stats.minimal_splits += 1
    self.pieces.Clear()
    // The minimal pieces, grouped into one bundle per instruction as they are found (ranges come in order).
    var group_at := BtaNone
    var group_inst := BtaNone
    for k in 0..bd.n {
        r := self.lrs[int(bd.at + k)]
        var pos := r.from
        sp := self.UsesIn(r.vreg, r.from, r.to)
        var x := sp.lo
        for x < sp.hi {
            i := self.uses[x].point >> 1
            var hi: u32 = 0
            for x < sp.hi && self.uses[x].point >> 1 == i {
                u := self.uses[x]
                x += 1
                if u.req == BtaReq.Reg {
                    end := if u.def || (u.point & 1) == 1 { i * 2 + 2 } else { i * 2 + 1 }
                    if end > hi {
                        hi = end
                    }
                }
            }
            if hi == 0 {
                continue
            }
            lo := if r.from > i * 2 { r.from } else { i * 2 }
            if hi > r.to {
                hi = r.to
            }
            if pos < lo {
                self.pieces.Push(BtaLR(from: pos, to: lo, vreg: r.vreg)) else { fail BtaOom() }
            }
            pos = hi
            if group_inst != i {
                try self.CloseGroup(f, group_at, bd.spillset)
                group_at = Trunc[u32](self.lrs.Len())
                group_inst = i
            }
            self.lrs.Push(BtaLR(from: lo, to: hi, vreg: r.vreg)) else { fail BtaOom() }
        }
        if pos < r.to {
            self.pieces.Push(BtaLR(from: pos, to: r.to, vreg: r.vreg)) else { fail BtaOom() }
        }
    }
    try self.CloseGroup(f, group_at, bd.spillset)
    try self.SpillPieces(f, bd.spillset)
}

// Makes the ranges from `lrs[at]` to the end one queued bundle of spill set `set` (nothing when `at` is BtaNone).
BacktrackAlloc.CloseGroup(mut self, f: &helios_ir.MachFunc, at: u32, set: u32): layout.CompileError!void {
    if at == BtaNone {
        return
    }
    nb := try self.AddBundle(at, Trunc[u32](self.lrs.Len()) - at, set)
    try self.Enqueue(f, nb)
}
