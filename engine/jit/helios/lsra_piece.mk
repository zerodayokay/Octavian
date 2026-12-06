// Why: Before scanning, each vreg's lifetime intervals must be partitioned into uniform allocation pieces around defs, fixed operands, and call barriers.
// What: LsraKind, LsraSpan, LsraPiece, LsraPieces, LsraCut, and Lsra.PiecesUnit plus splitting helpers.
// How: Splits lifetimes at defs, fixed register constraints, Stack uses, and barriers (JS calls or safepoints/shims for references), leaving values in slots across barriers until their next non-frame-state use.

import helios_ir
import layout

// What a piece holds its value in.
enum LsraKind: u8 {
    // A def or a register-only use, in a register the scan picks.
    Reg
    // A fixed def's or use's register (`LsraPiece.loc`).
    Fixed
    // A register the scan picks, or the slot.
    Free
    // The slot (or the constant).
    Slot
}

// One clipped range of a piece.
struct LsraSpan {
    from: u32
    to: u32
}

// One piece (see the file comment).
struct LsraPiece {
    vreg: u32
    // The first point and the point past the last.
    from: u32
    to: u32
    // Its ranges: `spans[ranges_at..ranges_at + nranges]`.
    ranges_at: u32
    nranges: u32
    // Its use points, increasing: `uses[uses_at..uses_at + nuses]`.
    uses_at: u32
    nuses: u32
    // Registers it may not hold (the clobbers of what it crosses), as register-set bits.
    avoid: u32
    // Its location: Fixed's register, or the register the scan gave a Def or Free piece.
    loc: helios_ir.Location
    kind: LsraKind
    // A Free piece the scan put in the slot.
    spilled: bool
}

// Every vreg's pieces, contiguous per vreg in point order.
view struct LsraPieces {
    pieces: List[LsraPiece]
    spans: List[LsraSpan]
    uses: List[u32]
    // The first piece of each vreg (one more entry: the end).
    first: List[u32]
    // The vreg's slot is its constant.
    konst_home: List[bool]
}

// Empty lists in `a`.
LsraPieces.New(a: &Arena): LsraPieces from a {
    return LsraPieces(pieces: List[LsraPiece].New(a), spans: List[LsraSpan].New(a), uses: List[u32].New(a), first: List[u32].New(a), konst_home: List[bool].New(a))
}

// Sizes the per-vreg lists for `f`.
LsraPieces.Size(mut self, f: &helios_ir.MachFunc): layout.CompileError!void {
    self.first.Resize(f.VregCount() + 1, 0) else { fail LsraOom() }
    self.konst_home.Resize(f.VregCount(), false) else { fail LsraOom() }
}

// The pieces of vreg `v`.
LsraPieces.Of(&self, v: u32): []LsraPiece from self {
    return self.pieces.Items()[int(self.first[int(v)])..int(self.first[int(v) + 1])]
}

// The index of the piece of vreg `v` that point `pt` lies in (a binary search over its pieces), or -1.
LsraPieces.At(&self, v: u32, pt: u32): int {
    var lo := int(self.first[int(v)])
    end := int(self.first[int(v) + 1])
    var hi := end
    for lo < hi {
        mid := (lo + hi) / 2
        if self.pieces[mid].to <= pt {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    if lo >= end || self.pieces[lo].from > pt {
        return -1
    }
    piece := self.pieces[lo]
    if piece.nranges == 1 {
        return lo
    }
    var first := piece.ranges_at
    last := first + piece.nranges
    var stop := last
    for first < stop {
        mid := (first + stop) / 2
        if self.spans[int(mid)].to <= pt {
            first = mid + 1
        } else {
            stop = mid
        }
    }
    return if first < last && self.spans[int(first)].from <= pt { lo } else { -1 }
}

// The builder's state for one vreg: the open piece and two cursors into the vreg's ranges.
struct LsraCut {
    v: u32
    // The vreg's slot is its constant.
    konst: bool
    // Its value category (lsra_cross.mk): which crossings are barriers for it.
    cat: int
    open: bool
    // The open piece is a fixed use's, its end decided at the next point.
    fixed_use: bool
    // End of a register required at both points of one instruction, or zero.
    reg_end: u32
    kind: LsraKind
    from: u32
    loc: helios_ir.Location
    avoid: u32
    uses_at: u32
    // The first range not wholly before the open piece (CutClose's cursor).
    rc: u32
    // The first range not wholly before `upto` (the crossing search's cursor).
    xr: u32
    // Every crossing at a point below `upto` is applied.
    upto: u32
}

// One unit: vreg `cursor`'s pieces, from its events in point order.
Lsra.PiecesUnit(mut self): layout.CompileError!void {
    nv := self.f.VregCount()
    if self.cursor >= nv {
        self.ps.first[nv] = Trunc[u32](self.ps.pieces.Len())
        self.Next(LsraPhase.Sort)
        return
    }
    v := Trunc[u32](self.cursor)
    self.cursor += 1
    self.ps.first[int(v)] = Trunc[u32](self.ps.pieces.Len())
    head := self.iv.range_head[int(v)]
    if head == LsraNone {
        return
    }
    vr := *self.f.VregAt(v)
    // Vector ranges need wider spill homes than this scalar scan provides.
    if vr.rep == helios_ir.Rep.Vec {
        fail LsraUnsupported()
    }
    konst := vr.konst != helios_ir.NoConst && !self.iv.has_stack[int(v)]
    self.ps.konst_home[int(v)] = konst
    var c := LsraCut(v: v, konst: konst, cat: LsraCatOf(vr.rep), open: false, fixed_use: false, reg_end: 0, kind: LsraKind.Free, from: 0, loc: helios_ir.Location.None(), avoid: 0, uses_at: 0, rc: head, xr: head, upto: 0)
    var e := self.iv.event_head[int(v)]
    for e != LsraNone {
        ev := self.iv.events[int(e)]
        // The crossings before the event; a late use's own instruction's crossing comes first.
        try self.CutTo(mut c, ev.point, ev.point + (ev.point & 1))
        try self.CutEvent(mut c, &ev)
        e = ev.next
    }
    end := self.iv.range_end[int(v)]
    try self.CutTo(mut c, end, end)
    try self.CutClose(mut c, end)
}

// The kind a vreg goes on in after its def or a fixed use: a register's stretch, or its constant.
LsraCut.Rest(&self): LsraKind {
    return if self.konst { LsraKind.Slot } else { LsraKind.Free }
}

// Opens a piece of kind `kind` at `from` (in `loc` for Fixed).
Lsra.CutOpen(&self, c: mut LsraCut, kind: LsraKind, from: u32, loc: helios_ir.Location) {
    c.open = true
    c.fixed_use = false
    c.reg_end = 0
    c.kind = kind
    c.from = from
    c.loc = loc
    c.avoid = 0
    c.uses_at = Trunc[u32](self.ps.uses.Len())
}

// Closes the open piece at `to` and opens one of kind `kind` there (no location: Free or Slot).
Lsra.CutSwitch(mut self, c: mut LsraCut, to: u32, kind: LsraKind): layout.CompileError!void {
    try self.CutClose(c, to)
    self.CutOpen(c, kind, to, helios_ir.Location.None())
}

// Closes the open piece at `to`: its span `[from, to)` clipped to the vreg's ranges (adjacent ranges merged), and a
// Free piece's avoid set completed with the clobbers of every instruction it crosses; a piece with nothing live is
// dropped.
Lsra.CutClose(mut self, c: mut LsraCut, to: u32): layout.CompileError!void {
    if !c.open {
        return
    }
    c.open = false
    from := c.from
    at := self.ps.spans.Len()
    for c.rc != LsraNone && self.iv.ranges[int(c.rc)].to <= from {
        c.rc = self.iv.ranges[int(c.rc)].next
    }
    var r := c.rc
    var avoid := c.avoid
    for r != LsraNone && self.iv.ranges[int(r)].from < to {
        rg := self.iv.ranges[int(r)]
        s := if rg.from > from { rg.from } else { from }
        t := if rg.to < to { rg.to } else { to }
        if s < t {
            if c.kind == LsraKind.Free {
                avoid |= self.cross.AvoidIn(s, t)
            }
            n := self.ps.spans.Len()
            if n > at && self.ps.spans[n - 1].to == s {
                self.ps.spans[n - 1].to = t
            } else {
                self.ps.spans.Push(LsraSpan(from: s, to: t)) else { fail LsraOom() }
            }
        }
        if rg.to > to {
            break
        }
        r = rg.next
    }
    c.rc = r
    n := self.ps.spans.Len()
    if n == at {
        self.ps.uses.Truncate(int(c.uses_at))
        return
    }
    p := LsraPiece(
        vreg: c.v,
        from: self.ps.spans[at].from,
        to: self.ps.spans[n - 1].to,
        ranges_at: Trunc[u32](at),
        nranges: Trunc[u32](n - at),
        uses_at: c.uses_at,
        nuses: Trunc[u32](self.ps.uses.Len()) - c.uses_at,
        avoid: avoid,
        loc: c.loc,
        kind: c.kind,
        spilled: false,
    )
    self.ps.pieces.Push(p) else { fail LsraOom() }
}

// Applies what lies before an event at `p`: the end of an open fixed use's piece, and every crossing at a point
// below `bound` (the event's point, or past it for a late use, whose instruction's crossing comes first).
Lsra.CutTo(mut self, c: mut LsraCut, p: u32, bound: u32): layout.CompileError!void {
    if c.reg_end != 0 && p >= c.reg_end {
        try self.CutSwitch(c, c.reg_end, c.Rest())
    }
    if c.open && c.fixed_use {
        try self.CutFixedEnd(c, p, bound)
    }
    if c.open && c.kind == LsraKind.Free && bound > c.upto {
        lo := if c.from > c.upto { c.from } else { c.upto }
        if self.MeetsBarrier(c, lo, bound) {
            // The register is given up after the last use before the barrier (or at once with no use).
            n := self.ps.uses.Len()
            t := if n > int(c.uses_at) { self.ps.uses[n - 1] + 1 } else { c.from }
            try self.CutSwitch(c, t, LsraKind.Slot)
        }
    }
    if bound > c.upto {
        c.upto = bound
    }
}

// Ends an open fixed use's piece (at point f) once the next event, at `p`, is past its instruction: a constant's at
// f + 1 (its uses elsewhere read the constant); a value its instruction clobbers, writes or must cross in its slot
// (a call's argument live after it) at f + 1, into the slot; else at f + 2 (the register survived the instruction).
Lsra.CutFixedEnd(mut self, c: mut LsraCut, p: u32, bound: u32): layout.CompileError!void {
    f := c.from
    if c.konst {
        if p >= f + 1 {
            try self.CutSwitch(c, f + 1, LsraKind.Slot)
        }
        return
    }
    if bound > f + 1 && self.LiveAt(c, f + 1) && self.cross.Evicts(f >> 1, c.cat, c.loc.Regs().bits) {
        try self.CutSwitch(c, f + 1, LsraKind.Slot)
        return
    }
    if p >= f + 2 {
        try self.CutSwitch(c, f + 2, LsraKind.Free)
    }
}

// True when the vreg lives at point `q`, a late point no later search goes below (the cursor moves past the ranges
// before it).
Lsra.LiveAt(&self, c: mut LsraCut, q: u32): bool {
    for c.xr != LsraNone && self.iv.ranges[int(c.xr)].to <= q {
        c.xr = self.iv.ranges[int(c.xr)].next
    }
    return c.xr != LsraNone && self.iv.ranges[int(c.xr)].from <= q
}

// True when the vreg crosses a barrier for it at a late point of `[lo, hi)`: one next-barrier lookup per range.
Lsra.MeetsBarrier(&self, c: mut LsraCut, lo: u32, hi: u32): bool {
    for c.xr != LsraNone && self.iv.ranges[int(c.xr)].to <= lo {
        c.xr = self.iv.ranges[int(c.xr)].next
    }
    var r := c.xr
    for r != LsraNone {
        rg := self.iv.ranges[int(r)]
        if rg.from >= hi {
            return false
        }
        s := if rg.from > lo { rg.from } else { lo }
        t := if rg.to < hi { rg.to } else { hi }
        // The instructions whose late point lies in [s, t).
        if (s >> 1) < (t >> 1) && self.cross.BarrierIn(c.cat, s >> 1, t >> 1) {
            return true
        }
        if rg.to >= hi {
            return false
        }
        r = rg.next
    }
    return false
}

// Applies event `ev` to the builder.
Lsra.CutEvent(mut self, c: mut LsraCut, ev: &LsraEvent): layout.CompileError!void {
    p := ev.point
    match ev.kind {
        .Def {
            // OCT: 5.12 step 4 calls the call splits O1's only splitting; the cuts at a def and at fixed uses are
            // its fixed intervals (step 2) seen from the value's side: a def's piece needs a register and is never
            // spilled (the lifted defs are `Reg`), so "spilled whole" (step 3) spills one Free piece.
            fixed := ev.need == LsraNeed.Fixed
            self.CutOpen(c, if fixed { LsraKind.Fixed } else { LsraKind.Reg }, p, if fixed { LsraRegLoc(int(ev.reg)) } else { helios_ir.Location.None() })
            try self.CutSwitch(c, p + 1, c.Rest())
        }
        .Param {
            self.CutOpen(c, c.Rest(), p, helios_ir.Location.None())
        }
        .Use {
            try self.CutUse(c, ev)
        }
    }
}

// A use: constrained registers get their own piece; a slot use moves to the slot; an early use after a barrier
// reloads; a frame-state mention reads where the value is.
Lsra.CutUse(mut self, c: mut LsraCut, ev: &LsraEvent): layout.CompileError!void {
    p := ev.point
    match ev.need {
        .Fixed {
            try self.CutClose(c, p)
            self.CutOpen(c, LsraKind.Fixed, p, LsraRegLoc(int(ev.reg)))
            c.fixed_use = true
        }
        .LateReg | .LateFixed {
            j := p >> 1
            if self.cross.BarrierIn(c.cat, j, j + 1) {
                fail LsraUnsupported()
            }
            fixed := ev.need == LsraNeed.LateFixed
            loc := if fixed { LsraRegLoc(int(ev.reg)) } else { helios_ir.Location.None() }
            avoid := self.cross.avoid[int(j)]
            if fixed && (loc.Regs().bits & avoid) != 0 {
                fail LsraUnsupported()
            }
            try self.CutClose(c, p)
            self.CutOpen(c, if fixed { LsraKind.Fixed } else { LsraKind.Reg }, p, loc)
            c.reg_end = p + 2
            c.avoid = avoid
        }
        .Stack {
            if c.reg_end != 0 {
                fail LsraUnsupported()
            }
            if !c.open || c.kind != LsraKind.Slot {
                try self.CutSwitch(c, p, LsraKind.Slot)
            }
        }
        .Any {
            if !c.open {
                self.CutOpen(c, c.Rest(), p, helios_ir.Location.None())
            }
            // OCT: reloading at the next use treats a frame-state mention as no use: the exit reads its recipe
            // directly from the slot, so a reload there would only add an unnecessary load and register.
            if c.kind == LsraKind.Slot && !c.konst && !ev.state && (p & 1) == 0 {
                try self.CutSwitch(c, p, LsraKind.Free)
            }
            if c.kind == LsraKind.Free {
                if !ev.state {
                    self.ps.uses.Push(p) else { fail LsraOom() }
                }
                // An early use's register must survive a non-call's clobbers (a divisor is read after `cdq`).
                if (p & 1) == 0 {
                    c.avoid |= self.cross.UseAvoid(p >> 1)
                }
            }
        }
    }
}
