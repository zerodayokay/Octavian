// Why: Pieces produced by splitting must be assigned physical registers or evicted/spilled while honoring fixed blockers and call clobbers.
// What: LsraOccupied, LsraScan, and Lsra methods SortUnit, GroupFixed, NextUse, FixedBusy, Assign, ScanUnit, Pick, PartnerRegs, MultiCost, Blocked, and Spill.
// How: Walks Reg and Free pieces by start point, preferring predecessor and phi-partner registers and caller-saved registers first, and evicting or spilling by farthest next use when all compatible registers are occupied.

import helios_ir
import layout
import std.coll
import std.math

// The scan's lists.
view struct LsraScan {
    // The Reg and Free pieces by first point.
    order: List[u32]
    // The Fixed pieces by register, then by first point: register r's are `fixed[fixed_at[r]..fixed_at[r + 1]]`.
    fixed: List[u32]
    fixed_at: List[u32]
    // Per register, the first of its Fixed pieces not wholly before the current point.
    fcur: List[u32]
    active: List[u32]
    // Non-overlapping occupied spans of multi-span pieces, by register then exclusive end point.
    multi: coll.BTree[u64, LsraOccupied]
    // Registers with any indexed spans, and the latest end point ever indexed per register.
    indexed: u32
    last_end: [32]u32
    // Each vreg's phi partner (`LsraNone` for none) and the point where the partner's register counts.
    hint: List[u32]
    hint_at: List[u32]
}

struct LsraOccupied {
    from: u32
    piece: u32
}

// Empty lists in `a`.
LsraScan.New(a: &Arena): LsraScan from a {
    return LsraScan(
        order: List[u32].New(a),
        fixed: List[u32].New(a),
        fixed_at: List[u32].New(a),
        fcur: List[u32].New(a),
        active: List[u32].New(a),
        multi: coll.BTree[u64, LsraOccupied].New(a),
        indexed: 0,
        last_end: [0; 32],
        hint: List[u32].New(a),
        hint_at: List[u32].New(a),
    )
}

// Sizes the per-vreg lists for `f`.
LsraScan.Size(mut self, f: &helios_ir.MachFunc): layout.CompileError!void {
    self.hint.Resize(f.VregCount(), LsraNone) else { fail LsraOom() }
    self.hint_at.Resize(f.VregCount(), 0) else { fail LsraOom() }
}

// Records edge `e`'s phi partners (each argument and its parameter), keeping a vreg's first.
LsraScan.HintEdge(mut self, f: &helios_ir.MachFunc, e: u32) {
    ed := f.EdgeAt(e)
    pend := (f.BlockAt(ed.from).insts_at + f.BlockAt(ed.from).ninsts) * 2 - 1
    bf := f.BlockAt(ed.to).insts_at * 2
    args := f.EdgeArgs(e)
    for k, p in f.Params(ed.to) {
        a := args[k]
        if self.hint[int(a)] == LsraNone && a != p {
            self.hint[int(a)] = p
            self.hint_at[int(a)] = bf
        }
        if self.hint[int(p)] == LsraNone && a != p {
            self.hint[int(p)] = a
            self.hint_at[int(p)] = pend
        }
    }
}

// The register-set bit of a register location.
LsraBit(loc: helios_ir.Location): int {
    return int(math.TrailingZeros32(loc.Regs().bits))
}

// The location of register-set bit `r`.
LsraRegLoc(r: int): helios_ir.Location {
    if r < 16 {
        return helios_ir.Location.InGpr(Cast[helios_ir.Gpr](Trunc[u8](r)))
    }
    return helios_ir.Location.InXmm(Trunc[u8](r - 16))
}

// One unit: the pieces sorted by first point (counting sorts over points), and the Fixed pieces grouped by
// register. Two Fixed pieces sharing a register at one point are constraints no allocation meets.
// OCT: one unit of O(pieces + points) work.
Lsra.SortUnit(mut self): layout.CompileError!void {
    np := self.ps.pieces.Len()
    npoints := self.f.InstCount() * 2 + 2
    var count := self.a.Slice[u32](npoints + 1) else { fail LsraOom() }
    var fcount := self.a.Slice[u32](npoints + 1) else { fail LsraOom() }
    for p in self.ps.pieces.Items() {
        if p.kind == LsraKind.Fixed {
            fcount[int(p.from) + 1] += 1
        } else if p.kind != LsraKind.Slot {
            count[int(p.from) + 1] += 1
        }
    }
    for i in 0..npoints {
        count[i + 1] += count[i]
        fcount[i + 1] += fcount[i]
    }
    self.scan.order.Resize(int(count[npoints]), 0) else { fail LsraOom() }
    var byfrom := self.a.Slice[u32](int(fcount[npoints])) else { fail LsraOom() }
    for k in 0..np {
        p := self.ps.pieces[k]
        if p.kind == LsraKind.Fixed {
            byfrom[int(fcount[int(p.from)])] = Trunc[u32](k)
            fcount[int(p.from)] += 1
        } else if p.kind != LsraKind.Slot {
            self.scan.order[int(count[int(p.from)])] = Trunc[u32](k)
            count[int(p.from)] += 1
        }
    }
    try self.GroupFixed(byfrom[..])
    self.Next(LsraPhase.Scan)
}

// Groups the Fixed pieces `byfrom` (by first point) by register, keeping that order, and checks no two overlap.
Lsra.GroupFixed(mut self, byfrom: []u32): layout.CompileError!void {
    self.scan.fixed_at.Resize(33, 0) else { fail LsraOom() }
    self.scan.fcur.Resize(32, 0) else { fail LsraOom() }
    self.scan.fixed.Resize(byfrom.Len(), 0) else { fail LsraOom() }
    for k in byfrom {
        r := LsraBit(self.ps.pieces[int(k)].loc)
        if r >= 32 {
            fail LsraBad()
        }
        self.scan.fixed_at[r + 1] += 1
    }
    for r in 0..32 {
        self.scan.fixed_at[r + 1] += self.scan.fixed_at[r]
        self.scan.fcur[r] = self.scan.fixed_at[r]
    }
    for k in byfrom {
        r := LsraBit(self.ps.pieces[int(k)].loc)
        if r >= 32 {
            fail LsraBad()
        }
        at := int(self.scan.fcur[r])
        if at > int(self.scan.fixed_at[r]) && self.ps.pieces[int(self.scan.fixed[at - 1])].to > self.ps.pieces[int(k)].from {
            fail LsraBad()
        }
        self.scan.fixed[at] = k
        self.scan.fcur[r] += 1
    }
    for r in 0..32 {
        self.scan.fcur[r] = self.scan.fixed_at[r]
    }
}

// The first use of piece `k` at or after `pos`, or `LsraNone` when it has none left.
Lsra.NextUse(&self, k: u32, pos: u32): u32 {
    p := self.ps.pieces[int(k)]
    var lo := p.uses_at
    var hi := p.uses_at + p.nuses
    for lo < hi {
        mid := (lo + hi) / 2
        if self.ps.uses[int(mid)] < pos {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return if lo < p.uses_at + p.nuses { self.ps.uses[int(lo)] } else { LsraNone }
}

// The registers of `regs` a Fixed piece holds somewhere piece `k` lives.
Lsra.FixedBusy(mut self, k: u32, regs: u32): u32 {
    p := self.ps.pieces[int(k)]
    var busy: u32 = 0
    var left := regs
    for left != 0 {
        r := int(math.TrailingZeros32(left))
        left &= left - 1
        end := self.scan.fixed_at[r + 1]
        var c := self.scan.fcur[r]
        for c < end && self.ps.pieces[int(self.scan.fixed[int(c)])].to <= p.from {
            c += 1
        }
        self.scan.fcur[r] = c
        for span in self.ps.spans.Items()[int(p.ranges_at)..int(p.ranges_at + p.nranges)] {
            var lo := c
            var hi := end
            for lo < hi {
                mid := (lo + hi) / 2
                fp := self.ps.pieces[int(self.scan.fixed[int(mid)])]
                if fp.to <= span.from {
                    lo = mid + 1
                } else {
                    hi = mid
                }
            }
            c = lo
            if c >= end {
                break
            }
            if self.ps.pieces[int(self.scan.fixed[int(c)])].from < span.to {
                busy |= u32(1) << Trunc[u32](r)
                break
            }
        }
    }
    return busy
}

// The first index key whose occupied span might intersect `s`, and the first key of the next register.
// The indexed ranges for each register are disjoint, hence their begins and ends sort the same way.
LsraSpanKey(r: int, end: u32): u64 {
    return (Trunc[u64](r) << 32) | u64(end)
}

LsraScan.FirstMulti(&self, r: int, s: LsraSpan): ?u32 {
    if s.from >= self.last_end[r] {
        return none
    }
    var it := self.multi.Range(&LsraSpanKey(r, s.from + 1), &LsraSpanKey(r + 1, 0))
    if hit := it.Next() {
        if hit.value.from < s.to {
            return some(hit.value.piece)
        }
    }
    return none
}

// Records an assigned piece for subsequent interference queries.
Lsra.Assign(mut self, k: u32, r: int): layout.CompileError!void {
    self.ps.pieces[int(k)].loc = LsraRegLoc(r)
    p := self.ps.pieces[int(k)]
    if p.nranges == 1 {
        self.scan.active.Push(k) else { fail LsraOom() }
        return
    }
    self.scan.indexed |= u32(1) << Trunc[u32](r)
    if self.scan.last_end[r] < p.to {
        self.scan.last_end[r] = p.to
    }
    for s in self.ps.spans.Items()[int(p.ranges_at)..int(p.ranges_at + p.nranges)] {
        self.scan.multi.Set(LsraSpanKey(r, s.to), LsraOccupied(from: s.from, piece: k)) else { fail LsraOom() }
    }
}

// Removes entry `i` of `l` (the last one takes its place).
LsraDrop(l: mut List[u32], i: int) {
    l[i] = l[l.Len() - 1]
    _ = l.Pop()
}

// One unit: the next piece by first point gets a register or its slot.
Lsra.ScanUnit(mut self): layout.CompileError!void {
    if self.cursor >= self.scan.order.Len() {
        self.Next(LsraPhase.Slots)
        return
    }
    k := self.scan.order[self.cursor]
    self.cursor += 1
    p := self.ps.pieces[int(k)]
    var only := [LsraNone; 32]
    var busy: u32 = 0
    var i := 0
    for i < self.scan.active.Len() {
        q := self.scan.active[i]
        qp := self.ps.pieces[int(q)]
        if qp.to <= p.from {
            LsraDrop(mut self.scan.active, i)
        } else {
            only[LsraBit(qp.loc)] = q
            busy |= qp.loc.Regs().bits
            i += 1
        }
    }
    regs := LsraClassRegs(self.f.VregAt(p.vreg).class).bits & ~p.avoid
    cand := regs & ~self.FixedBusy(k, regs)
    var left := cand & ~busy & self.scan.indexed
    for left != 0 {
        r := int(math.TrailingZeros32(left))
        bit := u32(1) << Trunc[u32](r)
        left &= left - 1
        for s in self.ps.spans.Items()[int(p.ranges_at)..int(p.ranges_at + p.nranges)] {
            if self.scan.FirstMulti(r, s).IsSome() {
                busy |= bit
                break
            }
        }
    }
    free := cand & ~busy
    if free != 0 {
        try self.Assign(k, self.Pick(k, free))
    } else {
        try self.Blocked(k, cand, only)
    }
}

// The register piece `k` takes among `free`: its predecessor's, then its phi partner's, then its successor's fixed
// one, then the lowest caller-saved one, then the lowest.
Lsra.Pick(&self, k: u32, free: u32): int {
    p := self.ps.pieces[int(k)]
    if k > 0 {
        prev := self.ps.pieces[int(k) - 1]
        if prev.vreg == p.vreg && prev.loc.IsReg() && (prev.loc.Regs().bits & free) != 0 {
            return LsraBit(prev.loc)
        }
    }
    hint := self.PartnerRegs(p.vreg) & free
    if hint != 0 {
        return int(math.TrailingZeros32(hint))
    }
    if int(k) + 1 < self.ps.pieces.Len() {
        next := self.ps.pieces[int(k) + 1]
        if next.vreg == p.vreg && next.kind == LsraKind.Fixed && (next.loc.Regs().bits & free) != 0 {
            return LsraBit(next.loc)
        }
    }
    pref := free & ~helios_ir.CalleeSavedRegs(self.abi).bits
    return int(math.TrailingZeros32(if pref != 0 { pref } else { free }))
}

// The register (as register-set bits) vreg `v`'s phi partner has at the edge, or none: not scanned yet, or not in a
// register there.
Lsra.PartnerRegs(&self, v: u32): u32 {
    h := self.scan.hint[int(v)]
    if h == LsraNone {
        return 0
    }
    k := self.ps.At(h, self.scan.hint_at[int(v)])
    if k < 0 || self.ps.pieces[k].spilled || self.ps.pieces[k].kind == LsraKind.Slot {
        return 0
    }
    return self.ps.pieces[k].loc.Regs().bits
}

// The nearest next use among assigned multi-span pieces intersecting `p` in register `r`. Once a cost cannot
// improve on the current or best piece it does not matter how much lower it could go.
Lsra.MultiCost(&self, p: LsraPiece, r: int, cost: u32, threshold: ?u32): u32 {
    var best := cost
    if t := threshold {
        if best <= t {
            return best
        }
    }
    for s in self.ps.spans.Items()[int(p.ranges_at)..int(p.ranges_at + p.nranges)] {
        if s.from >= self.scan.last_end[r] {
            break
        }
        var it := self.scan.multi.Range(&LsraSpanKey(r, s.from + 1), &LsraSpanKey(r + 1, 0))
        for hit := it.Next() {
            // In a single span, a nearer use before this hit would already have appeared in an earlier hit.
            if hit.value.from >= s.to || (p.nranges == 1 && hit.value.from >= best) {
                break
            }
            n := self.NextUse(hit.value.piece, p.from)
            if n < best {
                best = n
                if t := threshold {
                    if n <= t {
                        return n
                    }
                }
            }
        }
    }
    return best
}

// No register of `cand` is free at this piece: choose the farthest of the current piece's next use and each
// register's nearest interference. Single-instruction Reg pieces are never spilled.
Lsra.Blocked(mut self, k: u32, cand: u32, only: [32]u32): layout.CompileError!void {
    p := self.ps.pieces[int(k)]
    var threshold: ?u32 = if p.kind == LsraKind.Free { some(self.NextUse(k, p.from)) } else { none }
    var best := -1
    var left := cand
    for left != 0 {
        r := int(math.TrailingZeros32(left))
        bit := u32(1) << Trunc[u32](r)
        left &= left - 1
        q := only[r]
        if q != LsraNone && self.ps.pieces[int(q)].kind == LsraKind.Reg {
            continue
        }
        var cost := if q == LsraNone { LsraNone } else { self.NextUse(q, p.from) }
        if (self.scan.indexed & bit) != 0 {
            cost = self.MultiCost(p, r, cost, threshold)
        }
        if t := threshold {
            if cost <= t {
                continue
            }
        }
        best = r
        threshold = some(cost)
        if cost == LsraNone {
            break
        }
    }
    if best < 0 {
        if p.kind != LsraKind.Free {
            fail LsraUnsupported()
        }
        self.ps.Spill(k)
        return
    }
    q := only[best]
    if q != LsraNone {
        self.ps.Spill(q)
        for i in 0..self.scan.active.Len() {
            if self.scan.active[i] == q {
                LsraDrop(mut self.scan.active, i)
                break
            }
        }
    }
    for at in int(p.ranges_at)..int(p.ranges_at + p.nranges) {
        s := self.ps.spans[at]
        for other := self.scan.FirstMulti(best, s) {
            op := self.ps.pieces[int(other)]
            for os in self.ps.spans.Items()[int(op.ranges_at)..int(op.ranges_at + op.nranges)] {
                _ = self.scan.multi.Remove(&LsraSpanKey(best, os.to))
            }
            self.ps.Spill(other)
        }
    }
    try self.Assign(k, best)
}

// Spills piece `q` whole, so no move across one of its holes needs a register again.
LsraPieces.Spill(mut self, q: u32) {
    self.pieces[int(q)].spilled = true
    self.pieces[int(q)].loc = helios_ir.Location.None()
}
