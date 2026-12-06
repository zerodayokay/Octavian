// Why: Piece splitting and register selection need O(1) queries for call clobbers and barriers over arbitrary instruction spans without per-(value, crossing) tables.
// What: LsraBarJs, LsraBarRef, LsraBarGpr, LsraBarXmm, LsraCall, LsraCats, LsraCatOf, LsraCatMask, LsraAvoidOf, LsraCross, and Lsra.FactsUnit.
// How: Records per-instruction avoid sets and barrier flags, builds next-barrier jump arrays per value category, and maintains a sparse OR table over clobbering instructions for O(1) span avoid queries.

import helios_ir
import layout
import std.math

// Barrier bits: the instruction is a JS call (a barrier for every value, J18).
const LsraBarJs: u8 = 1
// A safepoint or a call: a barrier for references (CT2.4).
const LsraBarRef: u8 = 2
// It clobbers every allocatable general register.
const LsraBarGpr: u8 = 4
// It clobbers every allocatable XMM register (a SysV shim).
const LsraBarXmm: u8 = 8
// Not a barrier: it is a call, so its clobbers do not bind its early uses (a callee reads its arguments first).
const LsraCall: u8 = 16

// The value categories: a general non-reference, a reference, a double or vector.
const LsraCats: int = 3

// The category of a value of representation `rep`.
LsraCatOf(rep: helios_ir.Rep): int {
    if rep.Class() == helios_ir.RegClass.Xmm {
        return 2
    }
    return if rep.IsReference() { 1 } else { 0 }
}

// The barrier bits that send a value of category `c` to its slot.
LsraCatMask(c: int): u8 {
    return match c {
        0 { LsraBarJs | LsraBarGpr }
        1 { LsraBarJs | LsraBarRef | LsraBarGpr }
        _ { LsraBarJs | LsraBarXmm }
    }
}

// What a value crossing instruction `ins` may not be in: its clobbers, a call's clobber set (J18, CT2.4), and the
// registers its fixed defs write.
LsraAvoidOf(ins: &helios_ir.MachInst, ops: []helios_ir.MachOperand, abi: helios_ir.Abi): helios_ir.RegSet {
    var s := ins.clobbers
    if (ins.flags & helios_ir.InstCallJs) != 0 {
        s = s.Union(helios_ir.JsCallClobbers())
    }
    if (ins.flags & helios_ir.InstCallShim) != 0 {
        s = s.Union(helios_ir.ShimCallClobbers(abi))
    }
    for o in ops {
        if o.kind != helios_ir.OperandKind.Use && o.constraint == helios_ir.Constraint.Fixed {
            s = s.Union(o.loc.Regs())
        }
    }
    return s
}

// The per-instruction facts (see the file comment).
view struct LsraCross {
    n: int
    avoid: List[u32]
    bar: List[u8]
    // `next[c * (n + 1) + i]`, `LsraNone` past the last.
    next: List[u32]
    rank: List[u32]
    // `tab[k * m + x]`: the OR of the avoid sets of clobbering instructions x to x + 2^k - 1 (0 past the end).
    tab: List[u32]
    m: int
}

// Empty facts in `a`.
LsraCross.New(a: &Arena): LsraCross from a {
    return LsraCross(n: 0, avoid: List[u32].New(a), bar: List[u8].New(a), next: List[u32].New(a), rank: List[u32].New(a), tab: List[u32].New(a), m: 0)
}

// Appends the next instruction's facts (instructions in order).
LsraCross.Add(mut self, ins: &helios_ir.MachInst, ops: []helios_ir.MachOperand, abi: helios_ir.Abi): layout.CompileError!void {
    avoid := LsraAvoidOf(ins, ops, abi)
    js := (ins.flags & helios_ir.InstCallJs) != 0
    call := js || (ins.flags & helios_ir.InstCallShim) != 0
    var b: u8 = 0
    if js {
        b |= LsraBarJs
    }
    if call || (ins.flags & helios_ir.InstSafepoint) != 0 {
        b |= LsraBarRef
    }
    if avoid.Covers(LsraClassRegs(helios_ir.RegClass.General)) {
        b |= LsraBarGpr
    }
    if avoid.Covers(LsraClassRegs(helios_ir.RegClass.Xmm)) {
        b |= LsraBarXmm
    }
    if call {
        b |= LsraCall
    }
    self.rank.Push(Trunc[u32](self.tab.Len())) else { fail LsraOom() }
    if !avoid.IsEmpty() {
        self.tab.Push(avoid.bits) else { fail LsraOom() }
    }
    self.avoid.Push(avoid.bits) else { fail LsraOom() }
    self.bar.Push(b) else { fail LsraOom() }
}

// Ends the facts once every instruction is added: the last rank, the table's upper levels and the next-barrier
// lists.
// OCT: one unit of O(instructions + m log m) work.
LsraCross.Finish(mut self): layout.CompileError!void {
    self.n = self.avoid.Len()
    m := self.tab.Len()
    self.m = m
    self.rank.Push(Trunc[u32](m)) else { fail LsraOom() }
    var w := 1
    for w * 2 <= m {
        below := self.tab.Len() - m
        for x in 0..m {
            hi := if x + w < m { self.tab[below + x + w] } else { 0 }
            self.tab.Push(self.tab[below + x] | hi) else { fail LsraOom() }
        }
        w *= 2
    }
    n := self.n
    self.next.Resize(LsraCats * (n + 1), LsraNone) else { fail LsraOom() }
    for c in 0..LsraCats {
        mask := LsraCatMask(c)
        at := c * (n + 1)
        var i := n
        for i > 0 {
            i -= 1
            self.next[at + i] = if (self.bar[i] & mask) != 0 { Trunc[u32](i) } else { self.next[at + i + 1] }
        }
    }
}

// True when an instruction of `[ja, jb)` is a barrier for a value of category `c`.
LsraCross.BarrierIn(&self, c: int, ja: u32, jb: u32): bool {
    return self.next[c * (self.n + 1) + int(ja)] < jb
}

// The registers a value crossing any instruction of `[ja, jb)` may not hold.
LsraCross.AvoidOver(&self, ja: u32, jb: u32): u32 {
    l := int(self.rank[int(ja)])
    r := int(self.rank[int(jb)])
    if l >= r {
        return 0
    }
    k := 31 - math.LeadingZeros32(Trunc[u32](r - l))
    at := k * self.m
    return self.tab[at + l] | self.tab[at + r - (1 << k)]
}

// The registers a value crossing a point of `[s, t)` may not hold (the instructions whose late point lies there).
LsraCross.AvoidIn(&self, s: u32, t: u32): u32 {
    return self.AvoidOver(s >> 1, t >> 1)
}

// What an early use at instruction `j` may not be in: a non-call's clobbers and fixed defs (a divisor is read after
// `cdq` writes `rdx`); nothing for a call.
LsraCross.UseAvoid(&self, j: u32): u32 {
    return if (self.bar[int(j)] & LsraCall) != 0 { 0 } else { self.avoid[int(j)] }
}

// True when instruction `j` sends a value of category `c` in register set `regs` to its slot as it crosses: a barrier
// for it, or a writer of its register.
LsraCross.Evicts(&self, j: u32, c: int, regs: u32): bool {
    return (self.bar[int(j)] & LsraCatMask(c)) != 0 || (self.avoid[int(j)] & regs) != 0
}

// One unit of the facts: block `cursor`'s instructions (blocks hold consecutive instructions, so this adds them in
// order).
Lsra.FactsUnit(mut self): layout.CompileError!void {
    nb := self.f.BlockCount()
    if self.cursor >= nb {
        try self.cross.Finish()
        self.Next(LsraPhase.Walk)
        return
    }
    b := Trunc[u32](self.cursor)
    self.cursor += 1
    blk := *self.f.BlockAt(b)
    for ii in 0..int(blk.ninsts) {
        i := blk.insts_at + Trunc[u32](ii)
        try self.cross.Add(self.f.InstAt(i), self.f.Operands(i), self.abi)
    }
}
