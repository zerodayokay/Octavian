// Why: Both Helios register allocators need to turn simultaneous edge or split-point moves into sequential machine moves without clobbering live sources.
// What: PmoveResolver (New, Resolve).
// How: Emits moves whose destination is not read by another pending move first, breaks cycles with scratch registers r11 (general) and xmm15 (XMM/Vec), and emits constant-source moves last while reusing internal scratch lists.

import helios_ir
import layout

/// The resolver's reusable state, in a compile's arena.
export view struct PmoveResolver {
    pending: List[helios_ir.MachMove]
    consts: List[helios_ir.MachMove]
}

/// A resolver whose lists live in `a`.
export PmoveResolver.New(a: &Arena): PmoveResolver from a {
    return PmoveResolver(pending: List[helios_ir.MachMove].New(a), consts: List[helios_ir.MachMove].New(a))
}

// The error of a move set that is not a parallel move: two moves to one destination, a scratch or pinned register
// named by the allocator, a destination that is a constant or none.
PmoveBad(): layout.CompileError {
    return layout.CompileError.Internal()
}

// The scratch register a value of `rep` is saved in while its cycle unwinds.
PmoveSaveScratch(rep: helios_ir.Rep): helios_ir.Location {
    if rep.Class() == helios_ir.RegClass.Xmm {
        return helios_ir.Location.InXmm(helios_ir.XmmScratch)
    }
    return helios_ir.Location.InGpr(helios_ir.Gpr.R11)
}

// True when `loc` is a scratch register, or a pinned one (rsp, rbp, r14, r15), which no move may read or write.
PmoveIsReserved(loc: helios_ir.Location): bool {
    return !loc.Regs().Intersect(helios_ir.ScratchRegs().Union(helios_ir.PinnedRegs())).IsEmpty()
}

/// Appends to `out` a sequence of moves with the effect of `moves` done at once (see the file comment). A move
/// whose source is its destination is dropped. Fails, leaving `out` partly written, on a set that is no parallel
/// move (two moves to one destination, a scratch or pinned register in the input, a destination that is a constant).
export PmoveResolver.Resolve(mut self, moves: []helios_ir.MachMove, out: mut List[helios_ir.MachMove]): layout.CompileError!void {
    try self.Load(moves)
    // The scratch holding a saved value, or none.
    var busy := helios_ir.Location.None()
    for self.pending.Len() > 0 {
        var progressed := false
        var i := 0
        for i < self.pending.Len() {
            m := self.pending[i]
            if self.IsRead(m.dst, i) {
                i += 1
                continue
            }
            try PmoveEmit(m, busy, out)
            if m.src.Same(busy) {
                busy = helios_ir.Location.None()
            }
            self.pending[i] = self.pending[self.pending.Len() - 1]
            _ = self.pending.Pop()
            progressed = true
        }
        if progressed {
            continue
        }
        // Every pending move is on a cycle: save the first one's destination and redirect its readers.
        d := self.pending[0].dst
        rep := self.ReaderRep(d)
        tmp := PmoveSaveScratch(rep)
        out.Push(helios_ir.MachMove(src: d, dst: tmp, rep: rep)) else { fail PmoveOom() }
        busy = tmp
        for k in 0..self.pending.Len() {
            if self.pending[k].src.Same(d) {
                self.pending[k].src = tmp
            }
        }
    }
    for m in self.consts.Items() {
        try PmoveEmit(m, helios_ir.Location.None(), out)
    }
}

// Fills the pending and constant lists from `moves`, dropping self-moves and refusing what is no parallel move.
PmoveResolver.Load(mut self, moves: []helios_ir.MachMove): layout.CompileError!void {
    self.pending.Clear()
    self.consts.Clear()
    for i, m in moves {
        if !(m.dst.IsReg() || m.dst.kind == helios_ir.LocKind.Slot) || m.src.IsNone() {
            fail PmoveBad()
        }
        if PmoveIsReserved(m.src) || PmoveIsReserved(m.dst) {
            fail PmoveBad()
        }
        for j in 0..i {
            if moves[j].dst.Same(m.dst) {
                fail PmoveBad()
            }
        }
        if m.src.Same(m.dst) {
            continue
        }
        if m.src.kind == helios_ir.LocKind.Const {
            self.consts.Push(m) else { fail PmoveOom() }
        } else {
            self.pending.Push(m) else { fail PmoveOom() }
        }
    }
}

// True when a pending move other than `skip` reads `loc`.
PmoveResolver.IsRead(&self, loc: helios_ir.Location, skip: int): bool {
    for k in 0..self.pending.Len() {
        if k != skip && self.pending[k].src.Same(loc) {
            return true
        }
    }
    return false
}

// The representation of the value a pending move reads from `loc` (the value saved when its cycle is broken).
PmoveResolver.ReaderRep(&self, loc: helios_ir.Location): helios_ir.Rep {
    for m in self.pending.Items() {
        if m.src.Same(loc) {
            return m.rep
        }
    }
    return helios_ir.Rep.Word64
}

// Emits one move, through a free scratch register when both ends are slots.
PmoveEmit(m: helios_ir.MachMove, busy: helios_ir.Location, out: mut List[helios_ir.MachMove]): layout.CompileError!void {
    if m.src.kind != helios_ir.LocKind.Slot || m.dst.kind != helios_ir.LocKind.Slot {
        out.Push(m) else { fail PmoveOom() }
        return
    }
    gpr := helios_ir.Location.InGpr(helios_ir.Gpr.R11)
    xmm := helios_ir.Location.InXmm(helios_ir.XmmScratch)
    var via := gpr
    if m.rep == helios_ir.Rep.Vec || busy.Same(gpr) {
        via = xmm
    }
    if busy.Same(via) {
        // A `Vec` slot-to-slot move while `xmm15` holds a saved `Vec`: no scratch is left, refused by design (the
        // loops keep vectors in registers).
        fail helios_ir.UnsupportedError()
    }
    out.Push(helios_ir.MachMove(src: m.src, dst: via, rep: m.rep)) else { fail PmoveOom() }
    out.Push(helios_ir.MachMove(src: via, dst: m.dst, rep: m.rep)) else { fail PmoveOom() }
}

// The error an exhausted arena becomes.
PmoveOom(): layout.CompileError {
    return helios_ir.LimitError()
}
