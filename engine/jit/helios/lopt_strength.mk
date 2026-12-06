// Why: Strength-reduces linear derived induction variables used as array indices or byte offsets into additive header phis.
// What: `LoptStrength` (`New`, `Made`, `SteppedPass`).
// How: Targets `scale * i + offset` chains (`scale` != 0, 1) feeding element, typed-array, atomic, vector, string, bounds, or address operands when all chain ops wrap identically modulo width, initializing `scale * start + offset` in the preheader and stepping by `scale * step` in latches while keeping cage masks in place.

import helios_ir
import layout

/// The strength reduction pass's state (see the file comment).
export view struct LoptStrength {
    facts: LoptFacts
    uses: helios_ir.UseIndex
    // Nodes made after `uses` was built have no use run.
    indexed: int
    next: int
    made: List[LoptReduced]
    latches: List[LoptEdge]
}

// One predecessor edge of a header: its phi-operand slot and its source block.
struct LoptEdge {
    slot: int
    block: helios_ir.BlockId
}

// One reduced derived variable: its basic variable, its linear form and its phi.
struct LoptReduced {
    basic: u32
    scale: i64
    offset: i64
    phi: helios_ir.NodeId
}

/// The pass's state for `g` in `a`.
export LoptStrength.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LoptStrength from a {
    facts := try LoptFacts.Build(a, g)
    uses := try helios_ir.BuildUseIndex(g, a)
    return LoptStrength(facts: facts, uses: uses, indexed: g.NodeCount(), next: 0, made: List[LoptReduced].New(a), latches: List[LoptEdge].New(a))
}

/// The number of phis the pass made.
export LoptStrength.Made(&self): int {
    return self.made.Len()
}

impl SteppedPass for LoptStrength {
    /// Visits up to `budget` loops.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.next < self.facts.tree.Count() {
            l := Trunc[u32](self.next)
            self.next += 1
            left -= 1
            if !self.facts.tree.LoopAt(l).irreducible {
                try self.VisitLoop(g, l)
            }
        }
        return if self.next < self.facts.tree.Count() { StepResult.More } else { StepResult.Done }
    }
}

// Reduces every candidate placed in the blocks whose innermost loop is `l`.
LoptStrength.VisitLoop(mut self, g: mut helios_ir.Graph, l: LoopId): layout.CompileError!void {
    // By index: `Visit` changes the pass's lists, so no loan of the tree may span it.
    for i in 0..self.facts.tree.Body(l).Len() {
        b := self.facts.tree.Body(l)[i]
        if self.facts.tree.InnermostOf(b) != l {
            continue
        }
        var n := g.First(b)
        for n != helios_ir.NoNode {
            next := g.Next(n)
            if int(n) < self.indexed {
                try self.Visit(g, n)
            }
            n = next
        }
    }
}

// Reduces `d` when it is a candidate (see the file comment).
LoptStrength.Visit(mut self, g: mut helios_ir.Graph, d: helios_ir.NodeId): layout.CompileError!void {
    rep := g.RepOf(d)
    if (rep != helios_ir.Rep.Int32 && rep != helios_ir.Rep.Word64) || g.Op(d) == helios_ir.Op.Phi {
        return
    }
    lin := self.facts.ivs.LinearOf(&*g, d) else { return }
    if lin.scale == 0 || lin.scale == 1 {
        return
    }
    iv := *self.facts.ivs.At(lin.basic)
    if self.facts.tree.LoopAt(iv.loop).irreducible || !self.facts.tree.Contains(iv.loop, g.NodeAt(d).block) || g.IsDead(iv.phi) || g.RepOf(iv.phi) != rep {
        return
    }
    if !LoptChainWraps(&*g, &self.facts.ivs, d, rep) || !self.UsedAsIndex(&*g, d) {
        return
    }
    p := try self.PhiFor(g, iv, lin, rep)
    if p != helios_ir.NoNode {
        try g.ReplaceUses(d, p)
    }
}

// True when every op from `d` down to its basic variable's phi wraps (no checked op) at `rep`, through `Copy` and `Refine`.
LoptChainWraps(g: &helios_ir.Graph, ivs: &IvTable, d: helios_ir.NodeId, rep: helios_ir.Rep): bool {
    var x := IvStrip(g, d)
    for _ in 0..IvChainLimit {
        if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) || g.RepOf(x) != rep {
            return false
        }
        if ivs.BasicOf(g, x) != NoIv {
            return true
        }
        if g.InputCount(x) != 2 {
            return false
        }
        match g.Op(x) {
            .Int32Add | .Int32Sub | .Int32Mul | .Int32Shl | .Word64Add | .Word64Sub | .Word64Mul | .Word64Shl {}
            _ {
                return false
            }
        }
        // The chain goes through the non-constant operand (LinearOf's walk).
        raw0 := g.Input(x, 0)
        raw1 := g.Input(x, 1)
        if raw0 == helios_ir.NoNode || int(raw0) >= g.NodeCount() || g.IsDead(raw0) || raw1 == helios_ir.NoNode || int(raw1) >= g.NodeCount() || g.IsDead(raw1) {
            return false
        }
        a := IvStrip(g, raw0)
        x = if a != helios_ir.NoNode && int(a) < g.NodeCount() && !g.IsDead(a) && IvConstOf(g, a).IsSome() { IvStrip(g, raw1) } else { a }
    }
    return false
}

// True when some use of `d` is an index or byte offset, directly or through one conversion.
LoptStrength.UsedAsIndex(&self, g: &helios_ir.Graph, d: helios_ir.NodeId): bool {
    for u in self.uses.Users(d) {
        if g.IsDead(u) {
            continue
        }
        if LoptIndexUse(g, u, d) {
            return true
        }
        if LoptIsConversion(g.Op(u)) && int(u) < self.indexed {
            for w in self.uses.Users(u) {
                if !g.IsDead(w) && LoptIndexUse(g, w, u) {
                    return true
                }
            }
        }
    }
    return false
}

// True for a conversion an index passes through on its way to an access.
LoptIsConversion(op: helios_ir.Op): bool {
    return match op {
        .Int32ToWord64 | .Int32ToUint32 | .Uint32ToWord64 | .Word64ToInt32 | .Uint32ToInt32 { true }
        _ { false }
    }
}

// True when `u` reads `v` in an index or byte-offset slot.
LoptIndexUse(g: &helios_ir.Graph, u: helios_ir.NodeId, v: helios_ir.NodeId): bool {
    slot := match g.Op(u) {
        .LoadElement | .StoreElement | .LoadTypedArray | .StoreTypedArray | .Atomic | .VecLoad | .VecStore | .StringCodeUnit | .AddrAdd { 1 }
        .CheckBounds | .DataAddr | .CageMask | .IndexClamp { 0 }
        _ { -1 }
    }
    return slot >= 0 && slot < g.InputCount(u) && g.Input(u, slot) == v
}

// The phi standing for `scale * i + offset` (made once per form), or `NoNode` when `i`'s loop has no preheader on
// its one entry edge.
LoptStrength.PhiFor(mut self, g: mut helios_ir.Graph, iv: IvBasic, lin: IvLinear, rep: helios_ir.Rep): layout.CompileError!helios_ir.NodeId {
    for r in self.made.Items() {
        if r.basic == lin.basic && r.scale == lin.scale && r.offset == lin.offset {
            return r.phi
        }
    }
    if iv.start == helios_ir.NoNode || int(iv.start) >= g.NodeCount() || g.IsDead(iv.start) || g.RepOf(iv.start) != rep {
        return helios_ir.NoNode
    }
    h := self.facts.tree.LoopAt(iv.loop).header
    pre := self.facts.tree.LoopAt(iv.loop).preheader
    entry := IvEntryEdge(&*g, &self.facts.tree, iv.loop) else { return helios_ir.NoNode }
    if pre == helios_ir.NoBlock || int(pre) >= g.BlockCount() || g.BlockAt(pre).dead || g.Preds(h)[entry] != pre || g.Terminator(pre) == helios_ir.NoNode {
        return helios_ir.NoNode
    }
    self.latches.Clear()
    for k, x in g.Preds(h) {
        if k != entry {
            if int(x) >= g.BlockCount() || g.BlockAt(x).dead || g.Terminator(x) == helios_ir.NoNode {
                return helios_ir.NoNode
            }
            self.latches.Push(LoptEdge(slot: k, block: x)) else { fail LoopOom() }
        }
    }
    mul := if rep == helios_ir.Rep.Word64 { helios_ir.Op.Word64Mul } else { helios_ir.Op.Int32Mul }
    add := if rep == helios_ir.Rep.Word64 { helios_ir.Op.Word64Add } else { helios_ir.Op.Int32Add }
    // The entry value scale * start + offset, in the preheader, by the same wrapping ops.
    t := g.Terminator(pre)
    ks := try LoptConstBefore(g, t, rep, lin.scale)
    ko := try LoptConstBefore(g, t, rep, lin.offset)
    m := try g.InsertBefore(t, mul, rep, [iv.start, ks][..])
    init := try g.InsertBefore(t, add, rep, [m, ko][..])
    // The step scale * step, wrapped to the width like every op of the chain.
    step := lin.scale *% iv.step
    p := try g.AddPhi(h, rep)
    try g.SetInput(p, entry, init)
    for e in self.latches.Items() {
        lt := g.Terminator(e.block)
        kd := try LoptConstBefore(g, lt, rep, step)
        inc := try g.InsertBefore(lt, add, rep, [p, kd][..])
        try g.SetInput(p, e.slot, inc)
    }
    self.made.Push(LoptReduced(basic: lin.basic, scale: lin.scale, offset: lin.offset, phi: p)) else { fail LoopOom() }
    return p
}
