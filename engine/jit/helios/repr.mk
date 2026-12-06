// Why: Helios O1 must lower Tagged arithmetic islands and phis into unboxed Int32 and Float64 operations with minimal boxing and -0/NaN guards.
// What: ReprPass (New, Types, Facts) and internal SteppedPass phases.
// How: Runs the type lattice, specializes Tagged phis, cancels redundant box/unbox pairs, runs backward fixpoints for truncating and -0-insensitive uses, converts wrapping/guarded Int32 arithmetic, and computes safe-double facts.

import helios_ir
import layout

// The phases, in order.
enum ReprPhase {
    Lattice
    PhiPlan
    PhiFill
    Cancel
    Uses
    Observe
    Trunc
    Sign
    TruncChain
    Arith
    Safe
    Types
    Done
}

/// The representation pass's state.
export view struct ReprPass {
    a: &Arena
    phase: ReprPhase
    cursor: int
    end: int
    lat: LatPass
    // The nodes the lattice typed are `0..typed`; phase 8 types the rest.
    typed: int
    // The new phi of each converted phi, by node id.
    newphi: mut []helios_ir.NodeId
    // Computed only if a phi could change the tag of its inputs.
    encoding_uses: []bool
    // The node count when phase 4 rebuilt the lattice's use index (`lat.uses`) for the later phases.
    uses_len: int
    observed: mut []bool
    // The CheckTag nodes the lattice proves (their operand's kinds all pass): they never exit.
    proven: mut []bool
    state_done: mut []bool
    trunc: ReprGfp
    sign: ReprGfp
    safe: ReprSafePass
}

/// The pass's state for `g`, in `a`. It reads `g` as `ReprFloatPass` left it.
export ReprPass.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!ReprPass from a {
    lat := try LatPass.New(a, g)
    // Placeholders until the phases that size them (the lattice's end, phase 4); a `mut` slice moves, so one each.
    var empty := a.Slice[u32](0) else { fail LatOom() }
    var no_observed := a.Slice[bool](0) else { fail LatOom() }
    var no_proven := a.Slice[bool](0) else { fail LatOom() }
    var no_done := a.Slice[bool](0) else { fail LatOom() }
    return ReprPass(
        a: a,
        phase: ReprPhase.Lattice,
        cursor: 0,
        end: 0,
        lat: lat,
        typed: 0,
        newphi: empty,
        encoding_uses: ReprNoEncodingUses,
        uses_len: 0,
        observed: no_observed,
        proven: no_proven,
        state_done: no_done,
        trunc: try ReprGfp.New(a, 0, false),
        sign: try ReprGfp.New(a, 0, true),
        safe: try ReprSafePass.New(a, 0),
    )
}

/// The types of every node (lattice types extended to the nodes the pass inserted): the pipeline hands them on.
export ReprPass.Types(&self): &LatTypes from self {
    return &self.lat.types
}

/// J6's facts: which doubles are proved safe, so which boxes need no canonicalization. Complete once the pass is
/// done.
export ReprPass.Facts(&self): ReprFacts from self {
    return ReprFacts.Of(self.safe.safe[..])
}

impl SteppedPass for ReprPass {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        for left > 0 {
            if self.phase == ReprPhase.Done {
                return StepResult.Done
            }
            try self.Unit(g)
            left -= 1
        }
        return if self.phase == ReprPhase.Done { StepResult.Done } else { StepResult.More }
    }
}

// Starts phase `p` over the nodes `0..NodeCount()`.
ReprPass.Enter(mut self, g: &helios_ir.Graph, p: ReprPhase) {
    self.phase = p
    self.cursor = 0
    self.end = g.NodeCount()
}

// One unit of the current phase.
ReprPass.Unit(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    match self.phase {
        .Lattice {
            if (try self.lat.Step(g, 1)) == StepResult.Done {
                self.typed = self.lat.types.types.Len()
                var np := self.a.Slice[u32](g.NodeCount()) else { fail LatOom() }
                np.Fill(helios_ir.NoNode)
                self.newphi = np
                self.Enter(&*g, ReprPhase.PhiPlan)
            }
        }
        .PhiPlan {
            if self.cursor == self.end {
                self.phase = ReprPhase.PhiFill
                self.cursor = 0
                return
            }
            try self.PlanPhi(g, Trunc[u32](self.cursor))
            self.cursor += 1
        }
        .PhiFill {
            if self.cursor == self.end {
                self.Enter(&*g, ReprPhase.Cancel)
                return
            }
            old := Trunc[u32](self.cursor)
            self.cursor += 1
            np := self.newphi[int(old)]
            if np != helios_ir.NoNode {
                try ReprFillPhi(g, old, np, self.newphi[..])
                _ = try ReprRetirePhi(g, old, np)
            }
        }
        .Cancel {
            if self.cursor == g.NodeCount() {
                self.phase = ReprPhase.Uses
                return
            }
            n := Trunc[u32](self.cursor)
            self.cursor += 1
            if helios_ir.IsLiveNode(&*g, n) {
                _ = try ReprCancel(g, n)
            }
        }
        .Uses {
            try self.StartUses(&*g)
        }
        .Observe {
            if self.cursor == self.end {
                self.phase = ReprPhase.Trunc
                return
            }
            try self.ObserveNode(&*g, Trunc[u32](self.cursor))
            self.cursor += 1
        }
        .Trunc {
            if try self.trunc.Unit(&*g, self.observed[..], self.proven[..]) {
                self.phase = ReprPhase.Sign
            }
        }
        .Sign {
            if try self.sign.Unit(&*g, self.observed[..], self.proven[..]) {
                self.phase = ReprPhase.TruncChain
            }
        }
        .TruncChain {
            try ReprBoundedTruncPropagate(self.a, &*g, self.uses_len, self.proven[..], mut self.trunc.out[..])
            self.Enter(&*g, ReprPhase.Arith)
            self.end = self.uses_len
        }
        .Arith {
            if self.cursor == self.end {
                self.safe = try ReprSafePass.New(self.a, g.NodeCount())
                self.phase = ReprPhase.Safe
                return
            }
            try self.Arith(g, Trunc[u32](self.cursor))
            self.cursor += 1
        }
        .Safe {
            if try self.safe.Unit(&*g, &self.lat.uses, self.uses_len) {
                self.Enter(&*g, ReprPhase.Types)
                self.cursor = self.typed
            }
        }
        .Types {
            if self.cursor >= self.end {
                self.phase = ReprPhase.Done
                return
            }
            n := Trunc[u32](self.cursor)
            self.cursor += 1
            try self.TypeNew(&*g, n)
        }
        .Done {}
    }
}

// Phase 2, one node: a live Tagged phi of a reachable block whose type maps to a raw representation gets
// its new phi (filled in the next phase, so phis that feed each other around a loop all exist first).
ReprPass.PlanPhi(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!void {
    if !helios_ir.IsLiveNode(&*g, n) || g.Op(n) != helios_ir.Op.Phi || g.RepOf(n) != helios_ir.Rep.Tagged {
        return
    }
    b := g.NodeAt(n).block
    if b == helios_ir.NoBlock || !self.lat.rpo.Reachable(b) {
        return
    }
    t := self.lat.types.TypeOf(n)
    rep := ReprPhiRep(t)
    if rep == helios_ir.Rep.Tagged {
        return
    }
    // A Float64 phi boxes every number as a double word: one that carried int32 words changes their encoding.
    if rep == helios_ir.Rep.Float64 && (t.kinds & LatInt32) != 0 {
        if self.encoding_uses.Len() == 0 {
            self.encoding_uses = try ReprEncodingUses(&*g, self.a)
        }
        if self.encoding_uses[int(n)] {
            return
        }
    }
    self.newphi[int(n)] = try g.AddPhi(b, rep)
}

// Phase 4: the use index of the graph as phases 2 and 3 left it, and the arrays of the backward phases. One unit
// (O(nodes + operands + frame-state entries)).
ReprPass.StartUses(mut self, g: &helios_ir.Graph): layout.CompileError!void {
    nn := g.NodeCount()
    // The lattice is done with its use index; this one is of the graph phases 2 and 3 left.
    self.lat.uses = try helios_ir.BuildUseIndex(g, self.a)
    self.uses_len = nn
    var obs := self.a.Slice[bool](nn) else { fail LatOom() }
    self.observed = obs
    var proven := self.a.Slice[bool](nn) else { fail LatOom() }
    self.proven = proven
    var done := self.a.Slice[bool](g.FrameStateCount()) else { fail LatOom() }
    self.state_done = done
    self.trunc = try ReprGfp.New(self.a, nn, false)
    self.sign = try ReprGfp.New(self.a, nn, true)
    self.Enter(g, ReprPhase.Observe)
}

// Phase 4, one node: when `n` can leave the code, every value its frame states name is observed. A `CheckTag` the
// lattice proves (its operand's kinds all pass) never exits, so its frame state observes nothing.
ReprPass.ObserveNode(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!void {
    if !helios_ir.IsLiveNode(g, n) {
        return
    }
    nd := g.NodeAt(n)
    if nd.frame_state == helios_ir.NoFrameState || !helios_ir.Info(nd.op).CanExit() {
        return
    }
    if nd.op == helios_ir.Op.CheckTag && g.InputCount(n) == 1 && g.Input(n, 0) != helios_ir.NoNode {
        k := self.lat.CheckedValStrict(g, g.Input(n, 0), n).kinds
        mask := LatTagKinds(Trunc[u8](nd.imm))
        if mask != LatAny && k != 0 && (k & ~mask) == 0 {
            self.proven[int(n)] = true
            return
        }
    }
    var fs := nd.frame_state
    for fs != helios_ir.NoFrameState && !self.state_done[int(fs)] {
        self.state_done[int(fs)] = true
        for i in 0..int(g.FrameStateAt(fs).nvalues) {
            v := g.FrameStateValue(fs, i)
            if v != helios_ir.NoNode && int(v) < self.observed.Len() {
                self.observed[int(v)] = true
            }
        }
        fs = g.FrameStateAt(fs).parent
    }
}

// True when `x` is a `ConstInt32` below 2^21 in magnitude (the product of it and an int32 stays below 2^53).
ReprSmallConst(g: &helios_ir.Graph, x: helios_ir.NodeId): bool {
    if x == helios_ir.NoNode || g.Op(x) != helios_ir.Op.ConstInt32 {
        return false
    }
    c := i64(Trunc[i32](g.NodeAt(x).imm))
    return c > -2097152 && c < 2097152
}

// The -0 test of checked op `op` (a `*`, `/`, `%` or negation), 1 unless JavaScript's result is -0, or none. A
// negation's test is `x != 0` (`*`, `/`, `%`, and `-x` can each produce -0).
ReprMinusZeroTest(op: helios_ir.Op): ?helios_ir.Op {
    return match op {
        .Int32MulChecked { some(helios_ir.Op.Int32MulNotMinusZero) }
        .Int32DivChecked { some(helios_ir.Op.Int32DivNotMinusZero) }
        .Int32ModChecked { some(helios_ir.Op.Int32ModNotMinusZero) }
        .Int32NegChecked { some(helios_ir.Op.Int32Ne) }
        _ { none }
    }
}

// The wrapping op for checked node `n` when its uses all truncate: `+`, `-`, and `*` by a constant
// below 2^21 in magnitude; none for another op.
ReprWrapOf(g: &helios_ir.Graph, n: helios_ir.NodeId): ?helios_ir.Op {
    return match g.Op(n) {
        .Int32AddChecked { some(helios_ir.Op.Int32Add) }
        .Int32SubChecked { some(helios_ir.Op.Int32Sub) }
        .Int32MulChecked {
            if ReprSmallConst(g, g.Input(n, 0)) || ReprSmallConst(g, g.Input(n, 1)) { some(helios_ir.Op.Int32Mul) } else { none }
        }
        _ { none }
    }
}

// Returns the signed int32 value of `x` when it is a `ConstInt32`, else none.
ReprConstI32(g: &helios_ir.Graph, x: helios_ir.NodeId): ?i32 {
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.Op(x) != helios_ir.Op.ConstInt32 {
        return none
    }
    return some(Trunc[i32](g.NodeAt(x).imm))
}

// True when checked node `n` can never produce IEEE-754 `-0.0` (e.g. `x * c` with `c > 0`, `x * x`,
// `x / c` with `c > 0`, `c / y` with `c != 0`, `c % y` with `c >= 0`, `-c` with `c != 0`).
ReprCannotBeMinusZero(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    op := g.Op(n)
    return match op {
        .Int32MulChecked {
            if g.InputCount(n) != 2 {
                false
            } else {
                a := g.Input(n, 0)
                b := g.Input(n, 1)
                ca := ReprConstI32(g, a)
                cb := ReprConstI32(g, b)
                a == b || (ca.IsSome() && (ca else { 0 }) > 0) || (cb.IsSome() && (cb else { 0 }) > 0)
            }
        }
        .Int32DivChecked {
            if g.InputCount(n) != 2 {
                false
            } else {
                ca := ReprConstI32(g, g.Input(n, 0))
                cb := ReprConstI32(g, g.Input(n, 1))
                (cb.IsSome() && (cb else { 0 }) > 0) || (ca.IsSome() && (ca else { 0 }) != 0)
            }
        }
        .Int32ModChecked {
            if g.InputCount(n) != 2 {
                false
            } else {
                ca := ReprConstI32(g, g.Input(n, 0))
                ca.IsSome() && (ca else { -1 }) >= 0
            }
        }
        .Int32NegChecked {
            if g.InputCount(n) != 1 {
                false
            } else {
                ca := ReprConstI32(g, g.Input(n, 0))
                ca.IsSome() && (ca else { 0 }) != 0
            }
        }
        _ { false }
    }
}

// Phase 6, one node: specialize or guard Int32 arithmetic nodes.
ReprPass.Arith(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!void {
    if !helios_ir.IsLiveNode(&*g, n) {
        return
    }
    if self.trunc.out[int(n)] {
        if w := ReprWrapOf(&*g, n) {
            // Wrapping int32: the op is pure now, so it carries no check kind and no frame state (J30).
            try g.SetOp(n, w)
            try g.SetFrameState(n, helios_ir.NoFrameState)
            try g.SetCheckKind(n, helios_ir.CheckKind.Unreached)
            return
        }
    }
    pred := ReprMinusZeroTest(g.Op(n)) else { return }
    if !self.sign.out[int(n)] && !ReprCannotBeMinusZero(&*g, n) {
        try ReprGuardMinusZero(g, n, pred)
    }
}

// Guards checked node `n` against a -0 result, right after it, by `pred` over its operands (a negation's against a
// zero constant): a `Guard` with kind `NotMinusZero` and `n`'s frame state and site, so the pass mints no guard at
// a (site, kind) that `ReprLedgerHits` did not consult (J23).
ReprGuardMinusZero(g: mut helios_ir.Graph, n: helios_ir.NodeId, pred: helios_ir.Op): layout.CompileError!void {
    if g.InputCount(n) != int(helios_ir.Info(g.Op(n)).fixed) {
        // A malformed checked op: the representation row's finding, and nothing this pass can guard.
        fail layout.CompileError.Internal()
    }
    var at := n
    var rhs := helios_ir.NoNode
    if g.InputCount(n) == 2 {
        rhs = g.Input(n, 1)
    } else {
        rhs = try ReprAfter(g, n, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, helios_ir.NoInputs)
        at = rhs
    }
    c := try ReprAfter(g, at, pred, helios_ir.Rep.Bit, [g.Input(n, 0), rhs][..])
    guard := try ReprAfter(g, c, helios_ir.Op.Guard, helios_ir.Rep.None, [c][..])
    try g.SetCheckKind(guard, helios_ir.CheckKind.NotMinusZero)
    try g.SetFrameState(guard, g.NodeAt(n).frame_state)
    if g.NodeAt(n).site != helios_ir.NoSite {
        s := g.SiteOf(n)
        try g.SetSite(guard, s.code, s.offset)
    }
}

// Phase 8, one node the pass inserted: its type from its representation and op, as the lattice gives it (no inserted
// node is a Tagged phi, so no join is needed).
ReprPass.TypeNew(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!void {
    v := self.lat.Transfer(g, n)
    try self.lat.types.Set(n, LatType.Bottom())
    try self.lat.types.Store(n, v)
}
