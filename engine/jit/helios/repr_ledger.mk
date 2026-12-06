// Why: Checked Int32 operations whose overflow or guard bit already failed in the deopt ledger must run in Float64 on recompile to avoid repeated deoptimizations.
// What: ReprLedger (New, Empty, Holds) and ReprFloatPass (New).
// How: Binary-searches the sorted site ledger, transitively marks checked Int32 ops and dependent checked users, rewrites them to Float64 ops with Int32ToFloat64/TruncateFloat64ToInt32 conversions, and retargets compares and frame states.

import helios_ir
import layout

// OCT: any user requiring an exact int32 (an Int32 phi, index, or switch key) cannot accept a double without
// a new check at a new site, so the compile is abandoned with `Unsupported`; the graph builder emits phis as
// Tagged, so phi users do not arise here.

/// The ledger the compile read (`J23`), as sites sorted by (code, offset), so a lookup is a binary search with
/// no hashing. The representation pass consumes the builder's own ledger.
export view struct ReprLedger {
    sites: []BuildSiteLedger
}

/// The ledger of `sites`, which must be sorted by (code, offset) with no site twice.
export ReprLedger.New(sites: []BuildSiteLedger): layout.CompileError!ReprLedger from sites {
    for i in 1..sites.Len() {
        if !ReprSiteBefore(sites[i - 1].code, sites[i - 1].offset, sites[i].code, sites[i].offset) {
            fail layout.CompileError.Internal()
        }
    }
    return ReprLedger(sites: sites)
}

// No ledger sites.
const ReprNoSites: []BuildSiteLedger = []

/// The empty ledger: nothing has failed yet.
export ReprLedger.Empty(): ReprLedger {
    return ReprLedger(sites: ReprNoSites)
}

// True when (c1, o1) sorts strictly before (c2, o2).
ReprSiteBefore(c1: u32, o1: u32, c2: u32, o2: u32): bool {
    return c1 < c2 || (c1 == c2 && o1 < o2)
}

/// True when the ledger holds `kind` at site `s`. O(log sites).
export ReprLedger.Holds(&self, s: helios_ir.Site, kind: helios_ir.CheckKind): bool {
    var lo := 0
    var hi := self.sites.Len()
    for lo < hi {
        mid := lo + (hi - lo) / 2
        x := self.sites[mid]
        if x.code == s.code && x.offset == s.offset {
            return (x.bits & (u32(1) << u32(u8(kind)))) != 0
        }
        if ReprSiteBefore(x.code, x.offset, s.code, s.offset) {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return false
}

// The Float64 op computing what checked int32 op `op` computes exactly, or none for another op.
ReprFloatOf(op: helios_ir.Op): ?helios_ir.Op {
    return match op {
        .Int32AddChecked { some(helios_ir.Op.Float64Add) }
        .Int32SubChecked { some(helios_ir.Op.Float64Sub) }
        .Int32MulChecked { some(helios_ir.Op.Float64Mul) }
        .Int32DivChecked { some(helios_ir.Op.Float64Div) }
        .Int32ModChecked { some(helios_ir.Op.Float64Mod) }
        .Int32NegChecked { some(helios_ir.Op.Float64Neg) }
        _ { none }
    }
}

// True when the ledger makes checked node `n` Float64: it holds NoOverflow at `n`'s site, or NotMinusZero there for
// the ops whose result can be -0 (`*`, `/`, `%`, negation; the ops `ReprGuardMinusZero` guards).
ReprLedgerHits(g: &helios_ir.Graph, ledger: &ReprLedger, n: helios_ir.NodeId): bool {
    s := g.SiteOf(n)
    if ledger.Holds(s, helios_ir.CheckKind.NoOverflow) {
        return true
    }
    return match g.Op(n) {
        .Int32MulChecked | .Int32DivChecked | .Int32ModChecked | .Int32NegChecked { ledger.Holds(s, helios_ir.CheckKind.NotMinusZero) }
        _ { false }
    }
}

// The Float64 comparison an int32 comparison becomes (exact for every pair of int32 values).
ReprFloatCompare(op: helios_ir.Op): ?helios_ir.Op {
    return match op {
        .Int32Eq { some(helios_ir.Op.Float64Eq) }
        .Int32Ne { some(helios_ir.Op.Float64Ne) }
        .Int32Lt { some(helios_ir.Op.Float64Lt) }
        .Int32Le { some(helios_ir.Op.Float64Le) }
        _ { none }
    }
}

// The phases of the ledger rewrite, in order.
enum ReprFloatPhase {
    // Marking each node the ledger makes Float64 (one node scanned per unit).
    Scan
    // Marking, in turn, the checked int32 arithmetic that reads a marked node (one marked node's users per unit).
    Close
    // Placing each marked node's Float64 op just before it, its operands unset (one node per unit).
    Plan
    // Filling each one's operands, re-targeting the marked node's users and removing it (one node per unit).
    Fill
    Done
}

/// The ledger-driven Float64 rewrite, stepped: one unit of budget is one node scanned, closed over,
/// placed or filled. `New` builds the use index (O(nodes + operands)); the phases are O(nodes + operands) in all. An
/// empty ledger, every function's first compile, costs nothing: no index, no scan.
export view struct ReprFloatPass {
    ledger: &ReprLedger
    phase: ReprFloatPhase
    cursor: int
    end: int
    // The users of the graph as the builder left it (an empty graph's for an empty ledger).
    uses: helios_ir.UseIndex
    // The nodes the rewrite turns into doubles, by node id.
    marked: mut []bool
    // The double each marked node becomes, by node id (`NoNode` until `Plan` places it).
    f64of: mut []helios_ir.NodeId
    work: List[helios_ir.NodeId]
}

/// The pass's state for `g`, in `a`.
export ReprFloatPass.New(a: &Arena, g: &helios_ir.Graph, ledger: &ReprLedger): layout.CompileError!ReprFloatPass from a, ledger {
    nn := if ledger.sites.Len() == 0 { 0 } else { g.NodeCount() }
    blank := helios_ir.Graph.New(a)
    uses := try helios_ir.BuildUseIndex(if nn == 0 { &blank } else { g }, a)
    var marked := a.Slice[bool](nn) else { fail LatOom() }
    var f64of := a.Slice[u32](nn) else { fail LatOom() }
    f64of.Fill(helios_ir.NoNode)
    return ReprFloatPass(
        ledger: ledger,
        phase: if nn == 0 { ReprFloatPhase.Done } else { ReprFloatPhase.Scan },
        cursor: 0,
        end: nn,
        uses: uses,
        marked: marked,
        f64of: f64of,
        work: List[helios_ir.NodeId].New(a),
    )
}

impl SteppedPass for ReprFloatPass {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        for left > 0 && self.phase != ReprFloatPhase.Done {
            try self.Unit(g)
            left -= 1
        }
        return if self.phase == ReprFloatPhase.Done { StepResult.Done } else { StepResult.More }
    }
}

// Starts phase `p` at node 0.
ReprFloatPass.Enter(mut self, p: ReprFloatPhase) {
    self.phase = p
    self.cursor = 0
}

// One unit of the current phase.
ReprFloatPass.Unit(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    if self.phase == ReprFloatPhase.Close {
        v := self.work.Pop() else {
            self.Enter(ReprFloatPhase.Plan)
            return
        }
        try self.MarkUsers(&*g, v)
        return
    }
    if self.cursor == self.end {
        match self.phase {
            .Scan {
                self.Enter(if self.work.Len() == 0 { ReprFloatPhase.Done } else { ReprFloatPhase.Close })
            }
            .Plan { self.Enter(ReprFloatPhase.Fill) }
            _ { self.Enter(ReprFloatPhase.Done) }
        }
        return
    }
    n := Trunc[u32](self.cursor)
    self.cursor += 1
    match self.phase {
        .Scan {
            if helios_ir.IsLiveNode(&*g, n) && ReprFloatOf(g.Op(n)).IsSome() && ReprLedgerHits(&*g, self.ledger, n) {
                try self.Mark(n)
            }
        }
        .Plan {
            if self.marked[int(n)] {
                try self.Place(g, n)
            }
        }
        .Fill {
            if self.marked[int(n)] {
                try self.Fill(g, n)
            }
        }
        _ {}
    }
}

// Marks `n` and queues it for `Close`, once.
ReprFloatPass.Mark(mut self, n: helios_ir.NodeId): layout.CompileError!void {
    if self.marked[int(n)] {
        return
    }
    self.marked[int(n)] = true
    self.work.Push(n) else { fail LatOom() }
}

// True when `u` reads `v` as an operand (not only by a frame-state entry).
ReprReads(g: &helios_ir.Graph, u: helios_ir.NodeId, v: helios_ir.NodeId): bool {
    for k in 0..g.InputCount(u) {
        if g.Input(u, k) == v {
            return true
        }
    }
    return false
}

// Marks each checked int32 arithmetic user of marked node `v`: it reads a double now, so it is computed in doubles
// too.
ReprFloatPass.MarkUsers(mut self, g: &helios_ir.Graph, v: helios_ir.NodeId): layout.CompileError!void {
    for i in 0..self.uses.Count(v) {
        u := self.uses.Users(v)[i]
        if helios_ir.IsLiveNode(g, u) && ReprFloatOf(g.Op(u)).IsSome() && ReprReads(g, u, v) {
            try self.Mark(u)
        }
    }
}

// Places marked node `r`'s Float64 op just before it, its operands unset until `Fill`.
ReprFloatPass.Place(mut self, g: mut helios_ir.Graph, r: helios_ir.NodeId): layout.CompileError!void {
    op := g.Op(r)
    fop := ReprFloatOf(op) else { return }
    k := g.InputCount(r)
    if k != int(helios_ir.Info(op).fixed) {
        // A malformed checked op: the representation row's finding, and nothing this rewrite can compute.
        fail layout.CompileError.Internal()
    }
    unset: [2]helios_ir.NodeId = [helios_ir.NoNode, helios_ir.NoNode]
    self.f64of[int(r)] = try g.InsertBefore(r, fop, helios_ir.Rep.Float64, unset[0..k])
}

// `x` as a double available at `at`: the double a marked `x` becomes (placed before `x`, so before everything `x`
// dominates), or `Int32ToFloat64(x)` inserted before `at`.
ReprFloatPass.AsFloat(&self, g: mut helios_ir.Graph, x: helios_ir.NodeId, at: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    if int(x) < self.f64of.Len() && self.f64of[int(x)] != helios_ir.NoNode {
        return self.f64of[int(x)]
    }
    return try g.InsertBefore(at, helios_ir.Op.Int32ToFloat64, helios_ir.Rep.Float64, [x][..])
}

// Fills marked node `r`'s double `d` with its operands as doubles, re-targets every user of `r` to `d` (see the file
// comment), and removes `r`.
ReprFloatPass.Fill(mut self, g: mut helios_ir.Graph, r: helios_ir.NodeId): layout.CompileError!void {
    d := self.f64of[int(r)]
    for k in 0..g.InputCount(r) {
        x := g.Input(r, k)
        if k == 1 && x == g.Input(r, 0) {
            // `x op x`: one conversion serves both operands.
            same := g.Input(d, 0)
            try g.SetInput(d, 1, same)
            continue
        }
        v := try self.AsFloat(g, x, d)
        try g.SetInput(d, k, v)
    }
    // The one truncation of `d`, made for the first truncating user, just before `r` (after `d`), where it
    // dominates every use of `r`.
    var t := helios_ir.NoNode
    for i in 0..self.uses.Count(r) {
        u := self.uses.Users(r)[i]
        t = try self.Retarget(g, r, d, u, t)
    }
    try g.Remove(r)
}

// Makes user `u` of marked node `r` use its double `d`, by frame-state entry and by operand; `t` is `d`'s truncation
// when one was made, and the result is the truncation after this user.
ReprFloatPass.Retarget(&self, g: mut helios_ir.Graph, r: helios_ir.NodeId, d: helios_ir.NodeId, u: helios_ir.NodeId, t: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    if !helios_ir.IsLiveNode(&*g, u) {
        return t
    }
    try ReprFloatStates(g, r, d, u)
    if !ReprReads(&*g, u, r) || self.marked[int(u)] {
        // A marked user reads `d` through `f64of` when it is filled.
        return t
    }
    op := g.Op(u)
    if op == helios_ir.Op.BoxInt32 {
        try g.SetOp(u, helios_ir.Op.BoxFloat64)
        try g.SetInput(u, 0, d)
        return t
    }
    if op == helios_ir.Op.Int32ToFloat64 {
        try g.ReplaceUses(u, d)
        try g.Remove(u)
        return t
    }
    if cmp := ReprFloatCompare(op) {
        x := try self.AsFloat(g, g.Input(u, 0), u)
        y := try self.AsFloat(g, g.Input(u, 1), u)
        c := try g.InsertBefore(u, cmp, helios_ir.Rep.Bit, [x, y][..])
        try g.ReplaceUses(u, c)
        try g.Remove(u)
        return t
    }
    var trunc := t
    for k in 0..g.InputCount(u) {
        if g.Input(u, k) != r {
            continue
        }
        if !ReprTruncates(&*g, u, k) {
            // OCT: a user that needs the exact int32 causes the compile to be abandoned, by design.
            fail helios_ir.UnsupportedError()
        }
        if trunc == helios_ir.NoNode {
            trunc = try g.InsertBefore(r, helios_ir.Op.TruncateFloat64ToInt32, helios_ir.Rep.Int32, [d][..])
        }
        try g.SetInput(u, k, trunc)
    }
    return trunc
}

// Makes every frame-state entry of `u`'s chain that names `r` name `d` (frame states are shared, so this serves every
// node that carries them).
ReprFloatStates(g: mut helios_ir.Graph, r: helios_ir.NodeId, d: helios_ir.NodeId, u: helios_ir.NodeId): layout.CompileError!void {
    var fs := g.NodeAt(u).frame_state
    for fs != helios_ir.NoFrameState {
        nv := int(g.FrameStateAt(fs).nvalues)
        for i in 0..nv {
            if g.FrameStateValue(fs, i) == r {
                try g.SetFrameStateValue(fs, i, d)
            }
        }
        fs = g.FrameStateAt(fs).parent
    }
}
