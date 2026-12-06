// Why: Helios O1 and O2 drivers share pipeline modes, compile limits, default no-op adapters, and release-mode structural/SSA/dominance IR verification.
// What: PipelineMode, PipelineLimits, PipelineNoCells, PipelineNoCallees, PipelineNoPeaLayout, PipelineCopyLedger, VerifyIrBasic, and VerifyRel.
// How: Defines stepped pipeline bounds and empty trait adapters, splits critical edges and lifts graphs for verification, and checks CFG symmetry, phi arity, dominance, operand availability, and purity invariants.

import helios_ir
import layout
import verify_rel

/// Compilation tier for Helios pipelines.
export enum PipelineMode: u8 {
    /// Fast optimizing tier.
    O1
    /// Peak optimizing tier.
    O2
}

/// Per-compile step and graph-size limits for a Helios pipeline.
export struct PipelineLimits {
    /// Maximum stepped units across all phases before abandoning with `CompileErrorKind.Limit`.
    export work_limit: int
    /// Maximum IR node count allowed in the graph before abandoning with `CompileErrorKind.Limit`.
    export max_nodes: int
    /// Backtracking allocator work limit for O2 (`BacktrackWorkLimit` by default).
    export bta_limit: int
}

/// Default per-compile limits for Helios O1.
export PipelineLimits.O1(): PipelineLimits {
    return PipelineLimits(work_limit: 500_000, max_nodes: 20_000, bta_limit: 0)
}

/// Default per-compile limits for Helios O2.
export PipelineLimits.O2(): PipelineLimits {
    return PipelineLimits(work_limit: BacktrackWorkLimit, max_nodes: 100_000, bta_limit: BacktrackWorkLimit)
}

/// Empty validity-cell view for builds without realm/cluster assumptions.
export struct PipelineNoCells {
    /// Unused placeholder field.
    export unused: u8
}

impl ValidityCells for PipelineNoCells {
    Holds(&self, cell: Assumption): bool {
        _ = cell
        return false
    }
}

/// Empty callee table for builds without inlinable callees.
export struct PipelineNoCallees {
    /// Unused placeholder field.
    export unused: u8
}

impl InlineCallees for PipelineNoCallees {
    Callee(&self, fn_index: u32): ?InlineCallee from self {
        _ = fn_index
        return none
    }
}

/// Empty object-layout view for O2 runs without S1 shape information (models arrays/arguments, skips objects).
export struct PipelineNoPeaLayout {
    /// Unused placeholder field.
    export unused: u8
}

impl PeaLayout for PipelineNoPeaLayout {
    FieldCount(&self, s: u64): ?int {
        _ = s
        return none
    }

    FieldOffset(&self, s: u64, i: int): u64 {
        _ = s
        _ = i
        return 0
    }

    FieldLocs(&self, s: u64, i: int): helios_ir.LocSet {
        _ = s
        _ = i
        return helios_ir.LocSet.Empty()
    }

    Transition(&self, from: u64, to: u64): bool {
        _ = from
        _ = to
        return false
    }

    ShapeOffset(&self): u64 {
        return 0
    }

    LengthOffset(&self): u64 {
        return 8
    }

    ElementsOffset(&self): u64 {
        return 16
    }

    ElementsLocs(&self): helios_ir.LocSet {
        return helios_ir.LocSet.Empty()
    }
}

/// Copies a builder's site-ledger entries into arena `a` and wraps them in a validated `ReprLedger`.
export PipelineCopyLedger(a: &Arena, sites: []BuildSiteLedger): layout.CompileError!ReprLedger from a {
    if sites.Len() == 0 {
        return ReprLedger.Empty()
    }
    var dst := a.Slice[BuildSiteLedger](sites.Len()) else { fail helios_ir.LimitError() }
    for i, s in sites {
        dst[i] = s
    }
    return try ReprLedger.New(dst[..])
}

// Enforces per-compile step and node-count limits before running the next unit.
PipelineCheckLimits(g: &helios_ir.Graph, limits: PipelineLimits, work: int): layout.CompileError!void {
    if work >= limits.work_limit || g.NodeCount() > limits.max_nodes {
        fail helios_ir.LimitError()
    }
}

// Steps `pass` one unit at a time while checking `limits` on every unit; returns the updated work count.
PipelineRunLocal[P: SteppedPass](pass: mut P, g: mut helios_ir.Graph, limits: PipelineLimits, start_work: int): layout.CompileError!int {
    var work := start_work
    for {
        try PipelineCheckLimits(&*g, limits, work)
        work += 1
        if try pass.Step(g, 1) == StepResult.Done {
            return work
        }
    }
}

// Splits every critical out-edge of block `b`, matching `Lsra.SplitUnit`.
PipelineSplitCriticalBlock(g: mut helios_ir.Graph, b: helios_ir.BlockId): layout.CompileError!void {
    if g.BlockAt(b).dead {
        return
    }
    n := g.Succs(b).Len()
    if n < 2 {
        return
    }
    for k in 0..n {
        s := g.Succs(b)[k]
        if g.Preds(s).Len() > 1 {
            _ = try g.SplitEdge(b, k)
        }
    }
}

// Orders reachable blocks with loop bodies contiguous and lifts `g` to `MachFunc` under `abi`.
PipelineOrderAndLift(a: &Arena, g: &helios_ir.Graph, abi: helios_ir.Abi): layout.CompileError!helios_ir.MachFunc from a {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    tree := try LoopTree.Build(g, &rpo, &dom, a)
    order := try LsraBlockOrder(&rpo, &tree, a)
    return try helios_ir.MachLift(g, order, abi, a)
}

// Empty `MachAlloc` placeholder for an unallocated pipeline.
PipelineEmptyAlloc(a: &Arena, abi: helios_ir.Abi): layout.CompileError!helios_ir.MachAlloc from a {
    var f := helios_ir.MachFunc.New(a, abi)
    try f.Finish(a)
    b := try helios_ir.MachAllocBuild.New(a, &f)
    return try b.Finish(a)
}

// Tag kind for an allocation result in `Index32` representation when building an exit recipe.
PipelineIndexKind(g: &helios_ir.Graph, n: helios_ir.NodeId): ?helios_ir.TagKind {
    return match g.Op(n) {
        .AllocObject | .AllocArray | .AllocCell | .AllocArguments { some(helios_ir.TagKind.Object) }
        _ { none }
    }
}

// Builds an exit recipe for a live frame-state entry `n` at frame index `x` and operand `op_idx` of `i`.
PipelineExitValueRecipe(g: &helios_ir.Graph, f: &helios_ir.MachFunc, src: &helios_ir.MachAlloc, i: u32, op_idx: int, n: helios_ir.NodeId, x: int, outer: bool): layout.CompileError!helios_ir.Recipe {
    if int(n) >= g.NodeCount() || g.IsDead(n) {
        fail layout.CompileError.Internal()
    }
    if x == helios_ir.FsArgc && outer && g.Op(n) == helios_ir.Op.Param && g.NodeAt(n).imm == helios_ir.ParamArgc {
        r := helios_ir.Recipe.Plain(helios_ir.RecipeTag.Keep) else { fail layout.CompileError.Internal() }
        return r
    }
    match g.Op(n) {
        .RematObject {
            fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
        }
        .RematArguments {
            r := helios_ir.Recipe.Plain(helios_ir.RecipeTag.Arguments) else { fail layout.CompileError.Internal() }
            return r
        }
        _ {}
    }
    ops := f.Operands(i)
    if op_idx < 0 || op_idx >= ops.Len() {
        fail layout.CompileError.Internal()
    }
    v := ops[op_idx].vreg
    var loc := src.OperandLoc(f, i, op_idx)
    konst := f.VregAt(v).konst
    if konst != helios_ir.NoConst && (loc.kind == helios_ir.LocKind.None || f.VregAt(v).rep == helios_ir.Rep.Word64) {
        loc = helios_ir.Location.OfConst(konst)
    }
    if loc.kind == helios_ir.LocKind.Const && x == helios_ir.FsArgc && int(loc.at) < f.ConstCount() && f.ConstAt(Trunc[u32](loc.at)).bits > 0x0FFF_FFFF {
        fail helios_ir.UnsupportedError()
    }
    if loc.kind == helios_ir.LocKind.Slot && loc.at != helios_ir.SlotClosure && loc.at > helios_ir.SlotFirstSpill {
        fail helios_ir.UnsupportedError()
    }
    rep := f.VregAt(v).rep
    var kind := helios_ir.TagKind.Object
    if rep == helios_ir.Rep.Index32 && loc.kind != helios_ir.LocKind.Const {
        kind = PipelineIndexKind(g, n) else { fail helios_ir.UnsupportedError() }
    }
    r := helios_ir.Recipe.FromLocation(loc, rep, kind) else { fail helios_ir.UnsupportedError() }
    return r
}

// Rebuilds `src` with exit descriptors attached for every exit-capable instruction of `f` lacking one (O1 LSRA).
PipelineAttachExits(a: &Arena, g: &helios_ir.Graph, f: &helios_ir.MachFunc, src: &helios_ir.MachAlloc): layout.CompileError!helios_ir.MachAlloc from a {
    var b := try helios_ir.MachAllocBuild.New(a, f)
    for ii in 0..f.InstCount() {
        i := Trunc[u32](ii)
        for k in 0..int(f.InstAt(i).nops) {
            try b.SetOperandLoc(f, i, k, src.OperandLoc(f, i, k))
        }
        if src.HasStackMap(i) {
            try b.AddStackMap(i, src.StackMap(i))
        }
    }
    for vi in 0..f.VregCount() {
        v := Trunc[u32](vi)
        for r in src.RangesOf(v) {
            try b.AddRange(v, r.from, r.to, r.loc)
        }
    }
    for p in 0..f.InstCount() * 2 {
        pt := Trunc[u32](p)
        for m in src.MovesAt(pt) {
            try b.AddMove(pt, m)
        }
    }
    for ei in 0..f.EdgeCount() {
        e := Trunc[u32](ei)
        for m in src.EdgeMoves(e) {
            try b.AddEdgeMove(e, m)
        }
    }
    for oi in 0..src.RematCount() {
        o := src.RematAt(Trunc[u32](oi))
        _ = try b.AddRematObj(o.shape, src.RematFields(o))
    }
    b.SetFrameSlots(src.FrameSlots())

    nfs := g.FrameStateCount()
    var chain := List[helios_ir.FrameStateId].New(a)
    var frame_ops := List[u32].New(a)
    var recipes := List[helios_ir.Recipe].New(a)
    for ii in 0..f.InstCount() {
        i := Trunc[u32](ii)
        if existing := src.ExitOf(i) {
            try b.AddExit(i, existing.state, existing.nframes, src.ExitRecipes(existing))
            continue
        }
        ins := f.InstAt(i)
        if (ins.flags & (helios_ir.InstExit | helios_ir.InstLazyExit)) == 0 || ins.state == helios_ir.NoFrameState {
            continue
        }
        chain.Clear()
        frame_ops.Clear()
        var live: u32 = 0
        var fs := ins.state
        for fs != helios_ir.NoFrameState {
            if int(fs) >= nfs || chain.Len() >= nfs {
                fail layout.CompileError.Verify()
            }
            chain.Push(fs) else { fail helios_ir.LimitError() }
            frame_ops.Push(live) else { fail helios_ir.LimitError() }
            st := g.FrameStateAt(fs)
            for x in 0..int(st.nvalues) {
                if g.FrameStateValue(fs, x) != helios_ir.NoNode {
                    live += 1
                }
            }
            fs = st.parent
        }
        ops := f.Operands(i)
        if int(live) > ops.Len() {
            fail layout.CompileError.Verify()
        }
        base := ops.Len() - int(live)
        recipes.Clear()
        var j := chain.Len()
        for j > 0 {
            j -= 1
            cf := chain[j]
            var k := base + int(frame_ops[j])
            st := g.FrameStateAt(cf)
            outer := st.parent == helios_ir.NoFrameState
            for x in 0..int(st.nvalues) {
                n := g.FrameStateValue(cf, x)
                var r := helios_ir.Recipe.Plain(helios_ir.RecipeTag.Undefined) else { fail layout.CompileError.Internal() }
                if n != helios_ir.NoNode {
                    r = try PipelineExitValueRecipe(g, f, src, i, k, n, x, outer)
                    k += 1
                }
                recipes.Push(r) else { fail helios_ir.LimitError() }
            }
        }
        try b.AddExit(i, ins.state, Trunc[u32](chain.Len()), recipes.Items())
    }
    return try b.Finish(a)
}

// Expected successor count of terminator `term`, or `-1` when `term` is malformed.
VerifyIrWantSuccs(g: &helios_ir.Graph, term: helios_ir.NodeId): int {
    nd := g.NodeAt(term)
    return match nd.op {
        .Jump { 1 }
        .Branch { 2 }
        .Switch {
            if g.InputCount(term) != 1 {
                return -1
            }
            want_cases := Trunc[u32](nd.imm)
            cases := g.ExtraRun(nd.imm)
            if cases.Len() != int(want_cases) {
                return -1
            }
            return cases.Len() + 1
        }
        .Return | .ReturnSentinel | .Exit { 0 }
        _ { -1 }
    }
}

// Verifies block structure, terminator integrity, CFG edge symmetry, and phi arity.
VerifyIrBlocks(g: &helios_ir.Graph): layout.CompileError!void {
    nb := g.BlockCount()
    nn := g.NodeCount()
    if nb <= 0 || g.BlockAt(helios_ir.EntryBlock).dead || g.Preds(helios_ir.EntryBlock).Len() != 0 {
        fail layout.CompileError.Verify()
    }
    for bi in 0..nb {
        b := Trunc[u32](bi)
        blk := g.BlockAt(b)
        if blk.dead {
            if g.Preds(b).Len() != 0 {
                fail layout.CompileError.Verify()
            }
            continue
        }
        term := blk.term
        if term == helios_ir.NoNode || int(term) >= nn || g.IsDead(term) {
            fail layout.CompileError.Verify()
        }
        tnd := g.NodeAt(term)
        if tnd.block != b || !helios_ir.Info(tnd.op).terminator {
            fail layout.CompileError.Verify()
        }
        want_succs := VerifyIrWantSuccs(g, term)
        if want_succs < 0 || want_succs != g.Succs(b).Len() {
            fail layout.CompileError.Verify()
        }
        for s in g.Succs(b) {
            if int(s) >= nb || g.BlockAt(s).dead {
                fail layout.CompileError.Verify()
            }
            if !g.PredIndex(s, b).IsSome() {
                fail layout.CompileError.Verify()
            }
        }
        for p_blk in g.Preds(b) {
            if int(p_blk) >= nb || g.BlockAt(p_blk).dead {
                fail layout.CompileError.Verify()
            }
        }
        // Phis precede non-phi instructions and match predecessor count.
        npreds := g.Preds(b).Len()
        var phi_steps := 0
        var p := g.FirstPhi(b)
        for p != helios_ir.NoNode {
            if int(p) >= nn || g.IsDead(p) || phi_steps >= nn {
                fail layout.CompileError.Verify()
            }
            phi_steps += 1
            pnd := g.NodeAt(p)
            if pnd.block != b || pnd.op != helios_ir.Op.Phi || g.InputCount(p) != npreds {
                fail layout.CompileError.Verify()
            }
            for k in 0..npreds {
                d := g.Input(p, k)
                if d == helios_ir.NoNode || int(d) >= nn || g.IsDead(d) {
                    fail layout.CompileError.Verify()
                }
            }
            p = g.Next(p)
        }
    }
}

// Verifies J30 purity, effect matching, and dominance of all inputs and frame-state values used by node `cur` in block `b`.
VerifyIrNodeUses(g: &helios_ir.Graph, rpo: &helios_ir.Rpo, dom: &helios_ir.DomTree, ord: []u32, b: helios_ir.BlockId, cur: helios_ir.NodeId, nn: int, nfs: int): layout.CompileError!void {
    cnd := g.NodeAt(cur)
    info := helios_ir.Info(cnd.op)
    if cnd.effect != info.effect {
        fail layout.CompileError.Verify()
    }
    if info.pure || cnd.op == helios_ir.Op.Refine {
        if cnd.effect != helios_ir.Effect.Pure || cnd.frame_state != helios_ir.NoFrameState || cnd.flags != 0 || !cnd.locs.IsEmpty() {
            fail layout.CompileError.Verify()
        }
    }
    for k in 0..g.InputCount(cur) {
        d := g.Input(cur, k)
        if d == helios_ir.NoNode || int(d) >= nn || g.IsDead(d) {
            fail layout.CompileError.Verify()
        }
        if !g.IsFloating(d) {
            db := g.NodeAt(d).block
            if db == helios_ir.NoBlock || !rpo.Reachable(db) || !dom.Dominates(db, b) {
                fail layout.CompileError.Verify()
            }
            if db == b && ord[int(d)] >= ord[int(cur)] {
                fail layout.CompileError.Verify()
            }
        }
    }
    var fs := cnd.frame_state
    var fs_steps := 0
    for fs != helios_ir.NoFrameState {
        if int(fs) >= nfs || fs_steps >= nfs {
            fail layout.CompileError.Verify()
        }
        fs_steps += 1
        st := g.FrameStateAt(fs)
        for k in 0..int(st.nvalues) {
            d := g.FrameStateValue(fs, k)
            if d != helios_ir.NoNode {
                if int(d) >= nn || g.IsDead(d) {
                    fail layout.CompileError.Verify()
                }
                if !g.IsFloating(d) {
                    db := g.NodeAt(d).block
                    if db == helios_ir.NoBlock || !rpo.Reachable(db) || !dom.Dominates(db, b) {
                        fail layout.CompileError.Verify()
                    }
                    if db == b && ord[int(d)] >= ord[int(cur)] {
                        fail layout.CompileError.Verify()
                    }
                }
            }
        }
        fs = st.parent
    }
}

// Verifies J30 purity and block-order SSA dominance over all reachable blocks of `g`.
VerifyIrReachable(a: &Arena, g: &helios_ir.Graph): layout.CompileError!void {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    nn := g.NodeCount()
    nfs := g.FrameStateCount()
    var ord := a.Slice[u32](nn) else { fail helios_ir.LimitError() }
    ord.Fill(helios_ir.NoIndex)
    for _, b in rpo.order {
        var idx: u32 = 0
        var p := g.FirstPhi(b)
        for p != helios_ir.NoNode {
            ord[int(p)] = idx
            idx += 1
            p = g.Next(p)
        }
        var cur := g.First(b)
        var inst_steps := 0
        for cur != helios_ir.NoNode {
            if int(cur) >= nn || g.IsDead(cur) || inst_steps >= nn {
                fail layout.CompileError.Verify()
            }
            inst_steps += 1
            cnd := g.NodeAt(cur)
            if cnd.block != b || cnd.op == helios_ir.Op.Phi {
                fail layout.CompileError.Verify()
            }
            if cnd.op == helios_ir.Op.Param && b != helios_ir.EntryBlock {
                fail layout.CompileError.Verify()
            }
            if helios_ir.Info(cnd.op).terminator {
                fail layout.CompileError.Verify()
            }
            ord[int(cur)] = idx
            idx += 1
            cur = g.Next(cur)
        }
        term := g.Terminator(b)
        if int(term) >= nn || g.IsDead(term) || g.NodeAt(term).block != b {
            fail layout.CompileError.Verify()
        }
        ord[int(term)] = idx
    }
    // Check live operand availability, J30 purity payloads, and dominance for placed uses.
    for _, b in rpo.order {
        var cur := g.First(b)
        for cur != helios_ir.NoNode {
            try VerifyIrNodeUses(&*g, &rpo, &dom, ord[..], b, cur, nn, nfs)
            cur = g.Next(cur)
        }
        term := g.Terminator(b)
        try VerifyIrNodeUses(&*g, &rpo, &dom, ord[..], b, term, nn, nfs)
        // Check incoming phi operands along predecessor edges.
        npreds := g.Preds(b).Len()
        var p := g.FirstPhi(b)
        for p != helios_ir.NoNode {
            for k in 0..npreds {
                pred := g.Preds(b)[k]
                d := g.Input(p, k)
                if d != helios_ir.NoNode && !g.IsFloating(d) {
                    db := g.NodeAt(d).block
                    if db == helios_ir.NoBlock || !rpo.Reachable(db) || !dom.Dominates(db, pred) {
                        fail layout.CompileError.Verify()
                    }
                }
            }
            p = g.Next(p)
        }
    }
}

/// Release IR verification: block/terminator/CFG integrity, phi arity, dominance, and J30 purity.
export VerifyIrBasic(a: &Arena, g: &helios_ir.Graph): layout.CompileError!void {
    try VerifyIrBlocks(g)
    try VerifyIrReachable(a, g)
}

// Verifies O1 placed-IR invariant: `VerifyIrBasic` plus no floating (`NoBlock`) inputs in live reachable nodes or frame states.
VerifyIrPlaced(a: &Arena, g: &helios_ir.Graph): layout.CompileError!void {
    try VerifyIrBasic(a, g)
    rpo := try helios_ir.ComputeRpo(g, a)
    nfs := g.FrameStateCount()
    for _, b in rpo.order {
        var p := g.FirstPhi(b)
        for p != helios_ir.NoNode {
            for k in 0..g.InputCount(p) {
                d := g.Input(p, k)
                if d != helios_ir.NoNode && g.IsFloating(d) {
                    fail layout.CompileError.Verify()
                }
            }
            p = g.Next(p)
        }
        var cur := g.First(b)
        for cur != helios_ir.NoNode {
            try VerifyIrPlacedUses(g, cur, nfs)
            cur = g.Next(cur)
        }
        try VerifyIrPlacedUses(g, g.Terminator(b), nfs)
    }
}

VerifyIrPlacedUses(g: &helios_ir.Graph, n: helios_ir.NodeId, nfs: int): layout.CompileError!void {
    for k in 0..g.InputCount(n) {
        if g.IsFloating(g.Input(n, k)) {
            fail layout.CompileError.Verify()
        }
    }
    var fs := g.NodeAt(n).frame_state
    var steps := 0
    for fs != helios_ir.NoFrameState {
        if int(fs) >= nfs || steps >= nfs {
            fail layout.CompileError.Verify()
        }
        steps += 1
        st := g.FrameStateAt(fs)
        for k in 0..int(st.nvalues) {
            d := g.FrameStateValue(fs, k)
            if d != helios_ir.NoNode && g.IsFloating(d) {
                fail layout.CompileError.Verify()
            }
        }
        fs = st.parent
    }
}

/// Release IR and post-allocation verification (`VerifyIrBasic` + `verify_rel.VerifyAlloc` + `verify_rel.VerifyJ27` +
/// `verify_rel.VerifyA36`).
export VerifyRel(a: &Arena, g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc): layout.CompileError!void {
    try VerifyIrBasic(a, g)
    if !f.IsFinished() || f.BlockCount() <= 0 {
        fail layout.CompileError.Verify()
    }
    try verify_rel.VerifyAlloc(f, alloc, a)
    try verify_rel.VerifyJ27(f, alloc)
    try verify_rel.VerifyA36(g, f, alloc, a)
}
