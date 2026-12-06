// Why: every Helios IR pass needs structural SSA, representation, effect, purity, safepoint, and call checks.
//
// What: SsaRow, Finding, VerifySsa, FirstFinding, CheckTerminators, CheckPhiArity, CheckReps,
// CheckEffects, CheckPurity, CheckDominance, CheckAddrSafepoints, and CheckCallEdges.
//
// How: each row walks Graph independently and returns its first Finding, checking block terminators,
// phi arity, op-table reps/effects, dominance, placed Addr safepoint safety, and post-call sentinel edges.

import helios_ir
import layout

/// A core SSA verifier row checked on Helios IR.
export enum SsaRow {
    /// The entry is live with no predecessor; every live block has one terminator, which ends it, and its lists
    /// hold what they should.
    Terminator
    /// Every phi has one operand per predecessor edge, none unset.
    PhiArity
    /// Every operand and frame-state entry is a live node that dominates its use.
    Dominance
    /// Each node's operand count and representations agree with its op row.
    Reps
    /// Each node's effect class is its op row's, and a node that can leave the code has its exit's frame state.
    Effects
    /// J30: a pure op's node has no effect payload (frame state, flags, locations) and effect `Pure`; only a pure
    /// op's node (or a frame-state recipe) is detached; a `Param` stands in the entry block.
    Purity
    /// J26: an `Addr` value is used only in its own block, with no safepoint between its definition and a use, the
    /// use included.
    AddrSafepoint
    /// 5.3 step 5 (CT9.2, CT11.3): a call that may throw is tested for the sentinel before any effect, TERM first.
    CallEdge
}

/// One verifier finding: the row, and the node and block it is about (`NoNode` or `NoBlock` when none applies).
export struct Finding {
    /// The row that failed.
    export row: SsaRow
    /// The node at fault, or `helios_ir.NoNode`.
    export node: helios_ir.NodeId
    /// The block at fault, or `helios_ir.NoBlock`.
    export block: helios_ir.BlockId
}

// A finding of `row` at node `n` of block `b`.
SsaAt(row: SsaRow, n: helios_ir.NodeId, b: helios_ir.BlockId): ?Finding {
    return some(Finding(row: row, node: n, block: b))
}

// The error an exhausted arena becomes (12 section 11's arena limit).
SsaOom(): layout.CompileError {
    return helios_ir.LimitError()
}

/// Runs every SSA row over `g` and fails with `CompileError.Verify` at the first finding. Scratch memory comes from
/// `a`. O(nodes + operands + frame-state entries + blocks + edges).
export VerifySsa(g: &helios_ir.Graph, a: &Arena): layout.CompileError!void {
    f := try FirstFinding(g, a)
    if f.IsSome() {
        fail layout.CompileError.Verify()
    }
}

/// The first finding of any SSA row over `g`, rows in `SsaRow`'s order, or none.
export FirstFinding(g: &helios_ir.Graph, a: &Arena): layout.CompileError!?Finding {
    if f := CheckTerminators(g) {
        return some(f)
    }
    if f := CheckPhiArity(g) {
        return some(f)
    }
    if f := try CheckDominance(g, a) {
        return some(f)
    }
    if f := CheckReps(g) {
        return some(f)
    }
    if f := CheckEffects(g) {
        return some(f)
    }
    if f := CheckPurity(g) {
        return some(f)
    }
    if f := try CheckAddrSafepoints(g, a) {
        return some(f)
    }
    return CheckCallEdges(g)
}

// The successor count `t`'s op gives its block, or -1 when `t` is no terminator.
SsaWantSuccs(g: &helios_ir.Graph, t: helios_ir.NodeId): int {
    return match g.Op(t) {
        .Jump { 1 }
        .Branch { 2 }
        .Switch { g.ExtraRun(g.NodeAt(t).imm).Len() + 1 }
        .Return | .ReturnSentinel | .Exit { 0 }
        _ { -1 }
    }
}

/// 7.1's "one terminator per block": the entry (block 0) is live and no edge enters it, so its phis, had it any,
/// would need no entry value; every live block has a terminator of a terminator op, as many successors as that op
/// names, all live; its phi list holds only its phis and its node list no phi and no terminator.
export CheckTerminators(g: &helios_ir.Graph): ?Finding {
    if g.BlockCount() == 0 {
        return SsaAt(SsaRow.Terminator, helios_ir.NoNode, helios_ir.NoBlock)
    }
    entry := g.BlockAt(helios_ir.EntryBlock)
    if entry.dead || entry.npreds != 0 {
        return SsaAt(SsaRow.Terminator, helios_ir.NoNode, helios_ir.EntryBlock)
    }
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        blk := g.BlockAt(b)
        if blk.dead {
            continue
        }
        t := blk.term
        if t == helios_ir.NoNode {
            return SsaAt(SsaRow.Terminator, helios_ir.NoNode, b)
        }
        want := SsaWantSuccs(g, t)
        if want < 0 || g.NodeAt(t).block != b || want != int(blk.nsuccs) {
            return SsaAt(SsaRow.Terminator, t, b)
        }
        for s in g.Succs(b) {
            if g.BlockAt(s).dead {
                return SsaAt(SsaRow.Terminator, t, b)
            }
        }
        var n := blk.first_phi
        for n != helios_ir.NoNode {
            if g.Op(n) != helios_ir.Op.Phi || g.NodeAt(n).block != b {
                return SsaAt(SsaRow.Terminator, n, b)
            }
            n = g.Next(n)
        }
        n = blk.first
        for n != helios_ir.NoNode {
            op := g.Op(n)
            if op == helios_ir.Op.Phi || helios_ir.Info(op).terminator || g.NodeAt(n).block != b {
                return SsaAt(SsaRow.Terminator, n, b)
            }
            n = g.Next(n)
        }
    }
    return none
}

/// 7.1's "one phi input per predecessor": every phi of a live block has exactly one operand per predecessor edge,
/// and none is unset.
export CheckPhiArity(g: &helios_ir.Graph): ?Finding {
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        blk := g.BlockAt(b)
        if blk.dead {
            continue
        }
        var n := blk.first_phi
        for n != helios_ir.NoNode {
            if g.InputCount(n) != int(blk.npreds) {
                return SsaAt(SsaRow.PhiArity, n, b)
            }
            for k in 0..g.InputCount(n) {
                if g.Input(n, k) == helios_ir.NoNode {
                    return SsaAt(SsaRow.PhiArity, n, b)
                }
            }
            n = g.Next(n)
        }
    }
    return none
}

/// 7.1's representation row (5.5): each node's operand count and representations, and its own representation,
/// agree with its op row (`RepSpec.Out` naming the node's own representation).
export CheckReps(g: &helios_ir.Graph): ?Finding {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) {
            continue
        }
        nd := g.NodeAt(n)
        info := helios_ir.Info(nd.op)
        k := g.InputCount(n)
        if k < int(info.fixed) || (!info.Variadic() && k != int(info.fixed)) {
            return SsaAt(SsaRow.Reps, n, nd.block)
        }
        if !info.out.Accepts(nd.rep, nd.rep) {
            return SsaAt(SsaRow.Reps, n, nd.block)
        }
        for j in 0..k {
            d := g.Input(n, j)
            if d == helios_ir.NoNode {
                continue
            }
            spec := if j < int(info.fixed) { info.ins[j] } else { info.rest }
            if !spec.Accepts(g.RepOf(d), nd.rep) {
                return SsaAt(SsaRow.Reps, n, nd.block)
            }
        }
    }
    return none
}

/// 7.1's effect row: each node's effect class is its op row's, and a node that can leave the code carries the frame
/// state its exit is encoded from (5.9, CT9): every check, `Exit` and `Poll`, and a call that may throw, run script or
/// break an assumption (its lazy exit's, CT4.7). A call's own frame state names no value for its pending register,
/// which the exit fills with the call's result.
export CheckEffects(g: &helios_ir.Graph): ?Finding {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) {
            continue
        }
        nd := g.NodeAt(n)
        if nd.effect != helios_ir.Info(nd.op).effect {
            return SsaAt(SsaRow.Effects, n, nd.block)
        }
        if SsaNeedsState(nd) && nd.frame_state == helios_ir.NoFrameState {
            return SsaAt(SsaRow.Effects, n, nd.block)
        }
        if nd.effect == helios_ir.Effect.Call && nd.frame_state != helios_ir.NoFrameState && !SsaPendingFree(g, nd.frame_state) {
            return SsaAt(SsaRow.Effects, n, nd.block)
        }
    }
    return none
}

// True when frame state `fs` names no pending register, or names one of its registers with no value there.
// `pending` is a Lumen register (sem numbering, 0 is `this`), whose value is `FsThis + pending`
// (`helios.BuildFsSlot`); a call never writes `this`, and an index past the frame's registers names no register.
SsaPendingFree(g: &helios_ir.Graph, fs: helios_ir.FrameStateId): bool {
    st := g.FrameStateAt(fs)
    if st.pending == helios_ir.NoReg {
        return true
    }
    if st.pending == 0 || int(st.pending) >= int(st.nvalues) - helios_ir.FsThis {
        return false
    }
    return g.FrameStateValue(fs, helios_ir.FsThis + int(st.pending)) == helios_ir.NoNode
}

// True when node `nd` can leave the code and so needs a frame state (see CheckEffects).
SsaNeedsState(nd: &helios_ir.Node): bool {
    return match nd.effect {
        .Check { true }
        .Call { nd.op == helios_ir.Op.Poll || (nd.flags & (helios_ir.CallMayThrow | helios_ir.CallMayRunScript | helios_ir.CallMayBreakAssumption)) != 0 }
        _ { false }
    }
}

/// J30's row: movable nodes, plus the pinned `Param` and `Refine`, are effect-free (no frame state, flags or
/// locations). Only a movable node may be detached, besides the frame-state recipes `RematObject`
/// and `RematArguments`, which compute nothing (a detached load floats above its guard, a detached store is dropped);
/// and a `Param`, the entry's value of a frame cell or register, stands in the entry block.
export CheckPurity(g: &helios_ir.Graph): ?Finding {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) {
            continue
        }
        nd := g.NodeAt(n)
        movable := helios_ir.Info(nd.op).pure
        if movable || nd.op == helios_ir.Op.Param || nd.op == helios_ir.Op.Refine {
            if nd.effect != helios_ir.Effect.Pure || nd.frame_state != helios_ir.NoFrameState || nd.flags != 0 || !nd.locs.IsEmpty() {
                return SsaAt(SsaRow.Purity, n, nd.block)
            }
        }
        recipe := nd.op == helios_ir.Op.RematObject || nd.op == helios_ir.Op.RematArguments
        if (nd.block == helios_ir.NoBlock && !movable && !recipe) || (nd.op == helios_ir.Op.Param && nd.block != helios_ir.EntryBlock) {
            return SsaAt(SsaRow.Purity, n, nd.block)
        }
    }
    return none
}

// What dominance is decided over: the tree, the positions, and each detached node's anchor.
view struct SsaDomFacts {
    rpo: helios_ir.Rpo
    dom: helios_ir.DomTree
    pos: []u32
    // A detached (O2 pure) node's anchor: the deepest placed node among its operands, through other detached nodes,
    // which every use of it must be dominated by (6.5: "the latest of its operands' blocks"); NoNode when it has
    // none (constants, parameters).
    anchor: mut []helios_ir.NodeId
}

// The deeper of two placed nodes on one dominator chain, or none when neither dominates the other.
SsaDeeper(g: &helios_ir.Graph, f: &SsaDomFacts, x: helios_ir.NodeId, y: helios_ir.NodeId): ?helios_ir.NodeId {
    if x == helios_ir.NoNode {
        return some(y)
    }
    if y == helios_ir.NoNode || x == y {
        return some(x)
    }
    if helios_ir.NodeDominates(g, &f.dom, f.pos, x, y) {
        return some(y)
    }
    if helios_ir.NodeDominates(g, &f.dom, f.pos, y, x) {
        return some(x)
    }
    return none
}

// The anchor of every detached node, by an explicit-stack post-order; a finding when a detached node's
// operands lie on no one dominator chain, are removed or unset, or form a cycle.
SsaAnchors(g: &helios_ir.Graph, f: mut SsaDomFacts, a: &Arena): layout.CompileError!?Finding {
    nn := g.NodeCount()
    // 0 unvisited, 1 on the stack, 2 done.
    var state := a.Slice[u8](nn) else { fail SsaOom() }
    var stack := List[helios_ir.NodeId].New(a)
    for i in 0..nn {
        root := Trunc[u32](i)
        if state[i] != 0 || !g.IsFloating(root) || !helios_ir.IsLiveNode(g, root) {
            continue
        }
        stack.Push(root) else { fail SsaOom() }
        state[i] = 1
        for stack.Len() > 0 {
            n := stack[stack.Len() - 1]
            // Push the first detached operand not done yet; finish n once none is left.
            var pushed := false
            for k in 0..g.InputCount(n) {
                d := g.Input(n, k)
                if d == helios_ir.NoNode || !g.IsFloating(d) || state[int(d)] == 2 {
                    continue
                }
                if state[int(d)] == 1 || !helios_ir.IsLiveNode(g, d) {
                    return SsaAt(SsaRow.Dominance, n, helios_ir.NoBlock)
                }
                state[int(d)] = 1
                stack.Push(d) else { fail SsaOom() }
                pushed = true
                break
            }
            if pushed {
                continue
            }
            _ = stack.Pop()
            var best := helios_ir.NoNode
            for k in 0..g.InputCount(n) {
                d := g.Input(n, k)
                if d == helios_ir.NoNode || g.IsDead(d) {
                    return SsaAt(SsaRow.Dominance, n, helios_ir.NoBlock)
                }
                cand := if g.IsFloating(d) { f.anchor[int(d)] } else { d }
                best = SsaDeeper(g, &*f, best, cand) else { return SsaAt(SsaRow.Dominance, n, helios_ir.NoBlock) }
            }
            f.anchor[int(n)] = best
            state[int(n)] = 2
        }
    }
    return none
}

// True when operand `d` is available at `point`, a placed node: `d` (or a detached `d`'s anchor) dominates it.
SsaAvailable(g: &helios_ir.Graph, f: &SsaDomFacts, d: helios_ir.NodeId, point: helios_ir.NodeId): bool {
    def := if g.IsFloating(d) { f.anchor[int(d)] } else { d }
    if def == helios_ir.NoNode {
        return true
    }
    return helios_ir.NodeDominates(g, &f.dom, f.pos, def, point)
}

// The finding for placed node `n` of reachable block `b`, if one of its operands or frame-state entries is unset,
// removed, or not available where it is used (a phi's operand i at the end of predecessor i).
SsaUseFinding(g: &helios_ir.Graph, f: &SsaDomFacts, n: helios_ir.NodeId, b: helios_ir.BlockId): ?Finding {
    phi := g.Op(n) == helios_ir.Op.Phi
    for k in 0..g.InputCount(n) {
        d := g.Input(n, k)
        if d == helios_ir.NoNode {
            if phi {
                // An unset phi operand is CheckPhiArity's finding.
                continue
            }
            return SsaAt(SsaRow.Dominance, n, b)
        }
        if g.IsDead(d) {
            return SsaAt(SsaRow.Dominance, n, b)
        }
        var point := n
        if phi {
            preds := g.Preds(b)
            if k >= preds.Len() || !f.rpo.Reachable(preds[k]) {
                continue
            }
            point = g.Terminator(preds[k])
            if point == helios_ir.NoNode {
                continue
            }
        }
        if !SsaAvailable(g, f, d, point) {
            return SsaAt(SsaRow.Dominance, n, b)
        }
    }
    var fs := g.NodeAt(n).frame_state
    for fs != helios_ir.NoFrameState {
        st := g.FrameStateAt(fs)
        for k in 0..int(st.nvalues) {
            d := g.FrameStateValue(fs, k)
            if d == helios_ir.NoNode {
                continue
            }
            if g.IsDead(d) || !SsaAvailable(g, f, d, n) {
                return SsaAt(SsaRow.Dominance, n, b)
            }
        }
        fs = st.parent
    }
    return none
}

// The finding for the phis, the nodes and the terminator of reachable block `b`.
SsaBlockUseFinding(g: &helios_ir.Graph, f: &SsaDomFacts, b: helios_ir.BlockId): ?Finding {
    var n := g.FirstPhi(b)
    for n != helios_ir.NoNode {
        if x := SsaUseFinding(g, f, n, b) {
            return some(x)
        }
        n = g.Next(n)
    }
    n = g.First(b)
    for n != helios_ir.NoNode {
        if x := SsaUseFinding(g, f, n, b) {
            return some(x)
        }
        n = g.Next(n)
    }
    t := g.Terminator(b)
    if t == helios_ir.NoNode {
        return none
    }
    return SsaUseFinding(g, f, t, b)
}

/// 7.1's "every use dominated by its definition": every operand and frame-state entry of every placed node of a
/// block reachable from the entry is a live node that dominates the use (a phi's operand i dominates the end of
/// predecessor i; a detached pure node is available where its anchor dominates, 6.5). Allocates its orders in `a`.
export CheckDominance(g: &helios_ir.Graph, a: &Arena): layout.CompileError!?Finding {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    pos := try helios_ir.ComputePositions(g, a)
    var anchor := a.Slice[u32](g.NodeCount()) else { fail SsaOom() }
    for i in 0..g.NodeCount() {
        anchor[i] = helios_ir.NoNode
    }
    var facts := SsaDomFacts(rpo: rpo, dom: dom, pos: pos, anchor: anchor)
    if x := try SsaAnchors(g, mut facts, a) {
        return some(x)
    }
    for b in facts.rpo.order {
        if x := SsaBlockUseFinding(g, &facts, b) {
            return some(x)
        }
    }
    return none
}

/// J26's row before register allocation: a placed `Addr`
/// value is used, by operand or frame-state entry, only by placed nodes of its own block, none a phi, and no
/// safepoint (an allocation, or a call that may collect) lies after its definition up to and including the use: an
/// address passed to a call that may collect is live into the collection, which may move its object. Detached nodes
/// are checked once elaboration has placed them. O(nodes + operands + the users' frame-state chains); allocates one
/// node-sized array in `a`.
export CheckAddrSafepoints(g: &helios_ir.Graph, a: &Arena): layout.CompileError!?Finding {
    // before[n]: the safepoints strictly before n in its block's order (the terminator last).
    var before := a.Slice[u32](g.NodeCount()) else { fail SsaOom() }
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead {
            continue
        }
        var c: u32 = 0
        var n := g.First(b)
        for n != helios_ir.NoNode {
            before[int(n)] = c
            if g.IsSafepoint(n) {
                c += 1
            }
            n = g.Next(n)
        }
        t := g.Terminator(b)
        if t != helios_ir.NoNode {
            before[int(t)] = c
        }
    }
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead {
            continue
        }
        var n := g.FirstPhi(b)
        for n != helios_ir.NoNode {
            if SsaAddrUse(g, before[..], n, b, true) {
                return SsaAt(SsaRow.AddrSafepoint, n, b)
            }
            n = g.Next(n)
        }
        n = g.First(b)
        for n != helios_ir.NoNode {
            if SsaAddrUse(g, before[..], n, b, false) {
                return SsaAt(SsaRow.AddrSafepoint, n, b)
            }
            n = g.Next(n)
        }
        t := g.Terminator(b)
        if t != helios_ir.NoNode && SsaAddrUse(g, before[..], t, b, false) {
            return SsaAt(SsaRow.AddrSafepoint, t, b)
        }
    }
    return none
}

// True when placed node `u` of block `b` (a phi when `phi`) uses a placed `Addr` it may not: by operand or by frame
// state, one of another block, any one when `u` is a phi, or one with a safepoint after it up to `u`, `u` included.
SsaAddrUse(g: &helios_ir.Graph, before: []u32, u: helios_ir.NodeId, b: helios_ir.BlockId, phi: bool): bool {
    at: u32 = if phi { 0 } else { before[int(u)] + (if g.IsSafepoint(u) { 1 } else { 0 }) }
    for k in 0..g.InputCount(u) {
        if SsaBadAddr(g, before, g.Input(u, k), b, at, phi) {
            return true
        }
    }
    var fs := g.NodeAt(u).frame_state
    for fs != helios_ir.NoFrameState {
        st := g.FrameStateAt(fs)
        for k in 0..int(st.nvalues) {
            if SsaBadAddr(g, before, g.FrameStateValue(fs, k), b, at, phi) {
                return true
            }
        }
        fs = st.parent
    }
    return false
}

// True when `d` is a placed, live `Addr` that a use at safepoint count `at` of block `b` may not read.
SsaBadAddr(g: &helios_ir.Graph, before: []u32, d: helios_ir.NodeId, b: helios_ir.BlockId, at: u32, phi: bool): bool {
    if d == helios_ir.NoNode || g.IsDead(d) || g.IsFloating(d) || g.RepOf(d) != helios_ir.Rep.Addr {
        return false
    }
    if phi || g.NodeAt(d).block != b {
        return true
    }
    // A safepoint that defines the address (a call returning one) comes before the value exists.
    own: u32 = if g.IsSafepoint(d) { 1 } else { 0 }
    return at > before[int(d)] + own
}

/// Checks the canonical form of every exceptional call edge (CT9.2, CT11.3): a placed call
/// that may throw is followed in its block by no node with an effect, so nothing runs on a sentinel result before
/// it is tested, and its block ends with a `Branch` on `TagTest(call, Sentinel)`; that branch's taken successor,
/// past blocks that only jump, ends with a `Branch` on `TagTest(call, Term)` with no node with an effect before it,
/// so TERM is tested first. The tested value may reach a test through `Copy` nodes and phis whose operands are all
/// that value (such as a loop's exit phis). A `Poll` defines no value: its TERM leaves through its exit (CT11.2).
export CheckCallEdges(g: &helios_ir.Graph): ?Finding {
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead {
            continue
        }
        var n := g.First(b)
        for n != helios_ir.NoNode {
            nd := g.NodeAt(n)
            if nd.effect == helios_ir.Effect.Call && nd.op != helios_ir.Op.Poll && (nd.flags & helios_ir.CallMayThrow) != 0 {
                if f := SsaCallEdgeFinding(g, b, n) {
                    return some(f)
                }
            }
            n = g.Next(n)
        }
    }
    return none
}

// The finding for may-throw call `c` of block `b`, if its sentinel and TERM tests are not 5.3 step 5's.
SsaCallEdgeFinding(g: &helios_ir.Graph, b: helios_ir.BlockId, c: helios_ir.NodeId): ?Finding {
    if x := SsaFirstEffect(g, g.Next(c)) {
        return SsaAt(SsaRow.CallEdge, x, b)
    }
    // A row runs alone too: a branch with no successor (the terminator row's finding) is not followed.
    if !SsaTestsTag(g, g.Terminator(b), c, helios_ir.TagKind.Sentinel) || g.Succs(b).Len() == 0 {
        return SsaAt(SsaRow.CallEdge, c, b)
    }
    s := SsaPastJumps(g, g.Succs(b)[0])
    if s == helios_ir.NoBlock {
        return SsaAt(SsaRow.CallEdge, c, b)
    }
    if x := SsaFirstEffect(g, g.First(s)) {
        return SsaAt(SsaRow.CallEdge, x, s)
    }
    if !SsaTestsTag(g, g.Terminator(s), c, helios_ir.TagKind.Term) {
        return SsaAt(SsaRow.CallEdge, c, s)
    }
    return none
}

// The first node with an effect from `n` on along its list, or none.
SsaFirstEffect(g: &helios_ir.Graph, n: helios_ir.NodeId): ?helios_ir.NodeId {
    var x := n
    for x != helios_ir.NoNode {
        if g.NodeAt(x).effect != helios_ir.Effect.Pure {
            return some(x)
        }
        x = g.Next(x)
    }
    return none
}

// The block control reaches from `s` past blocks that only jump (a `Jump` and no node with an effect), or `NoBlock`
// when the jumps cycle.
SsaPastJumps(g: &helios_ir.Graph, s: helios_ir.BlockId): helios_ir.BlockId {
    var x := s
    for _ in 0..g.BlockCount() {
        t := g.Terminator(x)
        if t == helios_ir.NoNode || g.Op(t) != helios_ir.Op.Jump || g.Succs(x).Len() == 0 || SsaFirstEffect(g, g.First(x)).IsSome() {
            return x
        }
        x = g.Succs(x)[0]
    }
    return helios_ir.NoBlock
}

// True when terminator `t` is a `Branch` on `TagTest(v, kind)` and `v` stands for `c`.
SsaTestsTag(g: &helios_ir.Graph, t: helios_ir.NodeId, c: helios_ir.NodeId, kind: helios_ir.TagKind): bool {
    if t == helios_ir.NoNode || g.Op(t) != helios_ir.Op.Branch || g.InputCount(t) != 1 {
        return false
    }
    x := g.Input(t, 0)
    if x == helios_ir.NoNode || g.Op(x) != helios_ir.Op.TagTest || g.InputCount(x) != 1 || g.NodeAt(x).imm != u64(u8(kind)) {
        return false
    }
    return SsaSourceOf(g, g.Input(x, 0)) == c
}

// The value `v` stands for through `Copy` nodes and phis whose operands are all one value (or the phi itself), or
// `NoNode` past NodeCount steps.
SsaSourceOf(g: &helios_ir.Graph, v: helios_ir.NodeId): helios_ir.NodeId {
    var x := v
    for _ in 0..g.NodeCount() {
        if x == helios_ir.NoNode {
            return x
        }
        op := g.Op(x)
        if op == helios_ir.Op.Copy && g.InputCount(x) == 1 {
            x = g.Input(x, 0)
            continue
        }
        if op != helios_ir.Op.Phi {
            return x
        }
        var only := helios_ir.NoNode
        for k in 0..g.InputCount(x) {
            o := g.Input(x, k)
            if o == x {
                continue
            }
            if only != helios_ir.NoNode && o != only {
                return x
            }
            only = o
        }
        if only == helios_ir.NoNode {
            return x
        }
        x = only
    }
    return helios_ir.NoNode
}
