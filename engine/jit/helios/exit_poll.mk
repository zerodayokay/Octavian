// Why: Determines which loop back-edge `Poll` nodes can safely omit explicit interrupt checks because a dominating prologue JS call already polls.
// What: `ExitPollPlan` (`IsFolded`, `FoldedCount`) and `ExitPollPlanBuild`.
// How: Computes dominators and marks blocks containing default/fast prologue JS calls (`CallJs`, `ConstructJs`, `CallFast`), folding a `Poll` only when a marked block dominates it from its loop header in a reducible loop; keeps `Poll` nodes intact as GC safepoints.

import helios_ir
import layout

/// For each back-edge `Poll`, whether 4.6's rule keeps its explicit interrupt test.
export view struct ExitPollPlan {
    folded: mut []bool
    nfolded: int
}

/// True when poll `n`'s explicit test is left out (a dominating prologue call polls for it).
export ExitPollPlan.IsFolded(&self, n: helios_ir.NodeId): bool {
    return int(n) < self.folded.Len() && self.folded[int(n)]
}

/// The number of folded polls.
export ExitPollPlan.FoldedCount(&self): int {
    return self.nfolded
}

// True for a call that runs a callee's prologue (3.8, 3.9): the default form or a fast-path entry.
ExitRunsPrologue(op: helios_ir.Op): bool {
    return match op {
        .CallJs | .ConstructJs | .CallFast { true }
        _ { false }
    }
}

/// The poll plan of `g`, in `a`. O(nodes + polls x dominator-path length).
export ExitPollPlanBuild(g: &helios_ir.Graph, a: &Arena): layout.CompileError!ExitPollPlan from a {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    var folded := a.Slice[bool](g.NodeCount()) else { fail ExitOom() }
    folded.Fill(false)
    // A block's prologue call, and every poll, in one walk of the lists.
    var has_call := a.Slice[bool](g.BlockCount()) else { fail ExitOom() }
    has_call.Fill(false)
    var polls := List[helios_ir.NodeId].New(a)
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead || !rpo.Reachable(b) {
            continue
        }
        var n := g.First(b)
        for n != helios_ir.NoNode {
            op := g.Op(n)
            if op == helios_ir.Op.Poll {
                polls.Push(n) else { fail ExitOom() }
            } else if ExitRunsPrologue(op) {
                has_call[bi] = true
            }
            n = g.Next(n)
        }
    }
    var nfolded := 0
    for p in polls.Items() {
        if ExitPollFolds(g, &dom, has_call[..], p) {
            folded[int(p)] = true
            nfolded += 1
        }
    }
    return ExitPollPlan(folded: folded, nfolded: nfolded)
}

// True when poll `p`'s back-edge is dominated, from its loop header, by a block with a prologue call. A call in the
// poll's own block counts only before the poll.
ExitPollFolds(g: &helios_ir.Graph, dom: &helios_ir.DomTree, has_call: []bool, p: helios_ir.NodeId): bool {
    b := g.NodeAt(p).block
    t := g.Terminator(b)
    if t == helios_ir.NoNode || g.Op(t) != helios_ir.Op.Jump {
        return false
    }
    h := g.Succs(b)[0]
    if !dom.Dominates(h, b) {
        return false
    }
    var m := g.Prev(p)
    for m != helios_ir.NoNode {
        if ExitRunsPrologue(g.Op(m)) {
            return true
        }
        m = g.Prev(m)
    }
    if b == h {
        return false
    }
    var x := dom.Idom(b)
    for x != helios_ir.NoBlock {
        if has_call[int(x)] {
            return true
        }
        if x == h {
            return false
        }
        x = dom.Idom(x)
    }
    return false
}
