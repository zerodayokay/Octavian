// Why: non-fast optimized entries must validate dependencies before executing any body work or loads.
//
// What: EntryFinding and CheckEntryDep.
//
// How: verifies the entry block contains only pure prologue nodes before the dependency-status test,
// checks the non-VALID arm handles UNVALIDATED/reload/sentinel returns, and checks VALID dominates the body.

import helios
import helios_ir

/// One finding of J44's row: the node at fault and its block, or `helios_ir.NoNode` when the entry block has no
/// test at all.
export struct EntryFinding {
    /// The node at fault (a node before the test, an effectful node inside it, or the entry block's terminator when
    /// it is no `Branch`), or `helios_ir.NoNode` for a missing test.
    export node: helios_ir.NodeId
    /// Its block.
    export block: helios_ir.BlockId
}

// True when `n` is part of the IR's prologue: a pure node of no operand.
EntryIsPrologue(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    return g.NodeAt(n).effect == helios_ir.Effect.Pure && g.InputCount(n) == 0
}

// A finding at node `n` of the entry block.
EntryAt(n: helios_ir.NodeId): ?EntryFinding {
    return some(EntryFinding(node: n, block: helios_ir.EntryBlock))
}

// Before choosing an outcome, a slow-path block may run only the specified effects, in order.
EntryEffects(g: &helios_ir.Graph, b: helios_ir.BlockId, allowed: []helios_ir.NodeId): ?EntryFinding {
    if g.FirstPhi(b) != helios_ir.NoNode {
        return some(EntryFinding(node: g.FirstPhi(b), block: b))
    }
    var k := 0
    var n := g.First(b)
    for n != helios_ir.NoNode {
        if g.NodeAt(n).effect != helios_ir.Effect.Pure {
            if k == allowed.Len() || n != allowed[k] {
                return some(EntryFinding(node: n, block: b))
            }
            k += 1
        }
        n = g.Next(n)
    }
    if k != allowed.Len() {
        return some(EntryFinding(node: g.Terminator(b), block: b))
    }
    return none
}

// Exclusive incoming links prevent a block in the prologue, sentinel path or invalid detour from being a loop
// header or an entry from the optimized body. Together they also exclude aliases between the test's blocks.
EntryLink(g: &helios_ir.Graph, b: helios_ir.BlockId, from: helios_ir.BlockId): bool {
    pred := g.Preds(b)
    return !g.BlockAt(b).dead && pred.Len() == 1 && pred[0] == from
}

EntryJoin(g: &helios_ir.Graph, b: helios_ir.BlockId, a: helios_ir.BlockId, d: helios_ir.BlockId): bool {
    pred := g.Preds(b)
    return !g.BlockAt(b).dead && a != d && pred.Len() == 2 &&
        ((pred[0] == a && pred[1] == d) || (pred[0] == d && pred[1] == a))
}

EntryTagBranch(g: &helios_ir.Graph, b: helios_ir.BlockId, call: helios_ir.NodeId, tag: helios_ir.TagKind): bool {
    term := g.Terminator(b)
    if term == helios_ir.NoNode || g.Op(term) != helios_ir.Op.Branch || g.InputCount(term) != 1 || g.Succs(b).Len() != 2 {
        return false
    }
    tag_test := g.Input(term, 0)
    return tag_test != helios_ir.NoNode && g.Op(tag_test) == helios_ir.Op.TagTest && g.InputCount(tag_test) == 1 &&
        g.NodeAt(tag_test).block == b && g.NodeAt(tag_test).imm == u64(u8(tag)) && g.Input(tag_test, 0) == call
}

EntrySentinel(g: &helios_ir.Graph, b: helios_ir.BlockId, from: helios_ir.BlockId, kind: u64): bool {
    term := g.Terminator(b)
    return EntryLink(g, b, from) && EntryEffects(g, b, helios_ir.NoInputs).IsNone() &&
        term != helios_ir.NoNode && g.Op(term) == helios_ir.Op.ReturnSentinel && g.NodeAt(term).imm == kind &&
        g.InputCount(term) == 0 && g.Succs(b).Len() == 0
}

EntryKeep(g: &helios_ir.Graph, b: helios_ir.BlockId): bool {
    term := g.Terminator(b)
    return term != helios_ir.NoNode && g.Op(term) == helios_ir.Op.Exit && g.InputCount(term) == 0 &&
        g.Succs(b).Len() == 0 && g.NodeAt(term).check == helios_ir.CheckKind.TierUp &&
        helios.OsrIsInPlace(g, g.NodeAt(term).frame_state)
}

// The staged default detour and OSR use a Keep exit; resume dispatches to one Keep exit per admitted point.
EntryInvalid(g: &helios_ir.Graph, b: helios_ir.BlockId): ?EntryFinding {
    if f := EntryEffects(g, b, helios_ir.NoInputs) {
        return some(f)
    }
    if EntryKeep(g, b) {
        return none
    }
    term := g.Terminator(b)
    succs := g.Succs(b)
    if term == helios_ir.NoNode || !((g.Op(term) == helios_ir.Op.Jump && g.InputCount(term) == 0 && succs.Len() == 1) ||
        (g.Op(term) == helios_ir.Op.Switch && g.InputCount(term) == 1 && succs.Len() >= 2)) {
        return some(EntryFinding(node: term, block: b))
    }
    for s in succs {
        if !EntryLink(g, s, b) || !EntryKeep(g, s) {
            return some(EntryFinding(node: g.Terminator(s), block: s))
        }
        if f := EntryEffects(g, s, helios_ir.NoInputs) {
            return some(f)
        }
    }
    return none
}

// Follow the false edge through UNVALIDATED, sentinel checks, and the fresh VALID test.
EntrySlow(g: &helios_ir.Graph, load: helios_ir.NodeId, valid: helios_ir.BlockId, slow: helios_ir.BlockId): ?EntryFinding {
    term := g.Terminator(slow)
    succs := g.Succs(slow)
    if !EntryLink(g, slow, helios_ir.EntryBlock) || helios.OsrDepBranchLoad(g, term, false) != load || succs.Len() != 2 {
        return some(EntryFinding(node: term, block: slow))
    }
    if f := EntryEffects(g, slow, helios_ir.NoInputs) {
        return some(f)
    }
    again := succs[0]
    invalid := succs[1]
    if !EntryLink(g, again, slow) || invalid == valid {
        return some(EntryFinding(node: term, block: slow))
    }
    var call := g.First(again)
    for call != helios_ir.NoNode && g.NodeAt(call).effect == helios_ir.Effect.Pure {
        call = g.Next(call)
    }
    if call == helios_ir.NoNode || g.Op(call) != helios_ir.Op.CallRuntime ||
        g.NodeAt(call).imm != helios.OsrRtValidate || g.InputCount(call) != 0 ||
        g.NodeAt(call).effect != helios_ir.Effect.Call || g.RepOf(call) != helios_ir.Rep.Tagged ||
        g.NodeAt(call).flags != helios_ir.CallMayCollect || g.NodeAt(call).locs.bits != helios_ir.LocSet.Globals().bits {
        return some(EntryFinding(node: call, block: again))
    }
    if f := EntryEffects(g, again, [call][..]) {
        return some(f)
    }
    if !EntryTagBranch(g, again, call, helios_ir.TagKind.Sentinel) {
        return some(EntryFinding(node: g.Terminator(again), block: again))
    }
    sentinel := g.Succs(again)[0]
    result := g.Succs(again)[1]
    if !EntryLink(g, sentinel, again) || !EntryTagBranch(g, sentinel, call, helios_ir.TagKind.Term) ||
        !EntrySentinel(g, g.Succs(sentinel)[0], sentinel, helios_ir.SentinelTerm) ||
        !EntrySentinel(g, g.Succs(sentinel)[1], sentinel, helios_ir.SentinelExc) {
        return some(EntryFinding(node: g.Terminator(sentinel), block: sentinel))
    }
    if f := EntryEffects(g, sentinel, helios_ir.NoInputs) {
        return some(f)
    }
    retry := g.Terminator(result)
    reload := helios.OsrDepBranchLoad(g, retry, true)
    next := g.Succs(result)
    if !EntryLink(g, result, again) || reload == helios_ir.NoNode || g.NodeAt(reload).block != result ||
        next.Len() != 2 || next[0] != valid || next[1] != invalid ||
        !EntryJoin(g, valid, helios_ir.EntryBlock, result) || !EntryJoin(g, invalid, slow, result) {
        return some(EntryFinding(node: retry, block: result))
    }
    if f := EntryEffects(g, result, [reload][..]) {
        return some(f)
    }
    return EntryInvalid(g, invalid)
}

/// J44's row: the first node of the entry block that the dependency test does not dominate, or that runs inside the
/// test with an effect, or a terminator that is no `Branch`; a finding with `NoNode` when the entry block has no test.
export CheckEntryDep(g: &helios_ir.Graph): ?EntryFinding {
    if g.BlockCount() == 0 || g.BlockAt(helios_ir.EntryBlock).dead || g.Preds(helios_ir.EntryBlock).Len() != 0 ||
        g.FirstPhi(helios_ir.EntryBlock) != helios_ir.NoNode {
        return EntryAt(helios_ir.NoNode)
    }
    var t := helios_ir.NoNode
    var n := g.First(helios_ir.EntryBlock)
    for n != helios_ir.NoNode {
        if t != helios_ir.NoNode {
            if g.NodeAt(n).effect != helios_ir.Effect.Pure {
                return EntryAt(n)
            }
        } else if helios.OsrIsDepTest(g, n) {
            t = n
        } else if !EntryIsPrologue(g, n) {
            return EntryAt(n)
        }
        n = g.Next(n)
    }
    if t == helios_ir.NoNode {
        return EntryAt(helios_ir.NoNode)
    }
    term := g.Terminator(helios_ir.EntryBlock)
    succs := g.Succs(helios_ir.EntryBlock)
    if helios.OsrDepBranchLoad(g, term, true) != t || succs.Len() != 2 ||
        succs[0] == succs[1] || succs[0] == helios_ir.EntryBlock || succs[1] == helios_ir.EntryBlock {
        return EntryAt(if term == helios_ir.NoNode { t } else { term })
    }
    return EntrySlow(g, t, succs[0], succs[1])
}
