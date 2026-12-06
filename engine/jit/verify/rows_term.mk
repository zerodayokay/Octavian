// Why: a termination sentinel (TERM) must never reach any JS catch or finally handler block.
//
// What: CheckBuildTerm.
//
// How: propagates potential TERM reachability forward from Sentinel and Term Branch edges (excluding
// the not-taken arm of a dominating Term test on the same value) and flags any path reaching a handler.

import helios_ir
import layout

/// CT11.3's row: the first `Branch` on a TERM or sentinel test from whose taken successor a block of `handlers` is
/// reachable while the tested value may be TERM, or none. One forward search per test, over blocks stamped per
/// search. Scratch in `a`. O(tests x blocks reached), and a TERM path is normally one or two blocks.
export CheckBuildTerm(g: &helios_ir.Graph, handlers: []helios_ir.BlockId, a: &Arena): layout.CompileError!?BuildFinding {
    nb := g.BlockCount()
    var is_handler := a.Slice[bool](nb) else { fail BldOom() }
    for h in handlers {
        if int(h) < nb {
            is_handler[int(h)] = true
        }
    }
    var stamp := a.Slice[u32](nb) else { fail BldOom() }
    var work := List[helios_ir.BlockId].New(a)
    var search: u32 = 0
    for i in 0..nb {
        b := Trunc[u32](i)
        t := g.Terminator(b)
        if g.BlockAt(b).dead || t == helios_ir.NoNode {
            continue
        }
        x := BldTermCarrier(g, t) else { continue }
        search += 1
        if try BldTermReaches(g, x, g.Succs(b)[0], is_handler[..], stamp, search, mut work) {
            return BldAt(BuildRow.Term, t, b)
        }
    }
    return none
}

// The value terminator `t` tests when it is a `Branch` on `TagTest(x, kind)`, or none.
BldTestedValue(g: &helios_ir.Graph, t: helios_ir.NodeId, kind: helios_ir.TagKind): ?helios_ir.NodeId {
    if g.Op(t) != helios_ir.Op.Branch || g.InputCount(t) != 1 {
        return none
    }
    c := g.Input(t, 0)
    if c == helios_ir.NoNode || g.Op(c) != helios_ir.Op.TagTest || g.NodeAt(c).imm != u64(u8(kind)) || g.InputCount(c) != 1 {
        return none
    }
    return some(g.Input(c, 0))
}

// True when a block of `is_handler` is reachable from `start` while `x` may be TERM: a TERM or sentinel test of `x`
// is taken (its successor 0 only), every other terminator's successors are followed.
BldTermReaches(g: &helios_ir.Graph, x: helios_ir.NodeId, start: helios_ir.BlockId, is_handler: []bool, stamp: mut []u32, search: u32, work: mut List[helios_ir.BlockId]): layout.CompileError!bool {
    work.Clear()
    work.Push(start) else { fail BldOom() }
    for work.Len() > 0 {
        s := work.Pop() else { break }
        if stamp[int(s)] == search {
            continue
        }
        stamp[int(s)] = search
        if is_handler[int(s)] {
            return true
        }
        t := g.Terminator(s)
        if t != helios_ir.NoNode && BldTestsOf(g, t, x) {
            work.Push(g.Succs(s)[0]) else { fail BldOom() }
            continue
        }
        for y in g.Succs(s) {
            work.Push(y) else { fail BldOom() }
        }
    }
    return false
}

// The value terminator `t` tests for TERM: `x` of a `Branch` on `TagTest(x, Term)` or `TagTest(x, Sentinel)`.
BldTermCarrier(g: &helios_ir.Graph, t: helios_ir.NodeId): ?helios_ir.NodeId {
    if x := BldTestedValue(g, t, helios_ir.TagKind.Term) {
        return some(x)
    }
    return BldTestedValue(g, t, helios_ir.TagKind.Sentinel)
}
// True when terminator `t` is a TERM or sentinel test of `x`.
BldTestsOf(g: &helios_ir.Graph, t: helios_ir.NodeId, x: helios_ir.NodeId): bool {
    y := BldTermCarrier(g, t) else { return false }
    return y == x
}
