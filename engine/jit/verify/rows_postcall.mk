// Why: may-throw calls must immediately dispatch Sentinel and TERM before any handler or side effect runs.
//
// What: PostCallRow, PostCallFinding, and CheckPostCall.
//
// How: checks each may-throw call ends its block with a Sentinel Branch (after only pure nodes), routes
// the sentinel arm directly to a TERM Branch whose taken path exits via ReturnSentinel(TERM), and checks deps.

import helios_ir

/// What a post-call finding is about.
export enum PostCallRow: u8 {
    /// An effectful node follows a may-throw call in its block.
    NotLast
    /// The call's block does not end with a `Branch` on `TagTest(call, Sentinel)`.
    NoSentinel
    /// The sentinel edge does not test `TERM` first, into `ReturnSentinel(TERM)`.
    TermNotFirst
    /// A dependent call lacks a lazy exit, or its pending destination is malformed.
    NoLazyExit
}

/// One post-call finding: the row and the call it is about.
export struct PostCallFinding {
    export row: PostCallRow
    export node: helios_ir.NodeId
}

// True when terminator `t` is a `Branch` on `TagTest(call, kind)`.
ExitBranchesOnTag(g: &helios_ir.Graph, t: helios_ir.NodeId, call: helios_ir.NodeId, kind: helios_ir.TagKind): bool {
    if t == helios_ir.NoNode || g.Op(t) != helios_ir.Op.Branch || g.InputCount(t) < 1 {
        return false
    }
    c := g.Input(t, 0)
    return c != helios_ir.NoNode && g.Op(c) == helios_ir.Op.TagTest && g.NodeAt(c).imm == u64(u8(kind)) && g.InputCount(c) == 1 && g.Input(c, 0) == call
}

// Poll is call-effect IR, not a call returning into dependent code (CT12.3).
ExitIsCall(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    return g.NodeAt(n).effect == helios_ir.Effect.Call && g.Op(n) != helios_ir.Op.Poll
}

// True when this call has a lazy frame state with a well-formed pending destination (if it has one).
ExitValidLazyState(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    fs := g.NodeAt(n).frame_state
    if int(fs) >= g.FrameStateCount() {
        return false
    }
    st := g.FrameStateAt(fs)
    return st.pending == helios_ir.NoReg || (st.pending > 0 && u64(st.pending) + u64(helios_ir.FsThis) < u64(st.nvalues) && g.FrameStateValue(fs, helios_ir.FsThis + int(st.pending)) == helios_ir.NoNode)
}

// The row call `n`, which ends block `b`'s effects, fails, or none.
ExitPostCallOf(g: &helios_ir.Graph, b: helios_ir.BlockId, n: helios_ir.NodeId, has_deps: bool): ?PostCallRow {
    if (has_deps || g.NodeAt(n).frame_state != helios_ir.NoFrameState) && !ExitValidLazyState(g, n) {
        return some(PostCallRow.NoLazyExit)
    }
    if (g.NodeAt(n).flags & helios_ir.CallMayThrow) == 0 {
        return none
    }
    if !ExitPureFrom(g, g.Next(n)) {
        return some(PostCallRow.NotLast)
    }
    if g.Succs(b).Len() != 2 || g.Succs(b)[0] == g.Succs(b)[1] || !ExitBranchesOnTag(g, g.Terminator(b), n, helios_ir.TagKind.Sentinel) {
        return some(PostCallRow.NoSentinel)
    }
    s := g.Succs(b)[0]
    if g.Succs(s).Len() != 2 || g.Succs(s)[0] == g.Succs(s)[1] || !ExitPureFrom(g, g.First(s)) || !ExitBranchesOnTag(g, g.Terminator(s), n, helios_ir.TagKind.Term) {
        return some(PostCallRow.TermNotFirst)
    }
    if !ExitReturnsTerm(g, g.Succs(s)[0]) {
        return some(PostCallRow.TermNotFirst)
    }
    return none
}

// True when `m` and every node after it on its list are pure.
ExitPureFrom(g: &helios_ir.Graph, m: helios_ir.NodeId): bool {
    var x := m
    for x != helios_ir.NoNode {
        if g.NodeAt(x).effect != helios_ir.Effect.Pure {
            return false
        }
        x = g.Next(x)
    }
    return true
}

// True when block `b` returns TERM, directly or through empty `Jump` blocks (loop shaping's dedicated exits, an
// inliner's edge to the outermost frame's TERM block). Bounded by the block count.
ExitReturnsTerm(g: &helios_ir.Graph, b: helios_ir.BlockId): bool {
    var x := b
    for _ in 0..g.BlockCount() {
        t := g.Terminator(x)
        if t == helios_ir.NoNode {
            return false
        }
        if g.Op(t) == helios_ir.Op.ReturnSentinel {
            return g.NodeAt(t).imm == helios_ir.SentinelTerm && ExitPureFrom(g, g.First(x))
        }
        if g.Op(t) != helios_ir.Op.Jump || g.First(x) != helios_ir.NoNode || g.FirstPhi(x) != helios_ir.NoNode || g.Succs(x).Len() != 1 {
            return false
        }
        x = g.Succs(x)[0]
    }
    return false
}

/// The post-call row's first finding over `g` (after lowering; `has_deps` when the code object has `deps`), or none.
export CheckPostCall(g: &helios_ir.Graph, has_deps: bool): ?PostCallFinding {
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead {
            continue
        }
        var n := g.First(b)
        for n != helios_ir.NoNode {
            if ExitIsCall(g, n) {
                if row := ExitPostCallOf(g, b, n, has_deps) {
                    return some(PostCallFinding(row: row, node: n))
                }
            }
            n = g.Next(n)
        }
    }
    return none
}
