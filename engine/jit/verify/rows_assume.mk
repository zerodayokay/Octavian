// Why: operations that may invalidate compiled assumptions must carry a call and lazy exit when deps exist.
//
// What: AssumeRow, AssumeFinding, and CheckAssume.
//
// How: scans live Graph nodes in O(nodes) and reports CallMayBreakAssumption on non-call nodes or on
// calls lacking a lazy-exit frame state when the compiled code tracks dependencies.

import helios_ir

/// What a CT12.6 finding is about.
export enum AssumeRow: u8 {
    /// A node that is not a call is marked as one that may break an assumption.
    NotACall
    /// In code with `deps`, a call that may break an assumption has no lazy exit (no frame state).
    NoCheck
}

/// One CT12.6 finding: the row and the node.
export struct AssumeFinding {
    export row: AssumeRow
    export node: helios_ir.NodeId
}

/// The CT12.6 row's first finding over `g` (after lowering; `has_deps` when the code object has `deps`), or none.
export CheckAssume(g: &helios_ir.Graph, has_deps: bool): ?AssumeFinding {
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead {
            continue
        }
        var n := g.First(b)
        for n != helios_ir.NoNode {
            nd := g.NodeAt(n)
            if (nd.flags & helios_ir.CallMayBreakAssumption) != 0 {
                if !ExitIsCall(g, n) {
                    return some(AssumeFinding(row: AssumeRow.NotACall, node: n))
                }
                if (has_deps || nd.frame_state != helios_ir.NoFrameState) && !ExitValidLazyState(g, n) {
                    return some(AssumeFinding(row: AssumeRow.NoCheck, node: n))
                }
            }
            n = g.Next(n)
        }
    }
    return none
}
