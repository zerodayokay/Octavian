// Why: inlined callee code must only execute after Function and SameRealm guards on the call's closure.
//
// What: InlineFinding and CheckInlineGuards.
//
// How: verifies every node tagged with an inlined frame's code index is dominated by that frame's
// entry block, which is strictly dominated by matching Function and SameRealm guards on its closure.

import helios
import helios_ir
import layout

/// What J25's row found: an inlined frame's entry block lacking a dominating guard (`node` is `NoNode`), or a node
/// whose frame state names an inlined frame the facts do not list or that the frame's entry does not dominate
/// (`block` is that node's).
export struct InlineFinding {
    /// The node at fault, or `helios_ir.NoNode`.
    export node: helios_ir.NodeId
    /// The block at fault.
    export block: helios_ir.BlockId
}

/// J25's row: the first live node in a reachable block whose frame-state chain names a code index other than 0 that
/// `frames` does not list, or whose frame's entry block does not dominate it; else the first inlined frame of
/// `frames` whose entry block is not strictly dominated by a `CheckFunction` of its function index and a
/// `CheckSameRealm`, both on its closure; or none. Scratch in `a`. O(nodes x chain depth + frames x guards).
export CheckInlineGuards(g: &helios_ir.Graph, frames: []helios.InlineFrame, a: &Arena): layout.CompileError!?InlineFinding {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    entries := try InlEntries(g, frames, a)
    var guards := List[helios_ir.NodeId].New(a)
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) || g.IsFloating(n) || !rpo.Reachable(g.NodeAt(n).block) {
            continue
        }
        if !InlChainInside(g, &dom, entries, n) {
            return some(InlineFinding(node: n, block: g.NodeAt(n).block))
        }
        op := g.Op(n)
        if op == helios_ir.Op.CheckFunction || op == helios_ir.Op.CheckSameRealm {
            guards.Push(n) else { fail BldOom() }
        }
    }
    for f in frames {
        if int(f.entry) >= g.BlockCount() || !rpo.Reachable(f.entry) {
            // No node of the frame is reachable either (the chain test above): the frame is never entered.
            continue
        }
        if !InlGuarded(g, &dom, guards.Items(), &f) {
            return some(InlineFinding(node: helios_ir.NoNode, block: f.entry))
        }
    }
    return none
}

// The entry block of each listed code index (`NoBlock` for one `frames` does not list; index 0, the compiled
// function, has none). A frame whose entry is not a block of `g` is reported as unreachable.
InlEntries(g: &helios_ir.Graph, frames: []helios.InlineFrame, a: &Arena): layout.CompileError![]helios_ir.BlockId from a {
    var top: u32 = 0
    for f in frames {
        if f.code > top {
            top = f.code
        }
    }
    var entries := a.Slice[helios_ir.BlockId](int(top) + 1) else { fail BldOom() }
    for i in 0..entries.Len() {
        entries[i] = helios_ir.NoBlock
    }
    for f in frames {
        entries[int(f.code)] = if int(f.entry) < g.BlockCount() { f.entry } else { helios_ir.NoBlock }
    }
    return entries[..]
}

// True when every inlined frame node `n`'s frame-state chain names is listed and its entry block dominates `n`'s
// block (a frame's code is reached only through its entry, which the guards dominate).
InlChainInside(g: &helios_ir.Graph, dom: &helios_ir.DomTree, entries: []helios_ir.BlockId, n: helios_ir.NodeId): bool {
    b := g.NodeAt(n).block
    var fs := g.NodeAt(n).frame_state
    for fs != helios_ir.NoFrameState {
        st := g.FrameStateAt(fs)
        if st.code != 0 {
            if int(st.code) >= entries.Len() {
                return false
            }
            e := entries[int(st.code)]
            if e == helios_ir.NoBlock || !dom.Dominates(e, b) {
                return false
            }
        }
        fs = st.parent
    }
    return true
}

// True when frame `f`'s entry is strictly dominated by a `CheckFunction` of its function index and a
// `CheckSameRealm`, both on its closure, among `guards`.
InlGuarded(g: &helios_ir.Graph, dom: &helios_ir.DomTree, guards: []helios_ir.NodeId, f: &helios.InlineFrame): bool {
    closure := g.Resolve(f.closure)
    var function := false
    var realm := false
    for n in guards {
        b := g.NodeAt(n).block
        if b == f.entry || !dom.Dominates(b, f.entry) || g.Input(n, 0) != closure {
            continue
        }
        if g.Op(n) == helios_ir.Op.CheckFunction {
            function = function || g.NodeAt(n).imm == u64(f.fn_index)
        } else {
            realm = true
        }
    }
    return function && realm
}
