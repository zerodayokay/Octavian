// Why: Helios IR omits persistent use lists to save memory and edit cost, so passes
// that inspect all users of a node need a fast on-demand reverse index.
// What: UseIndex (Users, Count), IsLiveNode, and BuildUseIndex.
// How: performs two linear passes over live blocks, nodes, and frame-state chains to
// pack each node's users into a single compressed CSR-style arena slice.

import layout

/// The users of each node, as one compressed run per node. A user appears once per operand or frame-state entry
/// naming the node (a frame state names a node for every node carrying that state, its parents' entries included),
/// so the run's length is the node's use count.
export view struct UseIndex {
    at: []u32
    users: []NodeId
}

/// The users of `n`.
export UseIndex.Users(&self, n: NodeId): []NodeId from self {
    return self.users[int(self.at[int(n)])..int(self.at[int(n) + 1])]
}

/// The use count of `n`.
export UseIndex.Count(&self, n: NodeId): int {
    return int(self.at[int(n) + 1] - self.at[int(n)])
}

/// True when `n` is not removed: placed on a block's list, a terminator, or detached (O2's floating pure nodes). A
/// node `ReplaceUses` forwarded stays live, with no uses, until a pass removes it.
export IsLiveNode(g: &Graph, n: NodeId): bool {
    nd := g.NodeAt(n)
    return nd.block != DeadBlock
}

// Calls `visit(def, user)` for every operand and frame-state entry of every live node.
IrEachUse(g: &Graph, const visit: fn(def: NodeId, user: NodeId)) {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !IsLiveNode(g, n) {
            continue
        }
        for k in 0..g.InputCount(n) {
            d := g.Input(n, k)
            if d != NoNode {
                visit(d, n)
            }
        }
        var fs := g.NodeAt(n).frame_state
        for fs != NoFrameState {
            st := g.FrameStateAt(fs)
            for k in 0..int(st.nvalues) {
                d := g.FrameStateValue(fs, k)
                if d != NoNode {
                    visit(d, n)
                }
            }
            fs = st.parent
        }
    }
}

/// Builds the use index of `g` in `a`.
export BuildUseIndex(g: &Graph, a: &Arena): layout.CompileError!UseIndex from a {
    nn := g.NodeCount()
    var at := a.Slice[u32](nn + 1) else { fail IrOom() }
    IrEachUse(g, fn(def: NodeId, user: NodeId) {
        _ = user
        at[int(def) + 1] += 1
    })
    for i in 0..nn {
        at[i + 1] += at[i]
    }
    var users := a.Slice[u32](int(at[nn])) else { fail IrOom() }
    var fill := a.Slice[u32](nn) else { fail IrOom() }
    for i in 0..nn {
        fill[i] = at[i]
    }
    IrEachUse(g, fn(def: NodeId, user: NodeId) {
        users[int(fill[int(def)])] = user
        fill[int(def)] += 1
    })
    return UseIndex(at: at[..], users: users[..])
}
