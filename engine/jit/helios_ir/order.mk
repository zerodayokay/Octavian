// Why: Helios passes and register allocation need reverse post-order, dominator trees,
// and O(1) block/node dominance queries that cannot overflow the native call stack.
// What: NoIndex, Rpo, ComputeRpo, DomTree, ComputeDominators, ComputePositions,
// and NodeDominates.
// How: uses iterative DFS with explicit arena stacks and Cooper-Harvey-Kennedy
// iterative dominators plus pre/post-order intervals; unreachable blocks get NoIndex.

import layout

/// No index: an unreachable block's order index.
export const NoIndex: u32 = 0xFFFF_FFFF

/// Reverse post-order of the blocks reachable from the entry.
export view struct Rpo {
    /// The reachable blocks, entry first, each before its successors except along back-edges.
    export order: []BlockId
    /// Each block's position in `order`, or `NoIndex` when unreachable; indexed by block id.
    export index: []u32
}

/// True when block `b` is reachable from the entry.
export Rpo.Reachable(&self, b: BlockId): bool {
    return self.index[int(b)] != NoIndex
}

/// Computes the reverse post-order of `g`'s blocks from the entry. O(blocks + edges); allocates two block-sized
/// arrays and a stack in `a`.
export ComputeRpo(g: &Graph, a: &Arena): layout.CompileError!Rpo from a {
    nb := g.BlockCount()
    var index := a.Slice[u32](nb) else { fail IrOom() }
    var post := a.Slice[u32](nb) else { fail IrOom() }
    for i in 0..nb {
        index[i] = NoIndex
    }
    if nb == 0 {
        return Rpo(order: post[0..0], index: index[..])
    }
    // Explicit DFS: each stack entry is (block, next successor to visit); `index` marks visited (0) until numbered.
    var stack := List[u64].New(a)
    stack.Push(u64(EntryBlock) << 32) else { fail IrOom() }
    index[int(EntryBlock)] = 0
    var count := 0
    for stack.Len() > 0 {
        top := stack[stack.Len() - 1]
        b := Trunc[u32](top >> 32)
        k := Trunc[u32](top)
        succs := g.Succs(b)
        if int(k) < succs.Len() {
            stack[stack.Len() - 1] = top + 1
            s := succs[int(k)]
            if index[int(s)] == NoIndex && !g.BlockAt(s).dead {
                index[int(s)] = 0
                stack.Push(u64(s) << 32) else { fail IrOom() }
            }
            continue
        }
        _ = stack.Pop()
        post[count] = b
        count += 1
    }
    // Reverse the post-order in place and number it.
    for i in 0..count / 2 {
        t := post[i]
        post[i] = post[count - 1 - i]
        post[count - 1 - i] = t
    }
    for i in 0..count {
        index[int(post[i])] = Trunc[u32](i)
    }
    return Rpo(order: post[0..count], index: index[..])
}

/// The dominator tree of the reachable blocks (Cooper, Harvey and Kennedy, "A Simple, Fast Dominance Algorithm").
export view struct DomTree {
    /// Each block's immediate dominator; the entry's is itself; `NoBlock` when unreachable.
    export idom: []BlockId
    // Pre- and post-order numbers of the tree, for O(1) dominance; NoIndex when unreachable.
    pre: []u32
    post: []u32
    // Children in the tree: block b's are kids[kid_at[b]..kid_at[b + 1]].
    kid_at: []u32
    kids: []BlockId
}

/// True when block `x` dominates block `y` (every block dominates itself). O(1).
export DomTree.Dominates(&self, x: BlockId, y: BlockId): bool {
    if x == y {
        return true
    }
    px := self.pre[int(x)]
    py := self.pre[int(y)]
    if px == NoIndex || py == NoIndex {
        return false
    }
    return px <= py && self.post[int(y)] <= self.post[int(x)]
}

/// The immediate dominator of `b`: the entry's is the entry, an unreachable block's `NoBlock`.
export DomTree.Idom(&self, b: BlockId): BlockId {
    return self.idom[int(b)]
}

/// The blocks `b` immediately dominates.
export DomTree.Children(&self, b: BlockId): []BlockId from self {
    return self.kids[int(self.kid_at[int(b)])..int(self.kid_at[int(b) + 1])]
}

// The nearest common dominator of two processed blocks, walking up by order index.
IrIntersect(idom: []BlockId, index: []u32, x: BlockId, y: BlockId): BlockId {
    var f1 := x
    var f2 := y
    for f1 != f2 {
        for index[int(f1)] > index[int(f2)] {
            f1 = idom[int(f1)]
        }
        for index[int(f2)] > index[int(f1)] {
            f2 = idom[int(f2)]
        }
    }
    return f1
}

/// Computes the dominator tree of `g` over `rpo`. O(blocks + edges) per iteration; reducible graphs, which Prism's
/// bytecode gives, settle in at most loop-depth-plus-two iterations. Allocates in `a`.
export ComputeDominators(g: &Graph, rpo: &Rpo, a: &Arena): layout.CompileError!DomTree from a {
    nb := g.BlockCount()
    var idom := a.Slice[u32](nb) else { fail IrOom() }
    for i in 0..nb {
        idom[i] = NoBlock
    }
    if rpo.order.Len() == 0 {
        return try IrBuildTree(a, idom[..], nb)
    }
    idom[int(EntryBlock)] = EntryBlock
    var changed := true
    for changed {
        changed = false
        for i in 1..rpo.order.Len() {
            b := rpo.order[i]
            var new := NoBlock
            for p in g.Preds(b) {
                if idom[int(p)] == NoBlock {
                    continue
                }
                new = if new == NoBlock { p } else { IrIntersect(idom[..], rpo.index, p, new) }
            }
            if new != idom[int(b)] {
                idom[int(b)] = new
                changed = true
            }
        }
    }
    return try IrBuildTree(a, idom[..], nb)
}

// The children lists and pre/post numbers of the tree `idom` describes, by an explicit-stack walk from the entry.
IrBuildTree(a: &Arena, idom: []BlockId, nb: int): layout.CompileError!DomTree from a, idom {
    var kid_at := a.Slice[u32](nb + 1) else { fail IrOom() }
    var kids := a.Slice[u32](nb) else { fail IrOom() }
    var pre := a.Slice[u32](nb) else { fail IrOom() }
    var post := a.Slice[u32](nb) else { fail IrOom() }
    // Count each block's children, then place them (a counting sort by parent).
    for b in 0..nb {
        pre[b] = NoIndex
        post[b] = NoIndex
        d := idom[b]
        if d != NoBlock && d != Trunc[u32](b) {
            kid_at[int(d) + 1] += 1
        }
    }
    for b in 0..nb {
        kid_at[b + 1] += kid_at[b]
    }
    var fill := a.Slice[u32](nb) else { fail IrOom() }
    for b in 0..nb {
        fill[b] = kid_at[b]
    }
    for b in 0..nb {
        d := idom[b]
        if d != NoBlock && d != Trunc[u32](b) {
            kids[int(fill[int(d)])] = Trunc[u32](b)
            fill[int(d)] += 1
        }
    }
    if nb == 0 || idom[int(EntryBlock)] == NoBlock {
        return DomTree(idom: idom, pre: pre[..], post: post[..], kid_at: kid_at[..], kids: kids[..])
    }
    // Pre/post numbering: a stack of (block, next child).
    var stack := List[u64].New(a)
    stack.Push(u64(EntryBlock) << 32) else { fail IrOom() }
    var clock: u32 = 0
    pre[int(EntryBlock)] = clock
    clock += 1
    for stack.Len() > 0 {
        top := stack[stack.Len() - 1]
        b := Trunc[u32](top >> 32)
        k := Trunc[u32](top)
        lo := kid_at[int(b)]
        hi := kid_at[int(b) + 1]
        if lo + k < hi {
            stack[stack.Len() - 1] = top + 1
            c := kids[int(lo + k)]
            pre[int(c)] = clock
            clock += 1
            stack.Push(u64(c) << 32) else { fail IrOom() }
            continue
        }
        _ = stack.Pop()
        post[int(b)] = clock
        clock += 1
    }
    return DomTree(idom: idom, pre: pre[..], post: post[..], kid_at: kid_at[..], kids: kids[..])
}

/// Each live node's position in its block: phis first (0, 1, ...), then the list's nodes, then the terminator;
/// `NoIndex` for detached and removed nodes. With a `DomTree` it decides node dominance (`NodeDominates`).
/// O(nodes); allocates one node-sized array in `a`.
export ComputePositions(g: &Graph, a: &Arena): layout.CompileError![]u32 from a {
    nn := g.NodeCount()
    var pos := a.Slice[u32](nn) else { fail IrOom() }
    for i in 0..nn {
        pos[i] = NoIndex
    }
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead {
            continue
        }
        var k: u32 = 0
        var n := g.FirstPhi(b)
        for n != NoNode {
            pos[int(n)] = k
            k += 1
            n = g.Next(n)
        }
        n = g.First(b)
        for n != NoNode {
            pos[int(n)] = k
            k += 1
            n = g.Next(n)
        }
        t := g.Terminator(b)
        if t != NoNode {
            pos[int(t)] = k
        }
    }
    return pos[..]
}

/// True when placed node `def` dominates placed node `use`: its block strictly dominates `use`'s, or it is earlier
/// in the same block. A phi's operand is used at the end of the predecessor, so a caller checking phi operands asks
/// about the predecessor's terminator. O(1).
export NodeDominates(g: &Graph, dom: &DomTree, pos: []u32, def: NodeId, use: NodeId): bool {
    bd := g.NodeAt(def).block
    bu := g.NodeAt(use).block
    if bd == NoBlock || bd == DeadBlock || bu == NoBlock || bu == DeadBlock {
        return false
    }
    if bd == bu {
        return pos[int(def)] < pos[int(use)]
    }
    return dom.Dominates(bd, bu)
}
