// Why: Discovers natural loops, loop nesting trees, exits, and irreducible regions over the Helios IR control-flow graph.
// What: `LoopId`, `NoLoop`, `LoopExit`, `Loop`, and `LoopTree` (`Build`, `Count`, `LoopAt`, `InnermostOf`, `DepthOf`, `Contains`, `Encloses`, `IsIrreducible`, `Latches`, `Body`, `Exits`, `FirstChild`, `NextSibling`, `IsDedicatedExit`).
// How: Identifies back-edges via RPO and dominance, builds loop bodies innermost-first using Havlak-style parent links on an explicit stack, marks irreducible cycles from non-dominating retreating edges, and lays out loops in preorder for O(1) containment queries.

import helios_ir
import layout

/// A loop's id: its index in pre-order of the loop tree (an enclosing loop has a smaller id).
export type LoopId = u32

/// No loop: the innermost loop of a block in no loop, the parent of an outermost loop.
export const NoLoop: LoopId = 0xFFFF_FFFF

/// One edge leaving a loop: successor `succ` of block `from` (in `from`'s `Succs` order) is `to`, outside the loop.
export struct LoopExit {
    /// The block inside the loop.
    export from: helios_ir.BlockId
    /// The successor index in `from`'s successor list.
    export succ: u32
    /// The block outside the loop.
    export to: helios_ir.BlockId
}

/// One natural loop.
export struct Loop {
    /// The header: the target of every back-edge, dominating the body.
    export header: helios_ir.BlockId
    /// The enclosing loop, or `NoLoop`.
    export parent: LoopId
    /// The nesting depth: 1 for an outermost loop.
    export depth: u32
    /// True when the body holds a block of an irreducible region: no loop optimization runs on the loop.
    export irreducible: bool
    /// The preheader: the header's only predecessor from outside the loop, when that block has the header as its
    /// only successor; `NoBlock` otherwise (`LoopShape` makes one).
    export preheader: helios_ir.BlockId
    /// The number of loops in the subtree, this one included (its descendants are the next `size - 1` ids).
    export size: u32
    // Runs into the tree's lists.
    latches_at: u32
    nlatches: u32
    body_at: u32
    nbody: u32
    exits_at: u32
    nexits: u32
}

/// The loop tree of a graph (see the file comment), in a compile's arena. Valid until the CFG next changes.
export view struct LoopTree {
    loops: mut []Loop
    // The innermost loop of each block, or NoLoop; indexed by block id.
    block_loop: []LoopId
    // Each block of an irreducible region; indexed by block id.
    irreducible: []bool
    latches: []helios_ir.BlockId
    // Every reachable block in a loop, sorted by innermost loop id (so each body is a run).
    body: []helios_ir.BlockId
    exits: []LoopExit
}

/// The number of loops: ids are `0..Count()`.
export LoopTree.Count(&self): int {
    return self.loops.Len()
}

/// Loop `l`.
export LoopTree.LoopAt(&self, l: LoopId): &Loop from self {
    return &self.loops[int(l)]
}

/// The innermost loop holding block `b`, or `NoLoop`.
export LoopTree.InnermostOf(&self, b: helios_ir.BlockId): LoopId {
    return self.block_loop[int(b)]
}

/// The loop depth of block `b`: 0 outside every loop.
export LoopTree.DepthOf(&self, b: helios_ir.BlockId): u32 {
    l := self.block_loop[int(b)]
    if l == NoLoop {
        return 0
    }
    return self.loops[int(l)].depth
}

/// True when loop `l` holds block `b` (in its own body or a nested loop's). O(1).
export LoopTree.Contains(&self, l: LoopId, b: helios_ir.BlockId): bool {
    x := self.block_loop[int(b)]
    return x != NoLoop && x >= l && x < l + self.loops[int(l)].size
}

/// True when loop `outer` is `inner` or encloses it. O(1).
export LoopTree.Encloses(&self, outer: LoopId, inner: LoopId): bool {
    return inner >= outer && inner < outer + self.loops[int(outer)].size
}

/// True when block `b` lies in an irreducible region.
export LoopTree.IsIrreducible(&self, b: helios_ir.BlockId): bool {
    return self.irreducible[int(b)]
}

/// The latches of loop `l`: the sources of its back-edges (a self-loop's header is its own latch).
export LoopTree.Latches(&self, l: LoopId): []helios_ir.BlockId from self {
    lp := &self.loops[int(l)]
    return self.latches[int(lp.latches_at)..int(lp.latches_at + lp.nlatches)]
}

/// Every block of loop `l`, nested loops' included, in increasing innermost-loop order (the header's run first).
export LoopTree.Body(&self, l: LoopId): []helios_ir.BlockId from self {
    lp := &self.loops[int(l)]
    return self.body[int(lp.body_at)..int(lp.body_at + lp.nbody)]
}

/// The edges leaving loop `l`, in body order.
export LoopTree.Exits(&self, l: LoopId): []LoopExit from self {
    lp := &self.loops[int(l)]
    return self.exits[int(lp.exits_at)..int(lp.exits_at + lp.nexits)]
}

/// The loops directly inside `l`, by walking its subtree's ids (each child's subtree is skipped whole).
/// O(children).
export LoopTree.FirstChild(&self, l: LoopId): LoopId {
    if self.loops[int(l)].size <= 1 {
        return NoLoop
    }
    return l + 1
}

/// The next sibling of `l` under its parent, or `NoLoop` (with `FirstChild`, walks a loop's children in order).
export LoopTree.NextSibling(&self, l: LoopId): LoopId {
    next := l + self.loops[int(l)].size
    p := self.loops[int(l)].parent
    if p == NoLoop {
        if int(next) < self.loops.Len() {
            return next
        }
        return NoLoop
    }
    if next < p + self.loops[int(p)].size {
        return next
    }
    return NoLoop
}

/// True when every predecessor of exit target `to` lies in loop `l` (a dedicated exit).
export LoopTree.IsDedicatedExit(&self, g: &helios_ir.Graph, l: LoopId, to: helios_ir.BlockId): bool {
    for p in g.Preds(to) {
        if !self.Contains(l, p) {
            return false
        }
    }
    return true
}

// The scratch state of one build: loops in discovery order, before renumbering.
view struct LoopFound {
    header: List[helios_ir.BlockId]
    parent: List[u32]
    latches_at: List[u32]
    nlatches: List[u32]
    latches: List[helios_ir.BlockId]
}

// The error an exhausted arena becomes.
LoopOom(): layout.CompileError {
    return helios_ir.LimitError()
}

// The outermost loop found so far that holds loop `l` (parent links of discovery ids).
LoopTop(f: &LoopFound, l: u32): u32 {
    var x := l
    for f.parent[int(x)] != NoLoop {
        x = f.parent[int(x)]
    }
    return x
}

/// Builds the loop tree of `g` over its reverse post-order and dominator tree, in `a` (see the file comment).
export LoopTree.Build(g: &helios_ir.Graph, rpo: &helios_ir.Rpo, dom: &helios_ir.DomTree, a: &Arena): layout.CompileError!LoopTree from a {
    nb := g.BlockCount()
    var found := LoopFound(
        header: List[helios_ir.BlockId].New(a),
        parent: List[u32].New(a),
        latches_at: List[u32].New(a),
        nlatches: List[u32].New(a),
        latches: List[helios_ir.BlockId].New(a),
    )
    var irr_edges := List[u64].New(a)
    try LoopFindHeaders(g, rpo, dom, mut found, mut irr_edges)
    // Discovery ids per block, then the bodies' walk, headers innermost first (found in decreasing RPO order).
    var disc := a.Slice[u32](nb) else { fail LoopOom() }
    for i in 0..nb {
        disc[i] = NoLoop
    }
    try LoopWalkBodies(g, rpo, mut found, disc, a)
    var irr := a.Slice[bool](nb) else { fail LoopOom() }
    try LoopMarkIrreducible(g, rpo, irr_edges.Items(), irr, a)
    return try LoopNumber(g, rpo, &found, disc[..], irr[..], a)
}

// Finds every loop header and its latches (headers in decreasing RPO index), and the irreducible retreating edges
// as `(source << 32) | target`.
LoopFindHeaders(g: &helios_ir.Graph, rpo: &helios_ir.Rpo, dom: &helios_ir.DomTree, found: mut LoopFound, irr_edges: mut List[u64]): layout.CompileError!void {
    var k := rpo.order.Len()
    for k > 0 {
        k -= 1
        h := rpo.order[k]
        hi := rpo.index[int(h)]
        var id := NoLoop
        for t in g.Preds(h) {
            if !rpo.Reachable(t) || rpo.index[int(t)] < hi {
                continue
            }
            // A retreating edge t -> h.
            if !dom.Dominates(h, t) {
                irr_edges.Push((u64(t) << 32) | u64(h)) else { fail LoopOom() }
                continue
            }
            if id == NoLoop {
                id = Trunc[u32](found.header.Len())
                found.header.Push(h) else { fail LoopOom() }
                found.parent.Push(NoLoop) else { fail LoopOom() }
                found.latches_at.Push(Trunc[u32](found.latches.Len())) else { fail LoopOom() }
                found.nlatches.Push(0) else { fail LoopOom() }
            }
            // A Switch naming h twice from t is one latch.
            if found.latches.Len() > int(found.latches_at[int(id)]) && found.latches[found.latches.Len() - 1] == t {
                continue
            }
            found.latches.Push(t) else { fail LoopOom() }
            found.nlatches[int(id)] += 1
        }
    }
}

// Claims each loop's body blocks (`disc[b]`: the innermost loop's discovery id) and links inner loops to their
// parents, by a backward walk from the latches per header, innermost header first.
LoopWalkBodies(g: &helios_ir.Graph, rpo: &helios_ir.Rpo, found: mut LoopFound, disc: mut []u32, a: &Arena): layout.CompileError!void {
    nb := g.BlockCount()
    // mark[b] == cur + 1: b was visited by loop cur's walk.
    var mark := a.Slice[u32](nb) else { fail LoopOom() }
    var work := List[helios_ir.BlockId].New(a)
    for li in 0..found.header.Len() {
        cur := Trunc[u32](li)
        h := found.header[li]
        if disc[int(h)] == NoLoop {
            disc[int(h)] = cur
        }
        mark[int(h)] = cur + 1
        at := int(found.latches_at[li])
        for j in 0..int(found.nlatches[li]) {
            work.Push(found.latches[at + j]) else { fail LoopOom() }
        }
        for work.Len() > 0 {
            x := work.Pop() else { helios_ir.NoBlock }
            if mark[int(x)] == cur + 1 {
                continue
            }
            mark[int(x)] = cur + 1
            var from := x
            if disc[int(x)] == NoLoop {
                disc[int(x)] = cur
            } else {
                // x is in an inner loop: its outermost loop so far becomes a child, and the walk goes on from that
                // loop's header (its body is walked already).
                top := LoopTop(&*found, disc[int(x)])
                if top == cur {
                    continue
                }
                found.parent[int(top)] = cur
                from = found.header[int(top)]
                mark[int(from)] = cur + 1
            }
            for p in g.Preds(from) {
                if rpo.Reachable(p) && mark[int(p)] != cur + 1 {
                    work.Push(p) else { fail LoopOom() }
                }
            }
        }
    }
}

// Marks the blocks of every irreducible region: for each irreducible retreating edge t -> s, the blocks reachable
// from s that reach t. O((blocks + edges) per irreducible edge); Prism's bytecode gives none.
LoopMarkIrreducible(g: &helios_ir.Graph, rpo: &helios_ir.Rpo, irr_edges: []u64, irr: mut []bool, a: &Arena): layout.CompileError!void {
    if irr_edges.Len() == 0 {
        return
    }
    nb := g.BlockCount()
    var fwd := a.Slice[u32](nb) else { fail LoopOom() }
    var bwd := a.Slice[u32](nb) else { fail LoopOom() }
    var work := List[helios_ir.BlockId].New(a)
    for k, e in irr_edges {
        stamp := Trunc[u32](k + 1)
        t := Trunc[u32](e >> 32)
        s := Trunc[u32](e)
        // Forward from s.
        work.Push(s) else { fail LoopOom() }
        fwd[int(s)] = stamp
        for work.Len() > 0 {
            x := work.Pop() else { helios_ir.NoBlock }
            for y in g.Succs(x) {
                if rpo.Reachable(y) && fwd[int(y)] != stamp {
                    fwd[int(y)] = stamp
                    work.Push(y) else { fail LoopOom() }
                }
            }
        }
        // Backward from t, within the forward set.
        if fwd[int(t)] != stamp {
            continue
        }
        work.Push(t) else { fail LoopOom() }
        bwd[int(t)] = stamp
        irr[int(t)] = true
        for work.Len() > 0 {
            x := work.Pop() else { helios_ir.NoBlock }
            for y in g.Preds(x) {
                if rpo.Reachable(y) && fwd[int(y)] == stamp && bwd[int(y)] != stamp {
                    bwd[int(y)] = stamp
                    irr[int(y)] = true
                    work.Push(y) else { fail LoopOom() }
                }
            }
        }
    }
}

// Renumbers the found loops in pre-order of the tree (children by increasing header RPO index) and fills the tree:
// depths, subtree sizes, the innermost loop per block, the bodies as runs, latches, exits, preheaders and the
// irreducible flags.
LoopNumber(g: &helios_ir.Graph, rpo: &helios_ir.Rpo, found: &LoopFound, disc: []u32, irr: []bool, a: &Arena): layout.CompileError!LoopTree from a, irr {
    nl := found.header.Len()
    pre := try LoopPreorder(found, a)
    var loops := a.Slice[Loop](nl) else { fail LoopOom() }
    var latches := a.Slice[helios_ir.BlockId](found.latches.Len()) else { fail LoopOom() }
    var nlat: u32 = 0
    for d in 0..nl {
        id := int(pre[d])
        par := found.parent[d]
        at := int(found.latches_at[d])
        n := found.nlatches[d]
        for j in 0..int(n) {
            latches[int(nlat) + j] = found.latches[at + j]
        }
        loops[id] = Loop(
            header: found.header[d],
            parent: if par == NoLoop { NoLoop } else { pre[int(par)] },
            depth: 1,
            irreducible: false,
            preheader: helios_ir.NoBlock,
            size: 1,
            latches_at: nlat,
            nlatches: n,
            body_at: 0,
            nbody: 0,
            exits_at: 0,
            nexits: 0,
        )
        nlat += n
    }
    // Pre-order puts a parent before its children: depths forward, subtree sizes backward.
    for id in 0..nl {
        p := loops[id].parent
        if p != NoLoop {
            loops[id].depth = loops[int(p)].depth + 1
        }
    }
    var id := nl
    for id > 0 {
        id -= 1
        p := loops[id].parent
        if p != NoLoop {
            loops[int(p)].size += loops[id].size
        }
    }
    var block_loop := a.Slice[u32](g.BlockCount()) else { fail LoopOom() }
    for b in 0..g.BlockCount() {
        block_loop[b] = if disc[b] == NoLoop { NoLoop } else { pre[int(disc[b])] }
    }
    body := try LoopBodies(rpo, block_loop[..], loops, a)
    var none_exits := a.Slice[LoopExit](0) else { fail LoopOom() }
    var tree := LoopTree(loops: loops, block_loop: block_loop[..], irreducible: irr, latches: latches[..], body: body, exits: none_exits[..])
    tree.exits = try LoopExits(g, mut tree, a)
    LoopFinishFlags(g, mut tree)
    return tree
}

// The pre-order number of each found loop (by discovery id): roots and each loop's children in increasing header RPO
// index, which is decreasing discovery id. Uses an explicit stack.
LoopPreorder(found: &LoopFound, a: &Arena): layout.CompileError![]u32 from a {
    nl := found.header.Len()
    // Children by parent (roots under the virtual parent nl), each list in decreasing discovery id.
    var kid_at := a.Slice[u32](nl + 2) else { fail LoopOom() }
    for d in 0..nl {
        p := found.parent[d]
        k := if p == NoLoop { nl } else { int(p) }
        kid_at[k + 1] += 1
    }
    for k in 0..nl + 1 {
        kid_at[k + 1] += kid_at[k]
    }
    var fill := a.Slice[u32](nl + 1) else { fail LoopOom() }
    for k in 0..nl + 1 {
        fill[k] = kid_at[k]
    }
    var kids := a.Slice[u32](nl) else { fail LoopOom() }
    var d := nl
    for d > 0 {
        d -= 1
        p := found.parent[d]
        k := if p == NoLoop { nl } else { int(p) }
        kids[int(fill[k])] = Trunc[u32](d)
        fill[k] += 1
    }
    var pre := a.Slice[u32](nl) else { fail LoopOom() }
    // Stack entries: (node << 32) | next child index; node nl is the virtual root.
    var stack := List[u64].New(a)
    stack.Push(u64(Trunc[u32](nl)) << 32) else { fail LoopOom() }
    var clock: u32 = 0
    for stack.Len() > 0 {
        top := stack[stack.Len() - 1]
        n := int(Trunc[u32](top >> 32))
        k := Trunc[u32](top)
        if kid_at[n] + k < kid_at[n + 1] {
            stack[stack.Len() - 1] = top + 1
            c := kids[int(kid_at[n] + k)]
            pre[int(c)] = clock
            clock += 1
            stack.Push(u64(c) << 32) else { fail LoopOom() }
            continue
        }
        _ = stack.Pop()
    }
    return pre[..]
}

// Every reachable block in a loop, sorted by innermost loop id (a counting sort), and each loop's body run.
LoopBodies(rpo: &helios_ir.Rpo, block_loop: []u32, loops: mut []Loop, a: &Arena): layout.CompileError![]helios_ir.BlockId from a {
    nl := loops.Len()
    var at := a.Slice[u32](nl + 1) else { fail LoopOom() }
    for b in rpo.order {
        l := block_loop[int(b)]
        if l != NoLoop {
            at[int(l) + 1] += 1
        }
    }
    for l in 0..nl {
        at[l + 1] += at[l]
    }
    var fill := a.Slice[u32](nl) else { fail LoopOom() }
    for l in 0..nl {
        fill[l] = at[l]
    }
    var body := a.Slice[helios_ir.BlockId](int(at[nl])) else { fail LoopOom() }
    for b in rpo.order {
        l := block_loop[int(b)]
        if l != NoLoop {
            body[int(fill[int(l)])] = b
            fill[int(l)] += 1
        }
    }
    for l in 0..nl {
        loops[l].body_at = at[l]
        loops[l].nbody = at[l + int(loops[l].size)] - at[l]
    }
    return body[..]
}

// Every loop's exit edges, as runs of one array in loop order: counted, then filled.
LoopExits(g: &helios_ir.Graph, tree: mut LoopTree, a: &Arena): layout.CompileError![]LoopExit from a {
    var n := 0
    for li in 0..tree.loops.Len() {
        l := Trunc[u32](li)
        for x in tree.Body(l) {
            for s in g.Succs(x) {
                if !tree.Contains(l, s) {
                    n += 1
                }
            }
        }
    }
    var out := a.Slice[LoopExit](n) else { fail LoopOom() }
    var k: u32 = 0
    for li in 0..tree.loops.Len() {
        l := Trunc[u32](li)
        tree.loops[li].exits_at = k
        for x in tree.Body(l) {
            for j, s in g.Succs(x) {
                if !tree.Contains(l, s) {
                    out[int(k)] = LoopExit(from: x, succ: Trunc[u32](j), to: s)
                    k += 1
                }
            }
        }
        tree.loops[li].nexits = k - tree.loops[li].exits_at
    }
    return out[..]
}

// Each loop's preheader (when one exists already) and irreducible flag.
LoopFinishFlags(g: &helios_ir.Graph, tree: mut LoopTree) {
    for li in 0..tree.loops.Len() {
        l := Trunc[u32](li)
        tree.loops[li].preheader = LoopEntryBlock(g, &*tree, l)
        for b in tree.Body(l) {
            if tree.irreducible[int(b)] {
                tree.loops[li].irreducible = true
                break
            }
        }
    }
}

// The preheader of loop `l`: the header's only predecessor edge from outside the loop comes from a
// block whose only successor is the header; `NoBlock` otherwise.
LoopEntryBlock(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId): helios_ir.BlockId {
    h := tree.loops[int(l)].header
    var entry := helios_ir.NoBlock
    for p in g.Preds(h) {
        if tree.Contains(l, p) {
            continue
        }
        if entry != helios_ir.NoBlock {
            return helios_ir.NoBlock
        }
        entry = p
    }
    if entry == helios_ir.NoBlock || g.Succs(entry).Len() != 1 {
        return helios_ir.NoBlock
    }
    return entry
}
