// Why: Handles value availability checks, loop-depth-minimizing block placement, and local rematerialization for `Elaborate`.
// What: Internal helpers (`ElabIsConst`, `ElabIsRemat`, `ElabIsPinned`, `ElabArgs`) and `Elaborate` placement methods (`Available`, `ElabId`, `BuildNode`, `Place`, `Hoist`, `Insert`, `MatValue`, `ConstIn`, `ElabRemat`, `BuildRemat`).
// How: Pins `UnboxIndex`, `CageMask`, and `Index32ToWord64` against hoisting so unboxed/untracked cage values cannot cross safepoints unguarded; rematerializes constants once per block and `Addr`/`Index32ToWord64` at each use, and fails cleanly if a chosen equivalence class picks an unavailable leaf.

import helios_ir
import layout

// True for the constant ops (rematerialized per block, never hoisted on their own).
ElabIsConst(op: helios_ir.Op): bool {
    return match op {
        .ConstInt32 | .ConstUint32 | .ConstFloat64 | .ConstBit | .ConstWord64 | .ConstTagged | .ConstIndex32 { true }
        _ { false }
    }
}

// True when chosen e-node `e` is rematerialized where its user is placed: a constant, an address (`Addr`),
// or an `Index32ToWord64` (and a `CageMask` directly wrapping one) so no GC-untracked raw cage index is ever
// hoisted or cached across a safepoint.
ElabIsRemat(eg: &Egraph, e: EgraphId): bool {
    op := eg.Op(e)
    if ElabIsConst(op) || eg.Rep(e) == helios_ir.Rep.Addr || op == helios_ir.Op.Index32ToWord64 {
        return true
    }
    if op == helios_ir.Op.CageMask {
        arg0 := eg.Arg(e, 0)
        if arg0 != EgraphNone && eg.Op(arg0) == helios_ir.Op.Index32ToWord64 {
            return true
        }
    }
    return false
}

// True for an op whose result is valid only behind the check before its use, so it is never hoisted. `UnboxIndex` makes an `Index32`
// from a value word (a cage index of a known object kind) that a safepoint's stack map names to the collector.
// Hoisted above the loop's own tag check, it would hold a non-reference's low bits, live across the
// loop's safepoints, on the iterations that never reach the check: a forged cage index the collector marks or moves.
// `Index32ToWord64` is likewise pinned so its untracked Word64 copy never detaches from its GC-rooted `Index32`.
ElabIsPinned(op: helios_ir.Op): bool {
    return op == helios_ir.Op.UnboxIndex || op == helios_ir.Op.CageMask || op == helios_ir.Op.Index32ToWord64
}

// True when skeleton value `v` (a leaf's node) is available at the current use: its block dominates the current
// block and, in the current block, it is a phi or was walked before the use. A hash-consed class is shared by every
// block that computes it, and a matcher builds right sides from any member of a class, so a chosen member can
// name a skeleton value of another block; such a choice fails the compile rather than making a use its definition
// does not dominate. O(1).
Elaborate.Available(&self, g: &helios_ir.Graph, v: helios_ir.NodeId): bool {
    if v == helios_ir.NoNode || int(v) >= self.nir {
        return false
    }
    b := g.NodeAt(v).block
    // A detached or removed node (its block is `NoBlock` or `DeadBlock`) is no skeleton value.
    if int(b) >= g.BlockCount() || !self.dom.Dominates(b, self.block) {
        return false
    }
    if b != self.block || g.Op(v) == helios_ir.Op.Phi {
        return true
    }
    return self.walked[int(v)] && v != self.at
}

// The operands of e-node `e` and their count.
ElabArgs(eg: &Egraph, e: EgraphId): ElabArgList {
    var l := ElabArgList(ids: [EgraphNone; 3], count: 0)
    for j in 0..3 {
        x := eg.Arg(e, j)
        if x != EgraphNone {
            l.ids[l.count] = x
            l.count += 1
        }
    }
    return l
}

// An e-node's operands.
struct ElabArgList {
    ids: [3]EgraphId
    count: int
}

// Pushes `Elab` items for operands `args`, last first, so the first one's value ends up lowest on the value stack.
Elaborate.PushArgs(mut self, args: ElabArgList): layout.CompileError!void {
    for i in 0..args.count {
        try self.Push(ElabKind.Elab, args.ids[args.count - 1 - i], 0)
    }
}

// Pushes the value of id `c` at the current use: a leaf's skeleton node, a deferred rematerialized e-node, the node
// already placed for its choice in a block dominating the use, or (queued) its choice placed now.
Elaborate.ElabId(mut self, g: &helios_ir.Graph, c: EgraphId): layout.CompileError!void {
    if int(c) >= self.ext.choice.Len() {
        fail layout.CompileError.Internal()
    }
    e := self.ext.choice[int(c)]
    if e == EgraphNone || int(e) >= self.ext.eg.Count() {
        fail layout.CompileError.Internal()
    }
    if self.ext.eg.IsLeaf(e) {
        raw := Trunc[u32](self.ext.eg.Imm(e))
        if int(raw) >= self.nir {
            fail layout.CompileError.Internal()
        }
        v := g.Resolve(raw)
        if !self.Available(g, v) {
            // Not SSA for this use (see `Available`): 7.1's dominance row.
            fail layout.CompileError.Internal()
        }
        try self.PushVal(v, EgraphNone)
        return
    }
    if ElabIsRemat(&self.ext.eg, e) {
        try self.PushVal(helios_ir.NoNode, e)
        return
    }
    v := self.placed[int(e)]
    if v != helios_ir.NoNode && self.dom.Dominates(g.NodeAt(v).block, self.block) {
        try self.PushVal(v, EgraphNone)
        return
    }
    try self.Push(ElabKind.Build, e, helios_ir.NoBlock)
    try self.PushArgs(ElabArgs(&self.ext.eg, e))
}

// Places e-node `e` over its operands' values, the top of the value stack, in block `pb` (or the block `Place`
// chooses): first rematerializing any deferred operand there (then this item runs again), then making the node and
// leaving its value in place of the operands'.
Elaborate.BuildNode(mut self, g: mut helios_ir.Graph, e: EgraphId, pb: helios_ir.BlockId): layout.CompileError!void {
    args := ElabArgs(&self.ext.eg, e)
    base := self.vals.Len() - args.count
    if base < 0 {
        fail layout.CompileError.Internal()
    }
    p := if pb == helios_ir.NoBlock { self.Place(&*g, e, base) } else { pb }
    var deferred := false
    for j in 0..args.count {
        if self.vals[base + j].node == helios_ir.NoNode {
            if !deferred {
                try self.Push(ElabKind.Build, e, p)
                deferred = true
            }
            try self.Push(ElabKind.Mat, Trunc[u32](base + j), p)
        }
    }
    if deferred {
        return
    }
    var ins: [3]helios_ir.NodeId = [helios_ir.NoNode; 3]
    for j in 0..args.count {
        ins[j] = self.vals[base + j].node
    }
    eg := &self.ext.eg
    n := try g.AddImm(helios_ir.NoBlock, eg.Op(e), eg.Rep(e), eg.Imm(e), ins[0..args.count])
    remat := ElabIsRemat(eg, e)
    try self.Insert(g, n, p)
    self.vals.Truncate(base)
    try self.PushVal(n, EgraphNone)
    if !remat {
        self.placed[int(e)] = n
    }
}

// The block for e-node `e` over the operand values from value-stack index `base`: the entry block for a `Param`;
// the current block for a pinned op or when an operand is a deferred address (it goes just before its user);
// otherwise `Hoist` from the latest operand block (the one every other operand block dominates). Every operand value
// is available at the use: a leaf by `Available`, a placed node by the scoped map's dominance test or by being
// placed for this use.
Elaborate.Place(&self, g: &helios_ir.Graph, e: EgraphId, base: int): helios_ir.BlockId {
    op := self.ext.eg.Op(e)
    if op == helios_ir.Op.Param {
        return helios_ir.EntryBlock
    }
    if ElabIsPinned(op) {
        return self.block
    }
    var latest := helios_ir.EntryBlock
    for j in base..self.vals.Len() {
        v := self.vals[j]
        if v.node == helios_ir.NoNode {
            if !ElabIsConst(self.ext.eg.Op(v.pending)) {
                return self.block
            }
            continue
        }
        // The operand blocks all dominate the use, so they lie on one dominator-tree path.
        vb := g.NodeAt(v.node).block
        if self.dom.Dominates(latest, vb) {
            latest = vb
        }
    }
    return self.Hoist(latest)
}

// The block with the smallest loop depth between block `latest` (dominating the current block) and the current
// block: the preheader of the outermost loop that holds the current block but not `latest`, skipping a loop that is
// irreducible or has no preheader; else the current block. O(loop depth).
Elaborate.Hoist(&self, latest: helios_ir.BlockId): helios_ir.BlockId {
    var best := self.block
    var l := self.tree.InnermostOf(self.block)
    for l != NoLoop && !self.tree.Contains(l, latest) {
        lp := self.tree.LoopAt(l)
        if !lp.irreducible && lp.preheader != helios_ir.NoBlock && self.dom.Dominates(latest, lp.preheader) {
            best = lp.preheader
        }
        l = lp.parent
    }
    return best
}

// Puts new node `n` in block `p`: just before the use in the current block, else at the end of `p` (an enclosing
// block, whose own nodes are all walked already).
Elaborate.Insert(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, p: helios_ir.BlockId): layout.CompileError!void {
    if p == self.block {
        try g.PlaceBefore(n, self.at)
    } else {
        try g.Place(n, p)
    }
    self.nplaced += 1
}

// Rematerializes the deferred value at value-stack index `idx` in block `p`: a constant from its copy in `p` or a
// new one; an address by placing it over its operands, elaborated now (`MatDone` moves it into `idx`).
Elaborate.MatValue(mut self, g: mut helios_ir.Graph, idx: u32, p: helios_ir.BlockId): layout.CompileError!void {
    if int(idx) >= self.vals.Len() {
        fail layout.CompileError.Internal()
    }
    e := self.vals[int(idx)].pending
    if e == EgraphNone || int(e) >= self.ext.eg.Count() {
        fail layout.CompileError.Internal()
    }
    args := ElabArgs(&self.ext.eg, e)
    if args.count > 0 {
        try self.Push(ElabKind.MatDone, idx, 0)
        try self.Push(ElabKind.Build, e, p)
        try self.PushArgs(args)
        return
    }
    k := try self.ConstIn(g, e, p)
    self.vals[int(idx)] = ElabVal(node: k, pending: EgraphNone)
}

// The copy of constant e-node `e` in block `p`, made there when neither of its two slots holds one: `placed[e]`
// (unused for a rematerialized e-node) keeps the copy in the block being walked, `konst[e]` the copy last made at
// the end of an enclosing block for a hoisted user, so a body whose users alternate between itself and its
// preheader makes one copy in each. A copy is reused only in its own block, where it precedes every later use.
Elaborate.ConstIn(mut self, g: mut helios_ir.Graph, e: EgraphId, p: helios_ir.BlockId): layout.CompileError!helios_ir.NodeId {
    here := self.placed[int(e)]
    if here != helios_ir.NoNode && g.NodeAt(here).block == p {
        return here
    }
    far := self.konst[int(e)]
    if far != helios_ir.NoNode && g.NodeAt(far).block == p {
        return far
    }
    eg := &self.ext.eg
    k := try g.AddImm(helios_ir.NoBlock, eg.Op(e), eg.Rep(e), eg.Imm(e), helios_ir.NoInputs)
    try self.Insert(g, k, p)
    if p == self.block {
        self.placed[int(e)] = k
    } else {
        self.konst[int(e)] = k
    }
    return k
}

// Allocates the recipe tables on the first frame-state recipe seen. All allocations succeed before flipping
// `remat_ready`, so an OOM leaves the state consistent for the failed step.
Elaborate.EnsureRematTables(mut self): layout.CompileError!void {
    if self.remat_ready {
        return
    }
    var rnode := self.arena.Slice[helios_ir.NodeId](self.nir) else { fail ElabOom() }
    var rblock := self.arena.Slice[helios_ir.BlockId](self.nir) else { fail ElabOom() }
    raddr := self.arena.Slice[bool](self.nir) else { fail ElabOom() }
    ractive := self.arena.Slice[bool](self.nir) else { fail ElabOom() }
    rrepl := self.arena.Slice[bool](self.nir) else { fail ElabOom() }
    rnode.Fill(helios_ir.NoNode)
    rblock.Fill(helios_ir.NoBlock)
    self.remat_node = rnode
    self.remat_block = rblock
    self.remat_has_addr = raddr
    self.remat_active = ractive
    self.remat_replaced = rrepl
    self.remat_ready = true
}

// Elaborates virtual-object frame-state recipe `r` (`RematObject` or `RematArguments`), reusing an identical or
// dominating rebuilt recipe in the current dominator subtree or rebuilding it over its elaborated operands.
Elaborate.ElabRemat(mut self, g: &helios_ir.Graph, r: helios_ir.NodeId): layout.CompileError!void {
    if !self.IsRecipe(g, r) {
        fail layout.CompileError.Internal()
    }
    try self.EnsureRematTables()
    if self.remat_active[int(r)] {
        fail layout.CompileError.Internal()
    }
    prev := self.remat_node[int(r)]
    if prev != helios_ir.NoNode && self.dom.Dominates(self.remat_block[int(r)], self.block) {
        if self.remat_has_addr[int(r)] {
            self.fs_has_addr = true
        }
        try self.PushVal(prev, EgraphNone)
        return
    }
    self.remat_active[int(r)] = true
    try self.Push(ElabKind.BuildRemat, r, 0)
    k := g.InputCount(r)
    for i in 0..k {
        slot := k - 1 - i
        d := g.Input(r, slot)
        if self.IsRecipe(g, d) {
            try self.Push(ElabKind.ElabRemat, d, 0)
        } else if self.IsDetached(g, d) {
            c := try self.IdOf(d)
            try self.Push(ElabKind.Elab, c, 0)
        } else {
            try self.Push(ElabKind.PushNode, d, 0)
        }
    }
}

// Rebuilds floating recipe `r` over the values on top of the value stack, rematerializing any deferred operands
// (`pending != EgraphNone`) in the current block first so literal `NoNode` fields stay unset.
Elaborate.BuildRemat(mut self, g: mut helios_ir.Graph, r: helios_ir.NodeId): layout.CompileError!void {
    if !self.IsRecipe(&*g, r) || !self.remat_ready {
        fail layout.CompileError.Internal()
    }
    k := g.InputCount(r)
    base := self.vals.Len() - k
    if base < 0 {
        fail layout.CompileError.Internal()
    }
    var deferred := false
    for j in 0..k {
        if self.vals[base + j].pending != EgraphNone {
            if !deferred {
                try self.Push(ElabKind.BuildRemat, r, 0)
                deferred = true
            }
            try self.Push(ElabKind.Mat, Trunc[u32](base + j), self.block)
        }
    }
    if deferred {
        return
    }
    self.remat_ins.Clear()
    var changed := false
    var has_addr := false
    for j in 0..k {
        old_v := g.Input(r, j)
        v := self.vals[base + j].node
        if v != old_v {
            changed = true
        }
        if v != helios_ir.NoNode && g.RepOf(v) == helios_ir.Rep.Addr {
            has_addr = true
        }
        if old_v != helios_ir.NoNode && int(old_v) < self.nir && self.remat_has_addr[int(old_v)] {
            has_addr = true
        }
        self.remat_ins.Push(v) else { fail ElabOom() }
    }
    if has_addr {
        self.fs_has_addr = true
        self.remat_has_addr[int(r)] = true
    }
    var out := r
    var out_block := helios_ir.EntryBlock
    if changed {
        if g.Op(r) == helios_ir.Op.RematObject {
            out = try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, g.NodeAt(r).imm, self.remat_ins.Items())
        } else {
            out = try g.Add(helios_ir.NoBlock, helios_ir.Op.RematArguments, helios_ir.Rep.Tagged, self.remat_ins.Items())
        }
        out_block = self.block
        if !self.remat_replaced[int(r)] {
            self.remat_replaced[int(r)] = true
            self.old_remats.Push(r) else { fail ElabOom() }
        }
    }
    self.remat_active[int(r)] = false
    if !has_addr {
        self.remat_node[int(r)] = out
        self.remat_block[int(r)] = out_block
    }
    self.vals.Truncate(base)
    try self.PushVal(out, EgraphNone)
}
