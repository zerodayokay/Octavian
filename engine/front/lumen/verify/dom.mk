// Why: verifying that every Loop back-edge targets a dominating loop header requires a fast,
// non-recursive dominator tree pass.
//
// What: DomTree and Lengauer-Tarjan dominator computation helpers.
//
// How: runs iterative DFS and simple Lengauer-Tarjan with path compression over forward and exception
// edges, indexing all buffers by 1-based DFS number.

// The dominator tree's buffers, reused across records.
view struct DomTree {
    pred_start: List[u32]
    preds: List[u32]
    cursor: List[u32]
    dfn: List[u32]
    vertex: List[u32]
    parent: List[u32]
    semi: List[u32]
    ancestor: List[u32]
    best: List[u32]
    idom: List[u32]
    samedom: List[u32]
    bucket_head: List[u32]
    bucket_next: List[u32]
    pre: List[u32]
    size: List[u32]
    stack: List[u64]
    path: List[u32]
    count: int
}

// Empty buffers in `a`.
DomTree.New(a: &Arena): DomTree {
    return DomTree(
        pred_start: List[u32].New(a),
        preds: List[u32].New(a),
        cursor: List[u32].New(a),
        dfn: List[u32].New(a),
        vertex: List[u32].New(a),
        parent: List[u32].New(a),
        semi: List[u32].New(a),
        ancestor: List[u32].New(a),
        best: List[u32].New(a),
        idom: List[u32].New(a),
        samedom: List[u32].New(a),
        bucket_head: List[u32].New(a),
        bucket_next: List[u32].New(a),
        pre: List[u32].New(a),
        size: List[u32].New(a),
        stack: List[u64].New(a),
        path: List[u32].New(a),
        count: 0,
    )
}

// Computes the dominator tree of `cfg`'s forward graph from block 0.
DomTree.Compute(mut self, cfg: &Cfg): OutOfMemory!void {
    try self.BuildPreds(cfg)
    try self.Search(cfg)
    try self.SemiDominators()
    try self.Intervals()
}

// Whether block `b` is reachable from block 0 along forward and exception edges.
DomTree.Reachable(&self, b: int): bool {
    return self.dfn.Items()[b] != 0
}

// Whether block `h` dominates block `b`, both reachable: `b`'s preorder number lies in `h`'s
// subtree interval. O(1).
DomTree.Dominates(&self, h: int, b: int): bool {
    dh := int(self.dfn.Items()[h])
    db := int(self.dfn.Items()[b])
    if dh == 0 || db == 0 {
        return false
    }
    pre := self.pre.Items()
    return pre[dh] <= pre[db] && pre[db] < pre[dh] + self.size.Items()[dh]
}

// The predecessor lists of the forward graph, by counting sort over its edges.
DomTree.BuildPreds(mut self, cfg: &Cfg): OutOfMemory!void {
    n := cfg.BlockCount()
    try Refill(mut self.pred_start, n + 1, 0)
    ps := self.pred_start.ItemsMut()
    exc := cfg.exc_target.Items()
    for b in 0..n {
        for s in cfg.Successors(b) {
            ps[int(s) + 1] += 1
        }
        if exc[b] != NoBlock {
            ps[int(exc[b]) + 1] += 1
        }
    }
    for b in 0..n {
        ps[b + 1] += ps[b]
    }
    try Refill(mut self.preds, int(ps[n]), 0)
    self.cursor.Clear()
    for b in 0..n {
        try self.cursor.Push(ps[b])
    }
    for b in 0..n {
        for s in cfg.Successors(b) {
            self.AddPred(int(s), b)
        }
        if exc[b] != NoBlock {
            self.AddPred(int(exc[b]), b)
        }
    }
}

// Appends `p` to the predecessors of `s`.
DomTree.AddPred(mut self, s: int, p: int) {
    at := self.cursor.Items()[s]
    self.preds.ItemsMut()[int(at)] = Trunc[u32](p)
    self.cursor.ItemsMut()[s] = at + 1
}

// Numbers the blocks reachable from block 0 in depth-first preorder, with an explicit stack of
// (block, next edge) pairs: edge k < degree is the k-th forward successor, edge degree the
// exception edge.
DomTree.Search(mut self, cfg: &Cfg): OutOfMemory!void {
    n := cfg.BlockCount()
    try Refill(mut self.dfn, n, 0)
    try Refill(mut self.vertex, n + 1, 0)
    try Refill(mut self.parent, n + 1, 0)
    self.stack.Clear()
    self.count = 1
    self.dfn.ItemsMut()[0] = 1
    try self.stack.Push(0)
    for self.stack.Len() > 0 {
        top := self.stack.Items()[self.stack.Len() - 1]
        b := Trunc[int](top >> 32)
        k := Trunc[int](top & 0xFFFF_FFFF)
        succ := cfg.Successors(b)
        if k > succ.Len() {
            _ = self.stack.Pop()
            continue
        }
        last := self.stack.Len() - 1
        self.stack.ItemsMut()[last] = top + 1
        s := if k < succ.Len() { succ[k] } else { cfg.exc_target.Items()[b] }
        if s != NoBlock && self.dfn.Items()[int(s)] == 0 {
            self.count += 1
            self.dfn.ItemsMut()[int(s)] = Trunc[u32](self.count)
            self.vertex.ItemsMut()[self.count] = s
            self.parent.ItemsMut()[self.count] = self.dfn.Items()[b]
            try self.stack.Push(u64(s) << 32)
        }
    }
}

// The semidominators, then the immediate dominators (Lengauer and Tarjan's steps 2 to 4).
DomTree.SemiDominators(mut self): OutOfMemory!void {
    nn := self.count
    try Refill(mut self.semi, nn + 1, 0)
    try Refill(mut self.ancestor, nn + 1, 0)
    try Refill(mut self.best, nn + 1, 0)
    try Refill(mut self.idom, nn + 1, 0)
    try Refill(mut self.samedom, nn + 1, 0)
    try Refill(mut self.bucket_head, nn + 1, 0)
    try Refill(mut self.bucket_next, nn + 1, 0)
    for d in 1..(nn + 1) {
        self.semi.ItemsMut()[d] = Trunc[u32](d)
        self.best.ItemsMut()[d] = Trunc[u32](d)
    }
    var w := nn
    for w >= 2 {
        p := self.parent.Items()[w]
        // Step 2: the semidominator is the least DFS number reachable through a predecessor.
        self.semi.ItemsMut()[w] = try self.SemiOf(w, p)
        s := int(self.semi.Items()[w])
        self.bucket_next.ItemsMut()[w] = self.bucket_head.Items()[s]
        self.bucket_head.ItemsMut()[s] = Trunc[u32](w)
        self.ancestor.ItemsMut()[w] = p
        // Step 3: implicitly define the immediate dominator of each node in p's bucket.
        var v := self.bucket_head.Items()[int(p)]
        for v != 0 {
            next := self.bucket_next.Items()[int(v)]
            y := try self.Eval(int(v))
            if self.semi.Items()[y] == self.semi.Items()[int(v)] {
                self.idom.ItemsMut()[int(v)] = p
            } else {
                self.samedom.ItemsMut()[int(v)] = Trunc[u32](y)
            }
            v = next
        }
        self.bucket_head.ItemsMut()[int(p)] = 0
        w -= 1
    }
    // Step 4: explicitly define the deferred immediate dominators, in DFS order.
    for d in 2..(nn + 1) {
        sd := int(self.samedom.Items()[d])
        if sd != 0 {
            self.idom.ItemsMut()[d] = self.idom.Items()[sd]
        }
    }
}

// The semidominator of DFS node `w` whose DFS parent is `p`.
DomTree.SemiOf(mut self, w: int, p: u32): OutOfMemory!u32 {
    var s := p
    wb := int(self.vertex.Items()[w])
    lo := int(self.pred_start.Items()[wb])
    hi := int(self.pred_start.Items()[wb + 1])
    for j in lo..hi {
        dv := self.dfn.Items()[int(self.preds.Items()[j])]
        if dv == 0 {
            continue
        }
        var cand := dv
        if int(dv) > w {
            y := try self.Eval(int(dv))
            cand = self.semi.Items()[y]
        }
        if cand < s {
            s = cand
        }
    }
    return s
}

// The ancestor of `v` in the linked forest with the least semidominator, compressing the path:
// the iterative form of the recursive EVAL, so the depth of the forest never reaches the stack.
DomTree.Eval(mut self, v: int): OutOfMemory!int {
    self.path.Clear()
    var x := v
    for {
        a := int(self.ancestor.Items()[x])
        if a == 0 || self.ancestor.Items()[a] == 0 {
            break
        }
        try self.path.Push(Trunc[u32](x))
        x = a
    }
    var i := self.path.Len()
    for i > 0 {
        i -= 1
        u := int(self.path.Items()[i])
        a := int(self.ancestor.Items()[u])
        b := self.best.Items()[a]
        self.ancestor.ItemsMut()[u] = self.ancestor.Items()[a]
        if self.semi.Items()[int(b)] < self.semi.Items()[int(self.best.Items()[u])] {
            self.best.ItemsMut()[u] = b
        }
    }
    return int(self.best.Items()[v])
}

// Preorder numbers and subtree sizes of the dominator tree, so Dominates is O(1). A node's
// immediate dominator has a smaller DFS number, so one pass down and one up suffice.
DomTree.Intervals(mut self): OutOfMemory!void {
    nn := self.count
    try Refill(mut self.size, nn + 1, 1)
    try Refill(mut self.pre, nn + 1, 0)
    try Refill(mut self.cursor, nn + 1, 0)
    var d := nn
    for d >= 2 {
        p := int(self.idom.Items()[d])
        self.size.ItemsMut()[p] += self.size.Items()[d]
        d -= 1
    }
    self.cursor.ItemsMut()[1] = 1
    for k in 2..(nn + 1) {
        p := int(self.idom.Items()[k])
        at := self.cursor.Items()[p]
        self.pre.ItemsMut()[k] = at
        self.cursor.ItemsMut()[p] = at + self.size.Items()[k]
        self.cursor.ItemsMut()[k] = at + 1
    }
}

// LV14's round bound: the most Loop headers dominating any block, which bounds the
// loop-nesting depth. Reuses `cursor` for the per-node counts.
DomTree.LoopDepth(mut self, cfg: &Cfg): OutOfMemory!int {
    nn := self.count
    try Refill(mut self.cursor, nn + 1, 0)
    loops := cfg.loop_target.Items()
    for b in 0..loops.Len() {
        h := loops[b]
        if h != NoBlock && self.Reachable(b) {
            self.cursor.ItemsMut()[int(self.dfn.Items()[int(h)])] = 1
        }
    }
    var deepest := 0
    for d in 1..(nn + 1) {
        own := self.cursor.Items()[d]
        up := if d == 1 { u32(0) } else { self.cursor.Items()[int(self.idom.Items()[d])] }
        depth := own + up
        self.cursor.ItemsMut()[d] = depth
        if int(depth) > deepest {
            deepest = int(depth)
        }
    }
    return deepest
}
