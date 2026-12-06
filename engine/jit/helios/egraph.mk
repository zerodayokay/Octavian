// Why: Implements the acyclic equality graph (aegraph) used by Helios O2 for single-pass pure value numbering and bounded rewriting.
// What: `EgraphId`, `EgraphNone`, `EgraphMaxDepth`, `EgraphMaxRewrites`, `EgraphGrowth`, `EgraphNoArgs`, `EgraphMatcher`, and `Egraph` (`New`, `NewWithProtected`, `Make`, `Union`, `Rewrite`, `Find`, `First`, `Next`, `Best`).
// How: Stores 32-byte `EgNode` entries in topological creation order with path-halving union-find (lowest id as root) and an open-addressed hash table; rewrites run eagerly at `Make` up to `EgraphMaxDepth` and `EgraphMaxRewrites` without saturation loops or rebuilding.

import helios_ir
import layout

/// An e-graph id: a pure e-node, a leaf or a union (see the file comment).
export type EgraphId = u32

/// No id: an absent operand, or the end of a member walk.
export const EgraphNone: EgraphId = 0xFFFF_FFFF

/// Maximum e-graph rewrite depth: the matcher runs on nodes made at depths 0 (intake) to `EgraphMaxDepth - 1`,
/// a right side's nodes one deeper than the node they rewrite; a node made at this depth is kept but not rewritten
/// (matching Cranelift's `rewrite_depth >= REWRITE_LIMIT` of 5).
export const EgraphMaxDepth: int = 5

/// Maximum number of rewrites applied to a single e-node.
export const EgraphMaxRewrites: int = 8

/// Maximum number of e-nodes tracked in one equivalence-class ring.
const EgraphMaxClassNodes: int = 5

/// Section 11's e-graph limit: at most this many ids per IR node of the compile (a target).
export const EgraphGrowth: int = 4

/// No operands, for `Make` of a constant or a `Param`.
export const EgraphNoArgs: []EgraphId = []

/// Rule matcher callback: called once on each new pure e-node `n`. For every rule whose left side matches `n`, it
/// builds the right side with `eg.Make` (or names an existing id) and calls `eg.Rewrite(n, rhs)`, and it stops when
/// `Rewrite` returns false. It is a capture-free function, so the generated matcher and the tests' matchers share
/// the module without sharing a name.
export type EgraphMatcher = fn(eg: mut Egraph, n: EgraphId): layout.CompileError!void

// What an entry is.
enum EgKind: u8 {
    // A pure e-node: `op` over `args`.
    Node
    // A skeleton value (`imm` is its IR node id), with no operands.
    Leaf
    // `args[0]` and `args[1]` are equal.
    Union
}

// One entry: 32 bytes, two to a cache line.
struct EgNode {
    op: helios_ir.Op
    rep: helios_ir.Rep
    kind: EgKind
    args: [3]EgraphId
    imm: u64
    // The next id on the class ring.
    next: EgraphId
    // The id this entry's creation returned (see `Result`).
    result: EgraphId
}

// The matching frame of one node being rewritten.
struct EgFrame {
    node: EgraphId
    value: EgraphId
    count: int
}

const EgNoProtected: []bool = []

/// An e-graph in a compile's arena, built from a Helios graph by its intake (`Step`, egraph_intake.mk).
export view struct Egraph {
    nodes: List[EgNode]
    parent: List[EgraphId]
    arena: &Arena
    table: mut []u64
    mask: int
    // The e-nodes in the table.
    hashed: int
    limit: int
    matcher: EgraphMatcher
    frames: [EgraphMaxDepth]EgFrame
    depth: int
    // Intake (egraph_intake.mk): each IR node's id, or `EgraphNone`; the IR node walked to; the operand stack.
    classes: mut []EgraphId
    cursor: int
    stack: List[helios_ir.NodeId]
    // Optional per-node protection bitmap: protected pure IR nodes stay opaque `Leaf`s (e.g. Spectre index masks).
    protected: []bool
    // True once a step failed: the e-graph is partial (a matcher stopped mid-node, its frames stale) and every later
    // step refuses it, so no pass builds on it (G1; 12 section 11 abandons the compile).
    failed: bool
}

// The error of an exhausted arena or a passed limit.
EgLimit(): layout.CompileError {
    return helios_ir.LimitError()
}

/// The e-graph of `g`'s compile, in `a`: its limit is `EgraphGrowth` ids per IR node ever made (`g.NodeCount()`,
/// removed ones included), its table holds twice the IR's node count before it grows, and `matcher` rewrites each
/// new node.
export Egraph.New(a: &Arena, g: &helios_ir.Graph, matcher: EgraphMatcher): layout.CompileError!Egraph from a {
    nir := g.NodeCount()
    return try Egraph.WithLimitAndProtected(a, nir, EgraphGrowth * nir, matcher, EgNoProtected)
}

/// Like `Egraph.New`, keeping any pure IR node marked in `protected` as an opaque `Leaf` (not rewritten or hoisted).
export Egraph.NewWithProtected(
    a: &Arena, g: &helios_ir.Graph, matcher: EgraphMatcher, protected: []bool,
): layout.CompileError!Egraph from a, protected {
    nir := g.NodeCount()
    return try Egraph.WithLimitAndProtected(a, nir, EgraphGrowth * nir, matcher, protected)
}

// An e-graph for an IR of `nir` nodes with at most `limit` ids (tests choose their own limit).
Egraph.WithLimit(a: &Arena, nir: int, limit: int, matcher: EgraphMatcher): layout.CompileError!Egraph from a {
    return try Egraph.WithLimitAndProtected(a, nir, limit, matcher, EgNoProtected)
}

Egraph.WithLimitAndProtected(
    a: &Arena, nir: int, limit: int, matcher: EgraphMatcher, protected: []bool,
): layout.CompileError!Egraph from a, protected {
    var cap := 16
    for cap < 4 * nir {
        cap *= 2
    }
    var table := a.Slice[u64](cap) else { fail EgLimit() }
    var classes := a.Slice[EgraphId](nir) else { fail EgLimit() }
    classes.Fill(EgraphNone)
    frame := EgFrame(node: EgraphNone, value: EgraphNone, count: 0)
    return Egraph(
        nodes: List[EgNode].New(a),
        parent: List[EgraphId].New(a),
        arena: a,
        table: table,
        mask: cap - 1,
        hashed: 0,
        limit: limit,
        matcher: matcher,
        frames: [frame; EgraphMaxDepth],
        depth: 0,
        classes: classes,
        cursor: 0,
        stack: List[helios_ir.NodeId].New(a),
        protected: protected,
        failed: false,
    )
}

// ---- Reading (the matcher's and extraction's view) ----

/// The number of ids made: ids are `0..Count()`.
export Egraph.Count(&self): int {
    return self.nodes.Len()
}

/// The limit on `Count()` (section 11).
export Egraph.Limit(&self): int {
    return self.limit
}

/// True when `n` is a pure e-node (not a leaf, not a union): the only entries a rule matches.
export Egraph.IsNode(&self, n: EgraphId): bool {
    return self.nodes[int(n)].kind == EgKind.Node
}

/// True when `n` is a leaf: a skeleton value (`Imm` is its IR node id).
export Egraph.IsLeaf(&self, n: EgraphId): bool {
    return self.nodes[int(n)].kind == EgKind.Leaf
}

/// True when `n` is a union of `Arg(n, 0)` and `Arg(n, 1)`.
export Egraph.IsUnion(&self, n: EgraphId): bool {
    return self.nodes[int(n)].kind == EgKind.Union
}

/// The op of e-node `n`, or of a leaf's IR node (a union's op means nothing).
export Egraph.Op(&self, n: EgraphId): helios_ir.Op {
    return self.nodes[int(n)].op
}

/// The result representation of `n`.
export Egraph.Rep(&self, n: EgraphId): helios_ir.Rep {
    return self.nodes[int(n)].rep
}

/// The immediate of e-node `n` (a constant's bits, a `Param` slot), or a leaf's IR node id: all 64 bits as made, part of
/// the hash-cons key. A rule reads a constant by its op's width: `ConstInt32`, `ConstUint32` and `ConstIndex32` mean
/// the low 32 bits and `ConstBit` the low bit (`helios_ir.Op`'s variant lines).
export Egraph.Imm(&self, n: EgraphId): u64 {
    return self.nodes[int(n)].imm
}

/// Operand `i` (0 to 2) of `n` as made, or `EgraphNone` past its operands.
export Egraph.Arg(&self, n: EgraphId, i: int): EgraphId {
    return self.nodes[int(n)].args[i]
}

/// The id `n`'s creation returned: `n`, or the union of `n` and its rewrites. Extraction starts a class at it.
export Egraph.Result(&self, n: EgraphId): EgraphId {
    return self.nodes[int(n)].result
}

/// The first pure e-node of `c`'s class, starting at `c`, or `EgraphNone` when the class has none (a leaf alone).
export Egraph.FirstNode(&self, c: EgraphId): EgraphId {
    if self.nodes[int(c)].kind == EgKind.Node {
        return c
    }
    return self.NextNode(c, c)
}

/// The pure e-node after `m` on `c`'s class ring, or `EgraphNone` back at `c`. A walk from `FirstNode(c)` sees each
/// e-node once; one made during the walk may or may not be seen. O(class size) for a whole walk.
export Egraph.NextNode(&self, c: EgraphId, m: EgraphId): EgraphId {
    var x := self.nodes[int(m)].next
    for x != c {
        if self.nodes[int(x)].kind == EgKind.Node {
            return x
        }
        x = self.nodes[int(x)].next
    }
    return EgraphNone
}

/// The root of `n`'s class, compressing the path as it goes.
export Egraph.Find(mut self, n: EgraphId): EgraphId {
    var x := n
    for self.parent[int(x)] != x {
        gp := self.parent[int(self.parent[int(x)])]
        self.parent[int(x)] = gp
        x = gp
    }
    return x
}

/// True when `a` and `b` are in one class.
export Egraph.Same(mut self, a: EgraphId, b: EgraphId): bool {
    return self.Find(a) == self.Find(b)
}

/// The id IR node `n` entered as (intake), or `EgraphNone` when it did not enter (a skeleton node no pure node
/// uses).
export Egraph.ClassOf(&self, n: helios_ir.NodeId): EgraphId {
    return self.classes[int(n)]
}

// ---- Building ----

// The hash of an e-node's key; `a0..a2` are operand roots.
EgHash(op: helios_ir.Op, rep: helios_ir.Rep, imm: u64, a0: EgraphId, a1: EgraphId, a2: EgraphId): u32 {
    k1 := u64(u16(op)) | (u64(u8(rep)) << 16) | (u64(a0) << 32)
    k2 := u64(a1) | (u64(a2) << 32)
    var h := (k1 *% 0x9E37_79B9_7F4A_7C15) ^ (k2 *% 0xC2B2_AE3D_27D4_EB4F) ^ (imm *% 0x1656_67B1_9E37_79F9)
    h ^= h >> 31
    h *%= 0xBF58_476D_1CE4_E5B9
    h ^= h >> 29
    return Trunc[u32](h)
}

// Appends an entry, alone in its class, ring and result, and its union-find word; fails past the limit.
Egraph.Push(mut self, op: helios_ir.Op, rep: helios_ir.Rep, kind: EgKind, args: [3]EgraphId, imm: u64): layout.CompileError!EgraphId {
    if self.nodes.Len() >= self.limit {
        fail EgLimit()
    }
    id := Trunc[u32](self.nodes.Len())
    self.nodes.Push(EgNode(op: op, rep: rep, kind: kind, args: args, imm: imm, next: id, result: id)) else { fail EgLimit() }
    self.parent.Push(id) else { fail EgLimit() }
    return id
}

/// The id of pure op `op` (rep `rep`, immediate `imm`) over `args`: an existing node's result when one has the same
/// key (value numbering), else a new node, rewritten by the matcher when made below `EgraphMaxDepth`. `args` must
/// be existing ids, as many as the op's fixed operands. O(1) expected, plus the rewrites.
export Egraph.Make(mut self, op: helios_ir.Op, rep: helios_ir.Rep, imm: u64, args: []EgraphId): layout.CompileError!EgraphId {
    // Two fields of the op's row, read in place rather than copying the row.
    row := int(u16(op))
    if !helios_ir.OpTable[row].pure || args.Len() != int(helios_ir.OpTable[row].fixed) {
        fail layout.CompileError.Internal()
    }
    var a: [3]EgraphId = [EgraphNone; 3]
    var r: [3]EgraphId = [EgraphNone; 3]
    for i, x in args {
        if int(x) >= self.nodes.Len() {
            fail layout.CompileError.Internal()
        }
        a[i] = x
        r[i] = self.Find(x)
    }
    if helios_ir.OpTable[row].commutative && r[1] < r[0] {
        t0 := a[0]
        a[0] = a[1]
        a[1] = t0
        s0 := r[0]
        r[0] = r[1]
        r[1] = s0
    }
    if 2 * (self.hashed + 1) > self.table.Len() {
        try self.Grow()
    }
    h := EgHash(op, rep, imm, r[0], r[1], r[2])
    // One probe sequence: the existing node, or the empty slot the new one takes.
    var slot := int(h) & self.mask
    for {
        e := self.table[slot]
        if e == 0 {
            break
        }
        if Trunc[u32](e >> 32) == h {
            id := Trunc[u32](e) - 1
            if self.KeyIs(id, op, rep, imm, r) {
                return self.nodes[int(id)].result
            }
        }
        slot = (slot + 1) & self.mask
    }
    id := try self.Push(op, rep, EgKind.Node, a, imm)
    // In the table before the rules run, so a right side that rebuilds this node finds it.
    self.table[slot] = (u64(h) << 32) | u64(id + 1)
    self.hashed += 1
    if self.depth < EgraphMaxDepth {
        try self.RunMatcher(id)
    }
    return self.nodes[int(id)].result
}

// Doubles the table, re-placing each entry by the hash it keeps: the rare path, taken only when the e-nodes pass
// twice the IR's node count.
Egraph.Grow(mut self): layout.CompileError!void {
    cap := 2 * self.table.Len()
    var t := self.arena.Slice[u64](cap) else { fail EgLimit() }
    mask := cap - 1
    for e in self.table {
        if e == 0 {
            continue
        }
        var slot := int(Trunc[u32](e >> 32)) & mask
        for t[slot] != 0 {
            slot = (slot + 1) & mask
        }
        t[slot] = e
    }
    self.table = t
    self.mask = mask
}

// True when node `id` has key (op, rep, imm, roots `r`).
Egraph.KeyIs(mut self, id: EgraphId, op: helios_ir.Op, rep: helios_ir.Rep, imm: u64, r: [3]EgraphId): bool {
    nd := &self.nodes[int(id)]
    if nd.op != op || nd.rep != rep || nd.imm != imm {
        return false
    }
    args := nd.args
    for i in 0..3 {
        x := args[i]
        if x == EgraphNone {
            if r[i] != EgraphNone {
                return false
            }
        } else if r[i] == EgraphNone || self.Find(x) != r[i] {
            return false
        }
    }
    return true
}

// Runs the matcher on new node `id` in a fresh frame and records the union of its rewrites as its result.
Egraph.RunMatcher(mut self, id: EgraphId): layout.CompileError!void {
    self.frames[self.depth] = EgFrame(node: id, value: id, count: 0)
    self.depth += 1
    m := self.matcher
    try m(self, id)
    self.depth -= 1
    self.nodes[int(id)].result = self.frames[self.depth].value
}

/// Reports that node `n`, the node the matcher was called on, equals `rhs` (a right side built with `Make`, or any
/// existing id). Unions them unless they are already one class, and returns whether `n` may take another rewrite
/// (false at the per-node or class size cap, or when `n` is not the node being matched). A rewrite into `n`'s own
/// class does not count. A right side of another representation than `n`'s is a rule bug and a `CompileError`, never
/// a union: a class holds one representation, so extraction can never hand a user a value of the wrong one.
export Egraph.Rewrite(mut self, n: EgraphId, rhs: EgraphId): layout.CompileError!bool {
    if self.depth == 0 || int(rhs) >= self.nodes.Len() {
        fail layout.CompileError.Internal()
    }
    f := self.frames[self.depth - 1]
    if f.node != n || f.count >= EgraphMaxRewrites {
        return false
    }
    if self.nodes[int(rhs)].rep != self.nodes[int(n)].rep {
        fail layout.CompileError.Internal()
    }
    ra := self.Find(f.value)
    rb := self.Find(rhs)
    if ra == rb {
        return true
    }
    if self.ClassNodes(ra) + self.ClassNodes(rb) > EgraphMaxClassNodes {
        return false
    }
    u := try self.Union(f.value, rhs, ra, rb)
    self.frames[self.depth - 1].value = u
    self.frames[self.depth - 1].count = f.count + 1
    return f.count + 1 < EgraphMaxRewrites
}

// Counts only e-nodes: leaves and union entries are not matches. The walk is bounded by the class and rewrite caps.
Egraph.ClassNodes(&self, root: EgraphId): int {
    var count := 0
    var n := self.FirstNode(root)
    for n != EgraphNone {
        count += 1
        n = self.NextNode(root, n)
    }
    return count
}

// Makes the union entry of `a` and `b`, whose roots `ra` and `rb` differ, and merges their classes and rings. Only
// `Rewrite` calls it, after it has found the roots: splicing a ring with itself would split it, so equal roots must
// never reach here.
Egraph.Union(mut self, a: EgraphId, b: EgraphId, ra: EgraphId, rb: EgraphId): layout.CompileError!EgraphId {
    rep := self.nodes[int(a)].rep
    // A union's op is unused; `Phi` because no rule names it.
    u := try self.Push(helios_ir.Op.Phi, rep, EgKind.Union, [a, b, EgraphNone], 0)
    // The lower root stays the root.
    if ra < rb {
        self.parent[int(rb)] = ra
        self.parent[int(u)] = ra
    } else {
        self.parent[int(ra)] = rb
        self.parent[int(u)] = rb
    }
    // Splice the two rings, then put u after a.
    na := self.nodes[int(a)].next
    self.nodes[int(a)].next = self.nodes[int(b)].next
    self.nodes[int(b)].next = na
    self.nodes[int(u)].next = self.nodes[int(a)].next
    self.nodes[int(a)].next = u
    return u
}

// The leaf of IR node `n` (a skeleton value: op `op`, rep `rep`): never hash-consed with another, never rewritten.
Egraph.MakeLeaf(mut self, n: helios_ir.NodeId, op: helios_ir.Op, rep: helios_ir.Rep): layout.CompileError!EgraphId {
    return try self.Push(op, rep, EgKind.Leaf, [EgraphNone; 3], u64(n))
}
