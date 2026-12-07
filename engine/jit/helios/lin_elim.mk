// Redundant-check and redundant-load removal, one pass for both Helios modes (engine docs 5.8, 6.6; 04 14.7,
// ), stepped (8.3): Helios O1's check elimination by dominance and load elimination within a block, and Helios
// O2's redundant-check removal and load forwarding on the skeleton, are this one walk with two scopes (`LinScope`).
//
// The walk visits the reachable blocks in dominator-tree preorder with an explicit stack (8.3). Two tables:
//
// - Facts about values, which nothing can change once a dominating node has established them (a tag, a guard's
// condition, a bounds pair, a closure's function index and realm, a wrapper's brand, a checked op's result): a
// chained hash in the compile's arena, scoped to the dominator subtree by an undo mark per frame, so a check is
// removed exactly when an identical one dominates it (12 5.8). A tag check on a value its own box proves (an
// `Int32` check on a `BoxInt32`) is removed too.
// - Facts about memory, which a write or a call can change (loads, a shape, an elements kind, a buffer's
// attachment): the fixed table of lin_mem.mk. In `LinScope.Block` (Helios O1) it starts empty in every block, so
// loads are forwarded within a block only. In `LinScope.Extended` (Helios O2's forward flow) a block with one
// predecessor starts from the table its predecessor (its immediate dominator) ended with, and a merge starts empty:
// a path into a merge may cross a write the dominator never saw. That is 6.6's forward dataflow with an empty meet
// at merges and loop headers, sound without iteration, and O(nodes).
//
// Lowering's 32-bit store of a constant at the cell's shape offset is the code's own transition: the
// `CheckShape` it dominates in the memory table, with `s` in its set, is removed (6.6).
//
// Removing a check or a load: `ReplaceUses` to the dominating node (a value-producing check or a load) and `Remove`.
// O(nodes) in total, the tables O(1) per node; one unit of budget is one node, one block entered or one left.

import helios_ir
import layout
import oct_heap.cage

/// How far the memory table of loads and memory checks reaches (the value facts always reach the dominator subtree).
export enum LinScope {
    /// Within a block: Helios O1's load elimination (12 5.8).
    Block
    /// Along single-predecessor edges from the dominator: Helios O2's skeleton passes (12 6.6).
    Extended
}

// No fact or snapshot index.
const LinNone: u32 = 0xFFFF_FFFF

// One value fact: the check node that established (op, imm, a, b), and the next fact of its hash chain.
struct LinValueFact {
    op: helios_ir.Op
    imm: u64
    a: helios_ir.NodeId
    b: helios_ir.NodeId
    node: helios_ir.NodeId
    next: u32
    bucket: u32
}

// One frame of the dominator-tree walk.
struct LinFrame {
    block: helios_ir.BlockId
    // The next child to visit.
    kid: int
    // The value facts' count when the block was entered: leaving it pops back to it.
    mark: int
    // The index of the memory table this block ended with (`LinScope.Extended`), or LinNone.
    snap: u32
}

// Where the walk is.
enum LinWalk {
    // Before the entry block.
    Start
    // Processing the top frame's block's nodes.
    Nodes
    // Visiting the top frame's children.
    Children
}

/// Redundant-check and redundant-load removal, in stepped form.
export view struct LinRedundancy {
    reach: LinScope
    dom: helios_ir.DomTree
    walk: LinWalk
    next: helios_ir.NodeId
    stack: List[LinFrame]
    heads: mut []u32
    mask: u64
    facts: List[LinValueFact]
    mem: LinMem
    snaps: List[LinMem]
    preserve_spectre: bool
    protected: []bool
    /// The number of checks and loads removed.
    export removed: int
}

/// The pass's state for `g` under `reach`, in `a`: the dominator tree (O(blocks + edges), computed here once) and a
/// value-fact hash of a power of two at least the node count.
export LinRedundancy.New(a: &Arena, g: &helios_ir.Graph, reach: LinScope): layout.CompileError!LinRedundancy from a {
    return try LinRedundancy.NewWithSpectre(a, g, reach, false)
}

/// Redundancy removal with explicit `preserve_spectre`: skips pure GVN on Spectre-protected index masks.
export LinRedundancy.NewWithSpectre(a: &Arena, g: &helios_ir.Graph, reach: LinScope, preserve_spectre: bool): layout.CompileError!LinRedundancy from a {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    var size := 16
    for size < g.NodeCount() {
        size *= 2
    }
    var heads := a.Slice[u32](size) else { fail helios_ir.LimitError() }
    heads.Fill(LinNone)
    protected := if preserve_spectre {
        try HeliosSpectreProtectedNodes(a, g)
    } else {
        (a.Slice[bool](0) else { fail helios_ir.LimitError() })[..]
    }
    return LinRedundancy(
        reach: reach,
        dom: dom,
        walk: LinWalk.Start,
        next: helios_ir.NoNode,
        stack: List[LinFrame].New(a),
        heads: heads,
        mask: Trunc[u64](size - 1),
        facts: List[LinValueFact].New(a),
        mem: LinMem.New(),
        snaps: List[LinMem].New(a),
        preserve_spectre: preserve_spectre,
        protected: protected,
        removed: 0,
    )
}

// The bucket of a value fact's key.
LinRedundancy.Bucket(&self, op: helios_ir.Op, imm: u64, a: helios_ir.NodeId, b: helios_ir.NodeId): u32 {
    // The multiplies wrap by design: a Fibonacci mix of the key's words.
    h := (u64(u16(op)) *% 0x9E37_79B9_7F4A_7C15) ^ (imm *% 0xC2B2_AE3D_27D4_EB4F) ^ (((u64(a) << 32) | u64(b)) *% 0x1656_67B1_9E37_79F9)
    return Trunc[u32]((h ^ (h >> 29)) & self.mask)
}

// The check node that established (op, imm, a, b) in a dominating position, or none.
LinRedundancy.FindValue(&self, op: helios_ir.Op, imm: u64, a: helios_ir.NodeId, b: helios_ir.NodeId): ?helios_ir.NodeId {
    var i := self.heads[int(self.Bucket(op, imm, a, b))]
    for i != LinNone {
        f := &self.facts[int(i)]
        if f.op == op && f.imm == imm && f.a == a && f.b == b {
            return some(f.node)
        }
        i = f.next
    }
    return none
}

// Records that check `node` established (op, imm, a, b) for the dominator subtree of its block.
LinRedundancy.AddValue(mut self, op: helios_ir.Op, imm: u64, a: helios_ir.NodeId, b: helios_ir.NodeId, node: helios_ir.NodeId): layout.CompileError!void {
    k := self.Bucket(op, imm, a, b)
    f := LinValueFact(op: op, imm: imm, a: a, b: b, node: node, next: self.heads[int(k)], bucket: k)
    self.heads[int(k)] = Trunc[u32](self.facts.Len())
    self.facts.Push(f) else { fail helios_ir.LimitError() }
}

// Pops the value facts back to `mark`, restoring each chain's head (they were pushed last-in, first-out).
LinRedundancy.Unwind(mut self, mark: int) {
    for self.facts.Len() > mark {
        f := self.facts.Pop() else { return }
        self.heads[int(f.bucket)] = f.next
    }
}

// Enters block `b`, a child of the frame whose memory snapshot is `parent_snap`: the memory table is that snapshot
// when the scope is extended and `b` has one predecessor, else empty.
LinRedundancy.Enter(mut self, g: &helios_ir.Graph, b: helios_ir.BlockId, parent_snap: u32): layout.CompileError!void {
    self.stack.Push(LinFrame(block: b, kid: 0, mark: self.facts.Len(), snap: LinNone)) else { fail helios_ir.LimitError() }
    if self.reach == LinScope.Extended && parent_snap != LinNone && g.Preds(b).Len() == 1 {
        self.mem = self.snaps[int(parent_snap)]
    } else {
        self.mem = LinMem.New()
    }
    self.next = g.First(b)
    self.walk = LinWalk.Nodes
}

// One unit of the walk's control: enter the next child of the top frame, or leave the top frame. Done when the
// stack empties, and on every later call (J2: a step after `Done` reads no frame).
LinRedundancy.Advance(mut self, g: &helios_ir.Graph): layout.CompileError!StepResult {
    if self.stack.Len() == 0 {
        return StepResult.Done
    }
    top := self.stack.Len() - 1
    fr := self.stack[top]
    kids := self.dom.Children(fr.block)
    if fr.kid < kids.Len() {
        c := kids[fr.kid]
        self.stack[top].kid = fr.kid + 1
        try self.Enter(g, c, fr.snap)
        return StepResult.More
    }
    _ = self.stack.Pop()
    self.Unwind(fr.mark)
    if fr.snap != LinNone {
        _ = self.snaps.Pop()
    }
    return if self.stack.Len() == 0 { StepResult.Done } else { StepResult.More }
}

impl SteppedPass for LinRedundancy {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        for left > 0 {
            left -= 1
            match self.walk {
                .Start {
                    if g.BlockCount() == 0 {
                        return StepResult.Done
                    }
                    try self.Enter(&*g, helios_ir.EntryBlock, LinNone)
                }
                .Nodes {
                    n := self.next
                    if n == helios_ir.NoNode {
                        // The block's end: keep its memory table for its single-predecessor children.
                        if self.reach == LinScope.Extended {
                            self.stack[self.stack.Len() - 1].snap = Trunc[u32](self.snaps.Len())
                            self.snaps.Push(self.mem) else { fail helios_ir.LimitError() }
                        }
                        self.walk = LinWalk.Children
                        continue
                    }
                    // The successor first: removal takes `n` off its list.
                    self.next = g.Next(n)
                    if try self.Visit(g, n) {
                        self.removed += 1
                    }
                }
                .Children {
                    if try self.Advance(&*g) == StepResult.Done {
                        return StepResult.Done
                    }
                }
            }
        }
        return StepResult.More
    }
}

// The offset of a cell's shape id (01 O1's word 0; oct_heap.cage), where the code's own transition stores it.
const LinShapeOffset: u64 = cage.OffShapeId

// The elements-store index reload required after a safepoint (01 E7).
const LinElementsOffset: u64 = cage.OffElements

// The size of a cell's word 0 (shape id, kind byte, gc byte, hash): a store below it may change a shape or a kind.
const LinHeaderBytes: u64 = 8
