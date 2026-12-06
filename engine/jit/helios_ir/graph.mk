// Why: Helios O1 and O2 share a single dense SSA IR that supports O(1) edits,
// cheap forwarding, and panic-free arena allocation without per-node heap overhead.
// What: NodeId, BlockId, FrameStateId, Node, Block, Graph, and their mutators,
// terminators, phi builders, forwarding helpers, and SplitEdge / RemoveBlock.
// How: blocks, nodes, operands, and edges live in dense arena lists indexed by u32.
//
// Layout. A node costs one 56-byte Node plus 4 bytes per operand in inputs. A block's
// phis and non-phi nodes form two doubly linked lists via Node.prev and Node.next;
// terminators sit in Block.term off those lists. O1 keeps every node placed in order,
// while O2 detaches pure nodes (Unlink: Node.block == NoBlock) and orders the skeleton.
// Phis store one operand per predecessor edge with capacity IrPhiCap for amortized O(1)
// growth. ReplaceUses forwards in O(1) via Node.forward until CompactForwarding runs.
// Mutators start fresh nodes conservatively and return CompileError!T on limit or bad IDs.

import layout

/// The id of a node: an index into the graph's node list.
export type NodeId = u32

/// The id of a block: an index into the graph's block list. Block 0 is the entry.
export type BlockId = u32

/// The id of an interned frame state.
export type FrameStateId = u32

/// No node: an unset operand (a phi's unfilled back-edge input) or an absent value (a dead register in a frame
/// state).
export const NoNode: NodeId = 0xFFFF_FFFF

/// No block: the `block` of a detached (floating) node.
export const NoBlock: BlockId = 0xFFFF_FFFF

/// The `block` of a removed node.
export const DeadBlock: BlockId = 0xFFFF_FFFE

/// No frame state.
export const NoFrameState: FrameStateId = 0xFFFF_FFFF

/// No site: a check whose site is its frame state's (code, offset).
export const NoSite: u32 = 0xFFFF_FFFF

/// The entry block.
export const EntryBlock: BlockId = 0

/// An empty operand or successor list, for builders of nodes with no operands.
export const NoInputs: []NodeId = []

/// One IR node. Read through `Graph.NodeAt`; change only through the graph's mutators.
export struct Node {
    /// The opcode.
    export op: Op
    /// The result's representation.
    export rep: Rep
    /// The effect class; matches the op table on creation.
    export effect: Effect
    /// The check kind of a `Check` node or an `Exit` terminator.
    export check: CheckKind
    /// Call flags (`CallMayCollect`...) of a `Call` node, store flags (`StoreBarrier`, `StoreInit`) of a `Write`.
    export flags: u8
    /// The operand count.
    export ninputs: u16
    /// The first operand's index in the graph's operand list.
    export inputs_at: u32
    /// The block whose list holds the node, `NoBlock` when detached, `DeadBlock` when removed.
    export block: BlockId
    /// The previous node on the block's list, or `NoNode`.
    export prev: NodeId
    /// The next node on the block's list, or `NoNode`.
    export next: NodeId
    /// The frame state of a node that can leave the code, or `NoFrameState`.
    export frame_state: FrameStateId
    /// A check's site index (`Graph.SetSite`), or `NoSite` when it is the frame state's.
    export site: u32
    /// The node that replaced this one (`ReplaceUses`), or `NoNode`.
    export forward: NodeId
    /// The immediate (`ImmUse`; the op's variant line says what it holds).
    export imm: u64
    /// The locations a `Read` reads, a `Write` writes, a `Call` may write.
    export locs: LocSet
}

/// One basic block: its phis, its node list, one terminator, and its edges.
export struct Block {
    /// The first node of the list, or `NoNode`.
    export first: NodeId
    /// The last node of the list, or `NoNode`.
    export last: NodeId
    /// The first phi, or `NoNode`.
    export first_phi: NodeId
    /// The last phi, or `NoNode`.
    export last_phi: NodeId
    /// The terminator node, or `NoNode` while unset.
    export term: NodeId
    /// The first predecessor's index in the graph's edge list.
    export preds_at: u32
    /// The predecessor count: one per incoming edge, so a block a `Switch` names twice appears twice.
    export npreds: u32
    /// The capacity of the predecessor run.
    export preds_cap: u32
    /// The first successor's index in the edge list.
    export succs_at: u32
    /// The successor count (the terminator's: 1, 2, the cases plus 1, or 0).
    export nsuccs: u32
    /// True once `RemoveBlock` removed it.
    export dead: bool
}

/// A check's site when it differs from its frame state's (such as a hoisted check).
export struct Site {
    /// The code record's index in the compile's table (0 the compiled function, then each inlined callee).
    export code: u32
    /// The bytecode offset.
    export offset: u32
}

/// A Helios graph in a compile's arena.
export view struct Graph {
    nodes: List[Node]
    inputs: List[NodeId]
    blocks: List[Block]
    edges: List[u32]
    extra: List[u32]
    sites: List[Site]
    states: List[FrameState]
    state_values: List[NodeId]
    state_table: List[u32]
}

/// The error an exhausted compile arena, or a per-compile resource limit, becomes: the compile is abandoned
/// and the function stays in its tier.
export LimitError(): layout.CompileError {
    return layout.CompileError(kind: layout.CompileErrorKind.Limit)
}

/// The error a pass that refuses its input by design (an operation or shape it does not compile yet) fails with:
/// the compile is abandoned and the function stays in its tier.
export UnsupportedError(): layout.CompileError {
    return layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
}

// The error every failed allocation of the graph becomes.
IrOom(): layout.CompileError {
    return LimitError()
}

// The error of a bad id or operand index passed to a mutator.
IrBad(): layout.CompileError {
    return layout.CompileError.Internal()
}

/// An empty graph in `a`. Allocates nothing until the first block.
export Graph.New(a: &Arena): Graph from a {
    return Graph(
        nodes: List[Node].New(a),
        inputs: List[NodeId].New(a),
        blocks: List[Block].New(a),
        edges: List[u32].New(a),
        extra: List[u32].New(a),
        sites: List[Site].New(a),
        states: List[FrameState].New(a),
        state_values: List[NodeId].New(a),
        state_table: List[u32].New(a),
    )
}

/// The number of nodes ever made (removed ones included): ids are `0..NodeCount()`.
export Graph.NodeCount(&self): int {
    return self.nodes.Len()
}

/// The number of blocks ever made (removed ones included).
export Graph.BlockCount(&self): int {
    return self.blocks.Len()
}

/// Node `n`.
export Graph.NodeAt(&self, n: NodeId): &Node from self {
    return &self.nodes[int(n)]
}

/// Block `b`.
export Graph.BlockAt(&self, b: BlockId): &Block from self {
    return &self.blocks[int(b)]
}

/// The opcode of `n`.
export Graph.Op(&self, n: NodeId): Op {
    return self.nodes[int(n)].op
}

/// The result representation of `n`.
export Graph.RepOf(&self, n: NodeId): Rep {
    return self.nodes[int(n)].rep
}

/// The operand count of `n`.
export Graph.InputCount(&self, n: NodeId): int {
    return int(self.nodes[int(n)].ninputs)
}

/// The node `n` stands for: `n` itself, or the end of its forwarding chain (`ReplaceUses`). `NoNode` stays.
export Graph.Resolve(&self, n: NodeId): NodeId {
    var x := n
    for x != NoNode && self.nodes[int(x)].forward != NoNode {
        x = self.nodes[int(x)].forward
    }
    return x
}

/// Operand `i` of `n`, resolved: `NoNode` for a phi's unfilled input.
export Graph.Input(&self, n: NodeId, i: int): NodeId {
    nd := &self.nodes[int(n)]
    return self.Resolve(self.inputs[int(nd.inputs_at) + i])
}

/// True once `Remove` removed `n`.
export Graph.IsDead(&self, n: NodeId): bool {
    return self.nodes[int(n)].block == DeadBlock
}

/// True when `n` is on no block's list (an O2 pure node, or a node `Unlink` detached).
export Graph.IsFloating(&self, n: NodeId): bool {
    return self.nodes[int(n)].block == NoBlock
}

/// The first node on `b`'s list, or `NoNode`.
export Graph.First(&self, b: BlockId): NodeId {
    return self.blocks[int(b)].first
}

/// The last node on `b`'s list, or `NoNode`.
export Graph.Last(&self, b: BlockId): NodeId {
    return self.blocks[int(b)].last
}

/// The first phi of `b`, or `NoNode`; `Next` walks the phis.
export Graph.FirstPhi(&self, b: BlockId): NodeId {
    return self.blocks[int(b)].first_phi
}

/// The node after `n` on its list, or `NoNode`.
export Graph.Next(&self, n: NodeId): NodeId {
    return self.nodes[int(n)].next
}

/// The node before `n` on its list, or `NoNode`.
export Graph.Prev(&self, n: NodeId): NodeId {
    return self.nodes[int(n)].prev
}

/// The terminator of `b`, or `NoNode` while unset.
export Graph.Terminator(&self, b: BlockId): NodeId {
    return self.blocks[int(b)].term
}

/// The predecessors of `b`, one per incoming edge; a phi's operand i belongs to edge i.
export Graph.Preds(&self, b: BlockId): []u32 from self {
    blk := &self.blocks[int(b)]
    at := int(blk.preds_at)
    return self.edges.Items()[at..at + int(blk.npreds)]
}

/// The successors of `b`, in its terminator's order.
export Graph.Succs(&self, b: BlockId): []u32 from self {
    blk := &self.blocks[int(b)]
    at := int(blk.succs_at)
    return self.edges.Items()[at..at + int(blk.nsuccs)]
}

/// The extra run `imm` names (`ImmUse.Extra`), or an empty run when it lies outside the list.
export Graph.ExtraRun(&self, imm: u64): []u32 from self {
    at := Trunc[u32](imm >> 32)
    len := Trunc[u32](imm)
    if u64(at) + u64(len) > u64(Trunc[u32](self.extra.Len())) {
        return self.extra.Items()[0..0]
    }
    return self.extra.Items()[int(at)..int(at) + int(len)]
}

/// The site of check `n`: its own when `SetSite` gave one, else its frame state's (code, offset), else (0, 0).
export Graph.SiteOf(&self, n: NodeId): Site {
    nd := &self.nodes[int(n)]
    if nd.site != NoSite {
        return self.sites[int(nd.site)]
    }
    if nd.frame_state != NoFrameState {
        fs := &self.states[int(nd.frame_state)]
        return Site(code: fs.code, offset: fs.offset)
    }
    return Site(code: 0, offset: 0)
}

/// True when `n` is a safepoint: an allocation, or a call with `CallMayCollect`.
export Graph.IsSafepoint(&self, n: NodeId): bool {
    nd := &self.nodes[int(n)]
    return nd.effect == Effect.Alloc || (nd.effect == Effect.Call && (nd.flags & CallMayCollect) != 0)
}

// ---- Building ----

/// Adds an empty block and returns its id. Allocates one `Block`.
export Graph.AddBlock(mut self): layout.CompileError!BlockId {
    id := Trunc[u32](self.blocks.Len())
    blk := Block(
        first: NoNode,
        last: NoNode,
        first_phi: NoNode,
        last_phi: NoNode,
        term: NoNode,
        preds_at: 0,
        npreds: 0,
        preds_cap: 0,
        succs_at: 0,
        nsuccs: 0,
        dead: false,
    )
    self.blocks.Push(blk) else { fail IrOom() }
    return id
}

/// The location set a fresh node of `op` has: every location for a `Read`, `Write` or `Call` (the conservative set,
/// which a builder narrows with `SetLocs`), none otherwise.
export DefaultLocs(op: Op): LocSet {
    return IrLocsOf(OpTable[int(u16(op))].effect)
}

/// The flags a fresh node of `op` has: every call flag for a `Call` (the conservative summary: it may collect, throw,
/// run script and break an assumption, so it is a safepoint), which a builder narrows with `SetFlags`; none
/// otherwise.
export DefaultFlags(op: Op): u8 {
    return IrFlagsOf(OpTable[int(u16(op))].effect)
}

// `DefaultLocs` of an op of effect `e`.
IrLocsOf(e: Effect): LocSet {
    return match e {
        .Read | .Write | .Call { LocSet.Unknown() }
        _ { LocSet.Empty() }
    }
}

// `DefaultFlags` of an op of effect `e`.
IrFlagsOf(e: Effect): u8 {
    return if e == Effect.Call { CallAll } else { 0 }
}

// The operand capacity of a phi's run for `n` operands: the least power of two that holds them, at least 2. Every
// phi run is allocated at this capacity or more (`Make`, `SetInputs`, `AppendPhiInput`), and counts only shrink in place
// (`RemovePredAt`), so an operand fits in place unless the count is a power of two: amortized O(1) per added edge.
IrPhiCap(n: int): int {
    var c := 2
    for c < n {
        c *= 2
    }
    return c
}

// True when `v` may be stored as an operand or a frame-state value: a node of this graph, or `NoNode`.
Graph.Storable(&self, v: NodeId): bool {
    return v == NoNode || int(v) < self.nodes.Len()
}

// Pushes `ins` as a new operand run of `cap` slots (`cap >= ins.Len()`, the rest `NoNode`) and returns its start.
Graph.PushRun(mut self, ins: []NodeId, cap: int): layout.CompileError!u32 {
    at := Trunc[u32](self.inputs.Len())
    for x in ins {
        if !self.Storable(x) {
            fail IrBad()
        }
        self.inputs.Push(x) else { fail IrOom() }
    }
    for _ in ins.Len()..cap {
        self.inputs.Push(NoNode) else { fail IrOom() }
    }
    return at
}

// Makes a node, its operands copied into the operand list, on no list, with its op's effect and the fresh payload
// of the file comment (`DefaultLocs`, `DefaultFlags`, no frame state).
Graph.Make(mut self, op: Op, rep: Rep, ins: []NodeId): layout.CompileError!NodeId {
    if ins.Len() > 0xFFFF {
        fail IrBad()
    }
    // The hot path of every builder: one pass that checks and pushes each operand (no helper call per node).
    id := Trunc[u32](self.nodes.Len())
    at := Trunc[u32](self.inputs.Len())
    for x in ins {
        // One unsigned compare: NoNode + 1 wraps to 0, every id of the graph + 1 is at most id.
        if (x +% 1) > id {
            fail IrBad()
        }
        self.inputs.Push(x) else { fail IrOom() }
    }
    if op == Op.Phi {
        for _ in ins.Len()..IrPhiCap(ins.Len()) {
            self.inputs.Push(NoNode) else { fail IrOom() }
        }
    }
    // One read of the op's row, not a copy of it.
    effect := OpTable[int(u16(op))].effect
    nd := Node(
        op: op,
        rep: rep,
        effect: effect,
        check: CheckKind.Unreached,
        flags: IrFlagsOf(effect),
        ninputs: Trunc[u16](ins.Len()),
        inputs_at: at,
        block: NoBlock,
        prev: NoNode,
        next: NoNode,
        frame_state: NoFrameState,
        site: NoSite,
        forward: NoNode,
        imm: 0,
        locs: IrLocsOf(effect),
    )
    self.nodes.Push(nd) else { fail IrOom() }
    return id
}

/// Appends a node to the end of `b`'s list, or makes it detached when `b` is `NoBlock`. Its effect is the op
/// table's; the immediate, locations, check kind, flags and frame state are set by the setters below. Builders check
/// ids, not semantics (the verifier checks semantics). O(operands).
export Graph.Add(mut self, b: BlockId, op: Op, rep: Rep, ins: []NodeId): layout.CompileError!NodeId {
    n := try self.Make(op, rep, ins)
    if b != NoBlock {
        try self.Place(n, b)
    }
    return n
}

/// `Add` with an immediate: constants, offsets, kinds.
export Graph.AddImm(mut self, b: BlockId, op: Op, rep: Rep, imm: u64, ins: []NodeId): layout.CompileError!NodeId {
    n := try self.Add(b, op, rep, ins)
    self.nodes[int(n)].imm = imm
    return n
}

/// Makes a node and puts it just before `at` on `at`'s list (a phi list when `at` is a phi); before a terminator,
/// which is on no list, it is appended to the terminator's block.
export Graph.InsertBefore(mut self, at: NodeId, op: Op, rep: Rep, ins: []NodeId): layout.CompileError!NodeId {
    n := try self.Make(op, rep, ins)
    try self.PlaceBefore(n, at)
    return n
}

/// Adds a phi of representation `rep` to `b`, with one `NoNode` operand per predecessor edge for `SetInput` to fill.
export Graph.AddPhi(mut self, b: BlockId, rep: Rep): layout.CompileError!NodeId {
    if int(b) >= self.blocks.Len() || self.blocks[int(b)].dead {
        fail IrBad()
    }
    np := int(self.blocks[int(b)].npreds)
    if np > 0xFFFF {
        fail IrBad()
    }
    // Make gives a phi of no operands a run of IrPhiCap(0) NoNode slots; a larger block needs a larger run.
    n := try self.Make(Op.Phi, rep, NoInputs)
    if np > IrPhiCap(0) {
        self.nodes[int(n)].inputs_at = try self.PushRun(NoInputs, IrPhiCap(np))
    }
    // Every slot is NoNode, the first np of them operands for SetInput to fill.
    self.nodes[int(n)].ninputs = Trunc[u16](np)
    // Link at the end of b's phi list.
    self.nodes[int(n)].block = b
    last := self.blocks[int(b)].last_phi
    self.nodes[int(n)].prev = last
    if last == NoNode {
        self.blocks[int(b)].first_phi = n
    } else {
        self.nodes[int(last)].next = n
    }
    self.blocks[int(b)].last_phi = n
    return n
}

// True when `n` is an id of this graph.
Graph.Has(&self, n: NodeId): bool {
    return int(n) < self.nodes.Len()
}

/// Sets operand `i` of `n` to `v` (a phi's input for predecessor edge `i`).
export Graph.SetInput(mut self, n: NodeId, i: int, v: NodeId): layout.CompileError!void {
    if !self.Has(n) || i < 0 || i >= int(self.nodes[int(n)].ninputs) || !self.Storable(v) {
        fail IrBad()
    }
    self.inputs[int(self.nodes[int(n)].inputs_at) + i] = v
}

/// Replaces all operands of `n` with `ins`, in place while its run has room, else in a new run at the end of the
/// operand list.
export Graph.SetInputs(mut self, n: NodeId, ins: []NodeId): layout.CompileError!void {
    if !self.Has(n) || ins.Len() > 0xFFFF {
        fail IrBad()
    }
    phi := self.nodes[int(n)].op == Op.Phi
    k := int(self.nodes[int(n)].ninputs)
    room := if phi { IrPhiCap(k) } else { k }
    if ins.Len() > room {
        cap := if phi { IrPhiCap(ins.Len()) } else { ins.Len() }
        self.nodes[int(n)].inputs_at = try self.PushRun(ins, cap)
    } else {
        for x in ins {
            if !self.Storable(x) {
                fail IrBad()
            }
        }
        at := int(self.nodes[int(n)].inputs_at)
        for i, x in ins {
            self.inputs[at + i] = x
        }
    }
    self.nodes[int(n)].ninputs = Trunc[u16](ins.Len())
}

// Appends operand `v` to phi `n` (a new predecessor edge's): in place while the run has room (`IrPhiCap`), else the
// run moves to a new one of twice the capacity.
Graph.AppendPhiInput(mut self, n: NodeId, v: NodeId): layout.CompileError!void {
    at := int(self.nodes[int(n)].inputs_at)
    k := int(self.nodes[int(n)].ninputs)
    if k >= 0xFFFF {
        fail IrBad()
    }
    if k == IrPhiCap(k) {
        // Copied by index: a push may move the list the old run lives in.
        nat := Trunc[u32](self.inputs.Len())
        for i in 0..k {
            x := self.inputs[at + i]
            self.inputs.Push(x) else { fail IrOom() }
        }
        for _ in k..IrPhiCap(k + 1) {
            self.inputs.Push(NoNode) else { fail IrOom() }
        }
        self.nodes[int(n)].inputs_at = nat
    }
    self.inputs[int(self.nodes[int(n)].inputs_at) + k] = v
    self.nodes[int(n)].ninputs = Trunc[u16](k + 1)
}

/// Sets the immediate of `n`.
export Graph.SetImm(mut self, n: NodeId, imm: u64): layout.CompileError!void {
    if !self.Has(n) {
        fail IrBad()
    }
    self.nodes[int(n)].imm = imm
}

/// Sets the location set of `n`.
export Graph.SetLocs(mut self, n: NodeId, locs: LocSet): layout.CompileError!void {
    if !self.Has(n) {
        fail IrBad()
    }
    self.nodes[int(n)].locs = locs
}

/// Sets the frame state of `n`.
export Graph.SetFrameState(mut self, n: NodeId, fs: FrameStateId): layout.CompileError!void {
    if !self.Has(n) || (fs != NoFrameState && int(fs) >= self.states.Len()) {
        fail IrBad()
    }
    self.nodes[int(n)].frame_state = fs
}

/// Sets the check kind of `n`.
export Graph.SetCheckKind(mut self, n: NodeId, kind: CheckKind): layout.CompileError!void {
    if !self.Has(n) {
        fail IrBad()
    }
    self.nodes[int(n)].check = kind
}

/// Sets the flags byte of `n` (call flags or store flags).
export Graph.SetFlags(mut self, n: NodeId, flags: u8): layout.CompileError!void {
    if !self.Has(n) {
        fail IrBad()
    }
    self.nodes[int(n)].flags = flags
}

/// Sets the result representation of `n` (used by the representation pass).
export Graph.SetRep(mut self, n: NodeId, rep: Rep): layout.CompileError!void {
    if !self.Has(n) {
        fail IrBad()
    }
    self.nodes[int(n)].rep = rep
}

/// Sets the effect class of `n`; a pass never needs it (the op fixes the effect), but the verifier's tests seed
/// violations with it.
export Graph.SetEffect(mut self, n: NodeId, effect: Effect): layout.CompileError!void {
    if !self.Has(n) {
        fail IrBad()
    }
    self.nodes[int(n)].effect = effect
}

/// Changes the opcode of `n` in place, keeping its operands, representation and immediate, and sets its effect to
/// the new op's (a removed check turning `Int32AddChecked` into `Int32Add`). When the effect class changes, its
/// location set and flags become a fresh node's of `op` (`DefaultLocs`, `DefaultFlags`); when `op` cannot leave the
/// code, its frame state, check kind and site are cleared, so the result is what `Add` of `op` would have made. A phi
/// is never made or unmade this way (its run and its list are a phi's).
export Graph.SetOp(mut self, n: NodeId, op: Op): layout.CompileError!void {
    // A phi's operand run has phi capacity and it lives on the phi list: no node becomes or stops being one in place.
    if !self.Has(n) || op == Op.Phi || self.nodes[int(n)].op == Op.Phi {
        fail IrBad()
    }
    info := Info(op)
    if self.nodes[int(n)].effect != info.effect {
        self.nodes[int(n)].locs = DefaultLocs(op)
        self.nodes[int(n)].flags = DefaultFlags(op)
    }
    if !info.CanExit() {
        self.nodes[int(n)].frame_state = NoFrameState
        self.nodes[int(n)].check = CheckKind.Unreached
        self.nodes[int(n)].site = NoSite
    }
    self.nodes[int(n)].op = op
    self.nodes[int(n)].effect = info.effect
}

/// Gives check `n` its own site (a hoisted check keeps the site of the check it replaced).
export Graph.SetSite(mut self, n: NodeId, code: u32, offset: u32): layout.CompileError!void {
    if !self.Has(n) {
        fail IrBad()
    }
    self.nodes[int(n)].site = Trunc[u32](self.sites.Len())
    self.sites.Push(Site(code: code, offset: offset)) else { fail IrOom() }
}

/// Stores `vals` as a run of extra words and returns the immediate naming it (`ImmUse.Extra`).
export Graph.AddExtra(mut self, vals: []u32): layout.CompileError!u64 {
    if vals.Len() > 0xFFFF_FFFF || self.extra.Len() > 0xFFFF_FFFF {
        fail IrBad()
    }
    at := u64(Trunc[u32](self.extra.Len()))
    for v in vals {
        self.extra.Push(v) else { fail IrOom() }
    }
    return (at << 32) | u64(Trunc[u32](vals.Len()))
}

// ---- Placement ----

/// Puts detached node `n` at the end of `b`'s list (`b`'s phi list for a phi). O(1).
export Graph.Place(mut self, n: NodeId, b: BlockId): layout.CompileError!void {
    if !self.Has(n) || int(b) >= self.blocks.Len() || self.blocks[int(b)].dead || self.nodes[int(n)].block != NoBlock {
        fail IrBad()
    }
    phi := self.nodes[int(n)].op == Op.Phi
    last := if phi { self.blocks[int(b)].last_phi } else { self.blocks[int(b)].last }
    self.nodes[int(n)].block = b
    self.nodes[int(n)].prev = last
    self.nodes[int(n)].next = NoNode
    if last == NoNode {
        if phi {
            self.blocks[int(b)].first_phi = n
        } else {
            self.blocks[int(b)].first = n
        }
    } else {
        self.nodes[int(last)].next = n
    }
    if phi {
        self.blocks[int(b)].last_phi = n
    } else {
        self.blocks[int(b)].last = n
    }
}

/// Puts detached node `n` just before `at` on `at`'s list; before `at`'s block's terminator, which is on no list,
/// at the end of the block's list (its phi list for a phi). A phi goes only before a phi, and any other node only
/// before a node of the other list or the terminator. O(1).
export Graph.PlaceBefore(mut self, n: NodeId, at: NodeId): layout.CompileError!void {
    if !self.Has(n) || !self.Has(at) || self.nodes[int(n)].block != NoBlock {
        fail IrBad()
    }
    b := self.nodes[int(at)].block
    if b == NoBlock || b == DeadBlock {
        fail IrBad()
    }
    if self.blocks[int(b)].term == at {
        try self.Place(n, b)
        return
    }
    if (self.nodes[int(n)].op == Op.Phi) != (self.nodes[int(at)].op == Op.Phi) {
        fail IrBad()
    }
    prev := self.nodes[int(at)].prev
    self.nodes[int(n)].block = b
    self.nodes[int(n)].prev = prev
    self.nodes[int(n)].next = at
    self.nodes[int(at)].prev = n
    if prev != NoNode {
        self.nodes[int(prev)].next = n
    } else if self.nodes[int(at)].op == Op.Phi {
        self.blocks[int(b)].first_phi = n
    } else {
        self.blocks[int(b)].first = n
    }
}

/// Takes `n` off its block's list, leaving it detached (floating). O(1). A terminator is never unlinked:
/// `SetTerminator` replaces it and `RemoveBlock` removes it.
export Graph.Unlink(mut self, n: NodeId): layout.CompileError!void {
    if !self.Has(n) {
        fail IrBad()
    }
    b := self.nodes[int(n)].block
    if b == NoBlock || b == DeadBlock {
        return
    }
    if self.blocks[int(b)].term == n {
        fail IrBad()
    }
    phi := self.nodes[int(n)].op == Op.Phi
    prev := self.nodes[int(n)].prev
    next := self.nodes[int(n)].next
    if prev != NoNode {
        self.nodes[int(prev)].next = next
    } else if phi {
        self.blocks[int(b)].first_phi = next
    } else {
        self.blocks[int(b)].first = next
    }
    if next != NoNode {
        self.nodes[int(next)].prev = prev
    } else if phi {
        self.blocks[int(b)].last_phi = prev
    } else {
        self.blocks[int(b)].last = prev
    }
    self.nodes[int(n)].block = NoBlock
    self.nodes[int(n)].prev = NoNode
    self.nodes[int(n)].next = NoNode
}

/// Removes `n`: takes it off its list and marks it dead. A use of a removed node that `ReplaceUses` did not forward
/// is an SSA violation.
export Graph.Remove(mut self, n: NodeId): layout.CompileError!void {
    try self.Unlink(n)
    self.nodes[int(n)].block = DeadBlock
}

/// Makes every use of `old`, operands and frame-state entries alike, a use of `new`, in O(1): `old` forwards to
/// `new` (see the file comment). Refuses a forwarding cycle. `old` stays a node of its block, with no uses, until a
/// pass removes it (`Remove`, or dead-node removal for a pure `old`). An `old` already forwarded has no uses left (an
/// earlier call moved them to its target), so the call does nothing: re-pointing it would move the target's uses.
export Graph.ReplaceUses(mut self, old: NodeId, new: NodeId): layout.CompileError!void {
    if !self.Has(old) || !self.Has(new) {
        fail IrBad()
    }
    if self.nodes[int(old)].forward != NoNode {
        return
    }
    if self.Resolve(new) == old {
        fail IrBad()
    }
    self.nodes[int(old)].forward = new
}

/// Rewrites every operand and frame-state entry to its resolved node, so forwarding chains cost nothing to read.
/// O(operands + frame-state entries).
export Graph.CompactForwarding(mut self) {
    for i in 0..self.inputs.Len() {
        self.inputs[i] = self.Resolve(self.inputs[i])
    }
    for i in 0..self.state_values.Len() {
        self.state_values[i] = self.Resolve(self.state_values[i])
    }
}

// ---- Terminators and edges ----

// Appends predecessor `p` to `b` and a `NoNode` operand to each of `b`'s phis.
Graph.AddPred(mut self, b: BlockId, p: BlockId): layout.CompileError!void {
    n := int(self.blocks[int(b)].npreds)
    cap := int(self.blocks[int(b)].preds_cap)
    if n == cap {
        // Grow the run by doubling into fresh edge slots; the old run stays in the arena.
        ncap := if cap == 0 { 2 } else { cap * 2 }
        at := int(self.blocks[int(b)].preds_at)
        nat := self.edges.Len()
        for i in 0..ncap {
            v := if i < n { self.edges[at + i] } else { NoBlock }
            self.edges.Push(v) else { fail IrOom() }
        }
        self.blocks[int(b)].preds_at = Trunc[u32](nat)
        self.blocks[int(b)].preds_cap = Trunc[u32](ncap)
    }
    self.edges[int(self.blocks[int(b)].preds_at) + n] = p
    self.blocks[int(b)].npreds = Trunc[u32](n + 1)
    var phi := self.blocks[int(b)].first_phi
    for phi != NoNode {
        try self.AppendPhiInput(phi, NoNode)
        phi = self.nodes[int(phi)].next
    }
}

// Removes predecessor edge `i` of `b`, and operand `i` of each of `b`'s phis.
Graph.RemovePredAt(mut self, b: BlockId, i: int) {
    at := int(self.blocks[int(b)].preds_at)
    n := int(self.blocks[int(b)].npreds)
    for k in i..n - 1 {
        self.edges[at + k] = self.edges[at + k + 1]
    }
    self.blocks[int(b)].npreds = Trunc[u32](n - 1)
    var phi := self.blocks[int(b)].first_phi
    for phi != NoNode {
        pat := int(self.nodes[int(phi)].inputs_at)
        pn := int(self.nodes[int(phi)].ninputs)
        if i < pn {
            for k in i..pn - 1 {
                self.inputs[pat + k] = self.inputs[pat + k + 1]
            }
            self.nodes[int(phi)].ninputs = Trunc[u16](pn - 1)
        }
        phi = self.nodes[int(phi)].next
    }
}

// Removes one edge `b -> s`: the last occurrence of `b` among `s`'s predecessors, so removing a terminator's edges
// in reverse order undoes them in the order they were added.
Graph.RemoveEdge(mut self, b: BlockId, s: BlockId) {
    at := int(self.blocks[int(s)].preds_at)
    var i := int(self.blocks[int(s)].npreds) - 1
    for i >= 0 {
        if self.edges[at + i] == b {
            self.RemovePredAt(s, i)
            return
        }
        i -= 1
    }
}

/// The index of the first edge from `p` among `b`'s predecessors (the phi operand that edge feeds), or none.
export Graph.PredIndex(&self, b: BlockId, p: BlockId): ?int {
    for i, x in self.Preds(b) {
        if x == p {
            return some(i)
        }
    }
    return none
}

/// Ends `b` with terminator op `op` (one of `Jump`, `Branch`, `Switch`, `Return`, `ReturnSentinel`, `Exit`),
/// operands `ins` and successors `succs`, replacing any terminator it had: the old edges go first, with their phi
/// operands, then each new edge appends `b` to its successor's predecessors and a `NoNode` operand to its phis.
/// Returns the terminator node. O(operands + edges + successor phis).
export Graph.SetTerminator(mut self, b: BlockId, op: Op, ins: []NodeId, succs: []BlockId): layout.CompileError!NodeId {
    return try self.SetTerminatorTail(b, op, ins, succs, NoBlock)
}

// `SetTerminator` with one more successor `tail` after `succs` unless it is `NoBlock` (a switch's default).
Graph.SetTerminatorTail(mut self, b: BlockId, op: Op, ins: []NodeId, succs: []BlockId, tail: BlockId): layout.CompileError!NodeId {
    if int(b) >= self.blocks.Len() || (tail != NoBlock && int(tail) >= self.blocks.Len()) {
        fail IrBad()
    }
    for s in succs {
        if int(s) >= self.blocks.Len() {
            fail IrBad()
        }
    }
    try self.ClearTerminator(b)
    t := try self.Make(op, Rep.None, ins)
    self.nodes[int(t)].block = b
    nat := self.edges.Len()
    for s in succs {
        self.edges.Push(s) else { fail IrOom() }
    }
    if tail != NoBlock {
        self.edges.Push(tail) else { fail IrOom() }
    }
    n := self.edges.Len() - nat
    self.blocks[int(b)].succs_at = Trunc[u32](nat)
    self.blocks[int(b)].nsuccs = Trunc[u32](n)
    self.blocks[int(b)].term = t
    for k in 0..n {
        s := self.edges[nat + k]
        try self.AddPred(s, b)
    }
    return t
}

// Drops `b`'s terminator and its edges, last edge first.
Graph.ClearTerminator(mut self, b: BlockId): layout.CompileError!void {
    old := self.blocks[int(b)].term
    if old == NoNode {
        return
    }
    var k := int(self.blocks[int(b)].nsuccs) - 1
    for k >= 0 {
        s := self.edges[int(self.blocks[int(b)].succs_at) + k]
        self.RemoveEdge(b, s)
        k -= 1
    }
    self.blocks[int(b)].nsuccs = 0
    self.blocks[int(b)].term = NoNode
    self.nodes[int(old)].block = DeadBlock
}

/// Ends `b` with `Jump` to `target`.
export Graph.SetJump(mut self, b: BlockId, target: BlockId): layout.CompileError!NodeId {
    return try self.SetTerminator(b, Op.Jump, NoInputs, [target][..])
}

/// Ends `b` with `Branch` on `cond` (a `Bit`): to `if_true` on 1, else to `if_false`.
export Graph.SetBranch(mut self, b: BlockId, cond: NodeId, if_true: BlockId, if_false: BlockId): layout.CompileError!NodeId {
    return try self.SetTerminator(b, Op.Branch, [cond][..], [if_true, if_false][..])
}

/// Ends `b` with `Switch` on `key` (an `Int32`): to `targets[i]` when `key == cases[i]`, else to `default`.
export Graph.SetSwitch(mut self, b: BlockId, key: NodeId, cases: []u32, targets: []BlockId, default: BlockId): layout.CompileError!NodeId {
    if cases.Len() != targets.Len() {
        fail IrBad()
    }
    imm := try self.AddExtra(cases)
    t := try self.SetTerminatorTail(b, Op.Switch, [key][..], targets, default)
    self.nodes[int(t)].imm = imm
    return t
}

/// Ends `b` with `Return` of `value` (a `Tagged`).
export Graph.SetReturn(mut self, b: BlockId, value: NodeId): layout.CompileError!NodeId {
    return try self.SetTerminator(b, Op.Return, [value][..], NoInputs)
}

/// Ends `b` with `ReturnSentinel` of `which` (`SentinelExc` or `SentinelTerm`).
export Graph.SetReturnSentinel(mut self, b: BlockId, which: u64): layout.CompileError!NodeId {
    t := try self.SetTerminator(b, Op.ReturnSentinel, NoInputs, NoInputs)
    self.nodes[int(t)].imm = which
    return t
}

/// Ends `b` with `Exit` of kind `kind` at frame state `fs` (e.g. `Unreached` or `TierUp`).
export Graph.SetExit(mut self, b: BlockId, kind: CheckKind, fs: FrameStateId): layout.CompileError!NodeId {
    t := try self.SetTerminator(b, Op.Exit, NoInputs, NoInputs)
    self.nodes[int(t)].check = kind
    try self.SetFrameState(t, fs)
    return t
}

/// Removes block `b`: its terminator and outgoing edges go (with their successors' phi operands), and its phis and
/// nodes are marked removed. Its incoming edges must already be gone; a dead block with predecessors is a verifier
/// finding. O(nodes of b + edges).
export Graph.RemoveBlock(mut self, b: BlockId): layout.CompileError!void {
    if int(b) >= self.blocks.Len() {
        fail IrBad()
    }
    try self.ClearTerminator(b)
    var n := self.blocks[int(b)].first_phi
    for n != NoNode {
        next := self.nodes[int(n)].next
        try self.Remove(n)
        n = next
    }
    n = self.blocks[int(b)].first
    for n != NoNode {
        next := self.nodes[int(n)].next
        try self.Remove(n)
        n = next
    }
    self.blocks[int(b)].dead = true
}

/// Splits edge `k` of block `p` (its `k`-th successor `s`): a new block `m` takes the edge's place, ending with
/// `Jump` to `s`, and `s` keeps the predecessor slot (and so every phi operand) the edge had, now naming `m`. Returns
/// `m` (critical-edge splitting). O(successors of p + predecessors of s).
export Graph.SplitEdge(mut self, p: BlockId, k: int): layout.CompileError!BlockId {
    if int(p) >= self.blocks.Len() || k < 0 || k >= int(self.blocks[int(p)].nsuccs) {
        fail IrBad()
    }
    sat := int(self.blocks[int(p)].succs_at)
    s := self.edges[sat + k]
    // Which occurrence of p among s's predecessors this edge is: one per earlier successor slot naming s.
    var nth := 0
    for i in 0..k {
        if self.edges[sat + i] == s {
            nth += 1
        }
    }
    m := try self.AddBlock()
    pat := int(self.blocks[int(s)].preds_at)
    var seen := 0
    var slot := -1
    for i in 0..int(self.blocks[int(s)].npreds) {
        if self.edges[pat + i] == p {
            if seen == nth {
                slot = i
                break
            }
            seen += 1
        }
    }
    if slot < 0 {
        fail IrBad()
    }
    // m's Jump to s, built by hand so s keeps the slot instead of gaining one.
    t := try self.Make(Op.Jump, Rep.None, NoInputs)
    self.nodes[int(t)].block = m
    nat := self.edges.Len()
    self.edges.Push(s) else { fail IrOom() }
    self.blocks[int(m)].succs_at = Trunc[u32](nat)
    self.blocks[int(m)].nsuccs = 1
    self.blocks[int(m)].term = t
    try self.AddPredSlotOnly(m, p)
    self.edges[pat + slot] = m
    self.edges[sat + k] = m
    return m
}

// Appends predecessor `p` to `b`, which must have no phis (a block SplitEdge just made).
Graph.AddPredSlotOnly(mut self, b: BlockId, p: BlockId): layout.CompileError!void {
    if self.blocks[int(b)].first_phi != NoNode {
        fail IrBad()
    }
    try self.AddPred(b, p)
}
