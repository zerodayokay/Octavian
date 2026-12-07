// Partial escape analysis and scalar replacement on the skeleton (engine docs 6.7; Stadler, Wurthinger and
// Mossenbock, "Partial Escape Analysis and Scalar Replacement for Java", CGO 2014), with the IR half of `Remat`
// recipes (6.7, 11 CT4.1, CT4.3; L7-08) and BR4's initializing stores (02 BR4).
//
// An allocation the analysis can model (a candidate: `AllocObject` of a shape `PeaLayout` knows, `AllocArray` of a
// constant length up to `PeaMaxFields`, `AllocArguments`) becomes a virtual object at its allocation: a status, a
// shape and one value per field slot in the state of every block. Loads from it are replaced by the slot's value,
// stores update the slot (a shape-word store follows the transition table, S1), an identity compare of it folds, a
// shape check of it folds, and a frame state of an exit that names it names a `RematObject` of its fields instead
// (the allocator, HX08, turns that into a `Remat` recipe). Any other use is an escape: the object, and every
// virtual object its fields reach, is materialized just before the use (an allocation, then initializing stores
// with no safepoint between them, so they skip the barrier as BR4 allows; a store that links objects allocated
// later in the same materialization takes the barrier). A virtual object never materialized has no allocation left.
//
// Order. The pass walks blocks in reverse post-order. A block's entry state is the meet of its predecessors' exit
// states (pea_merge.mk): an object virtual with one shape on every edge stays virtual, one phi per field slot whose
// values differ; otherwise it is materialized on each edge where it is still virtual. Because loop headers see their
// back edges only after the body, the pass first runs dry rounds that change nothing in the graph and iterate the
// states to a fixpoint (a loop's header state settles); after `PeaLoopRounds` rounds every loop header is forced, so
// what is virtual at it is materialized on its forward edges, which is the preheader. Then one apply round replays
// the converged decisions and edits the graph. A graph with no loop needs no dry round: every predecessor is walked
// before its successors, so the apply round alone decides as a dry round would. Each round is O(nodes x live
// virtual objects); the dry rounds are bounded by the lattice (a status only falls) and by the forcing.
//
// Stepped (12 8.3): one unit of budget is one node of a block walked; a step ends between blocks, so the result never
// depends on the budget.

import helios_ir
import layout

/// The dry rounds after which every loop header is forced (12 6.7: "at most three times", a target).
export const PeaLoopRounds: int = 3

/// The most virtual objects one compile tracks (a target): the per-edge escape sets are one u64.
export const PeaMaxVirtual: int = 64

/// The most words the per-block exit states may take (a target: 16 MiB, an eighth of Helios O2's arena, 12 section
/// 11): blocks x (slots + objects). A compile over it tracks fewer candidates rather than fail for the arena.
export const PeaMaxStateWords: int = 1 << 22

/// No virtual object (`PeaPass.Virtuals` of a node that neither materializes nor rematerializes one).
export const PeaNoVirt: u32 = 0xFFFF_FFFF

// The kind of a candidate.
enum PeaKind: u8 {
    Object
    Array
    Arguments
}

// A candidate allocation (or loop-carried same-shape object phi): its node, kind, run of field slots, birth block,
// immediate (an object's shape index plus optional packed total_words in bits 32..39, or an array's elements kind),
// and phi-virtual metadata.
struct PeaVirt {
    node: helios_ir.NodeId
    kind: PeaKind
    at: u32
    cap: u32
    birth: helios_ir.BlockId
    imm: u64
    is_phi: bool
    phi_kind: u32
}

// The status of a virtual object in a state.
const PeaAbsent: u8 = 0
const PeaVirtual: u8 = 1
const PeaMat: u8 = 2

// An alias is `v << 2 | kind`: the raw cage index, the boxed reference word, or (arrays) the elements store.
const PeaNoAlias: u32 = 0xFFFF_FFFF
const PeaRaw: u32 = 0
const PeaBoxed: u32 = 1
const PeaElems: u32 = 2

// A merged field value in a dry round: the phi the apply round makes, `PeaMarkerBase | rep` (its representation, so
// a merge can tell slot values of two representations apart). It is no node, so it is never an alias.
const PeaMarkerBase: helios_ir.NodeId = 0xFFFF_FF00

// The marker of a phi of representation `r`.
PeaMarkerOf(r: helios_ir.Rep): helios_ir.NodeId {
    return PeaMarkerBase | u32(u8(r))
}

// True when slot value `x` is a dry round's marker.
PeaIsMarker(x: helios_ir.NodeId): bool {
    return x >= PeaMarkerBase && x != helios_ir.NoNode
}

// The phases of the pass.
enum PeaPhase {
    Dry
    Apply
    Finish
    Sweep
    Done
}

// One state: per virtual object its status and info (a virtual object's shape index, a materialized one's node),
// and every object's field slots (`helios_ir.NoNode` for a slot not written yet).
view struct PeaState {
    status: mut []u8
    info: mut []u32
    slots: mut []u32
}

// A phi the apply round made at a block, for virtual object `v` and slot `slot` (-1: the materialized node).
struct PeaPhi {
    block: helios_ir.BlockId
    v: u32
    slot: int
    phi: helios_ir.NodeId
}

/// Partial escape analysis in stepped form (12 6.7, 8.3). Make it with `PeaStart`; when it is done, `Virtuals` and
/// `Births` are J33's input (`oct_jit.verify`'s `PeaCheckVirtual`).
export view struct PeaPass {
    arena: &Arena
    shapes: PeaShapes
    rpo: helios_ir.Rpo
    virts: List[PeaVirt]
    nv: int
    ns: int
    nb: int
    norig: int
    // Per original node: the candidate it allocates, its alias, whether it may hold a candidate's reference, and the
    // value a removed load stands for.
    cand: mut []u32
    alias: mut []u32
    mayref: mut []bool
    repl: mut []u32
    // Per block: loop header, forced header, exit state computed, an allocation inserted before one of its nodes
    // (its initializing stores are checked again at the end, BR4); the exit states; whether any block is a header.
    header: mut []bool
    forced: mut []bool
    have: mut []bool
    mid: mut []bool
    out: PeaState
    // An original elements load can be reconstructed only until a write may replace its backing store.
    arrays: u64
    dirty_out: mut []u64
    dirty_work: [2]u64
    loops: bool
    nheaders: int
    // A loop header's entry fields from the last dry round and entry statuses (row `hidx[b]`), so the apply round
    // makes the phis the dry rounds found and closes its back edges by the converged decisions.
    hidx: mut []u32
    hin: mut []u32
    hst: mut []u32
    // The two working states: `PeaCur`, the block being walked, and `PeaTmp`, an edge's.
    work: PeaState
    phase: PeaPhase
    cursor: int
    round: int
    changed: bool
    loop_rounds: int
    // The apply round's records: phis made, nodes to remove at the end, the J33 map.
    phis: List[PeaPhi]
    phi_at: mut []u32
    phi_n: mut []u32
    dead: List[helios_ir.NodeId]
    virt_of: List[u32]
    mat_owner: List[helios_ir.NodeId]
    // The end's dead-node removal, stepped like the rounds; made when the apply round is over (it is sized by the
    // graph the round left).
    sweep: DeadNodes
    // Scratch: explicit stacks and stamps of the cone walks (pea_use.mk), per-edge escape sets and values.
    stack: List[helios_ir.NodeId]
    seen: mut []u32
    built: mut []u32
    stamp: u32
    esc: List[u64]
    slot_phi: mut []bool
    edge_mat: List[u32]
    edge_m: List[u32]
    edge_at: helios_ir.NodeId
    edge_slot: int
    edge_to: helios_ir.BlockId
    edge_pred: int
    // Edge 0 of a throwing call's block and of any empty jumps before its TERM test.
    before_term_test: mut []bool
    // Original nodes (terminators included) where inserting an effect would precede either sentinel test.
    protected_anchor: mut []bool
    preds: List[u32]
    chain: List[u32]
    vals: List[helios_ir.NodeId]
    // Per original frame state: 0 not looked at, 1 its chain holds no value that may reference a candidate (so no
    // exit through it names a virtual object), 2 it holds one.
    fs_refs: mut []u8
    // The recipes (pea_frame.mk): per virtual object its recipe node and the epoch it was made in. The epoch moves
    // with every change of the current state and at every block, so a recipe is reused only where it still holds
    // (a u32: 12 section 11's node limit keeps a compile's state changes far below 2^32); the last frame-state
    // rewrite (old, new) and its epoch, so the guards of one frame state share one.
    epoch: u32
    remat: mut []u32
    remat_at: mut []u32
    last_fs: helios_ir.FrameStateId
    last_new: helios_ir.FrameStateId
    last_epoch: u32
    // Per virtual object, the materialized node last boxed and its box.
    boxed_of: mut []u32
    boxed: mut []u32
    consts: List[helios_ir.NodeId]
}

// The working states.
const PeaCur: int = 0
const PeaTmp: int = 1

/// The pass's state for `g` in `a`, with object layouts read from `lay` (the S1 seam). O(nodes + operands).
export PeaStart[L: PeaLayout](a: &Arena, g: &helios_ir.Graph, lay: &L): layout.CompileError!PeaPass from a {
    rpo := try helios_ir.ComputeRpo(g, a)
    var shapes := try PeaShapesNew(a, lay)
    try PeaAddShapes(mut shapes, g, lay)
    try PeaShapesLink(mut shapes, a, lay)
    var p := PeaPass(
        arena: a,
        shapes: shapes,
        rpo: rpo,
        virts: List[PeaVirt].New(a),
        nv: 0,
        ns: 0,
        nb: g.BlockCount(),
        norig: g.NodeCount(),
        cand: try PeaFilled32(a, 0, 0),
        alias: try PeaFilled32(a, 0, 0),
        mayref: try PeaFlags(a, 0),
        repl: try PeaFilled32(a, 0, 0),
        header: try PeaFlags(a, 0),
        forced: try PeaFlags(a, 0),
        have: try PeaFlags(a, 0),
        mid: try PeaFlags(a, 0),
        out: try PeaStateNew(a, 0, 0),
        arrays: 0,
        dirty_out: a.Slice[u64](0) else { fail helios_ir.LimitError() },
        dirty_work: [0; 2],
        loops: false,
        nheaders: 0,
        hidx: try PeaFilled32(a, 0, 0),
        hin: try PeaFilled32(a, 0, 0),
        hst: try PeaFilled32(a, 0, 0),
        work: try PeaStateNew(a, 0, 0),
        phase: PeaPhase.Done,
        cursor: 0,
        round: 0,
        changed: false,
        loop_rounds: PeaLoopRounds,
        phis: List[PeaPhi].New(a),
        phi_at: try PeaFilled32(a, 0, 0),
        phi_n: try PeaFilled32(a, 0, 0),
        dead: List[helios_ir.NodeId].New(a),
        virt_of: List[u32].New(a),
        mat_owner: List[helios_ir.NodeId].New(a),
        sweep: DeadNodes(phase: DcePhase.Roots, cursor: 0, marked: try PeaFlags(a, 0), traced_states: try PeaFlags(a, 0), work: List[helios_ir.NodeId].New(a)),
        stack: List[helios_ir.NodeId].New(a),
        seen: try PeaFilled32(a, 0, 0),
        built: try PeaFilled32(a, 0, 0),
        stamp: 0,
        esc: List[u64].New(a),
        slot_phi: try PeaFlags(a, 0),
        edge_mat: List[u32].New(a),
        edge_m: List[u32].New(a),
        edge_at: helios_ir.NoNode,
        edge_slot: 0,
        edge_to: helios_ir.NoBlock,
        edge_pred: 0,
        before_term_test: try PeaFlags(a, 0),
        protected_anchor: try PeaFlags(a, 0),
        preds: List[u32].New(a),
        chain: List[u32].New(a),
        vals: List[helios_ir.NodeId].New(a),
        fs_refs: try PeaBytes(a, 0),
        epoch: 1,
        remat: try PeaFilled32(a, 0, 0),
        remat_at: try PeaFilled32(a, 0, 0),
        last_fs: helios_ir.NoFrameState,
        last_new: helios_ir.NoFrameState,
        last_epoch: 0,
        boxed_of: try PeaFilled32(a, 0, 0),
        boxed: try PeaFilled32(a, 0, 0),
        consts: List[helios_ir.NodeId].New(a),
    )
    try p.FindCandidates(g)
    if p.nv == 0 {
        // Nothing to analyse: the common case costs one scan of the nodes and allocates nothing node-sized.
        return p
    }
    try p.AllocNodes(a, g)
    try p.FindAliases(a, g)
    try p.FindHeaders(a, g)
    if p.loops {
        try p.FindPhiVirtuals(a, g)
    }
    try p.AllocStates(a)
    p.phase = if p.loops { PeaPhase.Dry } else { PeaPhase.Apply }
    return p
}

/// Runs escape analysis over `g` to completion in steps of `budget` and returns the pass (for `Virtuals`).
export PeaRun[L: PeaLayout](a: &Arena, g: mut helios_ir.Graph, lay: &L, budget: int): layout.CompileError!PeaPass from a {
    var p := try PeaStart(a, &*g, lay)
    _ = try RunStepped(mut p, g, budget)
    return p
}

/// Per node id of the graph after the pass, the virtual object a node materializes (an allocation) or
/// rematerializes (a `RematObject` or `RematArguments`), else `PeaNoVirt`.
export PeaPass.Virtuals(&self): []u32 from self {
    return self.virt_of.Items()
}

/// J24 proof indexed by node id: an emitted allocation names itself; each emitted store names the exact
/// allocation it initializes (cycle links included). Missing entries and `NoNode` carry no proof.
export PeaPass.Materializations(&self): []helios_ir.NodeId from self {
    return self.mat_owner.Items()
}

/// Per virtual object, the block its candidate allocation was in (a new object each time control reaches it).
export PeaPass.Births(&self, a: &Arena): layout.CompileError![]u32 from a {
    var out := a.Slice[u32](self.nv) else { fail helios_ir.LimitError() }
    for i in 0..self.nv {
        out[i] = self.virts[i].birth
    }
    return out[..]
}

// A u32 slice of `n` filled with `v`.
PeaFilled32(a: &Arena, n: int, v: u32): layout.CompileError!mut []u32 from a {
    var s := a.Slice[u32](n) else { fail helios_ir.LimitError() }
    s.Fill(v)
    return s
}

// A bool slice of `n`, all false.
PeaFlags(a: &Arena, n: int): layout.CompileError!mut []bool from a {
    var s := a.Slice[bool](n) else { fail helios_ir.LimitError() }
    s.Fill(false)
    return s
}

// A byte slice of `n`, all 0.
PeaBytes(a: &Arena, n: int): layout.CompileError!mut []u8 from a {
    var s := a.Slice[u8](n) else { fail helios_ir.LimitError() }
    s.Fill(0)
    return s
}

// Adds to `t` every shape a live `AllocObject` or a shape-word store of `g` names.
PeaAddShapes[L: PeaLayout](t: mut PeaShapes, g: &helios_ir.Graph, lay: &L): layout.CompileError!void {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) {
            continue
        }
        if g.Op(n) == helios_ir.Op.AllocObject {
            _ = try PeaShapesAdd(t, lay, g.NodeAt(n).imm & 0xFFFF_FFFF)
        } else if id := PeaShapeStore(g, n, t.shape_off) {
            _ = try PeaShapesAdd(t, lay, id)
        }
    }
}

impl SteppedPass for PeaPass {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        for left > 0 {
            match self.phase {
                .Dry {
                    if self.cursor == self.rpo.order.Len() {
                        try self.EndRound()
                        continue
                    }
                    left -= try self.Visit(g, self.rpo.order[self.cursor], false)
                    self.cursor += 1
                }
                .Apply {
                    if self.cursor == self.rpo.order.Len() {
                        self.phase = PeaPhase.Finish
                        continue
                    }
                    left -= try self.Visit(g, self.rpo.order[self.cursor], true)
                    self.cursor += 1
                }
                .Finish {
                    try self.Finish(g)
                    self.phase = PeaPhase.Sweep
                }
                .Sweep {
                    if try self.sweep.Step(g, left) == StepResult.More {
                        return StepResult.More
                    }
                    self.phase = PeaPhase.Done
                }
                .Done {
                    return StepResult.Done
                }
            }
        }
        return if self.phase == PeaPhase.Done { StepResult.Done } else { StepResult.More }
    }
}

// The end of a dry round (a graph with loops): converged goes to the apply round; after `loop_rounds` rounds every
// loop header is forced; a round that changed something starts another.
PeaPass.EndRound(mut self): layout.CompileError!void {
    self.round += 1
    self.cursor = 0
    if !self.changed {
        self.phase = PeaPhase.Apply
        return
    }
    self.changed = false
    if self.round == self.loop_rounds {
        for b in 0..self.nb {
            if self.header[b] {
                self.forced[b] = true
            }
        }
    }
    // Statuses only fall and forcing empties every header, so the rounds end long before this bound; a pass that
    // does not is a bug, reported as a failed compile rather than a hang.
    if self.round > self.loop_rounds + 2 * PeaMaxVirtual + 2 {
        fail layout.CompileError.Internal()
    }
}

// Walks block `b` (dry, or applying the converged decisions) and returns the units used: its nodes plus one.
PeaPass.Visit(mut self, g: mut helios_ir.Graph, b: helios_ir.BlockId, apply: bool): layout.CompileError!int {
    // A recipe made in another block is not reused here (its operands need not dominate this block).
    self.epoch +%= 1
    try self.Enter(g, b, apply)
    var units := 1
    var n := g.First(b)
    for n != helios_ir.NoNode {
        next := g.Next(n)
        if int(n) < self.norig {
            try self.Transfer(g, b, n, apply)
            units += 1
        }
        n = next
    }
    try self.UseAll(g, g.Terminator(b), apply)
    if self.Save(b) {
        self.changed = true
    }
    if apply {
        try self.CloseBackEdges(g, b)
    }
    return units
}
