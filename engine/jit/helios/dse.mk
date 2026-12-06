// Why: Eliminates redundant stores to newly allocated objects within a basic block before the object escapes or the field is loaded.
// What: `DseWindow`, `DsePass` (`SteppedPass`), `DseStart`, and `DseRun`.
// How: Scans each block forward tracking open `AllocObject`/`AllocArray` pending writes up to `DseWindow`; drops overwritten non-initializing stores (keeping initializing stores followed by a safepoint to satisfy write-barrier invariants) and clears pending tracking on field load or escape (including `Remat` frame-state recipes).

// Dead-store removal: a store into an object this
// code allocated goes when the same field is stored again before anything can see it, that is before the object
// escapes (any use other than as the object of a field load or store, its frame-state capture included) and before
// a load of that field. Escape analysis already removes every store into an object it scalar-replaced; this pass
// takes the allocations it could not (an unmodelled shape, a context cell) and the ones it materialized.

// BR4: an initializing store skips its barrier because no safepoint lies between the allocation and it; removing it
// would leave the field unwritten at a later safepoint, so an initializing store a safepoint follows is kept. No call
// or `Atomics` node can reach an object that has not escaped, so neither ends a window (04 14.7's rule concerns
// typed-array memory, which this pass never touches).

// One block at a time, forward, and only for allocations made in that block, from the allocation to the object's
// first escape: an object made or escaped elsewhere may be reached by a call, an exit or another reference. An
// exit's frame state names an object directly or through the `Remat` recipes escape analysis left (a field of a
// scalar-replaced object that holds it), and either is an escape: the exit rebuilds what the recipe says.
// O(nodes x pending stores), the pending list bounded by `DseWindow` (a target); a node's frame state is walked only
// while an allocation is open.
// Stepped (12 8.3): one unit of budget is one node; a step ends between blocks.

import helios_ir
import layout

/// The most stores one block's window keeps pending (a target): an older one is kept when it overflows.
export const DseWindow: int = 32

// A store whose field nothing has read since: the allocation, the byte offset, the store node.
struct PeaDsePending {
    obj: helios_ir.NodeId
    off: u64
    store: helios_ir.NodeId
}

// A pending `StoreGlobal(slot)` with no intervening read of `slot`, check, call, or safepoint.
struct PeaDseGlobal {
    slot: u64
    store: helios_ir.NodeId
}

/// Dead-store removal in stepped form. Make it with `DseStart`.
export view struct DsePass {
    rpo: helios_ir.Rpo
    // Per original node: the allocation it is (or a `BoxIndex`, `UnboxIndex`, `Copy` or `Refine` identity chain of), else `NoNode`.
    refs: mut []u32
    // Per allocation: a pure use other than that chain (and `TaggedEq`) reads it, so its uses have no place.
    excluded: mut []bool
    norig: int
    cursor: int
    pending: List[PeaDsePending]
    pending_globals: List[PeaDseGlobal]
    // Per allocation, the stamp of the block walked while it is open (allocated there, not escaped yet), and how
    // many are open.
    opened: mut []u32
    stamp: u32
    nopen: int
    // The recipe walk's stack and per-node visit stamps (a recipe DAG is walked once per node).
    stack: List[helios_ir.NodeId]
    seen: mut []u32
    walk: u32
}

/// The pass's state for `g` in `a`. O(nodes + operands).
export DseStart(a: &Arena, g: &helios_ir.Graph): layout.CompileError!DsePass from a {
    nn := g.NodeCount()
    var p := DsePass(
        rpo: try helios_ir.ComputeRpo(g, a),
        refs: try PeaFilled32(a, nn, helios_ir.NoNode),
        excluded: try PeaFlags(a, nn),
        norig: nn,
        cursor: 0,
        pending: List[PeaDsePending].New(a),
        pending_globals: List[PeaDseGlobal].New(a),
        opened: try PeaFilled32(a, nn, 0),
        stamp: 0,
        nopen: 0,
        stack: List[helios_ir.NodeId].New(a),
        seen: try PeaFilled32(a, nn, 0),
        walk: 0,
    )
    try p.FindRefs(a, g)
    return p
}

/// Runs dead-store removal over `g` to completion in steps of `budget`.
export DseRun(a: &Arena, g: mut helios_ir.Graph, budget: int): layout.CompileError!void {
    var p := try DseStart(a, &*g)
    _ = try RunStepped(mut p, g, budget)
}

// True for the allocation ops.
PeaDseIsAlloc(op: helios_ir.Op): bool {
    return op == helios_ir.Op.AllocObject || op == helios_ir.Op.AllocArray || op == helios_ir.Op.AllocCell || op == helios_ir.Op.AllocArguments
}

// The allocations of `g` and their alias chains, by a worklist over the use index; an allocation another pure node
// or a phi reads is excluded.
DsePass.FindRefs(mut self, a: &Arena, g: &helios_ir.Graph): layout.CompileError!void {
    uses := try helios_ir.BuildUseIndex(g, a)
    var work := List[helios_ir.NodeId].New(a)
    for i in 0..self.norig {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && !g.IsFloating(n) && PeaDseIsAlloc(g.Op(n)) {
            self.refs[i] = n
            work.Push(n) else { fail helios_ir.LimitError() }
        }
    }
    for work.Len() > 0 {
        x := work.Pop() else { break }
        obj := self.refs[int(x)]
        for u in uses.Users(x) {
            if !helios_ir.IsLiveNode(g, u) || self.refs[int(u)] != helios_ir.NoNode {
                continue
            }
            op := g.Op(u)
            if op == helios_ir.Op.BoxIndex || op == helios_ir.Op.UnboxIndex || op == helios_ir.Op.Copy || (op == helios_ir.Op.Refine && g.Input(u, 0) == x) {
                self.refs[int(u)] = obj
                work.Push(u) else { fail helios_ir.LimitError() }
            } else if op == helios_ir.Op.Phi || (PeaMovable(op) && op != helios_ir.Op.TaggedEq) {
                self.excluded[int(obj)] = true
            }
        }
    }
}

impl SteppedPass for DsePass {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        for left > 0 {
            if self.cursor == self.rpo.order.Len() {
                return StepResult.Done
            }
            left -= try self.Block(g, self.rpo.order[self.cursor])
            self.cursor += 1
        }
        return if self.cursor == self.rpo.order.Len() { StepResult.Done } else { StepResult.More }
    }
}

// The allocation `d` refers to, when this pass tracks it, else `NoNode`.
DsePass.Ref(&self, d: helios_ir.NodeId): helios_ir.NodeId {
    if d == helios_ir.NoNode || int(d) >= self.norig {
        return helios_ir.NoNode
    }
    return self.refs[int(d)]
}

// Walks block `b` and returns the units used: its nodes plus one.
DsePass.Block(mut self, g: mut helios_ir.Graph, b: helios_ir.BlockId): layout.CompileError!int {
    self.pending.Clear()
    self.pending_globals.Clear()
    // A new stamp closes every window of the block before.
    self.stamp += 1
    self.nopen = 0
    var units := 1
    var n := g.First(b)
    for n != helios_ir.NoNode {
        next := g.Next(n)
        try self.Node(g, n)
        units += 1
        n = next
    }
    try self.Uses(&*g, g.Terminator(b), 0)
    return units
}

// Node `n`'s effect on the window.
DsePass.Node(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!void {
    nd := *g.NodeAt(n)
    op := nd.op
    if g.IsSafepoint(n) || op == helios_ir.Op.Poll {
        self.DropInit(&*g)
        self.pending_globals.Clear()
    }
    if int(n) < self.norig && self.refs[int(n)] == n && !self.excluded[int(n)] {
        self.opened[int(n)] = self.stamp
        self.nopen += 1
    }
    if op == helios_ir.Op.StoreGlobal {
        try self.Uses(&*g, n, 0)
        if nd.imm != OsrDepCell {
            try self.OverwriteGlobal(g, nd.imm, n)
        }
        return
    }
    if op == helios_ir.Op.LoadGlobal {
        var i := 0
        for i < self.pending_globals.Len() {
            if self.pending_globals[i].slot == nd.imm {
                self.UnpendGlobal(i)
            } else {
                i += 1
            }
        }
        return
    }
    if nd.effect == helios_ir.Effect.Check || nd.effect == helios_ir.Effect.Call || nd.effect == helios_ir.Effect.Alloc ||
        op == helios_ir.Op.LoadRaw || op == helios_ir.Op.Atomic ||
        (nd.effect == helios_ir.Effect.Read && nd.locs.MayAlias(helios_ir.LocSet.Globals())) {
        self.pending_globals.Clear()
    }
    if op == helios_ir.Op.StoreField {
        if (g.NodeAt(n).flags & helios_ir.StoreSharedStruct) != 0 {
            try self.Uses(&*g, n, 0)
            return
        }
        obj := self.Ref(g.Input(n, 0))
        try self.Uses(&*g, n, 1)
        if obj != helios_ir.NoNode && self.Open(obj) {
            try self.Overwrite(g, obj, g.NodeAt(n).imm, n)
        }
        return
    }
    if op == helios_ir.Op.LoadField {
        obj := self.Ref(g.Input(n, 0))
        off := g.NodeAt(n).imm
        var i := 0
        for i < self.pending.Len() {
            if self.pending[i].obj == obj && self.pending[i].off == off {
                self.Unpend(i)
            } else {
                i += 1
            }
        }
        return
    }
    // Refine carries an edge fact but observes neither of its operands' memory.
    if op != helios_ir.Op.Refine {
        try self.Uses(&*g, n, 0)
    }
}

// Store `n` to field `off` of `obj`: a pending store of the same field goes, and `n` is pending.
DsePass.Overwrite(mut self, g: mut helios_ir.Graph, obj: helios_ir.NodeId, off: u64, n: helios_ir.NodeId): layout.CompileError!void {
    for i in 0..self.pending.Len() {
        if self.pending[i].obj == obj && self.pending[i].off == off {
            old := self.pending[i].store
            init := (g.NodeAt(old).flags & helios_ir.StoreInit) != 0
            // An alias may open the same DSE window, but only a direct store can inherit the BR4 proof.
            // Different representations need not overwrite the same bytes.
            if (!init || g.Input(n, 0) == obj) && g.RepOf(g.Input(old, 1)) == g.RepOf(g.Input(n, 1)) {
                if init {
                    try g.SetFlags(n, helios_ir.StoreInit)
                }
                try g.Remove(old)
            }
            self.pending[i] = PeaDsePending(obj: obj, off: off, store: n)
            return
        }
    }
    if self.pending.Len() == DseWindow {
        self.Unpend(0)
    }
    self.pending.Push(PeaDsePending(obj: obj, off: off, store: n)) else { fail helios_ir.LimitError() }
}

// Every allocation operand `from` on of `n`, or its frame state, names (directly or through a recipe) escapes: its
// pending stores are kept and its window closes for the rest of the block.
DsePass.Uses(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId, from: int): layout.CompileError!void {
    if n == helios_ir.NoNode || self.nopen == 0 {
        return
    }
    for k in from..g.InputCount(n) {
        self.Escape(self.Ref(g.Input(n, k)))
    }
    var fs := g.NodeAt(n).frame_state
    for fs != helios_ir.NoFrameState {
        fst := *g.FrameStateAt(fs)
        for k in 0..int(fst.nvalues) {
            d := g.FrameStateValue(fs, k)
            if PeaDseIsRecipe(g, d) {
                try self.EscapeRecipe(g, d)
            } else {
                self.Escape(self.Ref(d))
            }
        }
        fs = fst.parent
    }
}

// True when `d` is a `Remat` recipe node.
PeaDseIsRecipe(g: &helios_ir.Graph, d: helios_ir.NodeId): bool {
    return d != helios_ir.NoNode && (g.Op(d) == helios_ir.Op.RematObject || g.Op(d) == helios_ir.Op.RematArguments)
}

// Every allocation recipe `r`'s operands name, through nested recipes (each recipe once), escapes.
DsePass.EscapeRecipe(mut self, g: &helios_ir.Graph, r: helios_ir.NodeId): layout.CompileError!void {
    self.walk += 1
    self.stack.Clear()
    self.stack.Push(r) else { fail helios_ir.LimitError() }
    for self.stack.Len() > 0 {
        x := self.stack.Pop() else { break }
        if int(x) < self.norig {
            if self.seen[int(x)] == self.walk {
                continue
            }
            self.seen[int(x)] = self.walk
        }
        for k in 0..g.InputCount(x) {
            o := g.Input(x, k)
            if PeaDseIsRecipe(g, o) {
                self.stack.Push(o) else { fail helios_ir.LimitError() }
            } else {
                self.Escape(self.Ref(o))
            }
        }
    }
}

// Allocation `obj` escapes.
DsePass.Escape(mut self, obj: helios_ir.NodeId) {
    if obj == helios_ir.NoNode || !self.Open(obj) {
        return
    }
    self.opened[int(obj)] = 0
    self.nopen -= 1
    var i := 0
    for i < self.pending.Len() {
        if self.pending[i].obj == obj {
            self.Unpend(i)
        } else {
            i += 1
        }
    }
}

// Drops pending entry `i` (order does not matter).
DsePass.Unpend(mut self, i: int) {
    last := self.pending.Len() - 1
    self.pending[i] = self.pending[last]
    _ = self.pending.Pop()
}

// Drops pending global entry `i` (order does not matter).
DsePass.UnpendGlobal(mut self, i: int) {
    last := self.pending_globals.Len() - 1
    self.pending_globals[i] = self.pending_globals[last]
    _ = self.pending_globals.Pop()
}

// Store `n` to global `slot`: removes any pending dead store to the same `slot`, then records `n`.
DsePass.OverwriteGlobal(mut self, g: mut helios_ir.Graph, slot: u64, n: helios_ir.NodeId): layout.CompileError!void {
    for i in 0..self.pending_globals.Len() {
        if self.pending_globals[i].slot == slot {
            try g.Remove(self.pending_globals[i].store)
            self.pending_globals[i] = PeaDseGlobal(slot: slot, store: n)
            return
        }
    }
    if self.pending_globals.Len() == DseWindow {
        self.UnpendGlobal(0)
    }
    self.pending_globals.Push(PeaDseGlobal(slot: slot, store: n)) else { fail helios_ir.LimitError() }
}

// True when allocation `obj` was made in this block and has not escaped since. O(1).
DsePass.Open(&self, obj: helios_ir.NodeId): bool {
    return self.opened[int(obj)] == self.stamp
}

// A safepoint: an initializing store pending stays, so it leaves the window.
DsePass.DropInit(mut self, g: &helios_ir.Graph) {
    var i := 0
    for i < self.pending.Len() {
        if (g.NodeAt(self.pending[i].store).flags & helios_ir.StoreInit) != 0 {
            self.Unpend(i)
        } else {
            i += 1
        }
    }
}
