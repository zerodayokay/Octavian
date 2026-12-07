// Escape analysis's materialization and frame states (see pea.mk; 12 6.7, 5.9; 11 CT4.1, CT4.3; 02 BR4).
//
// Materializing a virtual object makes every virtual object its fields reach real too (the closure). Objects are
// allocated children first, each followed at once by its initializing stores: no safepoint lies between an
// allocation and its own stores, so they carry `StoreInit` and skip the barrier (BR4, AL1). A field that refers to
// an object of the same closure not allocated yet (a cycle) is linked after every allocation, with `StoreBarrier`.
//
// An exit's frame state that names a virtual object names a detached `RematObject` (shape and one operand per field,
// nested for a virtual field value) or `RematArguments` instead; the allocator turns it into a `Remat` recipe and
// the exit shim allocates all of an exit's objects first and links them after (CT4.3, L5-18). What a recipe cannot
// express is materialized before the node instead: an array, an object with a field not written yet, a cycle of
// virtual objects, and anything a call that may run script captures (6.7).

import helios_ir
import layout
import std.math

// The virtual objects of work state `w` in `bits` and every virtual object their fields reach: a worklist, each
// member's fields walked once.
PeaPass.Closure(mut self, g: &helios_ir.Graph, w: int, bits: u64): layout.CompileError!u64 {
    var all := bits & self.VirtualSet(w)
    var todo := all
    for todo != 0 {
        v := math.TrailingZeros64(todo)
        todo &= todo - 1
        more := try self.Refs(g, w, v) & ~all
        all |= more
        todo |= more
    }
    return all
}

// The virtual objects of work state `w`.
PeaPass.VirtualSet(&self, w: int): u64 {
    var bits: u64 = 0
    for v in 0..self.nv {
        if self.Status(w, v) == PeaVirtual {
            bits |= PeaBit(v)
        }
    }
    return bits
}

// The virtual objects the written field slots of `v` in work state `w` reach directly.
PeaPass.Refs(mut self, g: &helios_ir.Graph, w: int, v: int): layout.CompileError!u64 {
    vt := self.virts[v]
    var bits: u64 = 0
    for k in 0..int(vt.cap) {
        d := self.SlotOf(w, v, k)
        if d != helios_ir.NoNode {
            bits |= try self.Collect(g, d, w)
        }
    }
    return bits
}

// Materializes `bits` and their closure in work state `w` just before `at`: in a dry round only the statuses change.
PeaPass.Materialize(mut self, g: mut helios_ir.Graph, w: int, bits: u64, before: helios_ir.NodeId, apply: bool): layout.CompileError!void {
    if bits == 0 {
        return
    }
    all := try self.Closure(&*g, w, bits)
    if !apply {
        for v in 0..self.nv {
            if (all & PeaBit(v)) != 0 {
                self.SetStatus(w, v, PeaMat)
                self.SetInfo(w, v, 0)
            }
        }
        return
    }
    if all == 0 {
        return
    }
    at := try self.EffectAnchor(g, before)
    // An allocation before a node in the block's middle is a safepoint that may now lie between an earlier
    // allocation and its initializing store: `Finish` checks the block's initializing stores again (BR4).
    if at != g.Terminator(g.NodeAt(at).block) {
        self.mid[int(g.NodeAt(at).block)] = true
    }
    // Each member's references to the other members, once: allocating a member changes no member's slots, and the
    // members left stay virtual, so the sets stay exact for every pick.
    var refs: [64]u64 = [0; 64]
    var rest := all
    for rest != 0 {
        v := math.TrailingZeros64(rest)
        rest &= rest - 1
        refs[v] = (try self.Refs(&*g, w, v)) & all & ~PeaBit(v)
    }
    var left := all
    links := self.edge_mat.Len()
    for left != 0 {
        v := self.NextToAllocate(refs[..], left)
        if v < 0 {
            // A cycle of arguments objects alone cannot be (see NextToAllocate): a bug of this pass, reported as a
            // failed compile.
            fail layout.CompileError.Internal()
        }
        try self.Emit(g, w, v, left, at)
        left &= ~PeaBit(v)
    }
    // Cycle links, after every allocation of this materialization: a safepoint lies between, so they take the
    // barrier (BR4).
    var i := links
    for i < self.edge_mat.Len() {
        v := int(self.edge_mat[i])
        k := int(self.edge_mat[i + 1])
        shape := self.edge_mat[i + 2]
        m := self.Info(w, v)
        val := try self.Rebuild(g, self.SlotOf(w, v, k), w, at)
        elems := if self.virts[v].kind == PeaKind.Array { try self.ElementsOf(g, m, at) } else { helios_ir.NoNode }
        try self.EmitStore(g, v, m, elems, shape, k, val, helios_ir.StoreBarrier, at)
        i += 3
    }
    self.edge_mat.Truncate(links)
}

// The member of `left` to allocate next: the first whose fields reach no other member of `left` (`refs`, per
// member); in a cycle, the first that is no `arguments` object, whose fields are its allocation's operands and so
// cannot be linked after it. A cycle always holds another kind: an arguments object's operands exist before it.
// -1 when every member left is an arguments object in a cycle, which cannot be.
PeaPass.NextToAllocate(&self, refs: []u64, left: u64): int {
    var fallback := -1
    var rest := left
    for rest != 0 {
        v := math.TrailingZeros64(rest)
        rest &= rest - 1
        if (refs[v] & left) == 0 {
            return v
        }
        if fallback < 0 && self.virts[v].kind != PeaKind.Arguments {
            fallback = v
        }
    }
    return fallback
}

// Allocates `v` before `at`, then stores each written slot whose value reaches no object of `left` (not allocated
// yet, `v` included); the others are queued as cycle links (triples of object, slot and shape in `edge_mat`).
PeaPass.Emit(mut self, g: mut helios_ir.Graph, w: int, v: int, left: u64, at: helios_ir.NodeId): layout.CompileError!void {
    vt := self.virts[v]
    shape := self.Info(w, v)
    // The slot values first: rebuilding them may load an elements store, which is no safepoint.
    var vals: [16]helios_ir.NodeId = [helios_ir.NoNode; 16]
    for k in 0..int(vt.cap) {
        d := self.SlotOf(w, v, k)
        if d == helios_ir.NoNode {
            continue
        }
        if (try self.Collect(&*g, d, w) & left) != 0 {
            self.edge_mat.Push(Trunc[u32](v)) else { fail helios_ir.LimitError() }
            self.edge_mat.Push(Trunc[u32](k)) else { fail helios_ir.LimitError() }
            self.edge_mat.Push(shape) else { fail helios_ir.LimitError() }
            continue
        }
        vals[k] = try self.Rebuild(g, d, w, at)
    }
    m := try self.Allocate(g, w, v, vals[..int(vt.cap)], at)
    self.SetStatus(w, v, PeaMat)
    self.SetInfo(w, v, m)
    try self.Mark(m, v)
    try self.MarkMaterialization(m, m)
    if vt.kind == PeaKind.Arguments {
        return
    }
    // An array's element stores share one load of its elements store.
    var elems := helios_ir.NoNode
    for k in 0..int(vt.cap) {
        if vals[k] == helios_ir.NoNode {
            continue
        }
        if vt.kind == PeaKind.Array && elems == helios_ir.NoNode {
            elems = try self.ElementsOf(g, m, at)
        }
        try self.EmitStore(g, v, m, elems, shape, k, vals[k], helios_ir.StoreInit, at)
    }
}

// The allocation of `v` before `at`: its current shape, its constant length, or its arguments.
PeaPass.Allocate(mut self, g: mut helios_ir.Graph, w: int, v: int, vals: []helios_ir.NodeId, at: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    vt := self.virts[v]
    return match vt.kind {
        .Object {
            m := try g.InsertBefore(at, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, helios_ir.NoInputs)
            try g.SetImm(m, (vt.imm & 0xFF_0000_0000) | self.shapes.Id(self.Info(w, v)))
            m
        }
        .Array {
            len := try self.ConstIndex(g, int(vt.cap))
            m := try g.InsertBefore(at, helios_ir.Op.AllocArray, helios_ir.Rep.Index32, [len][..])
            try g.SetImm(m, vt.imm)
            m
        }
        .Arguments {
            for x in vals {
                if x == helios_ir.NoNode {
                    // Its slots are its operands, written at its birth, and `NextToAllocate` never picks it while one
                    // names a member not allocated yet: a bug of this pass, reported as a failed compile.
                    fail layout.CompileError.Internal()
                }
            }
            try g.InsertBefore(at, helios_ir.Op.AllocArguments, helios_ir.Rep.Index32, vals)
        }
    }
}

// Stores `val` to slot `k` of `v`, materialized as `m` (an object of shape index `shape`; an array whose elements
// store `elems` loads), before `at` with store flags `flags`: a field store of an object, or an element store of an
// array.
PeaPass.EmitStore(mut self, g: mut helios_ir.Graph, v: int, m: helios_ir.NodeId, elems: helios_ir.NodeId, shape: u32, k: int, val: helios_ir.NodeId, flags: u8, at: helios_ir.NodeId): layout.CompileError!void {
    vt := self.virts[v]
    if vt.kind == PeaKind.Object {
        s := try g.InsertBefore(at, helios_ir.Op.StoreField, helios_ir.Rep.None, [m, val][..])
        try g.SetImm(s, self.shapes.Offset(shape, k))
        try g.SetLocs(s, self.shapes.Locs(shape, k))
        try g.SetFlags(s, flags)
        try self.MarkMaterialization(s, m)
        return
    }
    idx := try self.ConstIndex(g, k)
    s := try g.InsertBefore(at, helios_ir.Op.StoreElement, helios_ir.Rep.None, [elems, idx, val][..])
    try g.SetImm(s, vt.imm)
    try g.SetLocs(s, helios_ir.LocSet.Elements(Trunc[u8](vt.imm)))
    try g.SetFlags(s, flags)
    try self.MarkMaterialization(s, m)
}

// The J24 mark belongs to this emitted node and the exact allocation it initializes, not to StoreInit.
PeaPass.MarkMaterialization(mut self, n: helios_ir.NodeId, owner: helios_ir.NodeId): layout.CompileError!void {
    for self.mat_owner.Len() <= int(n) {
        self.mat_owner.Push(helios_ir.NoNode) else { fail helios_ir.LimitError() }
    }
    self.mat_owner[int(n)] = owner
}

// BR4 again, after the apply round, in each block where a materialization sits before a node (`mid`): there an
// allocation may now lie between an earlier allocation and its initializing store, so a `StoreInit` store that is
// not into the block's last allocation since its last safepoint loses the flag, and takes the barrier when it
// stores a reference. O(nodes of those blocks).
PeaPass.RecheckInitStores(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    for bi in 0..self.nb {
        if !self.mid[bi] {
            continue
        }
        var fresh := helios_ir.NoNode
        var n := g.First(Trunc[u32](bi))
        for n != helios_ir.NoNode {
            nd := *g.NodeAt(n)
            if g.IsSafepoint(n) || nd.op == helios_ir.Op.Poll {
                fresh = if nd.effect == helios_ir.Effect.Alloc { n } else { helios_ir.NoNode }
            } else if PeaIsInitStore(&nd) && (fresh == helios_ir.NoNode || fresh != self.InitTarget(&*g, n)) {
                val := g.Input(n, g.InputCount(n) - 1)
                barrier := if val != helios_ir.NoNode && g.RepOf(val).IsReference() { helios_ir.StoreBarrier } else { 0 }
                try g.SetFlags(n, (nd.flags & ~helios_ir.StoreInit) | barrier)
            }
            n = g.Next(n)
        }
    }
}

// True when `nd` is a store with `StoreInit` (the flags byte of a call holds call flags, whose bit 1 is another).
PeaIsInitStore(nd: &helios_ir.Node): bool {
    return (nd.op == helios_ir.Op.StoreField || nd.op == helios_ir.Op.StoreElement) && (nd.flags & helios_ir.StoreInit) != 0
}

// The allocation initializing store `n` stores into: a field store's object, or the array whose elements-store
// field an element store's elements operand loads; else `NoNode`, which is no allocation.
PeaPass.InitTarget(&self, g: &helios_ir.Graph, n: helios_ir.NodeId): helios_ir.NodeId {
    o := g.Input(n, 0)
    if g.Op(n) == helios_ir.Op.StoreField {
        return o
    }
    if g.Op(n) != helios_ir.Op.StoreElement || o == helios_ir.NoNode || g.Op(o) != helios_ir.Op.LoadField || g.NodeAt(o).imm != self.shapes.elements_off {
        return helios_ir.NoNode
    }
    return g.Input(o, 0)
}
