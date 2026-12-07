// Escape analysis's uses (see pea.mk): what a use of a value needs given a state, and the rewritten value. A use
// reads a value through forwarding and the loads the pass replaced (`Res`). A value that is a candidate's alias
// stands for its virtual object; a pure node whose operands reach one is rebuilt at each use, because pure nodes are
// detached (6.2) and so have no single place: an alias in a `TaggedEq` folds while its object is virtual (no other
// value can be an object that has not escaped), and an alias anywhere else is an escape. `Collect` finds a use's
// escapes, `Materialize` (pea_mat.mk) makes them real, and `Rebuild` then gives the value with every alias replaced by
// its materialized node.

import helios_ir
import layout
import oct_heap.word

// Restrict cone rebuilding even before is reflected in the op table.
PeaMovable(op: helios_ir.Op): bool {
    return op != helios_ir.Op.Refine && helios_ir.Info(op).pure
}

// The bit of virtual object `v` in an escape set.
PeaBit(v: int): u64 {
    return u64(1) << v
}

// The node `d` stands for now: `d`'s forwarding, then the value of a load the pass replaced (a marker in a dry round
// when that value is a merge's future phi).
PeaPass.Res(&self, g: &helios_ir.Graph, d: helios_ir.NodeId): helios_ir.NodeId {
    // A dry round's merged slot holds a marker, which is no node of the graph.
    if PeaIsMarker(d) {
        return d
    }
    var r := g.Resolve(d)
    for r != helios_ir.NoNode && int(r) < self.norig && self.repl[int(r)] != helios_ir.NoNode {
        next := self.repl[int(r)]
        if PeaIsMarker(next) {
            return next
        }
        r = g.Resolve(next)
    }
    return r
}

// The representation of slot value `x` (written, so not `NoNode`): a marker's, else its node's.
PeaPass.SlotRep(&self, g: &helios_ir.Graph, x: helios_ir.NodeId): helios_ir.Rep {
    r := self.Res(g, x)
    if PeaIsMarker(r) {
        return Cast[helios_ir.Rep](Trunc[u8](r & 0xFF))
    }
    return g.RepOf(r)
}

// True when `r` is an original node that may hold a candidate's reference.
PeaPass.Tracked(&self, r: helios_ir.NodeId): bool {
    return r != helios_ir.NoNode && int(r) < self.norig && self.mayref[int(r)]
}

// The alias `r` is, or `PeaNoAlias`.
PeaPass.AliasOf(&self, r: helios_ir.NodeId): u32 {
    if r == helios_ir.NoNode || int(r) >= self.norig {
        return PeaNoAlias
    }
    return self.alias[int(r)]
}

// The virtual objects of work state `w` that a use of `d` lets escape: `d` itself when it is an alias of one, else the aliases
// in escaping positions of its pure cone. A boxed alias compared by `TaggedEq` does not escape: the compare folds.
PeaPass.Collect(mut self, g: &helios_ir.Graph, d: helios_ir.NodeId, w: int): layout.CompileError!u64 {
    r := self.Res(g, d)
    if !self.Tracked(r) {
        return 0
    }
    al := self.alias[int(r)]
    if al != PeaNoAlias {
        v := int(al >> 2)
        return if self.Status(w, v) == PeaVirtual { PeaBit(v) } else { 0 }
    }
    if !PeaMovable(g.Op(r)) {
        return 0
    }
    self.NextStamp()
    var bits: u64 = 0
    base := self.stack.Len()
    self.stack.Push(r) else { fail helios_ir.LimitError() }
    self.seen[int(r)] = self.stamp
    for self.stack.Len() > base {
        x := self.stack.Pop() else { break }
        eq := g.Op(x) == helios_ir.Op.TaggedEq
        for k in 0..g.InputCount(x) {
            o := self.Res(g, g.Input(x, k))
            if !self.Tracked(o) {
                continue
            }
            oa := self.alias[int(o)]
            if oa != PeaNoAlias {
                v := int(oa >> 2)
                if self.Status(w, v) == PeaVirtual {
                    can_fold := eq && (oa & 3) == PeaBoxed && (!self.virts[v].is_phi || self.Fold(g, x, w).IsSome())
                    if !can_fold {
                        bits |= PeaBit(v)
                    }
                }
                continue
            }
            if PeaMovable(g.Op(o)) && self.seen[int(o)] != self.stamp {
                self.seen[int(o)] = self.stamp
                self.stack.Push(o) else { fail helios_ir.LimitError() }
            }
        }
    }
    return bits
}

// The value a use of `d` reads in work state `w` once its escapes are materialized: an alias becomes its materialized node (or
// that node boxed, or its elements store, loaded before `at`); a pure cone that reaches an alias is copied with each
// alias replaced and each foldable `TaggedEq` a constant. Apply rounds only.
PeaPass.Rebuild(mut self, g: mut helios_ir.Graph, d: helios_ir.NodeId, w: int, at: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    r := self.Res(&*g, d)
    if !self.Tracked(r) {
        return r
    }
    al := self.alias[int(r)]
    if al != PeaNoAlias {
        return try self.Real(g, al, w, at)
    }
    if !PeaMovable(g.Op(r)) {
        return r
    }
    // Post-order over the cone: `seen` is gen when a node's operands are pushed, gen + 1 when it is built.
    self.NextStamp()
    base := self.stack.Len()
    self.stack.Push(r) else { fail helios_ir.LimitError() }
    for self.stack.Len() > base {
        x := self.stack[self.stack.Len() - 1]
        if self.seen[int(x)] == self.stamp + 1 {
            _ = self.stack.Pop()
            continue
        }
        if self.seen[int(x)] == self.stamp {
            _ = self.stack.Pop()
            self.built[int(x)] = try self.Copy(g, x, w, at)
            self.seen[int(x)] = self.stamp + 1
            continue
        }
        self.seen[int(x)] = self.stamp
        for k in 0..g.InputCount(x) {
            o := self.Res(&*g, g.Input(x, k))
            if self.Tracked(o) && self.alias[int(o)] == PeaNoAlias && PeaMovable(g.Op(o)) && self.seen[int(o)] != self.stamp && self.seen[int(o)] != self.stamp + 1 {
                self.stack.Push(o) else { fail helios_ir.LimitError() }
            }
        }
    }
    return self.built[int(r)]
}

// Pure node `x` of a cone being rebuilt, its operands built: a folded compare, a copy with new operands, or itself.
PeaPass.Copy(mut self, g: mut helios_ir.Graph, x: helios_ir.NodeId, w: int, at: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    op := g.Op(x)
    if op == helios_ir.Op.TaggedEq {
        if fold := self.Fold(&*g, x, w) {
            return try self.ConstBit(g, fold)
        }
    }
    var ins: [3]helios_ir.NodeId = [helios_ir.NoNode; 3]
    n := g.InputCount(x)
    if n > 3 {
        // A wide pure op reaching a candidate is outside this pass, e.g. when vectorization runs first.
        fail helios_ir.UnsupportedError()
    }
    var changed := false
    for k in 0..n {
        d := g.Input(x, k)
        o := self.Res(&*g, d)
        var y := o
        if self.Tracked(o) {
            al := self.alias[int(o)]
            if al != PeaNoAlias {
                y = try self.Real(g, al, w, at)
            } else if PeaMovable(g.Op(o)) {
                y = self.built[int(o)]
            }
        }
        ins[k] = y
        if y != d {
            changed = true
        }
    }
    if !changed {
        return x
    }
    nd := g.NodeAt(x)
    imm := nd.imm
    rep := nd.rep
    c := try g.AddImm(helios_ir.NoBlock, op, rep, imm, ins[..n])
    return c
}

// True when `r` is statically guaranteed NOT to be a JS Object (primitive constant or primitive box).
PeaIsNonObject(g: &helios_ir.Graph, r: helios_ir.NodeId): bool {
    if r == helios_ir.NoNode || PeaIsMarker(r) || int(r) >= g.NodeCount() {
        return false
    }
    return match g.Op(r) {
        .ConstTagged { !word.IsObject(g.NodeAt(r).imm) }
        .BoxInt32 | .BoxUint32 | .BoxFloat64 | .BoxBit { true }
        _ { false }
    }
}

// The value of `TaggedEq` node `x` when one side is a boxed alias of an object still virtual in work state `w`: 1 when both
// sides are the same object, else 0 (no other value can be an object that has not escaped). For a loop-carried
// phi-virtual, only self-comparison and comparison against a provably non-object value fold; comparing against another
// object returns `none` so `Collect` conservatively materializes it.
PeaPass.Fold(&self, g: &helios_ir.Graph, x: helios_ir.NodeId, w: int): ?u64 {
    ra := self.Res(g, g.Input(x, 0))
    rb := self.Res(g, g.Input(x, 1))
    a := self.AliasOf(ra)
    b := self.AliasOf(rb)
    av := a != PeaNoAlias && (a & 3) == PeaBoxed && self.Status(w, int(a >> 2)) == PeaVirtual
    bv := b != PeaNoAlias && (b & 3) == PeaBoxed && self.Status(w, int(b >> 2)) == PeaVirtual
    if !av && !bv {
        return none
    }
    if a == b {
        return some(1)
    }
    if av && self.virts[int(a >> 2)].is_phi && !PeaIsNonObject(g, rb) {
        return none
    }
    if bv && self.virts[int(b >> 2)].is_phi && !PeaIsNonObject(g, ra) {
        return none
    }
    return some(0)
}

// The real value of alias `al` in work state `w`, where its object is materialized: the node, the node boxed (a detached
// `BoxIndex`), or the node's elements store (a load placed before `at`).
PeaPass.Real(mut self, g: mut helios_ir.Graph, al: u32, w: int, at: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    v := int(al >> 2)
    if self.Status(w, v) != PeaMat {
        // A use whose escapes were not materialized first: a bug of this pass, reported as a failed compile.
        fail layout.CompileError.Internal()
    }
    m := self.Info(w, v)
    kind := al & 3
    if kind == PeaRaw {
        return m
    }
    if kind == PeaBoxed {
        // One detached box per materialized node: it is pure, so every use that `m` dominates may share it.
        if self.boxed_of[v] != m {
            self.boxed_of[v] = m
            self.boxed[v] = try g.AddImm(helios_ir.NoBlock, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [m][..])
        }
        return self.boxed[v]
    }
    if (self.dirty_work[w] & PeaBit(v)) != 0 {
        fail helios_ir.UnsupportedError()
    }
    return try self.ElementsOf(g, m, at)
}

// A load of materialized array `m`'s elements store, placed before `at`.
PeaPass.ElementsOf(mut self, g: mut helios_ir.Graph, m: helios_ir.NodeId, at: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    anchor := try self.EffectAnchor(g, at)
    e := try g.InsertBefore(anchor, helios_ir.Op.LoadField, helios_ir.Rep.Index32, [m][..])
    try g.SetImm(e, self.shapes.elements_off)
    try g.SetLocs(e, self.shapes.elements_locs)
    return e
}

// A fresh stamp for a cone walk (two values: operands pushed, node built); on wrap-around the marks restart.
PeaPass.NextStamp(mut self) {
    self.stamp +%= 2
    if self.stamp < 2 {
        for i in 0..self.norig {
            self.seen[i] = 0
        }
        self.stamp = 2
    }
}

// The shared detached `ConstBit` of `bit`.
PeaPass.ConstBit(mut self, g: mut helios_ir.Graph, bit: u64): layout.CompileError!helios_ir.NodeId {
    i := int(Trunc[u32](bit & 1))
    if self.consts[i] == helios_ir.NoNode {
        self.consts[i] = try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstBit, helios_ir.Rep.Bit, bit & 1, helios_ir.NoInputs)
    }
    return self.consts[i]
}

// The shared detached `ConstInt32` of `k`, 0 to `PeaMaxFields`.
PeaPass.ConstIndex(mut self, g: mut helios_ir.Graph, k: int): layout.CompileError!helios_ir.NodeId {
    i := 2 + k
    if self.consts[i] == helios_ir.NoNode {
        self.consts[i] = try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(Trunc[u32](k)), helios_ir.NoInputs)
    }
    return self.consts[i]
}

// Records that node `n` materializes or rematerializes virtual object `v` (J33's map).
PeaPass.Mark(mut self, n: helios_ir.NodeId, v: int): layout.CompileError!void {
    for self.virt_of.Len() <= int(n) {
        self.virt_of.Push(PeaNoVirt) else { fail helios_ir.LimitError() }
    }
    self.virt_of[int(n)] = Trunc[u32](v)
}
