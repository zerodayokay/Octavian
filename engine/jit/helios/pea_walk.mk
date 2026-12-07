// Escape analysis's walk of a block's skeleton (see pea.mk): each node's effect on the working state, and in an
// apply round its edit of the graph. A candidate's allocation makes it virtual; loads, stores and shape checks of a
// virtual object act on the state; every other use goes through `UseAll`, which materializes what escapes and
// rewrites the operands and the frame state.

import helios_ir
import layout

// Node `n` of block `b` (an original node on the block's list).
PeaPass.Transfer(mut self, g: mut helios_ir.Graph, b: helios_ir.BlockId, n: helios_ir.NodeId, apply: bool): layout.CompileError!void {
    op := g.Op(n)
    // A load's replacement and elements alias are recomputed at every visit (a loop's later round may differ).
    self.repl[int(n)] = helios_ir.NoNode
    if op == helios_ir.Op.LoadField {
        self.alias[int(n)] = PeaNoAlias
    }
    v := self.cand[int(n)]
    if v != PeaNoVirt {
        try self.Birth(&*g, int(v), n, apply)
        return
    }
    handled := match op {
        .LoadField { try self.LoadVirtual(g, n, apply) }
        .LoadElement { try self.LoadElementVirtual(g, n, apply) }
        .StoreField { try self.StoreVirtual(g, n, apply) }
        .StoreElement { try self.StoreElementVirtual(g, n, apply) }
        .CheckShape { try self.CheckVirtual(g, n, apply) }
        .CheckTag { try self.CheckTagVirtual(g, n, apply) }
        .TaggedEq { try self.TaggedEqVirtual(g, n, apply) }
        _ { false }
    }
    if !handled {
        try self.UseAll(g, n, apply)
    }
}

// The birth of virtual object `v` at its allocation `n`: no field written yet, or an arguments object's operands.
PeaPass.Birth(mut self, g: &helios_ir.Graph, v: int, n: helios_ir.NodeId, apply: bool): layout.CompileError!void {
    vt := self.virts[v]
    self.dirty_work[PeaCur] &= ~PeaBit(v)
    self.SetStatus(PeaCur, v, PeaVirtual)
    self.SetInfo(PeaCur, v, Trunc[u32](if vt.kind == PeaKind.Object { vt.imm & 0xFFFF_FFFF } else { 0 }))
    for k in 0..int(vt.cap) {
        self.SetSlot(PeaCur, v, k, if vt.kind == PeaKind.Arguments { self.Res(g, g.Input(n, k)) } else { helios_ir.NoNode })
    }
    if apply {
        self.dead.Push(n) else { fail helios_ir.LimitError() }
    }
}

// The virtual object operand `i` of `n` names with alias kind `kind`, or -1.
PeaPass.VirtualOperand(&self, g: &helios_ir.Graph, n: helios_ir.NodeId, i: int, kind: u32): int {
    al := self.AliasOf(self.Res(g, g.Input(n, i)))
    if al == PeaNoAlias || (al & 3) != kind || self.Status(PeaCur, int(al >> 2)) != PeaVirtual {
        return -1
    }
    return int(al >> 2)
}

// Load `n` reads value `val` of the state: its uses read `val` (apply: forwarded, and the load goes).
PeaPass.Replace(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, val: helios_ir.NodeId, apply: bool): layout.CompileError!void {
    self.repl[int(n)] = val
    if apply {
        try g.ReplaceUses(n, val)
        try g.Remove(n)
    }
}

// A store or check of a virtual object, acted on by the state: it goes (apply).
PeaPass.Drop(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, apply: bool): layout.CompileError!bool {
    if apply {
        try g.Remove(n)
    }
    return true
}

// `LoadField` of a virtual object: a written field slot's value, an array's constant length, or (an array's
// elements-store field) an elements alias. False when it is a use like any other.
PeaPass.LoadVirtual(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, apply: bool): layout.CompileError!bool {
    v := self.VirtualOperand(&*g, n, 0, PeaRaw)
    if v < 0 {
        return false
    }
    vt := self.virts[v]
    off := g.NodeAt(n).imm
    if vt.kind == PeaKind.Object {
        k := self.shapes.Slot(self.Info(PeaCur, v), off)
        if k < 0 {
            return false
        }
        return try self.ReplaceBySlot(g, n, v, k, apply)
    }
    if vt.kind != PeaKind.Array {
        return false
    }
    if off == self.shapes.elements_off && g.RepOf(n) == helios_ir.Rep.Index32 {
        self.alias[int(n)] = (Trunc[u32](v) << 2) | PeaElems
        if apply {
            self.dead.Push(n) else { fail helios_ir.LimitError() }
        }
        return true
    }
    if off == self.shapes.length_off && g.RepOf(n) == helios_ir.Rep.Int32 {
        if apply {
            try self.Replace(g, n, try self.ConstIndex(g, int(vt.cap)), true)
        }
        return true
    }
    return false
}

// Load `n` of slot `k` of virtual object `v`: replaced by the slot's value when it is written and of the load's
// representation (a field stored in one representation and read in another is read from memory, so the object is
// materialized: a use like any other, false).
PeaPass.ReplaceBySlot(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, v: int, k: int, apply: bool): layout.CompileError!bool {
    val := self.SlotOf(PeaCur, v, k)
    if val == helios_ir.NoNode || self.SlotRep(&*g, val) != g.RepOf(n) {
        return false
    }
    try self.Replace(g, n, val, apply)
    return true
}

// The element slot operand 1 of `n` names in array `v`: a `ConstInt32` below its length, or -1.
PeaPass.ElementSlot(&self, g: &helios_ir.Graph, n: helios_ir.NodeId, v: int): int {
    k := PeaConstOf(g, self.Res(g, g.Input(n, 1)), helios_ir.Op.ConstInt32) else { return -1 }
    return if (k & 0xFFFF_FFFF) < u64(self.virts[v].cap) { int(Trunc[u32](k)) } else { -1 }
}

// `LoadElement` of a virtual array's elements store at a constant index: the written slot's value.
PeaPass.LoadElementVirtual(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, apply: bool): layout.CompileError!bool {
    v := self.VirtualOperand(&*g, n, 0, PeaElems)
    if v < 0 || g.NodeAt(n).imm != self.virts[v].imm {
        return false
    }
    k := self.ElementSlot(&*g, n, v)
    if k < 0 {
        return false
    }
    return try self.ReplaceBySlot(g, n, v, k, apply)
}

// `StoreField` to a virtual object: a field slot takes the value, or a shape-word store of a constant shape the
// transition table reaches moves the object to it (S1). False when it is a use like any other.
PeaPass.StoreVirtual(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, apply: bool): layout.CompileError!bool {
    v := self.VirtualOperand(&*g, n, 0, PeaRaw)
    if v < 0 || self.virts[v].kind != PeaKind.Object {
        return false
    }
    vt := self.virts[v]
    off := g.NodeAt(n).imm
    if off == self.shapes.shape_off {
        id := PeaShapeStore(&*g, n, off) else { return false }
        to := self.shapes.Find(id)
        if to < 0 || !self.shapes.Moves(self.Info(PeaCur, v), Trunc[u32](to)) || self.shapes.Count(Trunc[u32](to)) > int(vt.cap) {
            return false
        }
        self.SetInfo(PeaCur, v, Trunc[u32](to))
        return try self.Drop(g, n, apply)
    }
    var k := self.shapes.Slot(self.Info(PeaCur, v), off)
    if k < 0 {
        // : `PropKindAddInline` writes the new inline slot BEFORE publishing `target_shape_id` so runtime
        // initialization invariant O2 holds. Accept a pre-transition slot write when the next non-pure node in the
        // same block is a valid shape transition extending the current shape to include `off`.
        var next := g.Next(n)
        for _ in 0..4 {
            if next == helios_ir.NoNode || g.NodeAt(next).effect != helios_ir.Effect.Pure {
                break
            }
            next = g.Next(next)
        }
        if next == helios_ir.NoNode || g.Op(next) != helios_ir.Op.StoreField ||
            self.VirtualOperand(&*g, next, 0, PeaRaw) != v || g.NodeAt(next).imm != self.shapes.shape_off {
            return false
        }
        to_id := PeaShapeStore(&*g, next, self.shapes.shape_off) else { return false }
        to := self.shapes.Find(to_id)
        if to < 0 || !self.shapes.Moves(self.Info(PeaCur, v), Trunc[u32](to)) || self.shapes.Count(Trunc[u32](to)) > int(vt.cap) {
            return false
        }
        k = self.shapes.Slot(Trunc[u32](to), off)
        if k < self.shapes.Count(self.Info(PeaCur, v)) {
            return false
        }
    }
    val := self.Res(&*g, g.Input(n, 1))
    if self.SlotRep(&*g, val) == helios_ir.Rep.Addr {
        return false
    }
    self.SetSlot(PeaCur, v, k, val)
    return try self.Drop(g, n, apply)
}

// `StoreElement` to a virtual array's elements store at a constant index: the slot takes the value.
PeaPass.StoreElementVirtual(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, apply: bool): layout.CompileError!bool {
    v := self.VirtualOperand(&*g, n, 0, PeaElems)
    if v < 0 || g.NodeAt(n).imm != self.virts[v].imm {
        return false
    }
    k := self.ElementSlot(&*g, n, v)
    if k < 0 {
        return false
    }
    val := self.Res(&*g, g.Input(n, 2))
    rep := self.SlotRep(&*g, val)
    // A Double store canonicalizes NaN (01 E8); its input is not necessarily what a load reads.
    if rep == helios_ir.Rep.Addr || rep == helios_ir.Rep.Float64 {
        return false
    }
    self.SetSlot(PeaCur, v, k, val)
    return try self.Drop(g, n, apply)
}

// `CheckShape` of a virtual object whose current shape it accepts: it cannot fail, so it goes. A check that would
// fail is a use like any other: the object is materialized and the check stays, to exit.
PeaPass.CheckVirtual(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, apply: bool): layout.CompileError!bool {
    v := self.VirtualOperand(&*g, n, 0, PeaRaw)
    if v < 0 || self.virts[v].kind != PeaKind.Object {
        return false
    }
    id := self.shapes.Id(self.Info(PeaCur, v))
    for s in g.ExtraRun(g.NodeAt(n).imm) {
        if u64(s) == (id & 0xFFFF_FFFF) {
            return try self.Drop(g, n, apply)
        }
    }
    return false
}

// `CheckTag(Object)` of a boxed virtual candidate: every candidate (`AllocObject`/`AllocArray`/`AllocArguments`) is
// statically an Object, so the check cannot fail and is dropped without materializing the object.
PeaPass.CheckTagVirtual(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, apply: bool): layout.CompileError!bool {
    if g.NodeAt(n).imm != u64(u8(helios_ir.TagKind.Object)) {
        return false
    }
    if self.VirtualOperand(&*g, n, 0, PeaBoxed) < 0 {
        return false
    }
    return try self.Drop(g, n, apply)
}

// Placed `TaggedEq` that folds against a virtual candidate (e.g. `keep === null` on a loop-carried virtual object phi):
// folds to `ConstBit(0/1)` without materializing the virtual object.
PeaPass.TaggedEqVirtual(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, apply: bool): layout.CompileError!bool {
    fold := self.Fold(&*g, n, PeaCur) else { return false }
    if apply {
        c := try self.ConstBit(g, fold)
        try self.Replace(g, n, c, true)
    }
    return true
}

// Any other use of values by node or terminator `n`: what its operands' cones and its frame state let escape is
// materialized just before it; then (apply) each operand reads its rewritten value and the frame state names
// recipes. An alias node is skipped: its uses are rewritten instead.
PeaPass.UseAll(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, apply: bool): layout.CompileError!void {
    if n == helios_ir.NoNode || (int(n) < self.norig && self.alias[int(n)] != PeaNoAlias) {
        return
    }
    var bits: u64 = 0
    for k in 0..g.InputCount(n) {
        bits |= try self.Collect(&*g, g.Input(n, k), PeaCur)
    }
    bits |= try self.FrameEscapes(&*g, n, PeaCur)
    try self.Materialize(g, PeaCur, bits, n, apply)
    if apply {
        for k in 0..g.InputCount(n) {
            d := g.Input(n, k)
            y := try self.Rebuild(g, d, PeaCur, n)
            if y != d {
                try g.SetInput(n, k, y)
            }
        }
        try self.RematFrame(g, n, PeaCur)
    }
    if self.arrays != 0 {
        self.NoteElementsWrite(&*g, n)
    }
}

// A write may change the store of an already materialized array. Recreating an earlier snapshot by loading
// after this write could read a different store. Virtual arrays are not reachable from this effect.
PeaPass.NoteElementsWrite(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId) {
    nd := g.NodeAt(n)
    if (nd.effect != helios_ir.Effect.Call && nd.effect != helios_ir.Effect.Write) || nd.op == helios_ir.Op.StoreElement || !nd.locs.MayAlias(self.shapes.elements_locs) {
        return
    }
    for v in 0..self.nv {
        if (self.arrays & PeaBit(v)) != 0 && self.Status(PeaCur, v) == PeaMat {
            self.dirty_work[PeaCur] |= PeaBit(v)
        }
    }
}
