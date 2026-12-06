// Why: Encodes deoptimization `Recipe` chains and `Remat` object tables for each exiting machine instruction in `BacktrackAlloc`.
// What: Internal `BtaIndexKind`, `BtaReadRecipe`, and `BacktrackAlloc` exit helpers (`ExitOf`, `ValueRecipe`, `RematObject`, `Number`, `FieldRecipe`, `RematTables`).
// How: Walks each exit's frame-state chain outermost-first using the instruction's trailing exit operands, numbers cyclic `Remat` object graphs depth-first with an explicit stack, and rejects unsupported unboxed-index or dead rematerialized-field cases cleanly.

import helios_ir
import layout

// The tag kind a cage-index value in a frame state is boxed with, when the allocator can tell: an allocation's result
// is an object. OCTAVIAN: Unsupported for any other `Index32` frame value (no node carries its tag kind).
BtaIndexKind(g: &helios_ir.Graph, n: helios_ir.NodeId): ?helios_ir.TagKind {
    return match g.Op(n) {
        .AllocObject | .AllocArray | .AllocCell | .AllocArguments { some(helios_ir.TagKind.Object) }
        _ { none }
    }
}

// The recipe reading a value of vreg `v` (IR node `n`) from `loc`.
BtaReadRecipe(f: &helios_ir.MachFunc, g: &helios_ir.Graph, v: u32, n: helios_ir.NodeId, loc: helios_ir.Location, outer_argc: bool, is_argc: bool): layout.CompileError!helios_ir.Recipe {
    if int(n) >= g.NodeCount() || g.IsDead(n) {
        fail BtaBad()
    }
    if outer_argc && g.Op(n) == helios_ir.Op.Param && g.NodeAt(n).imm == helios_ir.ParamArgc &&
        g.RepOf(n) == helios_ir.Rep.Word64 && f.VregAt(v).rep == helios_ir.Rep.Word64 {
        r := helios_ir.Recipe.Plain(helios_ir.RecipeTag.Keep) else { fail BtaBad() }
        return r
    }
    if loc.kind == helios_ir.LocKind.Const && is_argc {
        if int(loc.at) >= f.ConstCount() {
            fail BtaBad()
        }
        mc := f.ConstAt(Trunc[u32](loc.at))
        if g.Op(n) != helios_ir.Op.ConstWord64 || mc.rep != helios_ir.Rep.Word64 || mc.bits > 0x0FFF_FFFF {
            fail BtaUnsupported()
        }
    }
    if loc.kind == helios_ir.LocKind.Slot && loc.at != helios_ir.SlotClosure && loc.at > helios_ir.SlotFirstSpill {
        fail BtaUnsupported()
    }
    rep := f.VregAt(v).rep
    var kind := helios_ir.TagKind.Object
    if rep == helios_ir.Rep.Index32 && loc.kind != helios_ir.LocKind.Const {
        if int(n) >= g.NodeCount() {
            fail BtaBad()
        }
        kind = BtaIndexKind(g, n) else { fail BtaUnsupported() }
    }
    r := helios_ir.Recipe.FromLocation(loc, rep, kind) else { fail BtaUnsupported() }
    return r
}

// The exit of instruction `i`, when it can exit with a frame state (see the file comment).
BacktrackAlloc.ExitOf(mut self, a: &Arena into self, f: &helios_ir.MachFunc, g: &helios_ir.Graph, i: u32): layout.CompileError!void {
    ins := f.InstAt(i)
    if (ins.flags & (helios_ir.InstExit | helios_ir.InstLazyExit)) == 0 || ins.state == helios_ir.NoFrameState {
        return
    }
    nfs := g.FrameStateCount()
    // Objects are per exit (their fields' places are this exit's): forget the last exit's numbering.
    for x in self.emit.numbered.Items() {
        self.emit.obj_of[int(x)] = BtaNone
    }
    self.emit.numbered.Clear()
    // The chain, innermost first, with each frame's first exit operand (counted from the first frame-state operand).
    self.emit.chain.Clear()
    self.emit.frame_ops.Clear()
    var live: u32 = 0
    var fs := ins.state
    for fs != helios_ir.NoFrameState {
        if int(fs) >= nfs || self.emit.chain.Len() >= nfs {
            fail BtaBad()
        }
        self.emit.chain.Push(fs) else { fail BtaOom() }
        self.emit.frame_ops.Push(live) else { fail BtaOom() }
        st := g.FrameStateAt(fs)
        if int(st.nvalues) < helios_ir.FsRegs {
            fail BtaBad()
        }
        for k in 0..int(st.nvalues) {
            if g.FrameStateValue(fs, k) != helios_ir.NoNode {
                live += 1
            }
        }
        fs = st.parent
    }
    ops := f.Operands(i)
    if int(live) > ops.Len() {
        fail BtaBad()
    }
    base := ops.Len() - int(live)
    point := if (ins.flags & helios_ir.InstLazyExit) != 0 { i * 2 + 1 } else { i * 2 }
    self.emit.recipes.Clear()
    var j := self.emit.chain.Len()
    for j > 0 {
        j -= 1
        cf := self.emit.chain[j]
        var k := base + int(self.emit.frame_ops[j])
        st := g.FrameStateAt(cf)
        outer := st.parent == helios_ir.NoFrameState
        for x in 0..int(st.nvalues) {
            n := g.FrameStateValue(cf, x)
            var r := helios_ir.Recipe.Plain(helios_ir.RecipeTag.Undefined) else { fail BtaBad() }
            if n != helios_ir.NoNode {
                is_argc := x == helios_ir.FsArgc
                r = try self.ValueRecipe(a, f, g, i, k, n, outer && is_argc, is_argc, point)
                k += 1
            }
            self.emit.recipes.Push(r) else { fail BtaOom() }
        }
    }
    try self.out.AddExit(i, ins.state, Trunc[u32](self.emit.chain.Len()), self.emit.recipes.Items())
}

// The recipe of frame value `n`, whose exit operand is operand `k` of instruction `i`.
BacktrackAlloc.ValueRecipe(mut self, a: &Arena into self, f: &helios_ir.MachFunc, g: &helios_ir.Graph, i: u32, k: int, n: helios_ir.NodeId, outer_argc: bool, is_argc: bool, point: u32): layout.CompileError!helios_ir.Recipe {
    if int(n) >= g.NodeCount() || g.IsDead(n) {
        fail BtaBad()
    }
    match g.Op(n) {
        .RematObject {
            return helios_ir.Recipe.RematOf(try self.RematObject(a, f, g, n, point))
        }
        .RematArguments {
            r := helios_ir.Recipe.Plain(helios_ir.RecipeTag.Arguments) else { fail BtaBad() }
            return r
        }
        _ {}
    }
    v := f.Operands(i)[k].vreg
    var loc := self.emit.op_locs[int(f.InstAt(i).ops_at) + k]
    konst := f.VregAt(v).konst
    if konst != helios_ir.NoConst && (loc.kind == helios_ir.LocKind.None || f.VregAt(v).rep == helios_ir.Rep.Word64) {
        loc = helios_ir.Location.OfConst(konst)
    }
    return try BtaReadRecipe(f, g, v, n, loc, outer_argc, is_argc)
}

// The object-table id of `RematObject` node `n` at an exit reading at `point`: `n` and every object it reaches are
// numbered, then added in number order.
BacktrackAlloc.RematObject(mut self, a: &Arena into self, f: &helios_ir.MachFunc, g: &helios_ir.Graph, n: helios_ir.NodeId, point: u32): layout.CompileError!u32 {
    try self.RematTables(a, f, g)
    if self.emit.obj_of[int(n)] != BtaNone {
        return self.emit.obj_of[int(n)]
    }
    // Depth-first numbering with an explicit stack (`conflicts` is free once bundles are placed).
    first := self.emit.numbered.Len()
    self.conflicts.Clear()
    try self.Number(n)
    for self.conflicts.Len() > 0 {
        x := self.conflicts.Pop() else { break }
        for k in 0..g.InputCount(x) {
            d := g.Input(x, k)
            if d != helios_ir.NoNode {
                if int(d) >= g.NodeCount() {
                    fail BtaBad()
                }
                if g.Op(d) == helios_ir.Op.RematObject && self.emit.obj_of[int(d)] == BtaNone {
                    try self.Number(d)
                }
            }
        }
    }
    for xi in first..self.emit.numbered.Len() {
        x := self.emit.numbered[xi]
        self.emit.field_recipes.Clear()
        for k in 0..g.InputCount(x) {
            d := g.Input(x, k)
            self.emit.field_recipes.Push(try self.FieldRecipe(f, g, d, point)) else { fail BtaOom() }
        }
        shape := Trunc[u32](g.NodeAt(x).imm)
        id := try self.out.AddRematObj(shape, self.emit.field_recipes.Items())
        if id != self.emit.obj_of[int(x)] {
            fail BtaBad()
        }
    }
    return self.emit.obj_of[int(n)]
}

// Gives node `n` the next object id and stacks it.
BacktrackAlloc.Number(mut self, n: helios_ir.NodeId): layout.CompileError!void {
    self.emit.obj_of[int(n)] = self.emit.nobjs
    self.emit.nobjs += 1
    self.emit.numbered.Push(n) else { fail BtaOom() }
    self.conflicts.Push(n) else { fail BtaOom() }
}

// The recipe of a `Remat` object's field `d` at `point`.
BacktrackAlloc.FieldRecipe(&self, f: &helios_ir.MachFunc, g: &helios_ir.Graph, d: helios_ir.NodeId, point: u32): layout.CompileError!helios_ir.Recipe {
    if d == helios_ir.NoNode {
        r := helios_ir.Recipe.Plain(helios_ir.RecipeTag.Undefined) else { fail BtaBad() }
        return r
    }
    if int(d) >= g.NodeCount() {
        fail BtaBad()
    }
    match g.Op(d) {
        .RematObject {
            return helios_ir.Recipe.RematOf(self.emit.obj_of[int(d)])
        }
        .RematArguments {
            r := helios_ir.Recipe.Plain(helios_ir.RecipeTag.Arguments) else { fail BtaBad() }
            return r
        }
        _ {}
    }
    w := self.emit.node_vreg[int(d)]
    if w == BtaNone {
        // OCT: Unsupported (a Remat field's value must be kept live as an exit operand).
        fail BtaUnsupported()
    }
    if self.IsRemat(w) {
        return helios_ir.Recipe.Constant(f.VregAt(w).konst)
    }
    var loc := self.ReportedAt(w, point)
    if loc.IsNone() && f.VregAt(w).konst != helios_ir.NoConst {
        return helios_ir.Recipe.Constant(f.VregAt(w).konst)
    }
    if loc.IsNone() {
        // OCT: Unsupported (a Remat field's value is dead at the exit).
        fail BtaUnsupported()
    }
    return try BtaReadRecipe(f, g, w, d, loc, false, false)
}

// The node-to-vreg map and the per-node object ids, made the first time an exit names a `Remat` object.
BacktrackAlloc.RematTables(mut self, a: &Arena into self, f: &helios_ir.MachFunc, g: &helios_ir.Graph): layout.CompileError!void {
    nn := g.NodeCount()
    if self.emit.node_vreg.Len() == nn {
        return
    }
    var nv := a.Slice[u32](nn) else { fail BtaOom() }
    nv.Fill(BtaNone)
    for v in 0..self.nv {
        n := f.VregAt(Trunc[u32](v)).node
        if n != helios_ir.NoNode && int(n) < nn && nv[int(n)] == BtaNone {
            nv[int(n)] = Trunc[u32](v)
        }
    }
    var of := a.Slice[u32](nn) else { fail BtaOom() }
    of.Fill(BtaNone)
    self.emit.node_vreg = nv
    self.emit.obj_of = of
}
