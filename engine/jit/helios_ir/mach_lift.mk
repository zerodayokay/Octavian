// Why: Helios O1 runs linear-scan register allocation over scheduled SSA IR before
// x86-64 instruction selection so allocation sees exact ABI and fixed-register constraints.
// What: MachLift(g: &Graph, abi: Abi, a: &Arena), producing a MachFunc over IR opcodes.
// How: emits one MachInst per placed node with vreg n = node n, block parameters for phis,
// ABI/instruction constraints (idiv in rax/rdx, shift count in rcx, shim/fast args),
// and trailing frame-state operands on checks, polls, calls, and Exit terminators.

import layout

/// Lifts the placed nodes of `g`'s blocks in `order` (an emission order: every successor of a listed block listed
/// too) into a finished machine function for shim calls under `abi`, in `a`. O(nodes + operands + frame-state
/// entries + edges).
export MachLift(g: &Graph, order: []BlockId, abi: Abi, a: &Arena): layout.CompileError!MachFunc from a {
    var f := MachFunc.New(a, abi)
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        v := try f.AddVreg(g.RepOf(n), n)
        if MachIsConst(g.Op(n)) {
            k := try f.AddConst(g.NodeAt(n).imm, g.RepOf(n))
            try f.SetVregConst(v, k)
        }
    }
    // The machine block of each IR block.
    var mb := a.Slice[u32](g.BlockCount()) else { fail MachOom() }
    for i in 0..mb.Len() {
        mb[i] = NoBlock
    }
    for k, b in order {
        if int(b) >= g.BlockCount() || mb[int(b)] != NoBlock {
            fail MachBad()
        }
        mb[int(b)] = Trunc[u32](k)
    }
    var args := List[Vreg].New(a)
    for b in order {
        _ = try f.StartBlock(b)
        var n := g.FirstPhi(b)
        for n != NoNode {
            try f.AddParam(n)
            n = g.Next(n)
        }
        n = g.First(b)
        for n != NoNode {
            try MachLiftNode(mut f, g, n)
            n = g.Next(n)
        }
        t := g.Terminator(b)
        if t == NoNode {
            fail MachBad()
        }
        try MachLiftNode(mut f, g, t)
        try MachLiftEdges(mut f, g, b, mb[..], mut args)
    }
    try f.Finish(a)
    return f
}

// True for the constant ops (a vreg that always holds its node's immediate).
MachIsConst(op: Op): bool {
    return match op {
        .ConstInt32 | .ConstUint32 | .ConstFloat64 | .ConstBit | .ConstWord64 | .ConstTagged | .ConstIndex32 { true }
        _ { false }
    }
}

// The edges of block `b`, one per successor in order, each passing the successor's phi operands for that edge.
MachLiftEdges(f: mut MachFunc, g: &Graph, b: BlockId, mb: []u32, args: mut List[Vreg]): layout.CompileError!void {
    succs := g.Succs(b)
    for k, s in succs {
        if mb[int(s)] == NoBlock {
            fail MachBad()
        }
        // The predecessor slot of s this edge feeds: the n-th occurrence of b, n counting earlier slots naming s.
        var nth := 0
        for i in 0..k {
            if succs[i] == s {
                nth += 1
            }
        }
        var slot := -1
        var seen := 0
        for i, p in g.Preds(s) {
            if p == b {
                if seen == nth {
                    slot = i
                    break
                }
                seen += 1
            }
        }
        if slot < 0 {
            fail MachBad()
        }
        args.Clear()
        var phi := g.FirstPhi(s)
        for phi != NoNode {
            args.Push(g.Input(phi, slot)) else { fail MachOom() }
            phi = g.Next(phi)
        }
        _ = try f.AddSucc(mb[int(s)], args.Items())
    }
}

// The flags and clobbers of node `n`'s lifted instruction.
MachLiftShape(g: &Graph, n: NodeId, abi: Abi): MachShape {
    nd := g.NodeAt(n)
    info := Info(nd.op)
    var flags: u16 = 0
    var clobbers := RegSet.None()
    if info.terminator {
        flags |= InstTerminator
    }
    if info.effect == Effect.Check || nd.op == Op.Exit {
        flags |= InstExit
    }
    if g.IsSafepoint(n) {
        flags |= InstSafepoint
    }
    match nd.op {
        .CallJs | .ConstructJs | .CallFast {
            // A JS call is always a safepoint, whatever its flags say.
            flags |= InstCallJs | InstSafepoint
            clobbers = JsCallClobbers()
        }
        .CallRuntime | .CallGeneric {
            flags |= InstCallShim
            clobbers = ShimCallClobbers(abi)
        }
        .CallStub {
            flags |= InstCallShim
            clobbers = ShimCallClobbers(abi).Union(RegSet.OfGpr(Gpr.R13))
        }
        .Poll {
            flags |= InstSafepoint
            clobbers = ShimCallClobbers(abi)
        }
        .Int32Div | .Int32Mod | .Int32DivChecked | .Int32ModChecked {
            clobbers = RegSet.OfGpr(Gpr.Rax).Union(RegSet.OfGpr(Gpr.Rdx))
        }
        _ {
            if info.effect == Effect.Alloc {
                clobbers = ShimCallClobbers(abi)
            }
        }
    }
    if info.effect == Effect.Call && nd.frame_state != NoFrameState {
        flags |= InstLazyExit
    }
    return MachShape(flags: flags, clobbers: clobbers)
}

// An instruction's flags and clobbers.
struct MachShape {
    flags: u16
    clobbers: RegSet
}

// Appends `OperandKind.Use` operands for every leaf (non-`Remat*`) field input reachable from `RematObject` node `root`
// so `BacktrackAlloc` keeps every scalar-replaced field value live at the exiting instruction (`bta_exit.mk`).
MachAddRematFields(f: mut MachFunc, g: &Graph, root: NodeId, pos: OperandPos, seen: mut []NodeId, nseen: mut int): layout.CompileError!void {
    for k in 0..*nseen {
        if seen[k] == root {
            return
        }
    }
    if *nseen < seen.Len() {
        seen[*nseen] = root
        *nseen += 1
    } else {
        return
    }
    for k in 0..g.InputCount(root) {
        d := g.Input(root, k)
        if d == NoNode || int(d) >= g.NodeCount() || g.IsDead(d) {
            continue
        }
        op := g.Op(d)
        if op == Op.RematObject {
            try MachAddRematFields(f, g, d, pos, seen, nseen)
        } else if op != Op.RematArguments {
            try f.AddOperand(MachOperand(vreg: d, kind: OperandKind.Use, pos: pos, constraint: Constraint.Any, aux: 0, loc: Location.None()))
        }
    }
}

// Lifts node `n` into one instruction of the current block.
MachLiftNode(f: mut MachFunc, g: &Graph, n: NodeId): layout.CompileError!void {
    nd := g.NodeAt(n)
    shape := MachLiftShape(g, n, f.Abi())
    i := try f.AddInst(u16(nd.op), nd.imm, shape.flags, shape.clobbers.Minus(MachDefRegs(g, n)))
    try f.SetInstNode(i, n)
    try f.SetInstState(i, nd.frame_state)
    for k in 0..g.InputCount(n) {
        d := g.Input(n, k)
        if d == NoNode {
            fail MachBad()
        }
        u := try MachUseOf(g, n, k, f.Abi())
        try f.AddOperand(MachOperand(vreg: d, kind: OperandKind.Use, pos: u.pos, constraint: u.c, aux: 0, loc: u.loc))
    }
    if nd.rep != Rep.None {
        r := MachDefConstraint(g, n)
        if r.IsNone() {
            try f.Def(n, Constraint.Reg)
        } else {
            try f.DefFixed(n, r)
        }
    }
    late := Info(nd.op).effect == Effect.Call
    pos := if late { OperandPos.Late } else { OperandPos.Early }
    // Keep `RematObject` leaf field inputs live BEFORE the frame-state operands so the tail `ops.Len() - live`
    // stays in exact 1-to-1 lockstep with `bta_exit.mk` and `rows_recipe.mk`.
    var remat_seen: [32]NodeId = [NoNode; 32]
    var n_remat_seen := 0
    var rfs := nd.frame_state
    for rfs != NoFrameState {
        st := g.FrameStateAt(rfs)
        for k in 0..int(st.nvalues) {
            d := g.FrameStateValue(rfs, k)
            if d != NoNode && int(d) < g.NodeCount() && !g.IsDead(d) && g.Op(d) == Op.RematObject {
                try MachAddRematFields(f, g, d, pos, mut remat_seen[..], mut n_remat_seen)
            }
        }
        rfs = st.parent
    }
    var fs := nd.frame_state
    for fs != NoFrameState {
        st := g.FrameStateAt(fs)
        for k in 0..int(st.nvalues) {
            d := g.FrameStateValue(fs, k)
            if d == NoNode {
                continue
            }
            try f.AddOperand(MachOperand(vreg: d, kind: OperandKind.Use, pos: pos, constraint: Constraint.Any, aux: 0, loc: Location.None()))
        }
        fs = st.parent
    }
}

// How input `k` of node `n` is used.
struct MachUse {
    c: Constraint
    loc: Location
    pos: OperandPos
}

// An early use fixed in `r`.
MachUseIn(r: Gpr): MachUse {
    return MachUse(c: Constraint.Fixed, loc: Location.InGpr(r), pos: OperandPos.Early)
}

// The use of input `k` of node `n`; fails on a shim argument that is not a general-class word.
MachUseOf(g: &Graph, n: NodeId, k: int, abi: Abi): layout.CompileError!MachUse {
    any := MachUse(c: Constraint.Any, loc: Location.None(), pos: OperandPos.Early)
    stack := MachUse(c: Constraint.Stack, loc: Location.None(), pos: OperandPos.Late)
    op := g.Op(n)
    shim := op == Op.CallRuntime || op == Op.CallStub || op == Op.CallGeneric
    if shim && g.RepOf(g.Input(n, k)).Class() != RegClass.General {
        fail MachBad()
    }
    return match op {
        .Int32Div | .Int32Mod | .Int32DivChecked | .Int32ModChecked {
            if k == 0 { MachUseIn(Gpr.Rax) } else { MachUse(c: Constraint.Reg, loc: Location.None(), pos: OperandPos.Late) }
        }
        .Int32Shl | .Int32Sar | .Int32Shr | .Word64Shl | .Word64Shr {
            if k == 1 && !MachIsConst(g.Op(g.Input(n, 1))) {
                MachUse(c: Constraint.Fixed, loc: Location.InGpr(Gpr.Rcx), pos: OperandPos.Late)
            } else {
                any
            }
        }
        .CallFast {
            if r := FastArgGpr(k) { MachUseIn(r) } else { stack }
        }
        .CallRuntime | .CallStub | .CallGeneric {
            if r := ShimArgGpr(abi, k + 1) { MachUseIn(r) } else { stack }
        }
        .Return { MachUseIn(Gpr.Rax) }
        _ {
            if Info(op).effect == Effect.Alloc {
                MachUse(c: Constraint.Any, loc: Location.None(), pos: OperandPos.Late)
            } else {
                any
            }
        }
    }
}

// The fixed location of node `n`'s def, `Location.None()` for none.
MachDefConstraint(g: &Graph, n: NodeId): Location {
    return match g.Op(n) {
        .Int32Div | .Int32DivChecked { Location.InGpr(Gpr.Rax) }
        .Int32Mod | .Int32ModChecked { Location.InGpr(Gpr.Rdx) }
        .CallJs | .ConstructJs | .CallFast | .CallRuntime | .CallStub | .CallGeneric {
            if g.RepOf(n).Class() == RegClass.Xmm { Location.InXmm(0) } else { Location.InGpr(Gpr.Rax) }
        }
        _ { Location.None() }
    }
}

// The registers node `n`'s own def is fixed in (a clobber set never names them: the def is what survives there).
MachDefRegs(g: &Graph, n: NodeId): RegSet {
    if g.RepOf(n) == Rep.None {
        return RegSet.None()
    }
    return MachDefConstraint(g, n).Regs()
}
