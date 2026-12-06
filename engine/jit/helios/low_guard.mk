// Why: Lowers Spectrum guard steps into Helios IR `Check*` nodes, speculative branches, overflow checks, and validity-cell dependencies.
// What: Internal `LowTest`, `LowEmitTest`, `LowBranchTo`, `LowCond`, `LowShapeNode`, `LowLoadField`, `LowChecked`, `LowGuardBit`, `LowEmitGuard`, `LowTagGuard`, `LowGuardSame`, and `LowEmitOverflow`.
// How: Emits `Check*` nodes via `Builder.Speculate` for single-pick sites (falling back to branches when multiple picks exist or the ledger retired a guard kind), wires `GuardValid` directly into `deps`, and preserves `-0`/overflow semantics for checked integer arithmetic.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.sem
import oct_heap.cage

// One guard: the IR check op that stands for it (`op` over the first `nins` of `ins`, immediate `imm`: a tag kind,
// a shape id, a brand range), and for a shape test the shape value whose load the branch form compares.
struct LowTest {
    kind: helios_ir.CheckKind
    op: helios_ir.Op
    ins: [2]helios_ir.NodeId
    nins: u8
    imm: u64
    shape: sem.Val
}

// A test of `op` on `v` with immediate `imm`.
LowTestOf(kind: helios_ir.CheckKind, op: helios_ir.Op, v: helios_ir.NodeId, imm: u64): LowTest {
    return LowTest(kind: kind, op: op, ins: [v, helios_ir.NoNode], nins: 1, imm: imm, shape: LowNoShape())
}

// No shape value (a value id of 0 names none).
LowNoShape(): sem.Val {
    return sem.Val(id: 0, ty: sem.SemType.Shape, is_operand: false, is_param: false, operand: sem.NoOperand, def_step: 0)
}

// Emits test `t` in the current block (see the file comment); the build continues where the test passed.
LowEmitTest(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, t: &LowTest): layout.CompileError!void {
    var target := helios_ir.NoBlock
    if st.checks {
        var imm := t.imm
        if t.op == helios_ir.Op.CheckShape {
            imm = try g.AddExtra([Trunc[u32](t.imm)][..])
        }
        spec := Speculation(kind: t.kind, op: t.op, ins: t.ins, nins: t.nins, imm: imm, cell: Assumption(cluster: false, cell: BuildNoCell))
        r := try b.Speculate(g, &LowNoCells(unused: 0), &spec)
        if r.outcome != SpecOutcome.Generic {
            return
        }
        target = try LowGenBlock(st, g)
    } else {
        target = try LowFailTarget(st, b, g)
    }
    cond := try LowCond(st, b, g, t)
    try LowBranchTo(b, g, cond, target)
}

// Ends the current block with a branch on `cond`: on 1 to a new block, where the build continues, else to `target`.
LowBranchTo(b: mut Builder, g: mut helios_ir.Graph, cond: helios_ir.NodeId, target: helios_ir.BlockId): layout.CompileError!void {
    cont := try g.AddBlock()
    _ = try g.SetBranch(b.Block(), cond, cont, target)
    b.SetBlock(cont)
}

// The `Bit` that is 1 when test `t` passes, in the current block. A brand range has no branch form (icx.mk's file
// comment): the plan guards a `BrandSlot` stub by checks only.
LowCond(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, t: &LowTest): layout.CompileError!helios_ir.NodeId {
    blk := b.Block()
    return match t.op {
        .CheckTag { try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, t.imm, [t.ins[0]][..]) }
        .CheckShape {
            s := try LowShapeNode(st, g, blk, t.shape, t.ins[0])
            k := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, t.imm & 0xFFFF_FFFF, helios_ir.NoInputs)
            try g.Add(blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [s, k][..])
        }
        .CheckBounds {
            i := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [t.ins[0]][..])
            try g.Add(blk, helios_ir.Op.Uint32Lt, helios_ir.Rep.Bit, [i, t.ins[1]][..])
        }
        .Guard { t.ins[0] }
        _ { fail LowBad() }
    }
}

// The shape id of object `obj`: shape value `v`'s node when it names one (made at its first use, LoadShape being
// lazy), the prelude's shape word when `obj` is its guarded object, else a fresh load of the cell's shape word (01
// section 2: word 0's low half).
LowShapeNode(st: mut LowState, g: mut helios_ir.Graph, blk: helios_ir.BlockId, v: sem.Val, obj: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    if v.id != 0 && st.vals[int(v.id)].node != helios_ir.NoNode {
        return st.vals[int(v.id)].node
    }
    var n := st.pre_shape
    if n == helios_ir.NoNode || obj != st.pre_node {
        n = try LowLoadField(g, blk, obj, cage.OffShapeId, helios_ir.Rep.Int32)
    }
    if v.id != 0 {
        st.vals[int(v.id)].node = n
    }
    return n
}

// A load of the field at byte `off` of object `obj`, of representation `rep`, reading that field's class.
LowLoadField(g: mut helios_ir.Graph, blk: helios_ir.BlockId, obj: helios_ir.NodeId, off: u64, rep: helios_ir.Rep): layout.CompileError!helios_ir.NodeId {
    n := try g.AddImm(blk, helios_ir.Op.LoadField, rep, off, [obj][..])
    try g.SetLocs(n, helios_ir.LocSet.Field(0, Trunc[u32](off)))
    return n
}

// Int32 arithmetic that fails its case on overflow: O1's `*Checked` op when guards are checks (its value
// is the op's), else the `*Fits` predicate, a branch, and the wrapping op (recording `NoOverflow` either way).
LowChecked(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ops3: [3]helios_ir.Op, x: helios_ir.NodeId, y: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    // ops3: the checked op, the wrapping op, the predicate; `y` is NoNode for a unary op.
    nins: u8 = if y == helios_ir.NoNode { 1 } else { 2 }
    var target := helios_ir.NoBlock
    if st.checks {
        spec := Speculation(kind: helios_ir.CheckKind.NoOverflow, op: ops3[0], ins: [x, y], nins: nins, imm: 0, cell: Assumption(cluster: false, cell: BuildNoCell))
        r := try b.Speculate(g, &LowNoCells(unused: 0), &spec)
        if r.outcome == SpecOutcome.Guarded {
            try g.SetRep(r.node, helios_ir.Rep.Int32)
            return r.node
        }
        target = try LowGenBlock(st, g)
    } else {
        target = try LowFailTarget(st, b, g)
    }
    both := [x, y]
    ins := both[0..int(nins)]
    fits := try g.Add(b.Block(), ops3[2], helios_ir.Rep.Bit, ins)
    try LowBranchTo(b, g, fits, target)
    return try g.Add(b.Block(), ops3[1], helios_ir.Rep.Int32, ins)
}

// A guard on `Bit` `cond` of kind `kind` (a `Guard` check, or a branch).
LowGuardBit(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, kind: helios_ir.CheckKind, cond: helios_ir.NodeId): layout.CompileError!void {
    t := LowTestOf(kind, helios_ir.Op.Guard, cond, 0)
    try LowEmitTest(st, b, g, &t)
}

// Lowers guard step `s`: the type guards to `CheckTag` and the payload, the shape and
// brand guards to `CheckShape` and `CheckBrandRange`, the bounds guard to `CheckBounds`, the rest to a `Guard` on
// their `Bit`. OCTAVIAN: the undefined, null, boolean, true, false and same tests without dedicated check kinds take
// the miss kind (`CaseMiss` or `IcMiss`), so a failure there retires the site's picks as a miss does.
// `GuardValid`'s cell holds (the plan dropped a pick whose cell broke): it joins `deps` and makes no node.
LowEmitGuard(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step): layout.CompileError!void {
    match s.op {
        .GuardInt32 { try LowTagGuard(st, b, g, ins, s, helios_ir.CheckKind.Int32, helios_ir.TagKind.Int32, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32) }
        .GuardDouble { try LowTagGuard(st, b, g, ins, s, helios_ir.CheckKind.Number, helios_ir.TagKind.Double, helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64) }
        .GuardNumber { try LowTagGuard(st, b, g, ins, s, helios_ir.CheckKind.Number, helios_ir.TagKind.Number, helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64) }
        .GuardString { try LowTagGuard(st, b, g, ins, s, helios_ir.CheckKind.String, helios_ir.TagKind.String, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32) }
        .GuardObject { try LowTagGuard(st, b, g, ins, s, helios_ir.CheckKind.Object, helios_ir.TagKind.Object, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32) }
        .GuardSymbol { try LowTagGuard(st, b, g, ins, s, helios_ir.CheckKind.Symbol, helios_ir.TagKind.Symbol, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32) }
        .GuardBigInt { try LowTagGuard(st, b, g, ins, s, helios_ir.CheckKind.BigInt, helios_ir.TagKind.BigInt, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32) }
        .GuardBool { try LowTagGuard(st, b, g, ins, s, st.miss, helios_ir.TagKind.Boolean, helios_ir.Op.UnboxBit, helios_ir.Rep.Bit) }
        .GuardUndefined { try LowTagGuard(st, b, g, ins, s, st.miss, helios_ir.TagKind.Undefined, helios_ir.Op.Copy, helios_ir.Rep.None) }
        .GuardNull { try LowTagGuard(st, b, g, ins, s, st.miss, helios_ir.TagKind.Null, helios_ir.Op.Copy, helios_ir.Rep.None) }
        .GuardNullish { try LowTagGuard(st, b, g, ins, s, st.miss, helios_ir.TagKind.Nullish, helios_ir.Op.Copy, helios_ir.Rep.None) }
        .GuardTrue { try LowGuardBit(st, b, g, st.miss, try LowNodeOf(st, b, g, ins, s.args[0])) }
        .GuardFalse {
            x := try LowNodeOf(st, b, g, ins, s.args[0])
            try LowGuardBit(st, b, g, st.miss, try g.Add(b.Block(), helios_ir.Op.BitNot, helios_ir.Rep.Bit, [x][..]))
        }
        .GuardShape {
            obj := try LowNodeOf(st, b, g, ins, s.args[0])
            tst := LowTestOf(helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, try LowKonst(&*st, s.args[1]))
            try LowEmitTest(st, b, g, &tst)
            LowSet(st, s, obj)
        }
        .GuardSame { try LowGuardSame(st, b, g, ins, s) }
        .GuardBrandRange {
            shape := s.args[0]
            range := (try LowKonst(&*st, s.args[1]) << 32) | (try LowKonst(&*st, s.args[2]) & 0xFFFF_FFFF)
            tst := LowTestOf(helios_ir.CheckKind.BrandRange, helios_ir.Op.CheckBrandRange, st.vals[int(shape.id)].obj, range)
            try LowEmitTest(st, b, g, &tst)
        }
        .GuardInBounds {
            i := try LowNodeOf(st, b, g, ins, s.args[0])
            len := try g.Add(b.Block(), helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [try LowNodeOf(st, b, g, ins, s.args[1])][..])
            tst := LowTest(kind: helios_ir.CheckKind.Bounds, op: helios_ir.Op.CheckBounds, ins: [i, len], nins: 2, imm: 0, shape: LowNoShape())
            try LowEmitTest(st, b, g, &tst)
            LowSet(st, s, i)
        }
        .GuardValid {
            // OCT: both realm selectors name a cell of the requesting realm's table; the cluster adapter resolves
            // `OfShape` for a shape of another realm.
            try b.AddDep(Assumption(cluster: false, cell: Trunc[u32](try LowKonst(&*st, s.args[0]))))
        }
        _ { fail LowBad() }
    }
}

// A tag guard: `CheckTag` of `tag` with kind `kind`, then the payload by `unbox` of representation `rep` (`Copy`
// for a guard with no payload).
LowTagGuard(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step, kind: helios_ir.CheckKind, tag: helios_ir.TagKind, unbox: helios_ir.Op, rep: helios_ir.Rep): layout.CompileError!void {
    v := try LowNodeOf(st, b, g, ins, s.args[0])
    tst := LowTestOf(kind, helios_ir.Op.CheckTag, v, u64(u8(tag)))
    try LowEmitTest(st, b, g, &tst)
    if unbox != helios_ir.Op.Copy {
        LowSet(st, s, try g.Add(b.Block(), unbox, rep, [v][..]))
    }
}

// `GuardSame`: against a stub's shape param, a shape check of the shape's object; otherwise
// the operands compared by their type (value words by identity, int32s and shapes, booleans).
LowGuardSame(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step): layout.CompileError!void {
    if s.args[1].is_param {
        shape := s.args[0]
        var tst := LowTestOf(helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, st.vals[int(shape.id)].obj, try LowKonst(&*st, s.args[1]))
        tst.shape = shape
        try LowEmitTest(st, b, g, &tst)
        return
    }
    x := try LowNodeOf(st, b, g, ins, s.args[0])
    y := try LowNodeOf(st, b, g, ins, s.args[1])
    blk := b.Block()
    eq := match s.args[0].ty {
        .Value { try g.Add(blk, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [x, y][..]) }
        .Bool { try g.Add(blk, helios_ir.Op.BitNot, helios_ir.Rep.Bit, [try g.Add(blk, helios_ir.Op.BitXor, helios_ir.Rep.Bit, [x, y][..])][..]) }
        _ { try g.Add(blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [x, y][..]) }
    }
    try LowGuardBit(st, b, g, st.miss, eq)
}

// The int32 steps that fail their case: overflow, and -0 for `*`, `/`, `%` and negation (`NotMinusZero`);
// `>>>` fails when the unsigned result is not an int32.
LowEmitOverflow(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step): layout.CompileError!void {
    x := try LowNodeOf(st, b, g, ins, s.args[0])
    var y := helios_ir.NoNode
    if s.arg_count > 1 {
        y = try LowNodeOf(st, b, g, ins, s.args[1])
    }
    if s.op == sem.StepOp.IncOverflow || s.op == sem.StepOp.DecOverflow {
        y = try g.AddImm(b.Block(), helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    }
    v: helios_ir.NodeId = match s.op {
        .AddOverflow | .IncOverflow { try LowChecked(st, b, g, [helios_ir.Op.Int32AddChecked, helios_ir.Op.Int32Add, helios_ir.Op.Int32AddFits], x, y) }
        .SubOverflow | .DecOverflow { try LowChecked(st, b, g, [helios_ir.Op.Int32SubChecked, helios_ir.Op.Int32Sub, helios_ir.Op.Int32SubFits], x, y) }
        .MulOverflow { try LowChecked(st, b, g, [helios_ir.Op.Int32MulChecked, helios_ir.Op.Int32Mul, helios_ir.Op.Int32MulFits], x, y) }
        .DivExact { try LowChecked(st, b, g, [helios_ir.Op.Int32DivChecked, helios_ir.Op.Int32Div, helios_ir.Op.Int32DivFits], x, y) }
        .ModInt { try LowChecked(st, b, g, [helios_ir.Op.Int32ModChecked, helios_ir.Op.Int32Mod, helios_ir.Op.Int32ModFits], x, y) }
        .NegOverflow { try LowChecked(st, b, g, [helios_ir.Op.Int32NegChecked, helios_ir.Op.Int32Neg, helios_ir.Op.Int32NegFits], x, helios_ir.NoNode) }
        .Shr {
            u := try g.Add(b.Block(), helios_ir.Op.Int32Shr, helios_ir.Rep.Uint32, [x, y][..])
            try LowGuardBit(st, b, g, helios_ir.CheckKind.NoOverflow, try g.Add(b.Block(), helios_ir.Op.Uint32FitsInt32, helios_ir.Rep.Bit, [u][..]))
            try g.Add(b.Block(), helios_ir.Op.Uint32ToInt32, helios_ir.Rep.Int32, [u][..])
        }
        _ { fail LowBad() }
    }
    // Representation selection owns -0 for checked nodes. The branch form has no checked
    // node for it to rewrite, so its case must still reject -0 before publishing the result.
    if g.NodeAt(v).effect == helios_ir.Effect.Check {
        LowSet(st, s, v)
        return
    }
    // The -0 results JavaScript's `*`, `/`, `%` and unary `-` can give, which an int32 cannot hold.
    var nmz := helios_ir.NoNode
    match s.op {
        .MulOverflow { nmz = try g.Add(b.Block(), helios_ir.Op.Int32MulNotMinusZero, helios_ir.Rep.Bit, [x, y][..]) }
        .DivExact { nmz = try g.Add(b.Block(), helios_ir.Op.Int32DivNotMinusZero, helios_ir.Rep.Bit, [x, y][..]) }
        .ModInt { nmz = try g.Add(b.Block(), helios_ir.Op.Int32ModNotMinusZero, helios_ir.Rep.Bit, [x, y][..]) }
        .NegOverflow {
            zero := try g.AddImm(b.Block(), helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
            nmz = try g.Add(b.Block(), helios_ir.Op.Int32Ne, helios_ir.Rep.Bit, [x, zero][..])
        }
        _ {}
    }
    if nmz != helios_ir.NoNode {
        try LowGuardBit(st, b, g, helios_ir.CheckKind.NotMinusZero, nmz)
    }
    LowSet(st, s, v)
}
