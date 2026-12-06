// Why: Tagged phis whose inputs are proven Int32 or Number by the type lattice should lower to unboxed phis and cancel surrounding box/unbox pairs.
// What: ReprPhiRep, ReprAtEnd, ReprAtStart, ReprAfter, ReprUnboxed, ReprFillPhi, ReprRetirePhi, and ReprCancel.
// How: Replaces qualifying Tagged phis with Int32 or Float64 phis fed by unboxed edge values or Int32ToFloat64 conversions, boxes the new phi for remaining Tagged uses, and folds away redundant Unbox*(Box*) pairs.

import helios_ir
import layout
import oct_heap.word

// The representation assigned to a Tagged phi of type `t`: Int32, Float64, Bit, or Tagged (none).
ReprPhiRep(t: LatType): helios_ir.Rep {
    if t.IsInt32() {
        return helios_ir.Rep.Int32
    }
    if t.IsNumber() {
        return helios_ir.Rep.Float64
    }
    if t.IsBoolean() {
        return helios_ir.Rep.Bit
    }
    return helios_ir.Rep.Tagged
}

// Inserts a node at the end of `b`'s list, before its terminator.
ReprAtEnd(g: mut helios_ir.Graph, b: helios_ir.BlockId, op: helios_ir.Op, rep: helios_ir.Rep, imm: u64, ins: []helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    return try g.AddImm(b, op, rep, imm, ins)
}

// Inserts a node at the start of `b`'s list, after its phis.
ReprAtStart(g: mut helios_ir.Graph, b: helios_ir.BlockId, op: helios_ir.Op, rep: helios_ir.Rep, ins: []helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    first := g.First(b)
    if first == helios_ir.NoNode {
        return try g.Add(b, op, rep, ins)
    }
    return try g.InsertBefore(first, op, rep, ins)
}

// Inserts a node just after `n` on its list.
ReprAfter(g: mut helios_ir.Graph, n: helios_ir.NodeId, op: helios_ir.Op, rep: helios_ir.Rep, ins: []helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    next := g.Next(n)
    if next == helios_ir.NoNode {
        return try g.Add(g.NodeAt(n).block, op, rep, ins)
    }
    return try g.InsertBefore(next, op, rep, ins)
}

// The raw form of Tagged operand `x` in representation `rep` (Int32 or Float64) at the end of block `p`, inserting
// what it needs there. `newphi` maps a converted phi to its new phi.
ReprUnboxed(g: mut helios_ir.Graph, x: helios_ir.NodeId, rep: helios_ir.Rep, p: helios_ir.BlockId, newphi: []helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    if int(x) < newphi.Len() && newphi[int(x)] != helios_ir.NoNode {
        np := newphi[int(x)]
        if g.RepOf(np) == rep {
            return np
        }
        if rep == helios_ir.Rep.Float64 {
            // An Int32 phi into a Float64 phi.
            return try ReprAtEnd(g, p, helios_ir.Op.Int32ToFloat64, helios_ir.Rep.Float64, 0, [np][..])
        }
        // A Float64 phi into an Int32 phi (proved Int32 on this edge by a check): the tagged unbox below, behind
        // that check, never a truncation.
    }
    nd := g.NodeAt(x)
    op := nd.op
    imm := nd.imm
    if op == helios_ir.Op.BoxInt32 || (op == helios_ir.Op.BoxFloat64 && rep == helios_ir.Rep.Float64) ||
        (op == helios_ir.Op.BoxBit && rep == helios_ir.Rep.Bit) {
        y := g.Input(x, 0)
        if op == helios_ir.Op.BoxInt32 && rep == helios_ir.Rep.Float64 {
            return try ReprAtEnd(g, p, helios_ir.Op.Int32ToFloat64, helios_ir.Rep.Float64, 0, [y][..])
        }
        return y
    }
    if op == helios_ir.Op.ConstTagged && word.IsInt32(imm) && (rep == helios_ir.Rep.Int32 || rep == helios_ir.Rep.Float64) {
        i := word.UnboxInt32(imm)
        if rep == helios_ir.Rep.Int32 {
            return try ReprAtEnd(g, p, helios_ir.Op.ConstInt32, rep, u64(Trunc[u32](i)), helios_ir.NoInputs)
        }
        return try ReprAtEnd(g, p, helios_ir.Op.ConstFloat64, rep, f64(i).Bits(), helios_ir.NoInputs)
    }
    if op == helios_ir.Op.ConstTagged && word.IsDouble(imm) && rep == helios_ir.Rep.Float64 {
        return try ReprAtEnd(g, p, helios_ir.Op.ConstFloat64, rep, word.UnboxDouble(imm).Bits(), helios_ir.NoInputs)
    }
    if op == helios_ir.Op.ConstTagged && word.IsBoolean(imm) && rep == helios_ir.Rep.Bit {
        bit: u64 = if imm == word.True { 1 } else { 0 }
        return try ReprAtEnd(g, p, helios_ir.Op.ConstBit, rep, bit, helios_ir.NoInputs)
    }
    unbox := match rep {
        .Int32 { helios_ir.Op.UnboxInt32 }
        .Bit { helios_ir.Op.UnboxBit }
        _ { helios_ir.Op.UnboxFloat64 }
    }
    return try ReprAtEnd(g, p, unbox, rep, 0, [x][..])
}

// Fills new phi `np` of converted phi `old`: one unboxed operand per predecessor edge. Edges from unreachable
// predecessors take the same form; their code never runs.
ReprFillPhi(g: mut helios_ir.Graph, old: helios_ir.NodeId, np: helios_ir.NodeId, newphi: []helios_ir.NodeId): layout.CompileError!void {
    b := g.NodeAt(old).block
    rep := g.RepOf(np)
    for k in 0..g.InputCount(old) {
        if k >= g.Preds(b).Len() {
            // A phi with more operands than edges is malformed: CheckPhiArity's finding, not this pass's.
            break
        }
        p := g.Preds(b)[k]
        x := g.Input(old, k)
        if x == helios_ir.NoNode {
            continue
        }
        v := try ReprUnboxed(g, x, rep, p, newphi)
        try g.SetInput(np, k, v)
    }
}

// Replaces converted phi `old` by a box of its new phi `np` at the start of its block, and removes it.
ReprRetirePhi(g: mut helios_ir.Graph, old: helios_ir.NodeId, np: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    b := g.NodeAt(old).block
    box := match g.RepOf(np) {
        .Int32 { helios_ir.Op.BoxInt32 }
        .Bit { helios_ir.Op.BoxBit }
        _ { helios_ir.Op.BoxFloat64 }
    }
    t := try ReprAtStart(g, b, box, helios_ir.Rep.Tagged, [np][..])
    try g.ReplaceUses(old, t)
    try g.Remove(old)
    return t
}

// Folds unbox node `n` of a box: `UnboxInt32(BoxInt32(y))`, `UnboxFloat64(BoxFloat64(y))`, `UnboxBit(BoxBit(y))`,
// and `ToBoolean(BoxBit(y))` are `y`, and `UnboxFloat64(BoxInt32(y))` is `Int32ToFloat64(y)`. True when it folded.
ReprCancel(g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!bool {
    op := g.Op(n)
    if op != helios_ir.Op.UnboxInt32 && op != helios_ir.Op.UnboxFloat64 && op != helios_ir.Op.UnboxBit && op != helios_ir.Op.ToBoolean {
        return false
    }
    x := g.Input(n, 0)
    if x == helios_ir.NoNode {
        return false
    }
    xop := g.Op(x)
    y := if g.InputCount(x) == 1 { g.Input(x, 0) } else { helios_ir.NoNode }
    if y == helios_ir.NoNode {
        return false
    }
    if (op == helios_ir.Op.UnboxInt32 && xop == helios_ir.Op.BoxInt32) ||
        (op == helios_ir.Op.UnboxFloat64 && xop == helios_ir.Op.BoxFloat64) ||
        ((op == helios_ir.Op.UnboxBit || op == helios_ir.Op.ToBoolean) && xop == helios_ir.Op.BoxBit) {
        try g.ReplaceUses(n, y)
        try g.Remove(n)
        return true
    }
    if op == helios_ir.Op.UnboxFloat64 && xop == helios_ir.Op.BoxInt32 {
        try g.SetOp(n, helios_ir.Op.Int32ToFloat64)
        try g.SetInput(n, 0, y)
        return true
    }
    return false
}
