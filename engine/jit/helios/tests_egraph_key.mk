// Why: E-graph hash-consing must distinguish representation and full 64-bit immediate payloads while remaining sound if operand roots union after hashing.
// What: Two unit tests (EgTestConst, EgTestJoinXor) verifying full key equality and post-hash union soundness.
// How: Tests Copy across Tagged/Int32, 64-bit immediate bit differences, distinct NaN payloads, and unions that shift operand roots after initial insertion.

import helios_ir
import layout

// Makes a constant of op `op` (representation `rep`) with immediate `imm`.
EgTestConst(eg: mut Egraph, op: helios_ir.Op, rep: helios_ir.Rep, imm: u64): layout.CompileError!EgraphId {
    return try eg.Make(op, rep, imm, EgraphNoArgs)
}

test "L7-03 e-graph key: the representation, all 64 immediate bits and a double's bit pattern are in it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var eg := try Egraph.WithLimit(&arena, 0, 64, EgTestNoRules)
    // `Copy` chooses its representation per node: one value copied as Tagged and as Int32 is two values. (A `Param`
    // is a leaf, never hash-consed: it is pinned at the entry.)
    x := try eg.MakeLeaf(0, helios_ir.Op.Param, helios_ir.Rep.Tagged)
    pt := try eg.Make(helios_ir.Op.Copy, helios_ir.Rep.Tagged, 0, [x][..])
    pi := try eg.Make(helios_ir.Op.Copy, helios_ir.Rep.Int32, 0, [x][..])
    pt2 := try eg.Make(helios_ir.Op.Copy, helios_ir.Rep.Tagged, 0, [x][..])
    Assert(pt != pi && pt == pt2)
    // Immediates equal in their low 32 bits, differing above them and in bit 63 alone.
    rw := helios_ir.Rep.Word64
    w0 := try EgTestConst(mut eg, helios_ir.Op.ConstWord64, rw, 5)
    w1 := try EgTestConst(mut eg, helios_ir.Op.ConstWord64, rw, 5 | (1 << 32))
    w2 := try EgTestConst(mut eg, helios_ir.Op.ConstWord64, rw, 5 | (1 << 63))
    Assert(w0 != w1 && w0 != w2 && w1 != w2)
    // Doubles by bit pattern: +0 and -0 are two constants, so are two NaN payloads; equal bits are one.
    rf := helios_ir.Rep.Float64
    pz := try EgTestConst(mut eg, helios_ir.Op.ConstFloat64, rf, 0)
    nz := try EgTestConst(mut eg, helios_ir.Op.ConstFloat64, rf, 0x8000_0000_0000_0000)
    n1 := try EgTestConst(mut eg, helios_ir.Op.ConstFloat64, rf, 0x7FF8_0000_0000_0000)
    n2 := try EgTestConst(mut eg, helios_ir.Op.ConstFloat64, rf, 0x7FF8_0000_0000_0001)
    n1again := try EgTestConst(mut eg, helios_ir.Op.ConstFloat64, rf, 0x7FF8_0000_0000_0000)
    Assert(pz != nz && n1 != n2 && n1 == n1again)
    // One immediate under two ops is two constants (the int32 and the word of 5).
    i5 := try EgTestConst(mut eg, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5)
    Assert(i5 != w0)
}

// Rewrites `Int32Xor(a, b)` to `a` and then to `b` (unsound by design): it joins three classes, so `b`'s root moves
// down to `a`'s after nodes over `b` were hashed.
EgTestJoinXor(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if eg.Op(n) != helios_ir.Op.Int32Xor {
        return
    }
    if try eg.Rewrite(n, eg.Arg(n, 0)) {
        _ = try eg.Rewrite(n, eg.Arg(n, 1))
    }
}

test "L7-03 e-graph key: a union that moves a root after hashing only loses sharing" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var eg := try Egraph.WithLimit(&arena, 0, 64, EgTestJoinXor)
    ri := helios_ir.Rep.Int32
    a := try eg.MakeLeaf(0, helios_ir.Op.UnboxInt32, ri)
    b := try eg.MakeLeaf(1, helios_ir.Op.UnboxInt32, ri)
    c := try eg.MakeLeaf(2, helios_ir.Op.UnboxInt32, ri)
    neg_b := try eg.Make(helios_ir.Op.Int32Neg, ri, 0, [b][..])
    Assert(eg.Find(b) == b)
    _ = try eg.Make(helios_ir.Op.Int32Xor, ri, 0, [a, b][..])
    // b's class now has a's root, below the root `neg_b` was hashed with.
    Assert(eg.Find(b) == a && eg.Same(a, b))
    // The same node made again is a second node: the old entry's hash used the old root (missed sharing).
    neg_b2 := try eg.Make(helios_ir.Op.Int32Neg, ri, 0, [b][..])
    Assert(neg_b2 != neg_b && eg.IsNode(neg_b2))
    // A congruent node over the new root finds the new entry: sharing through the class, by current roots.
    neg_a := try eg.Make(helios_ir.Op.Int32Neg, ri, 0, [a][..])
    Assert(neg_a == neg_b2)
    // A node over another class is never one of them.
    neg_c := try eg.Make(helios_ir.Op.Int32Neg, ri, 0, [c][..])
    Assert(neg_c != neg_b && neg_c != neg_b2 && !eg.Same(neg_c, neg_b))
}
