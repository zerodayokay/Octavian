// Why: E-graph unit and outcome tests need a small, sound, hand-written Int32 decision-tree matcher independent of the generated rule table.
// What: EgTestIsConst, EgTestOtherThanConst, EgTestMatch, and EgTestNoRules.
// How: Implements four sound Int32 identities (x+0, x*1, x-x, -(-x)) with commutative operand checks against Egraph's matcher interface, leaving Float64 and Word64 untouched.

import helios_ir
import layout

// True when some e-node of `c`'s class is the constant `op` of immediate `k`.
EgTestIsConst(eg: &Egraph, c: EgraphId, op: helios_ir.Op, k: u64): bool {
    var m := eg.FirstNode(c)
    for m != EgraphNone {
        if eg.Op(m) == op && eg.Imm(m) == k {
            return true
        }
        m = eg.NextNode(c, m)
    }
    return false
}

// The operand of a commutative `n` other than a constant `op` of immediate `k`, or `EgraphNone`. Both orders are
// tried: operands are stored lower root first when made, which says nothing about which one is the constant.
EgTestOtherThanConst(eg: &Egraph, n: EgraphId, op: helios_ir.Op, k: u64): EgraphId {
    if EgTestIsConst(eg, eg.Arg(n, 1), op, k) {
        return eg.Arg(n, 0)
    }
    if EgTestIsConst(eg, eg.Arg(n, 0), op, k) {
        return eg.Arg(n, 1)
    }
    return EgraphNone
}

// The four rules above.
EgTestMatch(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    match eg.Op(n) {
        .Int32Add {
            x := EgTestOtherThanConst(&*eg, n, helios_ir.Op.ConstInt32, 0)
            if x != EgraphNone {
                _ = try eg.Rewrite(n, x)
            }
        }
        .Int32Mul {
            x := EgTestOtherThanConst(&*eg, n, helios_ir.Op.ConstInt32, 1)
            if x != EgraphNone {
                _ = try eg.Rewrite(n, x)
            }
        }
        .Int32Sub {
            if eg.Same(eg.Arg(n, 0), eg.Arg(n, 1)) {
                zero := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, EgraphNoArgs)
                _ = try eg.Rewrite(n, zero)
            }
        }
        .Int32Neg {
            c := eg.Arg(n, 0)
            var m := eg.FirstNode(c)
            for m != EgraphNone {
                if eg.Op(m) == helios_ir.Op.Int32Neg {
                    if !try eg.Rewrite(n, eg.Arg(m, 0)) {
                        return
                    }
                }
                m = eg.NextNode(c, m)
            }
        }
        _ {}
    }
}

// A matcher with no rules.
EgTestNoRules(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    _ = eg
    _ = n
}
