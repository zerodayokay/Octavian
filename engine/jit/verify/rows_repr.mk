// Why: representation selection must justify non-canonical BoxFloat64 nodes and guard every Unbox op.
//
// What: ReprRow, ReprFinding, VerifyRepr, FirstReprFinding, CheckBoxFloat64, and CheckUnboxes.
//
// How: CheckBoxFloat64 validates ReprFacts not-NaN claims inductively against safe sources and
// propagators; CheckUnboxes proves each UnboxInt32/UnboxFloat64 via LatTypes, CheckTag, or TagTest Branch.

import helios
import helios_ir
import layout

/// A row of this file.
export enum ReprRow {
    /// J6: a double claimed safe is not proved safe by V10's rules.
    BoxFloat64
    /// 5.5: an unbox is not behind a check that proves its operand's tag.
    Unbox
}

/// One finding of this file's rows: the row, the node at fault and its block.
export struct ReprFinding {
    /// The row that failed.
    export row: ReprRow
    /// The node at fault.
    export node: helios_ir.NodeId
    /// Its block (`helios_ir.NoBlock` when detached).
    export block: helios_ir.BlockId
}

// A finding of `row` at `n`.
ReprAt(g: &helios_ir.Graph, row: ReprRow, n: helios_ir.NodeId): ?ReprFinding {
    return some(ReprFinding(row: row, node: n, block: g.NodeAt(n).block))
}

/// Runs both rows over `g` with the types and J6 facts the representation pass left, and fails with
/// `CompileError.Verify` at the first finding.
export VerifyRepr(g: &helios_ir.Graph, types: &helios.LatTypes, facts: &helios.ReprFacts, a: &Arena): layout.CompileError!void {
    f := try FirstReprFinding(g, types, facts, a)
    if f.IsSome() {
        fail layout.CompileError.Verify()
    }
}

/// The first finding of J6's row, then of the conversion row, or none.
export FirstReprFinding(g: &helios_ir.Graph, types: &helios.LatTypes, facts: &helios.ReprFacts, a: &Arena): layout.CompileError!?ReprFinding {
    if f := CheckBoxFloat64(g, facts) {
        return some(f)
    }
    return try CheckUnboxes(g, types, a)
}

// V10's rule for node `n`, by this row: 0 never safe, 1 a safe source, 2 safe when its doubles are.
ReprV10(g: &helios_ir.Graph, n: helios_ir.NodeId): u8 {
    if g.RepOf(n) != helios_ir.Rep.Float64 {
        return 0
    }
    return match g.Op(n) {
        // An unboxed boxed double (V1 holds for it), an int32 or uint32 converted to double.
        .UnboxFloat64 | .Int32ToFloat64 | .Uint32ToFloat64 { 1 }
        // A constant whose bits are not a NaN, or one of the two canonical NaNs.
        .ConstFloat64 { if ReprCanonicalBits(g.NodeAt(n).imm) { 1 } else { 0 } }
        // SSE arithmetic over safe operands gives a safe result (V10); so do the merges.
        .Float64Add | .Float64Sub | .Float64Mul | .Float64Div | .Float64Sqrt | .Float64Neg | .Float64Abs { 2 }
        .Float64Min | .Float64Max | .Phi | .Copy | .Select { 2 }
        // Loads (V9), calls, and the ops a lowering may compute in Mk code.
        _ { 0 }
    }
}

// True when `bits` is not a NaN, or is `FFF8_0000_0000_0000` or `7FF8_0000_0000_0000` (01 V1).
ReprCanonicalBits(bits: u64): bool {
    exp := (bits >> 52) & 0x7FF
    frac := bits & 0x000F_FFFF_FFFF_FFFF
    return exp != 0x7FF || frac == 0 || bits == 0xFFF8_0000_0000_0000 || bits == 0x7FF8_0000_0000_0000
}

/// J6's row: every node the facts claim safe is justified by the non-NaN propagation rules from its operands' claims, so
/// every `BoxFloat64` either canonicalizes or boxes a safe double.
export CheckBoxFloat64(g: &helios_ir.Graph, facts: &helios.ReprFacts): ?ReprFinding {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) || !facts.Safe(n) {
            continue
        }
        rule := ReprV10(g, n)
        if rule == 0 {
            return ReprAt(g, ReprRow.BoxFloat64, n)
        }
        if rule == 1 {
            continue
        }
        for k in 0..g.InputCount(n) {
            // A Select's condition is not one of its doubles.
            if g.Op(n) == helios_ir.Op.Select && k == 0 {
                continue
            }
            x := g.Input(n, k)
            if x == helios_ir.NoNode || !facts.Safe(x) {
                return ReprAt(g, ReprRow.BoxFloat64, n)
            }
        }
    }
    return none
}

// The tag kinds an unbox needs its operand to have: Int32 for `UnboxInt32`, Number for `UnboxFloat64`.
ReprNeeds(op: helios_ir.Op): u16 {
    return if op == helios_ir.Op.UnboxInt32 { helios.LatInt32 } else { helios.LatNumber }
}

// The kinds a `CheckTag` or `TagTest` immediate proves, or every kind for one that proves no number class.
ReprTagProves(imm: u64): u16 {
    if imm > 0xFF || int(Trunc[u8](imm)) >= helios_ir.TagKindCount {
        return helios.LatAny
    }
    return match Cast[helios_ir.TagKind](Trunc[u8](imm)) {
        .Int32 { helios.LatInt32 }
        .Double { helios.LatFloat64 }
        .Number { helios.LatNumber }
        _ { helios.LatAny }
    }
}

/// The conversion row: every live placed `UnboxInt32` and `UnboxFloat64` of a reachable block has an
/// operand that the lattice types as an int32 (a number), or that a dominating `CheckTag`, or the true edge of a
/// dominating `Branch` on a `TagTest`, proves so. O(nodes + operands) for the orders and the use index, then per
/// unbox O(users of its operand + the dominator path from the unbox up to its operand's block); allocates in `a`.
export CheckUnboxes(g: &helios_ir.Graph, types: &helios.LatTypes, a: &Arena): layout.CompileError!?ReprFinding {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    pos := try helios_ir.ComputePositions(g, a)
    uses := try helios_ir.BuildUseIndex(g, a)
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        op := g.Op(n)
        if (op != helios_ir.Op.UnboxInt32 && op != helios_ir.Op.UnboxFloat64) || !helios_ir.IsLiveNode(g, n) || g.IsFloating(n) {
            continue
        }
        if !rpo.Reachable(g.NodeAt(n).block) {
            continue
        }
        if g.InputCount(n) != 1 || g.Input(n, 0) == helios_ir.NoNode || g.IsDead(g.Input(n, 0)) {
            // No live operand: nothing proves it (the SSA rows name the operand fault too).
            return ReprAt(g, ReprRow.Unbox, n)
        }
        x := g.Input(n, 0)
        need := ReprNeeds(op)
        k := types.TypeOf(x).kinds
        if k != 0 && (k & ~need) == 0 {
            continue
        }
        if ReprCheckedBefore(g, &dom, pos, &uses, x, n, need) || ReprBranchedBefore(g, &dom, x, n, need) {
            continue
        }
        return ReprAt(g, ReprRow.Unbox, n)
    }
    return none
}

// True when a placed `CheckTag` on `x` proving `need` dominates `n`.
ReprCheckedBefore(g: &helios_ir.Graph, dom: &helios_ir.DomTree, pos: []u32, uses: &helios_ir.UseIndex, x: helios_ir.NodeId, n: helios_ir.NodeId, need: u16): bool {
    for c in uses.Users(x) {
        if g.Op(c) != helios_ir.Op.CheckTag || g.Input(c, 0) != x {
            continue
        }
        if (ReprTagProves(g.NodeAt(c).imm) & ~need) == 0 && helios_ir.NodeDominates(g, dom, pos, c, n) {
            return true
        }
    }
    return false
}

// True when a block on `n`'s dominator chain is the true successor, and only successor edge, of a `Branch` on
// `TagTest(x)` proving `need`. The walk stops at `x`'s block: a `TagTest` of `x` lies at or below it, and a block
// whose one predecessor ends in that branch lies strictly below it.
ReprBranchedBefore(g: &helios_ir.Graph, dom: &helios_ir.DomTree, x: helios_ir.NodeId, n: helios_ir.NodeId, need: u16): bool {
    top := g.NodeAt(x).block
    var s := g.NodeAt(n).block
    for s != helios_ir.NoBlock && s != top {
        preds := g.Preds(s)
        if preds.Len() == 1 {
            p := preds[0]
            t := g.Terminator(p)
            if t != helios_ir.NoNode && g.Op(t) == helios_ir.Op.Branch && g.Succs(p)[0] == s && g.Succs(p)[1] != s {
                c := g.Input(t, 0)
                if c != helios_ir.NoNode && g.Op(c) == helios_ir.Op.TagTest && g.Input(c, 0) == x && (ReprTagProves(g.NodeAt(c).imm) & ~need) == 0 {
                    return true
                }
            }
        }
        if s == helios_ir.EntryBlock {
            return false
        }
        s = dom.Idom(s)
    }
    return false
}
