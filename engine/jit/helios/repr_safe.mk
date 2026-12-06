// Why: BoxFloat64 only needs NaN canonicalization when its operand might be a non-canonical NaN; proving safe doubles eliminates canonicalization overhead.
// What: ReprFacts (Of, Safe, Canonicalizes) and ReprSafePass (New, Unit, Drop).
// How: Runs a greatest fixpoint over Float64 nodes: starts with all nodes safe except unsafe loads/calls/non-SSE ops, propagates unsafety through phis/copies/selects/SSE arithmetic, and ensures StoreTypedArray always canonicalizes.

import helios_ir
import layout

/// J6's facts of a graph: a bit per node id, true when the node's double value is proved safe (V10).
export view struct ReprFacts {
    safe: []bool
}

/// Facts from a bit per node id (the representation pass's result, and the verifier's tests' seeded claims).
export ReprFacts.Of(safe: []bool): ReprFacts from safe {
    return ReprFacts(safe: safe)
}

/// True when node `n`'s double value is proved safe; false for a node made after the facts were computed.
export ReprFacts.Safe(&self, n: helios_ir.NodeId): bool {
    return int(n) < self.safe.Len() && self.safe[int(n)]
}

/// True when node `n`, a `BoxFloat64` or a float `StoreTypedArray`, must canonicalize its double (J6): a box whose
/// operand is not proved safe (V1 allows both canonical NaNs in a box), and every store (J6 allows only
/// `FFF8_0000_0000_0000` in memory; see the file comment).
export ReprFacts.Canonicalizes(&self, g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    if g.Op(n) != helios_ir.Op.BoxFloat64 || g.InputCount(n) != 1 {
        return true
    }
    return !self.Safe(g.Input(n, 0))
}

// How V10 decides a Float64 node from its op alone.
enum ReprSafeRule {
    // Safe whatever its operands are.
    Source
    // Safe when every Float64 operand is safe.
    Propagates
    // Never safe.
    Unsafe
}

// V10's rule for node `n` (a Float64 node; any other is `Unsafe`).
ReprSafeRuleOf(g: &helios_ir.Graph, n: helios_ir.NodeId): ReprSafeRule {
    if g.RepOf(n) != helios_ir.Rep.Float64 {
        return ReprSafeRule.Unsafe
    }
    return match g.Op(n) {
        .UnboxFloat64 | .Int32ToFloat64 | .Uint32ToFloat64 { ReprSafeRule.Source }
        .ConstFloat64 { if ReprSafeBits(g.NodeAt(n).imm) { ReprSafeRule.Source } else { ReprSafeRule.Unsafe } }
        .Float64Add | .Float64Sub | .Float64Mul | .Float64Div | .Float64Sqrt | .Float64Neg | .Float64Abs { ReprSafeRule.Propagates }
        .Float64Min | .Float64Max | .Phi | .Copy | .Select { ReprSafeRule.Propagates }
        _ { ReprSafeRule.Unsafe }
    }
}

// True when double bits `bits` are safe (V1): not a NaN, or one of the two canonical NaNs.
ReprSafeBits(bits: u64): bool {
    nan := (bits & 0x7FF0_0000_0000_0000) == 0x7FF0_0000_0000_0000 && (bits & 0x000F_FFFF_FFFF_FFFF) != 0
    return !nan || bits == 0xFFF8_0000_0000_0000 || bits == 0x7FF8_0000_0000_0000
}

// True when operand `k` of propagator `n` is one of the values its safety depends on (a `Select`'s condition is not).
ReprSafeOperand(g: &helios_ir.Graph, n: helios_ir.NodeId, k: int): bool {
    return !(g.Op(n) == helios_ir.Op.Select && k == 0)
}

/// The J6 facts, stepped: one unit is one node seeded or one unsafe value propagated to its users.
view struct ReprSafePass {
    seeding: bool
    cursor: int
    safe: mut []bool
    work: List[helios_ir.NodeId]
}

// A fixpoint over `nn` nodes, in `a`.
ReprSafePass.New(a: &Arena, nn: int): layout.CompileError!ReprSafePass from a {
    var safe := a.Slice[bool](nn) else { fail LatOom() }
    return ReprSafePass(seeding: true, cursor: 0, safe: safe, work: List[helios_ir.NodeId].New(a))
}

// Does one unit; true when done. `uses` covers the nodes below `uses_len`, which every Float64 node is.
ReprSafePass.Unit(mut self, g: &helios_ir.Graph, uses: &helios_ir.UseIndex, uses_len: int): layout.CompileError!bool {
    if self.seeding {
        if self.cursor == self.safe.Len() {
            self.seeding = false
            return false
        }
        n := Trunc[u32](self.cursor)
        self.cursor += 1
        if !helios_ir.IsLiveNode(g, n) {
            return false
        }
        rule := ReprSafeRuleOf(g, n)
        if rule == ReprSafeRule.Unsafe {
            return false
        }
        self.safe[int(n)] = true
        if rule == ReprSafeRule.Propagates && !ReprSafeOperandsKnown(g, n) {
            try self.Drop(n)
        }
        return false
    }
    // An unsafe value makes each propagator that reads it unsafe. A propagator is pure, so it names `v` by an
    // operand, never by a frame state; and `v`, a double, is never a `Select`'s condition (a Bit).
    v := self.work.Pop() else { return true }
    if int(v) >= uses_len {
        return false
    }
    for u in uses.Users(v) {
        if int(u) < self.safe.Len() && ReprSafeRuleOf(g, u) == ReprSafeRule.Propagates {
            try self.Drop(u)
        }
    }
    return false
}

// True when every operand propagator `n`'s safety depends on is a Float64 node (any other makes it unsafe).
ReprSafeOperandsKnown(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    for k in 0..g.InputCount(n) {
        x := g.Input(n, k)
        if ReprSafeOperand(g, n, k) && (x == helios_ir.NoNode || ReprSafeRuleOf(g, x) == ReprSafeRule.Unsafe) {
            return false
        }
    }
    return true
}

// Marks `n` unsafe and queues it, once.
ReprSafePass.Drop(mut self, n: helios_ir.NodeId): layout.CompileError!void {
    if !self.safe[int(n)] {
        return
    }
    self.safe[int(n)] = false
    self.work.Push(n) else { fail LatOom() }
}
