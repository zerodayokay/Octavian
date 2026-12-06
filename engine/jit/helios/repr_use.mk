// Why: Int32 arithmetic can wrap instead of checking overflow when all uses truncate, and *, /, %, and neg can omit -0 guards when no use distinguishes -0 from 0.
// What: ReprTruncates, ReprModularKind, ReprIgnoresSign, ReprPassesOn, ReprHarmless, ReprGfp, ReprNoEncodingUses, ReprEncodingUses, and ReprEncodingMark.
// How: Computes two greatest fixpoints over the use graph, propagating non-truncation and -0 sensitivity backward through phis, copies, selects, boxes, and unboxes, while treating any live exit frame-state mention as sensitive.

import helios_ir
import layout

// True when operand `k` of `u` reads only the int32 bits of its value (truncating uses: the bitwise
// operators, which apply ToInt32, and stores to the integer typed arrays, which take the value modulo their width).
ReprTruncates(g: &helios_ir.Graph, u: helios_ir.NodeId, k: int): bool {
    return match g.Op(u) {
        .Int32And | .Int32Or | .Int32Xor | .Int32Not | .Int32Shl | .Int32Sar | .Int32Shr { true }
        .StoreTypedArray { k == 2 && ReprModularKind(g.NodeAt(u).imm) }
        _ { false }
    }
}

// True for the typed elements kinds whose stores wrap: Int8, Uint8, Int16, Uint16, Int32, Uint32;
// not Uint8Clamped, which clamps.
ReprModularKind(kind: u64): bool {
    return kind == 12 || kind == 13 || kind == 15 || kind == 16 || kind == 17 || kind == 18
}

// True when operand `k` of `u` reads its value as an int32 whose sign of zero does not matter (beyond truncation):
// the int32 comparisons and fit predicates, an index, a switch key.
ReprIgnoresSign(g: &helios_ir.Graph, u: helios_ir.NodeId, k: int): bool {
    return match g.Op(u) {
        .Int32Eq | .Int32Ne | .Int32Lt | .Int32Le | .Int32AddFits | .Int32SubFits | .Int32MulFits { true }
        .CheckBounds | .Switch { k == 0 }
        .LoadElement | .StoreElement { k == 1 }
        _ { false }
    }
}

// True when operand `k` of `u` passes its value on unchanged, so the use is as harmless as `u`'s own uses.
ReprPassesOn(g: &helios_ir.Graph, u: helios_ir.NodeId, k: int): bool {
    return match g.Op(u) {
        .Phi { true }
        .Copy | .BoxInt32 | .UnboxInt32 { k == 0 }
        .Select { k == 1 || k == 2 }
        _ { false }
    }
}

// True when operand `k` of `u` is harmless in mode `sign` (false: only truncation; true: truncation or a use that
// ignores the sign of zero).
ReprHarmless(g: &helios_ir.Graph, u: helios_ir.NodeId, k: int, sign: bool): bool {
    return ReprTruncates(g, u, k) || (sign && ReprIgnoresSign(g, u, k))
}

/// One greatest fixpoint of the file comment's kind, stepped: `out[n]` ends true when every use of `n` is harmless
/// in mode `sign`. One unit of budget is one node seeded (its operand uses, O(operands)) or one false propagated;
/// it needs no use index, since a use is read from its user's operands.
view struct ReprGfp {
    sign: bool
    seeding: bool
    cursor: int
    out: mut []bool
    work: List[helios_ir.NodeId]
}

// A fixpoint over `nn` nodes in mode `sign`, in `a`.
ReprGfp.New(a: &Arena, nn: int, sign: bool): layout.CompileError!ReprGfp from a {
    var out := a.Slice[bool](nn) else { fail LatOom() }
    out.Fill(true)
    return ReprGfp(sign: sign, seeding: true, cursor: 0, out: out, work: List[helios_ir.NodeId].New(a))
}

// Marks `n` not harmless and queues it, once.
ReprGfp.Clear(mut self, n: helios_ir.NodeId): layout.CompileError!void {
    if !self.out[int(n)] {
        return
    }
    self.out[int(n)] = false
    self.work.Push(n) else { fail LatOom() }
}

// Does one unit; true when the fixpoint is reached. `observed[n]` says a live exit's frame state names `n`, and
// `proven[u]` that `u` is a check the lattice proves, which never exits and defines nothing, so its operand use is
// harmless.
ReprGfp.Unit(mut self, g: &helios_ir.Graph, observed: []bool, proven: []bool): layout.CompileError!bool {
    if self.seeding {
        if self.cursor == self.out.Len() {
            self.seeding = false
            return false
        }
        u := Trunc[u32](self.cursor)
        self.cursor += 1
        if !helios_ir.IsLiveNode(g, u) {
            // A removed node is no value and uses nothing: it is not harmless, but it passes nothing on.
            self.out[int(u)] = false
            return false
        }
        if observed[int(u)] {
            try self.Clear(u)
        }
        if proven[int(u)] {
            return false
        }
        // Each operand `u` uses in a way that is neither harmless nor passed on is not harmless.
        for k in 0..g.InputCount(u) {
            x := g.Input(u, k)
            if x == helios_ir.NoNode || int(x) >= self.out.Len() || !helios_ir.IsLiveNode(g, x) {
                continue
            }
            if !ReprHarmless(g, u, k, self.sign) && !ReprPassesOn(g, u, k) {
                try self.Clear(x)
            }
        }
        return false
    }
    // Propagate: a value passed on to a node that is not harmless is not harmless either.
    v := self.work.Pop() else { return true }
    for k in 0..g.InputCount(v) {
        x := g.Input(v, k)
        if x != helios_ir.NoNode && int(x) < self.out.Len() && ReprPassesOn(g, v, k) {
            try self.Clear(x)
        }
    }
    return false
}

// A mixed Number phi cannot re-encode its int32 inputs if a later use distinguishes an int32 word from a double.
// Seed those uses, then walk through the nodes that forward tagged words. O(nodes + operands) once, on demand.
const ReprNoEncodingUses: []bool = []

ReprEncodingUses(g: &helios_ir.Graph, a: &Arena): layout.CompileError![]bool from a {
    var sensitive := a.Slice[bool](g.NodeCount()) else { fail LatOom() }
    var work := List[helios_ir.NodeId].New(a)
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) {
            continue
        }
        nd := g.NodeAt(n)
        tag_test := (nd.op == helios_ir.Op.CheckTag || nd.op == helios_ir.Op.TagTest) &&
            (nd.imm == u64(u8(helios_ir.TagKind.Int32)) || nd.imm == u64(u8(helios_ir.TagKind.Double)))
        if tag_test || nd.op == helios_ir.Op.TaggedEq {
            for k in 0..g.InputCount(n) {
                try ReprEncodingMark(g.Input(n, k), sensitive, mut work)
            }
        }
    }
    for v := work.Pop() {
        for k in 0..g.InputCount(v) {
            forwards := match g.Op(v) {
                .Phi { true }
                .Copy | .Refine { k == 0 }
                .Select { k != 0 }
                _ { false }
            }
            if forwards {
                try ReprEncodingMark(g.Input(v, k), sensitive, mut work)
            }
        }
    }
    return sensitive[..]
}

ReprEncodingMark(n: helios_ir.NodeId, sensitive: mut []bool, work: mut List[helios_ir.NodeId]): layout.CompileError!void {
    if int(n) < sensitive.Len() && !sensitive[int(n)] {
        sensitive[int(n)] = true
        work.Push(n) else { fail LatOom() }
    }
}
