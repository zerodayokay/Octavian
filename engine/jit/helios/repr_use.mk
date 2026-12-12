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
    rk := kind & TypedKindRawMask
    return rk == 12 || rk == 13 || rk == 15 || rk == 16 || rk == 17 || rk == 18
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

// True when operand `k` of `u` passes its value on unchanged without crossing a `Phi` cycle, for bounded DAG
// truncation propagation.
ReprPassesOnNoPhi(g: &helios_ir.Graph, u: helios_ir.NodeId, k: int): bool {
    return match g.Op(u) {
        .Copy | .BoxInt32 | .UnboxInt32 { k == 0 }
        .Select { k == 1 || k == 2 }
        _ { false }
    }
}

// Maximum exact integer magnitude in IEEE-754 double (`2^53`) and worst-case signed int32 magnitude (`2^31`).
const ReprMaxExactDouble: u64 = 9_007_199_254_740_992
const ReprMaxInt32Mag: u64 = 2_147_483_648
const ReprMaxTruncRounds: int = 8

// Computes an upper bound on the exact integer magnitude of node `n` if `n` and its acyclic arithmetic ancestors
// compute in exact IEEE-754 integer arithmetic instead of throwing on 32-bit overflow. Never crosses `Phi` nodes
// so cycles are impossible; sets `can_absorb[n]` iff `n` is a wrappable checked arithmetic op whose result stays
// within `2^53` even when its candidate ancestors also wrap.
ReprCalcExactMag(g: &helios_ir.Graph, n: helios_ir.NodeId, state: mut []u8, cand_mag: mut []u64, can_absorb: mut []bool): u64 {
    if n == helios_ir.NoNode || int(n) >= state.Len() || !helios_ir.IsLiveNode(g, n) {
        return ReprMaxInt32Mag
    }
    st := state[int(n)]
    if st == 2 {
        return cand_mag[int(n)]
    }
    if st == 1 {
        return ReprMaxInt32Mag
    }
    state[int(n)] = 1
    var mag := ReprMaxInt32Mag
    match g.Op(n) {
        .ConstInt32 {
            ci := i64(Trunc[i32](g.NodeAt(n).imm))
            mag = if ci < 0 { Cast[u64](-ci) } else { Cast[u64](ci) }
        }
        .Copy | .BoxInt32 | .UnboxInt32 {
            if g.InputCount(n) >= 1 {
                mag = ReprCalcExactMag(g, g.Input(n, 0), state, cand_mag, can_absorb)
            }
        }
        .Select {
            if g.InputCount(n) >= 3 {
                m1 := ReprCalcExactMag(g, g.Input(n, 1), state, cand_mag, can_absorb)
                m2 := ReprCalcExactMag(g, g.Input(n, 2), state, cand_mag, can_absorb)
                mag = if m1 > m2 { m1 } else { m2 }
            }
        }
        .Int32AddChecked | .Int32SubChecked {
            if g.InputCount(n) == 2 {
                ma := ReprCalcExactMag(g, g.Input(n, 0), state, cand_mag, can_absorb)
                mb := ReprCalcExactMag(g, g.Input(n, 1), state, cand_mag, can_absorb)
                if ma <= ReprMaxExactDouble && mb <= ReprMaxExactDouble - ma {
                    mag = ma + mb
                    can_absorb[int(n)] = true
                }
            }
        }
        .Int32MulChecked {
            if g.InputCount(n) == 2 {
                a := g.Input(n, 0)
                b := g.Input(n, 1)
                ma := ReprCalcExactMag(g, a, state, cand_mag, can_absorb)
                mb := ReprCalcExactMag(g, b, state, cand_mag, can_absorb)
                // Only propagate truncation through constant-multiplier multiplies whose exact product stays <= 2^53.
                has_small := ReprSmallConst(g, a) || ReprSmallConst(g, b)
                if has_small && ma <= ReprMaxExactDouble && mb <= ReprMaxExactDouble && (mb == 0 || ma <= ReprMaxExactDouble / mb) {
                    mag = ma * mb
                    can_absorb[int(n)] = true
                }
            }
        }
        _ {}
    }
    cand_mag[int(n)] = mag
    state[int(n)] = 2
    return mag
}

// Marks `n` false in `out` and pushes it to `work`, once.
ReprClearBool(n: helios_ir.NodeId, out: mut []bool, work: mut List[helios_ir.NodeId]): layout.CompileError!void {
    if !out[int(n)] {
        return
    }
    out[int(n)] = false
    work.Push(n) else { fail LatOom() }
}

// Iteratively propagates 32-bit truncation through acyclic bounded (`<= 2^53`) chains of `Int32AddChecked`,
// `Int32SubChecked`, and small-constant `Int32MulChecked` into `trunc_out`. As each outer checked op becomes
// wrapped (pure), its frame state disappears, unblocking earlier nodes in the same expression tree (e.g.
// `((s + i * 3) - (i >> 1)) | 0`). Never propagates across `Phi` nodes.
ReprBoundedTruncPropagate(a: &Arena, g: &helios_ir.Graph, nn: int, proven: []bool, trunc_out: mut []bool): layout.CompileError!void {
    if nn == 0 {
        return
    }
    var state := a.Slice[u8](nn) else { fail LatOom() }
    var cand_mag := a.Slice[u64](nn) else { fail LatOom() }
    var can_absorb := a.Slice[bool](nn) else { fail LatOom() }
    var wrapped := a.Slice[bool](nn) else { fail LatOom() }
    var any_wrapped := false
    for i in 0..nn {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) {
            _ = ReprCalcExactMag(g, n, state, cand_mag, can_absorb)
            if trunc_out[i] && ReprWrapOf(g, n).IsSome() {
                wrapped[i] = true
                any_wrapped = true
            }
        }
    }
    if !any_wrapped {
        return
    }
    var obs := a.Slice[bool](nn) else { fail LatOom() }
    var fs_done := a.Slice[bool](g.FrameStateCount()) else { fail LatOom() }
    var next_trunc := a.Slice[bool](nn) else { fail LatOom() }
    var work := List[helios_ir.NodeId].New(a)
    for _ in 0..ReprMaxTruncRounds {
        obs.Fill(false)
        fs_done.Fill(false)
        for i in 0..nn {
            u := Trunc[u32](i)
            if !helios_ir.IsLiveNode(g, u) || proven[i] || wrapped[i] {
                continue
            }
            nd := g.NodeAt(u)
            if nd.frame_state == helios_ir.NoFrameState || !helios_ir.Info(nd.op).CanExit() {
                continue
            }
            var fs := nd.frame_state
            for fs != helios_ir.NoFrameState && !fs_done[int(fs)] {
                fs_done[int(fs)] = true
                for k in 0..int(g.FrameStateAt(fs).nvalues) {
                    v := g.FrameStateValue(fs, k)
                    if v != helios_ir.NoNode && int(v) < nn {
                        obs[int(v)] = true
                    }
                }
                fs = g.FrameStateAt(fs).parent
            }
        }
        next_trunc.Fill(true)
        work.Clear()
        for i in 0..nn {
            u := Trunc[u32](i)
            if !helios_ir.IsLiveNode(g, u) {
                next_trunc[i] = false
                continue
            }
            if obs[i] {
                try ReprClearBool(u, next_trunc, mut work)
            }
            if proven[i] {
                continue
            }
            absorbs := wrapped[i] && can_absorb[i]
            for k in 0..g.InputCount(u) {
                x := g.Input(u, k)
                if x == helios_ir.NoNode || int(x) >= nn || !helios_ir.IsLiveNode(g, x) {
                    continue
                }
                if !ReprTruncates(g, u, k) && !absorbs && !ReprPassesOnNoPhi(g, u, k) {
                    try ReprClearBool(x, next_trunc, mut work)
                }
            }
        }
        for v := work.Pop() {
            for k in 0..g.InputCount(v) {
                x := g.Input(v, k)
                if x != helios_ir.NoNode && int(x) < nn && ReprPassesOnNoPhi(g, v, k) {
                    try ReprClearBool(x, next_trunc, mut work)
                }
            }
        }
        var newly := 0
        for i in 0..nn {
            if !wrapped[i] && next_trunc[i] && can_absorb[i] && ReprWrapOf(g, Trunc[u32](i)).IsSome() {
                wrapped[i] = true
                trunc_out[i] = true
                newly += 1
            }
        }
        if newly == 0 {
            break
        }
    }
}

ReprEncodingMark(n: helios_ir.NodeId, sensitive: mut []bool, work: mut List[helios_ir.NodeId]): layout.CompileError!void {
    if int(n) < sensitive.Len() && !sensitive[int(n)] {
        sensitive[int(n)] = true
        work.Push(n) else { fail LatOom() }
    }
}
