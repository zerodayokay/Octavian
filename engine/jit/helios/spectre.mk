// Why: Speculative bounds-check bypass requires Spectre index-masking options, mask helpers, pass-preservation queries, and IR verifier enforcement across O1 and O2.
// What: PipelineOptions, SpectreCapacityMask, SpectreFindingKind, SpectreFinding, SpectreMatch, HeliosIsSpectreAccess, HeliosMatchSpectreMask, HeliosEmitSpectreConstMask, HeliosEmitSpectreCapMask, HeliosIsSpectreMaskNode, HeliosSpectreProtectedNodes, HeliosCheckSpectreMaskWithProofs, HeliosVerifySpectreMask, and HeliosVerifySpectreMaskWithProofs.
// How: Computes pow2_ceil(cap) - 1 masks and dynamic smear-chain masks, identifies protected mask/bounds-guard subgraphs for SkelSplit/LinConstFold/LICM, and verifies dominating bounds checks or BCE proofs for every indexed memory access.

import helios_ir
import layout
import oct_platform.vm

/// Compile options controlling Spectre hardening and data-cage masking in Helios O1 and O2 pipelines (07 12.2, 02 C9, L8-06).
export struct PipelineOptions {
    /// Enforce and preserve `pow2_ceil(cap) - 1` bounds-check index masking across O1 and O2 passes (default false).
    export spectre_index_mask: bool
    /// Cluster data-cage offset mask for J35 `Op.CageMask` (`02 C9`; `0` defaults to `vm.CompactDataMask`).
    export data_cage_mask: u64
}

/// Default Helios pipeline options (`spectre_index_mask: false`, `data_cage_mask: vm.CompactDataMask`).
export PipelineOptions.Default(): PipelineOptions {
    return PipelineOptions(spectre_index_mask: false, data_cage_mask: vm.CompactDataMask)
}

/// Returns a copy of `self` with `spectre_index_mask` set to `enabled`.
export PipelineOptions.WithSpectreIndexMask(self, enabled: bool): PipelineOptions {
    return PipelineOptions(spectre_index_mask: enabled, data_cage_mask: self.EffectiveDataCageMask())
}

/// Returns a copy of `self` with `data_cage_mask` set to `mask`.
export PipelineOptions.WithDataCageMask(self, mask: u64): PipelineOptions {
    return PipelineOptions(spectre_index_mask: self.spectre_index_mask, data_cage_mask: mask)
}

/// Returns the effective non-zero data-cage mask (`vm.CompactDataMask` when unset; `[B-1]`).
export PipelineOptions.EffectiveDataCageMask(&self): u64 {
    return if self.data_cage_mask != 0 { self.data_cage_mask } else { vm.CompactDataMask }
}

/// Computes `pow2_ceil(cap) - 1`, returning `0` when `cap <= 1`.
export SpectreCapacityMask(cap: u32): u32 {
    if cap <= 1 {
        return 0
    }
    var v := cap - 1
    v |= v >> 1
    v |= v >> 2
    v |= v >> 4
    v |= v >> 8
    v |= v >> 16
    return v
}

/// True when `imm` equals `pow2_ceil(cap) - 1` for some `cap: u32` (i.e., `0` or `2^k - 1` within 32 bits).
export SpectreIsValidConstMask(imm: u64): bool {
    if imm > 0xFFFF_FFFF {
        return false
    }
    return imm == 0 || (imm & (imm + 1)) == 0
}

/// Reason a Helios IR memory access failed Spectre index-mask verification.
export enum SpectreFindingKind: u8 {
    /// Index is not masked with a valid `pow2_ceil(cap) - 1` (or dynamic capacity smear) expression.
    UnmaskedAccess
    /// Mask is present, but no dominating bounds check (`CheckBounds`/`Guard`/BCE proof) guards the access.
    UnguardedAccess
    /// Mask node is placed before (or outside the dominance of) its bounds check.
    MaskBeforeGuard
}

/// One Spectre IR verifier finding.
export struct SpectreFinding {
    export kind: SpectreFindingKind
    export access: helios_ir.NodeId
    export node: helios_ir.NodeId
    export block: helios_ir.BlockId
}

/// Result of matching an IR Spectre index mask expression.
export struct SpectreMatch {
    /// The masking operation node (`CageMask`, `Word64And`, or `Int32And`).
    export mask_node: helios_ir.NodeId
    /// The unmasked index node fed into the mask.
    export base_idx: helios_ir.NodeId
    /// True if masked against a compile-time `pow2_ceil(cap) - 1` constant; false for dynamic capacity masking.
    export is_const: bool
    /// Mask constant when `is_const` is true.
    export const_mask: u64
}

/// True for memory ops covered by Spectre index-masking rules.
export HeliosIsSpectreAccess(op: helios_ir.Op): bool {
    return match op {
        .LoadElement | .StoreElement | .LoadTypedArray | .StoreTypedArray | .VecLoad | .VecStore | .Atomic { true }
        _ { false }
    }
}

// Strips trivial integer width/signedness casts and copies wrapping an index value (for live nodes).
SpectreUnwrapCast(g: &helios_ir.Graph, n: helios_ir.NodeId): helios_ir.NodeId {
    var cur := n
    for _ in 0..8 {
        if cur == helios_ir.NoNode || int(cur) >= g.NodeCount() || g.IsDead(cur) {
            break
        }
        op := g.Op(cur)
        is_cast := match op {
            .Copy | .Word64ToInt32 | .Int32ToWord64 | .Uint32ToInt32 | .Int32ToUint32 | .Uint32ToWord64 | .Index32ToWord64 { true }
            _ { false }
        }
        if !is_cast || g.InputCount(cur) < 1 {
            break
        }
        cur = g.Input(cur, 0)
    }
    return cur
}

// Same as `SpectreUnwrapCast`, also traversing casts/copies removed alongside a BCE-proved guard.
SpectreUnwrapCastAny(g: &helios_ir.Graph, n: helios_ir.NodeId): helios_ir.NodeId {
    var cur := n
    for _ in 0..8 {
        if cur == helios_ir.NoNode || int(cur) >= g.NodeCount() {
            break
        }
        op := g.Op(cur)
        is_cast := match op {
            .Copy | .Word64ToInt32 | .Int32ToWord64 | .Uint32ToInt32 | .Int32ToUint32 | .Uint32ToWord64 | .Index32ToWord64 { true }
            _ { false }
        }
        if !is_cast || g.InputCount(cur) < 1 {
            break
        }
        cur = g.Input(cur, 0)
    }
    return cur
}

SpectreConstU64(g: &helios_ir.Graph, n: helios_ir.NodeId): ?u64 {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return none
    }
    return SpectreConstU64Any(g, n)
}

// Like `SpectreConstU64`, also reading constants referenced by removed BCE-proved guards.
SpectreConstU64Any(g: &helios_ir.Graph, n: helios_ir.NodeId): ?u64 {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() {
        return none
    }
    return match g.Op(n) {
        .ConstWord64 { some(g.NodeAt(n).imm) }
        .ConstInt32 { some(u64(Trunc[u32](g.NodeAt(n).imm))) }
        .ConstUint32 { some(g.NodeAt(n).imm & 0xFFFF_FFFF) }
        _ { none }
    }
}

SpectreConstRaw(g: &helios_ir.Graph, n: helios_ir.NodeId): ?u64 {
    return SpectreConstU64(g, n)
}

// Checks a `cap - 1` bit-smearing chain of shift-or stages (`1..expected_shift`), returning the base `cap` node.
SpectreIsSmearChain(g: &helios_ir.Graph, n: helios_ir.NodeId, expected_shift: u64, want_w64: bool): ?helios_ir.NodeId {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return none
    }
    op := g.Op(n)
    sub_op := if want_w64 { helios_ir.Op.Word64Sub } else { helios_ir.Op.Int32Sub }
    if op == sub_op {
        if expected_shift != 0 || g.InputCount(n) != 2 {
            return none
        }
        one := SpectreConstU64(g, g.Input(n, 1)) else { return none }
        if one != 1 {
            return none
        }
        return some(g.Input(n, 0))
    }
    if expected_shift == 0 {
        return none
    }
    or_op := if want_w64 { helios_ir.Op.Word64Or } else { helios_ir.Op.Int32Or }
    shr_op := if want_w64 { helios_ir.Op.Word64Shr } else { helios_ir.Op.Int32Shr }
    if op != or_op || g.InputCount(n) != 2 {
        return none
    }
    prev := g.Input(n, 0)
    shr := g.Input(n, 1)
    if shr == helios_ir.NoNode || int(shr) >= g.NodeCount() || g.IsDead(shr) {
        return none
    }
    if g.Op(shr) != shr_op || g.InputCount(shr) != 2 || g.Input(shr, 0) != prev {
        return none
    }
    amt := SpectreConstU64(g, g.Input(shr, 1)) else { return none }
    if amt != expected_shift {
        return none
    }
    next_shift := expected_shift >> 1
    return SpectreIsSmearChain(g, prev, next_shift, want_w64)
}

// True when a `Word64` value is provably 32-bit zero-extended (no bits >= 32 set).
SpectreIsU32BoundedWord64(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return false
    }
    if k := SpectreConstU64(g, n) {
        return k <= 0xFFFF_FFFF
    }
    op := g.Op(n)
    if op == helios_ir.Op.Uint32ToWord64 || op == helios_ir.Op.Index32ToWord64 {
        return true
    }
    if op == helios_ir.Op.Copy && g.InputCount(n) == 1 {
        return SpectreIsU32BoundedWord64(g, g.Input(n, 0))
    }
    return false
}

// Checks `Select(cond, 0, pow2_ceil(cap) - 1)` dynamic Spectre capacity mask shape.
SpectreIsDynamicMaskExpr(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return false
    }
    cur := SpectreUnwrapCast(g, n)
    if cur == helios_ir.NoNode || int(cur) >= g.NodeCount() || g.IsDead(cur) {
        return false
    }
    if g.Op(cur) != helios_ir.Op.Select || g.InputCount(cur) != 3 {
        return false
    }
    cond := g.Input(cur, 0)
    zero_arm := g.Input(cur, 1)
    hi_arm := g.Input(cur, 2)
    z := SpectreConstU64(g, zero_arm) else { return false }
    if z != 0 || cond == helios_ir.NoNode || int(cond) >= g.NodeCount() || g.IsDead(cond) {
        return false
    }
    cop := g.Op(cond)
    // Only unsigned comparisons are valid: signed `Int32Le` turns capacities >= 2^31 into mask 0.
    is_le := cop == helios_ir.Op.Word64Le || cop == helios_ir.Op.Uint32Le
    if !is_le || g.InputCount(cond) != 2 {
        return false
    }
    c1 := SpectreConstU64(g, g.Input(cond, 1)) else { return false }
    if c1 != 1 {
        return false
    }
    cond_cap := g.Input(cond, 0)
    if hi_arm == helios_ir.NoNode || int(hi_arm) >= g.NodeCount() || g.IsDead(hi_arm) {
        return false
    }
    var smear_cap := helios_ir.NoNode
    if g.RepOf(hi_arm) == helios_ir.Rep.Word64 {
        if cap6 := SpectreIsSmearChain(g, hi_arm, 32, true) {
            smear_cap = cap6
        } else if cap5 := SpectreIsSmearChain(g, hi_arm, 16, true) {
            if !SpectreIsU32BoundedWord64(g, cap5) {
                return false
            }
            smear_cap = cap5
        } else {
            return false
        }
    } else {
        cap5 := SpectreIsSmearChain(g, hi_arm, 16, false) else { return false }
        smear_cap = cap5
    }
    return SpectreSameIndex(g, cond_cap, smear_cap)
}

SpectreMatchApplyPostChecks(m: SpectreMatch, had_sext: bool): ?SpectreMatch {
    if had_sext && (!m.is_const || (m.const_mask & 0x8000_0000) != 0) {
        // Sign-extending (`Int32ToWord64`) after masking with bit 31 potentially set produces negative 64-bit offsets.
        return none
    }
    return some(m)
}

/// Matches a valid Spectre index mask expression (`CageMask`, constant `And` with `2^k - 1`, or dynamic `Select` mask).
export HeliosMatchSpectreMask(g: &helios_ir.Graph, expr: helios_ir.NodeId): ?SpectreMatch {
    if expr == helios_ir.NoNode || int(expr) >= g.NodeCount() || g.IsDead(expr) {
        return none
    }
    var cur := expr
    var op := g.Op(cur)
    var had_sext := false
    for _ in 0..8 {
        is_cast := match op {
            .Copy | .Word64ToInt32 | .Uint32ToInt32 | .Int32ToUint32 | .Uint32ToWord64 | .Index32ToWord64 { true }
            .Int32ToWord64 {
                had_sext = true
                true
            }
            _ { false }
        }
        if !is_cast {
            break
        }
        if g.InputCount(cur) < 1 {
            return none
        }
        cur = g.Input(cur, 0)
        if cur == helios_ir.NoNode || int(cur) >= g.NodeCount() || g.IsDead(cur) {
            return none
        }
        op = g.Op(cur)
    }
    if op == helios_ir.Op.CageMask {
        if g.InputCount(cur) != 1 {
            return none
        }
        imm := g.NodeAt(cur).imm
        if !SpectreIsValidConstMask(imm) {
            return none
        }
        return SpectreMatchApplyPostChecks(
            SpectreMatch(mask_node: cur, base_idx: g.Input(cur, 0), is_const: true, const_mask: imm),
            had_sext,
        )
    }
    if op == helios_ir.Op.Word64And || op == helios_ir.Op.Int32And {
        if g.InputCount(cur) != 2 {
            return none
        }
        lhs := g.Input(cur, 0)
        rhs := g.Input(cur, 1)
        // Check dynamic capacity mask expressions before constant-mask matching so a constant index of the form
        // `0` or `2^k - 1` (e.g. peeled loop iteration 0 `a[0]`) is never misclassified as the mask operand.
        if SpectreIsDynamicMaskExpr(g, rhs) {
            return SpectreMatchApplyPostChecks(
                SpectreMatch(mask_node: cur, base_idx: lhs, is_const: false, const_mask: 0),
                had_sext,
            )
        }
        if SpectreIsDynamicMaskExpr(g, lhs) {
            return SpectreMatchApplyPostChecks(
                SpectreMatch(mask_node: cur, base_idx: rhs, is_const: false, const_mask: 0),
                had_sext,
            )
        }
        if rval := SpectreConstRaw(g, rhs) {
            m := if op == helios_ir.Op.Int32And { u64(Trunc[u32](rval)) } else { rval }
            if SpectreIsValidConstMask(m) {
                return SpectreMatchApplyPostChecks(
                    SpectreMatch(mask_node: cur, base_idx: lhs, is_const: true, const_mask: m),
                    had_sext,
                )
            }
        }
        if lval := SpectreConstRaw(g, lhs) {
            m := if op == helios_ir.Op.Int32And { u64(Trunc[u32](lval)) } else { lval }
            if SpectreIsValidConstMask(m) {
                return SpectreMatchApplyPostChecks(
                    SpectreMatch(mask_node: cur, base_idx: rhs, is_const: true, const_mask: m),
                    had_sext,
                )
            }
        }
    }
    return none
}

// Helper: allocates a node with immediate and places it immediately before `before`.
SpectreInsertBeforeImm(
    g: mut helios_ir.Graph, before: helios_ir.NodeId, op: helios_ir.Op, rep: helios_ir.Rep, imm: u64, inputs: []helios_ir.NodeId,
): layout.CompileError!helios_ir.NodeId {
    n := try g.AddImm(helios_ir.NoBlock, op, rep, imm, inputs)
    try g.PlaceBefore(n, before)
    return n
}

/// Emits a constant-capacity Spectre mask (`CageMask:W` for Word64, `Int32And:I32` for Int32) before `before`.
/// Placed in `before`'s block (`before != NoNode`).
export HeliosEmitSpectreConstMask(
    g: mut helios_ir.Graph, before: helios_ir.NodeId, idx: helios_ir.NodeId, cap: u32,
): layout.CompileError!helios_ir.NodeId {
    mask := u64(SpectreCapacityMask(cap))
    rep := g.RepOf(idx)
    if rep == helios_ir.Rep.Word64 {
        return try SpectreInsertBeforeImm(g, before, helios_ir.Op.CageMask, helios_ir.Rep.Word64, mask, &[idx])
    }
    k := try SpectreInsertBeforeImm(g, before, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(Trunc[u32](mask)), helios_ir.NoInputs)
    return try g.InsertBefore(before, helios_ir.Op.Int32And, helios_ir.Rep.Int32, &[idx, k])
}

/// Emits a branchless dynamic-capacity Spectre mask (`Word64` result) before `before`.
/// Computes `Select(Word64Le(cap, 1), 0, smear6(cap - 1))` and ANDs with `idx`.
export HeliosEmitSpectreCapMask(
    g: mut helios_ir.Graph, before: helios_ir.NodeId, idx: helios_ir.NodeId, cap: helios_ir.NodeId,
): layout.CompileError!helios_ir.NodeId {
    zero := try SpectreInsertBeforeImm(g, before, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    one := try SpectreInsertBeforeImm(g, before, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    cond := try g.InsertBefore(before, helios_ir.Op.Word64Le, helios_ir.Rep.Bit, &[cap, one])
    var v := try g.InsertBefore(before, helios_ir.Op.Word64Sub, helios_ir.Rep.Word64, &[cap, one])
    shifts: [6]u64 = [1, 2, 4, 8, 16, 32]
    for s in shifts {
        sc := try SpectreInsertBeforeImm(g, before, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, s, helios_ir.NoInputs)
        sh := try g.InsertBefore(before, helios_ir.Op.Word64Shr, helios_ir.Rep.Word64, &[v, sc])
        v = try g.InsertBefore(before, helios_ir.Op.Word64Or, helios_ir.Rep.Word64, &[v, sh])
    }
    mask_w := try g.InsertBefore(before, helios_ir.Op.Select, helios_ir.Rep.Word64, &[cond, zero, v])
    if g.RepOf(idx) == helios_ir.Rep.Word64 {
        return try g.InsertBefore(before, helios_ir.Op.Word64And, helios_ir.Rep.Word64, &[idx, mask_w])
    }
    mask_i := try g.InsertBefore(before, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, &[mask_w])
    return try g.InsertBefore(before, helios_ir.Op.Int32And, helios_ir.Rep.Int32, &[idx, mask_i])
}

SpectreMarkTree(g: &helios_ir.Graph, n: helios_ir.NodeId, marked: mut []bool, depth: int) {
    if depth <= 0 || n == helios_ir.NoNode || int(n) >= marked.Len() || g.IsDead(n) || marked[int(n)] {
        return
    }
    op := g.Op(n)
    keep := match op {
        .CageMask | .Word64And | .Int32And | .Select | .Word64Le | .Uint32Le |
            .Word64Sub | .Int32Sub | .Word64Or | .Int32Or | .Word64Shr | .Int32Shr |
            .Copy | .Word64ToInt32 | .Int32ToWord64 | .Uint32ToInt32 | .Int32ToUint32 |
            .Uint32ToWord64 | .Index32ToWord64 | .ConstWord64 | .ConstInt32 | .ConstUint32 { true }
        _ { false }
    }
    if !keep {
        return
    }
    marked[int(n)] = true
    for k in 0..g.InputCount(n) {
        SpectreMarkTree(g, g.Input(n, k), marked, depth - 1)
    }
}

/// True in O(1) when node `n` itself is a Spectre mask node, dynamic capacity mask `Select` expression, or cast wrapping one.
export HeliosIsSpectreMaskNode(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    return HeliosMatchSpectreMask(g, n).IsSome() || SpectreIsDynamicMaskExpr(g, n)
}

/// Computes a node bitmap marking every Spectre mask node (and dynamic capacity mask chain / cast) and
/// bounds-guard comparison nodes in `g` so `LinConstFold`, `SkelSplit`, and `Egraph` preserve them in place.
export HeliosSpectreProtectedNodes(a: &Arena, g: &helios_ir.Graph): layout.CompileError![]bool from a {
    n := g.NodeCount()
    var marked := a.Slice[bool](n) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    for id in 0..n {
        nid := Trunc[u32](id)
        if !helios_ir.IsLiveNode(g, nid) {
            continue
        }
        if g.Op(nid) == helios_ir.Op.Guard && g.InputCount(nid) >= 1 {
            cond := g.Input(nid, 0)
            if cond != helios_ir.NoNode && int(cond) < n && !g.IsDead(cond) {
                marked[int(cond)] = true
                if g.InputCount(cond) >= 1 {
                    u := g.Input(cond, 0)
                    if u != helios_ir.NoNode && int(u) < n && g.Op(u) == helios_ir.Op.Int32ToUint32 {
                        marked[int(u)] = true
                    }
                }
            }
            continue
        }
        if !HeliosIsSpectreAccess(g.Op(nid)) || g.InputCount(nid) < 2 {
            continue
        }
        idx := g.Input(nid, 1)
        if m := HeliosMatchSpectreMask(g, idx) {
            // Mark every wrapper cast/copy between `idx` and `m.mask_node` as well as `m.mask_node` and its mask tree.
            var w := idx
            for _ in 0..8 {
                if w == helios_ir.NoNode || int(w) >= n || g.IsDead(w) {
                    break
                }
                marked[int(w)] = true
                if w == m.mask_node || g.InputCount(w) < 1 {
                    break
                }
                w = g.Input(w, 0)
            }
            marked[int(m.mask_node)] = true
            if g.Op(m.mask_node) == helios_ir.Op.Word64And || g.Op(m.mask_node) == helios_ir.Op.Int32And {
                if g.InputCount(m.mask_node) == 2 {
                    lhs := g.Input(m.mask_node, 0)
                    rhs := g.Input(m.mask_node, 1)
                    if m.base_idx == lhs {
                        SpectreMarkTree(g, rhs, mut marked[..], 16)
                    } else {
                        SpectreMarkTree(g, lhs, mut marked[..], 16)
                    }
                }
            }
        }
    }
    return marked[..]
}

// True when `before` strictly precedes `after` in block-and-instruction dominance order.
SpectreDominatesBefore(
    g: &helios_ir.Graph, dom: &helios_ir.DomTree,
    ba: helios_ir.BlockId, a_node: helios_ir.NodeId,
    bb: helios_ir.BlockId, b_node: helios_ir.NodeId,
): bool {
    if int(ba) >= g.BlockCount() || int(bb) >= g.BlockCount() || g.BlockAt(ba).dead || g.BlockAt(bb).dead {
        return false
    }
    if !dom.Dominates(ba, bb) {
        return false
    }
    if ba != bb {
        return true
    }
    var cur := g.First(ba)
    for cur != helios_ir.NoNode {
        if cur == b_node {
            return false
        }
        if cur == a_node {
            return true
        }
        cur = g.Next(cur)
    }
    return false
}

// Extracts the bounds-checked unmasked index from a `CheckBounds` or unsigned bounds `Guard` node, or `NoNode`.
SpectreCheckIndex(g: &helios_ir.Graph, chk: helios_ir.NodeId): helios_ir.NodeId {
    if chk == helios_ir.NoNode || int(chk) >= g.NodeCount() || g.IsDead(chk) {
        return helios_ir.NoNode
    }
    op := g.Op(chk)
    if op == helios_ir.Op.CheckBounds {
        if g.InputCount(chk) < 2 {
            return helios_ir.NoNode
        }
        return SpectreUnwrapCast(g, g.Input(chk, 0))
    }
    if op == helios_ir.Op.Guard && g.InputCount(chk) >= 1 {
        cond := g.Input(chk, 0)
        if cond == helios_ir.NoNode || int(cond) >= g.NodeCount() || g.IsDead(cond) {
            return helios_ir.NoNode
        }
        cop := g.Op(cond)
        // Only unsigned comparisons establish a lower bound >= 0; signed `Int32Lt` passes negative indices.
        if (cop == helios_ir.Op.Uint32Lt || cop == helios_ir.Op.Word64Lt ||
            cop == helios_ir.Op.Uint32Le || cop == helios_ir.Op.Word64Le) && g.InputCount(cond) >= 2 {
            return SpectreUnwrapCast(g, g.Input(cond, 0))
        }
    }
    return helios_ir.NoNode
}

// True when two (possibly cast-wrapped) index nodes refer to the same SSA node or identical integer constant.
SpectreSameIndex(g: &helios_ir.Graph, a: helios_ir.NodeId, b: helios_ir.NodeId): bool {
    ua := SpectreUnwrapCastAny(g, a)
    ub := SpectreUnwrapCastAny(g, b)
    if ua == helios_ir.NoNode || ub == helios_ir.NoNode {
        return false
    }
    if ua == ub {
        return true
    }
    if ca := SpectreConstU64Any(g, ua) {
        if cb := SpectreConstU64Any(g, ub) {
            return ca == cb
        }
    }
    return false
}

// Finds a dominating bounds check (`CheckBounds` or unsigned bounds `Guard`) for `target_base` before `acc` in block `acc_blk`.
SpectreFindDominatingCheck(
    g: &helios_ir.Graph, dom: &helios_ir.DomTree, acc_blk: helios_ir.BlockId, acc: helios_ir.NodeId, target_base: helios_ir.NodeId,
): ?(block: helios_ir.BlockId, node: helios_ir.NodeId) {
    var b := acc_blk
    for int(b) < g.BlockCount() {
        var cur := g.First(b)
        for cur != helios_ir.NoNode {
            if b == acc_blk && cur == acc {
                break
            }
            cidx := SpectreCheckIndex(g, cur)
            if cidx != helios_ir.NoNode && SpectreSameIndex(g, cidx, target_base) {
                return some((block: b, node: cur))
            }
            cur = g.Next(cur)
        }
        idom := dom.Idom(b)
        if idom == helios_ir.NoBlock || idom == b {
            break
        }
        b = idom
    }
    return none
}

// Checks whether a recorded `BceProof` covers the unmasked index `target_base` and dominates `acc` and placed `mask_node`.
SpectreProofCovers(
    g: &helios_ir.Graph, dom: &helios_ir.DomTree, proofs: []BceProof,
    acc_blk: helios_ir.BlockId, acc: helios_ir.NodeId,
    mask_blk: helios_ir.BlockId, mask_node: helios_ir.NodeId,
    target_base: helios_ir.NodeId,
): bool {
    for p in proofs {
        if int(p.check) >= g.NodeCount() {
            continue
        }
        cidx := SpectreCheckIndex(g, p.check)
        if cidx == helios_ir.NoNode || !SpectreSameIndex(g, cidx, target_base) {
            // `p.check` was removed by Bce; inspect its raw input operand 0 via Graph node array.
            chk_nd := g.NodeAt(p.check)
            var matched := false
            if chk_nd.op == helios_ir.Op.CheckBounds && g.InputCount(p.check) >= 2 {
                matched = SpectreSameIndex(g, g.Input(p.check, 0), target_base)
            } else if chk_nd.op == helios_ir.Op.Guard && g.InputCount(p.check) >= 1 {
                cond := g.Input(p.check, 0)
                if cond != helios_ir.NoNode && int(cond) < g.NodeCount() && g.InputCount(cond) >= 2 {
                    cop := g.Op(cond)
                    unsigned_ok := cop == helios_ir.Op.Uint32Lt || cop == helios_ir.Op.Word64Lt ||
                        cop == helios_ir.Op.Uint32Le || cop == helios_ir.Op.Word64Le
                    if unsigned_ok || p.kind == BceProofKind.Hoist {
                        matched = SpectreSameIndex(g, g.Input(cond, 0), target_base)
                    }
                }
            }
            if !matched {
                continue
            }
        }
        if p.kind == BceProofKind.Hoist {
            if p.hoisted == helios_ir.NoNode || g.IsDead(p.hoisted) || g.IsFloating(p.hoisted) {
                continue
            }
            hb := g.NodeAt(p.hoisted).block
            if !SpectreDominatesBefore(g, dom, hb, p.hoisted, acc_blk, acc) {
                continue
            }
            if !SpectreDominatesBefore(g, dom, hb, p.hoisted, mask_blk, mask_node) {
                continue
            }
            return true
        }
        if int(p.block) < g.BlockCount() && !g.BlockAt(p.block).dead && dom.Dominates(p.block, acc_blk) {
            if dom.Dominates(p.block, mask_blk) {
                return true
            }
        }
    }
    return false
}

/// Checks Spectre index-masking invariants across all reachable blocks of `g`.
/// Returns all findings without failing, allowing callers and tests to inspect exact failure reasons.
export HeliosCheckSpectreMaskWithProofs(
    a: &Arena, g: &helios_ir.Graph, proofs: ?[]BceProof,
): layout.CompileError![]SpectreFinding from a {
    var findings := List[SpectreFinding].New(a)
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    for b in rpo.order {
        var cur := g.First(b)
        for cur != helios_ir.NoNode {
            if HeliosIsSpectreAccess(g.Op(cur)) {
                if g.InputCount(cur) < 2 {
                    findings.Push(SpectreFinding(
                        kind: SpectreFindingKind.UnmaskedAccess, access: cur, node: cur, block: b,
                    )) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
                    cur = g.Next(cur)
                    continue
                }
                idx := g.Input(cur, 1)
                m := HeliosMatchSpectreMask(g, idx) else {
                    findings.Push(SpectreFinding(
                        kind: SpectreFindingKind.UnmaskedAccess, access: cur, node: idx, block: b,
                    )) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
                    cur = g.Next(cur)
                    continue
                }
                if g.IsFloating(m.mask_node) || g.IsDead(m.mask_node) {
                    findings.Push(SpectreFinding(
                        kind: SpectreFindingKind.MaskBeforeGuard, access: cur, node: m.mask_node, block: b,
                    )) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
                    cur = g.Next(cur)
                    continue
                }
                mask_blk := g.NodeAt(m.mask_node).block
                if !SpectreDominatesBefore(g, &dom, mask_blk, m.mask_node, b, cur) {
                    findings.Push(SpectreFinding(
                        kind: SpectreFindingKind.MaskBeforeGuard, access: cur, node: m.mask_node, block: mask_blk,
                    )) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
                    cur = g.Next(cur)
                    continue
                }
                if chk := SpectreFindDominatingCheck(g, &dom, b, cur, m.base_idx) {
                    if !SpectreDominatesBefore(g, &dom, chk.block, chk.node, mask_blk, m.mask_node) {
                        findings.Push(SpectreFinding(
                            kind: SpectreFindingKind.MaskBeforeGuard, access: cur, node: m.mask_node, block: mask_blk,
                        )) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
                    }
                } else {
                    covered := if ps := proofs {
                        SpectreProofCovers(g, &dom, ps, b, cur, mask_blk, m.mask_node, m.base_idx)
                    } else {
                        false
                    }
                    if !covered {
                        findings.Push(SpectreFinding(
                            kind: SpectreFindingKind.UnguardedAccess, access: cur, node: cur, block: b,
                        )) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
                    }
                }
            }
            cur = g.Next(cur)
        }
    }
    return findings.Done()[..]
}

/// Verifies Spectre index-masking invariants across `g` without BCE proofs, failing `CompileError.Verify` on findings.
export HeliosVerifySpectreMask(a: &Arena, g: &helios_ir.Graph): layout.CompileError!void {
    try HeliosVerifySpectreMaskWithProofs(a, g, none)
}

/// Verifies Spectre index-masking invariants across `g` with optional BCE proofs, failing `CompileError.Verify` on findings.
export HeliosVerifySpectreMaskWithProofs(
    a: &Arena, g: &helios_ir.Graph, proofs: ?[]BceProof,
): layout.CompileError!void {
    fs := try HeliosCheckSpectreMaskWithProofs(a, g, proofs)
    if fs.Len() != 0 {
        fail layout.CompileError.Verify()
    }
}
