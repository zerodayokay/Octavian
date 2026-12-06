// Why: SharedStruct/SharedArray stores and shared-memory loads must preserve A13 primitive and A36 load-once rules.
//
// What: SharedMemRow, SharedMemFinding, CheckSharedStructA13, VerifySharedStructA13, CheckSharedLoadA36,
// VerifySharedLoadA36, VerifySharedMem, and VerifySharedMemPostAlloc.
//
// How: checks A13 stores have static primitive types or dominating primitive CheckTag/Guard/Branch
// proofs, and checks A36 shared loads stay placed, non-Pure, TypedArrays-aliased, and Index32-safe.

import helios
import helios_ir
import layout
import oct_heap.word
import verify_rel

/// What a shared-memory verifier finding is about.
export enum SharedMemRow: u8 {
    /// A13: a `SharedStruct`/`SharedArray` store writes a value lacking a static primitive proof or dominating guard.
    A13MissingGuard
    /// A36: a shared-memory load was detached/floated into the pure pool.
    A36FloatingSharedLoad
    /// A36: a shared-memory load carries `Effect.Pure` (allowing unrestricted CSE/hoisting/rematerialization).
    A36PureSharedLoad
    /// A36: a shared-memory load lacks `LocSet.TypedArrays()`, so `Atomic`/`Call` barriers would not alias it.
    A36MissingTypedLocs
    /// A36: post-allocation `verify_rel.CheckA36` reported rematerialization, duplication, or an invalid reload.
    A36PostAllocViolation
    /// A36: an `Index32ToWord64` (or `CageMask` wrapping one) crosses a safepoint or block boundary,
    /// detaching GC reference tracking from its `Index32` source.
    A36DetachedIndex32
}

/// One shared-memory verifier finding.
export struct SharedMemFinding {
    /// The violated row.
    export row: SharedMemRow
    /// The offending IR node, or `helios_ir.NoNode`.
    export node: helios_ir.NodeId
}

// Peels `Copy` and `Refine` wrappers to reach the canonical value node (bounded to avoid cycles on corrupted IR).
A13Strip(g: &helios_ir.Graph, n: helios_ir.NodeId): helios_ir.NodeId {
    var cur := n
    for _ in 0..16 {
        if cur == helios_ir.NoNode || int(cur) >= g.NodeCount() || g.IsDead(cur) {
            return cur
        }
        op := g.Op(cur)
        if (op == helios_ir.Op.Copy || op == helios_ir.Op.Refine) && g.InputCount(cur) >= 1 {
            cur = g.Input(cur, 0)
        } else {
            break
        }
    }
    return cur
}

// True when `a` and `b` denote the same underlying value modulo `Copy`/`Refine`.
A13SameVal(g: &helios_ir.Graph, a: helios_ir.NodeId, b: helios_ir.NodeId): bool {
    return A13Strip(g, a) == A13Strip(g, b)
}

// True when `TagKind` `imm` implies an A13-shareable JS primitive (`Number | Boolean | Undefined | Null`).
A13IsShareableTag(imm: u64): bool {
    if imm >= u64(Trunc[u32](helios_ir.TagKindCount)) {
        return false
    }
    return match Cast[helios_ir.TagKind](Trunc[u8](imm)) {
        .Int32 | .Double | .Number | .Boolean | .Undefined | .Null | .Nullish { true }
        _ { false }
    }
}

// True when `v` (already stripped) is statically guaranteed to hold an A13-shareable primitive word.
A13IsStaticPrimitive(g: &helios_ir.Graph, v: helios_ir.NodeId): bool {
    if v == helios_ir.NoNode || int(v) >= g.NodeCount() || g.IsDead(v) {
        return false
    }
    return match g.Op(v) {
        .BoxInt32 | .BoxUint32 | .BoxFloat64 | .BoxBit { true }
        .ConstTagged {
            w := g.NodeAt(v).imm
            word.IsInt32(w) || word.IsValidBoxedDouble(w) || word.IsBoolean(w) || word.IsUndefined(w) || word.IsNull(w)
        }
        _ { false }
    }
}

// True when boolean predicate `cond == 1` soundly implies `val` is an A13-shareable JS primitive.
//   - `TagTest(val, k)` -> `A13IsShareableTag(k)`
//   - `Or(a, b)` -> BOTH `a` and `b` must imply shareability
//   - `And(a, b)` -> EITHER `a` or `b` implies shareability
A13CondProves(g: &helios_ir.Graph, cond: helios_ir.NodeId, val: helios_ir.NodeId, depth: int): bool {
    if depth <= 0 {
        return false
    }
    c := A13Strip(g, cond)
    if c == helios_ir.NoNode || int(c) >= g.NodeCount() || g.IsDead(c) {
        return false
    }
    return match g.Op(c) {
        .TagTest {
            g.InputCount(c) >= 1 && A13SameVal(g, g.Input(c, 0), val) && A13IsShareableTag(g.NodeAt(c).imm)
        }
        .BitOr | .Int32Or {
            g.InputCount(c) == 2 && A13CondProves(g, g.Input(c, 0), val, depth - 1) && A13CondProves(g, g.Input(c, 1), val, depth - 1)
        }
        .BitAnd | .Int32And {
            g.InputCount(c) == 2 && (A13CondProves(g, g.Input(c, 0), val, depth - 1) || A13CondProves(g, g.Input(c, 1), val, depth - 1))
        }
        _ { false }
    }
}

// True when `raw_val` is proven A13-shareable immediately before `at_node` in `at_blk` (or at the end of `at_blk`
// when `at_node == NoNode`).
A13ValueProven(g: &helios_ir.Graph, rpo: &helios_ir.Rpo, dom: &helios_ir.DomTree, at_blk: helios_ir.BlockId, at_node: helios_ir.NodeId, raw_val: helios_ir.NodeId, depth: int): bool {
    v := A13Strip(g, raw_val)
    if v == helios_ir.NoNode || int(v) >= g.NodeCount() || g.IsDead(v) {
        return false
    }
    if A13IsStaticPrimitive(g, v) {
        return true
    }
    // Walk the dominator chain from `at_blk` to `EntryBlock`, checking strictly earlier guards and single-pred true branches.
    limit := rpo.order.Len() + 1
    var cur_b := at_blk
    var steps := 0
    for cur_b != helios_ir.NoBlock && steps < limit {
        steps += 1
        var n := g.First(cur_b)
        for n != helios_ir.NoNode {
            if cur_b == at_blk && at_node != helios_ir.NoNode && n == at_node {
                break
            }
            op := g.Op(n)
            if op == helios_ir.Op.CheckTag && g.InputCount(n) >= 1 && A13SameVal(g, g.Input(n, 0), v) && A13IsShareableTag(g.NodeAt(n).imm) {
                return true
            }
            if op == helios_ir.Op.Guard && g.InputCount(n) >= 1 && A13CondProves(g, g.Input(n, 0), v, 10) {
                return true
            }
            n = g.Next(n)
        }
        // Single-predecessor true-edge branch condition dominating `cur_b`.
        preds := g.Preds(cur_b)
        if preds.Len() == 1 {
            p := preds[0]
            if rpo.Reachable(p) {
                t := g.Terminator(p)
                if t != helios_ir.NoNode && g.Op(t) == helios_ir.Op.Branch && g.InputCount(t) >= 1 {
                    succs := g.Succs(p)
                    if succs.Len() == 2 && succs[0] == cur_b && succs[1] != cur_b && A13CondProves(g, g.Input(t, 0), v, 10) {
                        return true
                    }
                }
            }
        }
        if cur_b == helios_ir.EntryBlock {
            break
        }
        next_b := dom.Idom(cur_b)
        if next_b == cur_b {
            break
        }
        cur_b = next_b
    }
    // If `v` is a placed Phi, check whether every incoming arm is proven A13-shareable in its predecessor block.
    if depth > 0 && g.Op(v) == helios_ir.Op.Phi && !g.IsFloating(v) {
        pb := g.NodeAt(v).block
        preds := g.Preds(pb)
        if preds.Len() > 0 && preds.Len() == g.InputCount(v) {
            for k in 0..preds.Len() {
                p := preds[k]
                if !rpo.Reachable(p) {
                    continue
                }
                if !A13ValueProven(g, rpo, dom, p, helios_ir.NoNode, g.Input(v, k), depth - 1) {
                    return false
                }
            }
            return true
        }
    }
    return false
}

// Returns the input index of the stored JS value when `n` writes to a `SharedStruct`/`SharedArray`, else `-1`.
A13StoreValueInput(g: &helios_ir.Graph, n: helios_ir.NodeId): int {
    nd := g.NodeAt(n)
    shared := (nd.flags & helios_ir.StoreSharedStruct) != 0
    return match nd.op {
        .StoreField { if shared { 1 } else { -1 } }
        .StoreElement { if shared { 2 } else { -1 } }
        .Atomic {
            vi := helios.HeliosSharedAtomicValInput(nd.imm)
            if vi >= 0 {
                vi
            } else if shared {
                2
            } else {
                -1
            }
        }
        _ { -1 }
    }
}

/// Checks A13 across all reachable blocks of `g`: returns the first unguarded `SharedStruct`/`SharedArray` store
/// finding, or none when clean.
export CheckSharedStructA13(g: &helios_ir.Graph, a: &Arena): layout.CompileError!?SharedMemFinding {
    if g.BlockCount() == 0 {
        return none
    }
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    for _, b in rpo.order {
        var n := g.First(b)
        for n != helios_ir.NoNode {
            vi := A13StoreValueInput(g, n)
            if vi >= 0 {
                if vi >= g.InputCount(n) || !A13ValueProven(g, &rpo, &dom, b, n, g.Input(n, vi), 4) {
                    return some(SharedMemFinding(row: SharedMemRow.A13MissingGuard, node: n))
                }
            }
            n = g.Next(n)
        }
    }
    return none
}

/// Verifies A13 on `g`, failing with `CompileError.Verify` if any `SharedStruct`/`SharedArray` store lacks a guard.
export VerifySharedStructA13(g: &helios_ir.Graph, a: &Arena): layout.CompileError!void {
    if (try CheckSharedStructA13(g, a)).IsSome() {
        fail layout.CompileError.Verify()
    }
}

// True when `n` produces an untracked Word64 derived from an `Index32` (`Index32ToWord64` or `CageMask(Index32ToWord64)`).
A36IsDetachedIdxWord(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || !helios_ir.IsLiveNode(g, n) {
        return false
    }
    op := g.Op(n)
    if op == helios_ir.Op.Index32ToWord64 {
        return true
    }
    if op == helios_ir.Op.CageMask && g.InputCount(n) >= 1 {
        src := A13Strip(g, g.Input(n, 0))
        return src != helios_ir.NoNode && int(src) < g.NodeCount() && helios_ir.IsLiveNode(g, src) && g.Op(src) == helios_ir.Op.Index32ToWord64
    }
    return false
}

// Verifies every use of `n` (`Index32ToWord64` or `CageMask(Index32ToWord64)`) lies in `n`'s own block with zero
// intervening safepoints (`J26`).
A36CheckIndex32Uses(g: &helios_ir.Graph, uses: &helios_ir.UseIndex, n: helios_ir.NodeId): bool {
    if g.IsFloating(n) {
        return false
    }
    blk := g.NodeAt(n).block
    for u in uses.Users(n) {
        if !helios_ir.IsLiveNode(g, u) {
            continue
        }
        if g.IsFloating(u) || g.NodeAt(u).block != blk {
            return false
        }
        var cur := g.Next(n)
        var reached := false
        for cur != helios_ir.NoNode {
            if cur == u {
                reached = true
                break
            }
            if g.IsSafepoint(cur) || g.Op(cur) == helios_ir.Op.Poll {
                return false
            }
            cur = g.Next(cur)
        }
        if !reached && g.Terminator(blk) != u {
            return false
        }
        if !reached && g.Terminator(blk) == u {
            var chk := g.Next(n)
            for chk != helios_ir.NoNode {
                if g.IsSafepoint(chk) || g.Op(chk) == helios_ir.Op.Poll {
                    return false
                }
                chk = g.Next(chk)
            }
        }
    }
    return true
}

/// Checks IR-level A36 invariants across all live nodes of `g`: every shared-memory load (`LoadTypedArray`, `VecLoad`,
/// or `LoadSharedMem`) is placed, non-Pure, and includes `LocSet.TypedArrays()` in its location set, and no
/// `Index32ToWord64` (or `CageMask` wrapping one) crosses a safepoint or block boundary.
export CheckSharedLoadA36(g: &helios_ir.Graph, a: &Arena): layout.CompileError!?SharedMemFinding {
    ta_bits := helios_ir.LocSet.TypedArrays().bits
    var has_idx_w := false
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if A36IsDetachedIdxWord(g, n) {
            has_idx_w = true
        }
        if !verify_rel.A36IsSharedLoad(g, n) {
            continue
        }
        if g.IsFloating(n) {
            return some(SharedMemFinding(row: SharedMemRow.A36FloatingSharedLoad, node: n))
        }
        nd := g.NodeAt(n)
        if nd.effect == helios_ir.Effect.Pure {
            return some(SharedMemFinding(row: SharedMemRow.A36PureSharedLoad, node: n))
        }
        if (nd.locs.bits & ta_bits) != ta_bits {
            return some(SharedMemFinding(row: SharedMemRow.A36MissingTypedLocs, node: n))
        }
    }
    if has_idx_w {
        uses := try helios_ir.BuildUseIndex(g, a)
        for i in 0..g.NodeCount() {
            n := Trunc[u32](i)
            if A36IsDetachedIdxWord(g, n) && !A36CheckIndex32Uses(g, &uses, n) {
                return some(SharedMemFinding(row: SharedMemRow.A36DetachedIndex32, node: n))
            }
        }
    }
    return none
}

/// Verifies IR-level A36 invariants on `g`, failing with `CompileError.Verify` on any violation.
export VerifySharedLoadA36(g: &helios_ir.Graph, a: &Arena): layout.CompileError!void {
    if (try CheckSharedLoadA36(g, a)).IsSome() {
        fail layout.CompileError.Verify()
    }
}

/// Runs both A13 and IR-level A36 shared-memory verifier rows on `g`.
export VerifySharedMem(g: &helios_ir.Graph, a: &Arena): layout.CompileError!void {
    try VerifySharedStructA13(g, a)
    try VerifySharedLoadA36(g, a)
}

/// Runs A13, IR-level A36, and post-allocation `verify_rel.VerifyA36` on `(g, f, alloc)`.
export VerifySharedMemPostAlloc(g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, a: &Arena): layout.CompileError!void {
    try VerifySharedMem(g, a)
    try verify_rel.VerifyA36(g, f, alloc, a)
}
