// Why: escape analysis must materialize each virtual object at most once per path and keep StoreInit safe.
//
// What: PeaRow, PeaFinding, PeaVerify, PeaCheckVirtual, and PeaCheckInitStores.
//
// How: runs forward may-dataflow over reverse post-order to catch double materializations or stale
// post-materialization exit recipes (J33), and scans blocks to ensure StoreInit has no prior safepoint (BR4).

import helios_ir
import layout

/// An escape-analysis verifier row checked after PeaPass.
export enum PeaRow {
    /// J33: an allocation of a virtual object that a path already materialized.
    Once
    /// J33: a recipe of a virtual object in a frame state a path reaches after materializing it.
    AfterMaterialized
    /// J33: two distinct recipes for one virtual object in a single exit's frame-state chain.
    DuplicateRecipe
    /// BR4: an initializing store not into an allocation of its block with no safepoint between them.
    InitStore
}

/// One finding of these rows: the row, the node and block at fault, and the virtual object (or `0xFFFF_FFFF`).
export struct PeaFinding {
    /// The row that failed.
    export row: PeaRow
    /// The node at fault.
    export node: helios_ir.NodeId
    /// Its block.
    export block: helios_ir.BlockId
    /// The virtual object, or `0xFFFF_FFFF`.
    export virt: u32
}

// No virtual object in the map.
const PeaNone: u32 = 0xFFFF_FFFF

/// Runs J33's and BR4's rows (`elements_off`: the layout's elements-store offset) and fails with
/// `CompileError.Verify` at the first finding.
export PeaVerify(g: &helios_ir.Graph, virt: []u32, birth: []u32, elements_off: u64, a: &Arena): layout.CompileError!void {
    if (try PeaCheckVirtual(g, virt, birth, a)).IsSome() || PeaCheckInitStores(g, elements_off).IsSome() {
        fail layout.CompileError.Verify()
    }
}

// The scratch of J33's dataflow: per block an exit set of `words` u64s, the current set, whether a round grew a set;
// the recipe walk's stack and its per-node visit stamps (a recipe DAG is walked once per node, not once per path).
view struct PeaSets {
    out: mut []u64
    cur: mut []u64
    words: int
    grew: bool
    stack: List[helios_ir.NodeId]
    seen: mut []u32
    recipe: mut []helios_ir.NodeId
    stamp: u32
}

/// J33's row: the first allocation of an object a path already materialized, or recipe of one, or none. `virt` maps
/// node ids to virtual objects (`0xFFFF_FFFF` for none; nodes past its end have none), `birth` each object's block.
export PeaCheckVirtual(g: &helios_ir.Graph, virt: []u32, birth: []u32, a: &Arena): layout.CompileError!?PeaFinding {
    if virt.Len() > g.NodeCount() {
        fail layout.CompileError.Verify()
    }
    for b in birth {
        if int(b) >= g.BlockCount() || g.BlockAt(b).dead {
            fail layout.CompileError.Verify()
        }
    }
    for i, v in virt {
        if v == PeaNone {
            continue
        }
        n := Trunc[u32](i)
        if int(v) >= birth.Len() || (helios_ir.IsLiveNode(g, n) && !PeaMarksIdentity(g.Op(n))) {
            fail layout.CompileError.Verify()
        }
    }
    if birth.Len() == 0 {
        return none
    }
    rpo := try helios_ir.ComputeRpo(g, a)
    words := (birth.Len() + 63) / 64
    var out := a.Slice[u64](g.BlockCount() * words) else { fail helios_ir.LimitError() }
    out.Fill(0)
    var cur := a.Slice[u64](words) else { fail helios_ir.LimitError() }
    var seen := a.Slice[u32](g.NodeCount()) else { fail helios_ir.LimitError() }
    seen.Fill(0)
    var recipe := a.Slice[helios_ir.NodeId](birth.Len()) else { fail helios_ir.LimitError() }
    recipe.Fill(helios_ir.NoNode)
    var sets := PeaSets(out: out, cur: cur, words: words, grew: true, stack: List[helios_ir.NodeId].New(a), seen: seen, recipe: recipe, stamp: 0)
    // Rounds to the fixpoint (the sets only grow), then one round that reports.
    for sets.grew {
        sets.grew = false
        for b in rpo.order {
            _ = try PeaVisitBlock(g, &rpo, virt, birth, mut sets, b, false)
        }
    }
    for b in rpo.order {
        if f := try PeaVisitBlock(g, &rpo, virt, birth, mut sets, b, true) {
            return some(f)
        }
    }
    return none
}

// Block `b`'s transfer: its entry set, then each node and the terminator; `sets.grew` when its exit set grew. With
// `report`, its first finding.
PeaVisitBlock(g: &helios_ir.Graph, rpo: &helios_ir.Rpo, virt: []u32, birth: []u32, sets: mut PeaSets, b: helios_ir.BlockId, report: bool): layout.CompileError!?PeaFinding {
    w := sets.words
    for k in 0..w {
        sets.cur[k] = 0
    }
    for p in g.Preds(b) {
        if rpo.Reachable(p) {
            for k in 0..w {
                sets.cur[k] |= sets.out[int(p) * w + k]
            }
        }
    }
    for v in 0..birth.Len() {
        if birth[v] == b {
            sets.cur[v / 64] &= ~(u64(1) << (v % 64))
        }
    }
    var n := g.First(b)
    for n != helios_ir.NoNode {
        if f := try PeaVisitNode(g, virt, birth.Len(), sets, n, report) {
            return some(PeaFinding(row: f.row, node: f.node, block: b, virt: f.virt))
        }
        n = g.Next(n)
    }
    t := g.Terminator(b)
    if t != helios_ir.NoNode {
        if f := try PeaVisitNode(g, virt, birth.Len(), sets, t, report) {
            return some(PeaFinding(row: f.row, node: f.node, block: b, virt: f.virt))
        }
    }
    for k in 0..w {
        if sets.out[int(b) * w + k] != sets.cur[k] {
            sets.out[int(b) * w + k] = sets.cur[k]
            sets.grew = true
        }
    }
    return none
}

// These are the allocation and recipe ops escape analysis can mark.
PeaMarksIdentity(op: helios_ir.Op): bool {
    return op == helios_ir.Op.AllocObject || op == helios_ir.Op.AllocArray || op == helios_ir.Op.AllocArguments || op == helios_ir.Op.RematObject || op == helios_ir.Op.RematArguments
}

// The virtual object node `n` is in the map, or `PeaNone`.
PeaVirtOf(virt: []u32, n: helios_ir.NodeId, nv: int): u32 {
    if int(n) >= virt.Len() || virt[int(n)] == PeaNone || int(virt[int(n)]) >= nv {
        return PeaNone
    }
    return virt[int(n)]
}

// True when bit `v` is in the current set.
PeaHas(sets: &PeaSets, v: u32): bool {
    return (sets.cur[int(v) / 64] & (u64(1) << (int(v) % 64))) != 0
}

// Node `n`: a materializing allocation adds its object; with `report`, an allocation of an object already in the
// set, or a recipe of one in `n`'s frame state, is the finding.
PeaVisitNode(g: &helios_ir.Graph, virt: []u32, nv: int, sets: mut PeaSets, n: helios_ir.NodeId, report: bool): layout.CompileError!?PeaFinding {
    v := PeaVirtOf(virt, n, nv)
    if v != PeaNone && g.NodeAt(n).effect == helios_ir.Effect.Alloc {
        if report && PeaHas(&*sets, v) {
            return some(PeaFinding(row: PeaRow.Once, node: n, block: helios_ir.NoBlock, virt: v))
        }
        sets.cur[int(v) / 64] |= u64(1) << (int(v) % 64)
    }
    var fs := g.NodeAt(n).frame_state
    if !report || fs == helios_ir.NoFrameState {
        return none
    }
    sets.stamp +%= 1
    if sets.stamp == 0 {
        (mut sets.seen).Fill(0)
        sets.stamp = 1
    }
    for fs != helios_ir.NoFrameState {
        fst := *g.FrameStateAt(fs)
        for k in 0..int(fst.nvalues) {
            d := g.FrameStateValue(fs, k)
            if d == helios_ir.NoNode {
                continue
            }
            if bad := try PeaCheckRecipes(g, virt, nv, sets, n, d) {
                return some(bad)
            }
        }
        fs = fst.parent
    }
    return none
}

// Walk recipes once per exit's entire frame-state chain. A materialized identity must have no recipe, and a
// virtual identity must not be rebuilt twice just because it is named through two different frames or fields.
PeaCheckRecipes(g: &helios_ir.Graph, virt: []u32, nv: int, sets: mut PeaSets, n: helios_ir.NodeId, d: helios_ir.NodeId): layout.CompileError!?PeaFinding {
    if g.Op(d) != helios_ir.Op.RematObject && g.Op(d) != helios_ir.Op.RematArguments {
        return none
    }
    sets.stack.Clear()
    sets.stack.Push(d) else { fail helios_ir.LimitError() }
    for sets.stack.Len() > 0 {
        x := sets.stack.Pop() else { break }
        op := g.Op(x)
        // Each node once: a DAG costs its size, and a cycle (no well-formed graph has one) ends.
        if (op != helios_ir.Op.RematObject && op != helios_ir.Op.RematArguments) || sets.seen[int(x)] == sets.stamp {
            continue
        }
        sets.seen[int(x)] = sets.stamp
        v := PeaVirtOf(virt, x, nv)
        if v != PeaNone {
            if PeaHas(&*sets, v) {
                return some(PeaFinding(row: PeaRow.AfterMaterialized, node: n, block: helios_ir.NoBlock, virt: v))
            }
            prior := sets.recipe[int(v)]
            if prior != helios_ir.NoNode && sets.seen[int(prior)] == sets.stamp {
                return some(PeaFinding(row: PeaRow.DuplicateRecipe, node: n, block: helios_ir.NoBlock, virt: v))
            }
            sets.recipe[int(v)] = x
        }
        for k in 0..g.InputCount(x) {
            o := g.Input(x, k)
            if o != helios_ir.NoNode {
                sets.stack.Push(o) else { fail helios_ir.LimitError() }
            }
        }
    }
    return none
}
/// BR4's row: the first initializing store not into an allocation of its block with no safepoint between them, or
/// none. An element store's object is the array whose elements-store field (at byte offset `elements_off`, the
/// layout's) its elements operand loads; a load of any other field of a fresh object is some other store.
export PeaCheckInitStores(g: &helios_ir.Graph, elements_off: u64): ?PeaFinding {
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead {
            continue
        }
        // The allocation since the block's last safepoint, if any: an allocation is a safepoint itself, so at most
        // one is fresh at a time.
        var fresh := helios_ir.NoNode
        var n := g.First(b)
        for n != helios_ir.NoNode {
            nd := g.NodeAt(n)
            if g.IsSafepoint(n) || nd.op == helios_ir.Op.Poll {
                fresh = if nd.effect == helios_ir.Effect.Alloc { n } else { helios_ir.NoNode }
            } else if (nd.op == helios_ir.Op.StoreField || nd.op == helios_ir.Op.StoreElement) && (nd.flags & helios_ir.StoreInit) != 0 {
                if fresh == helios_ir.NoNode || PeaStoredObject(g, n, elements_off) != fresh {
                    return some(PeaFinding(row: PeaRow.InitStore, node: n, block: b, virt: PeaNone))
                }
            }
            n = g.Next(n)
        }
    }
    return none
}

// The object store `n` writes: a field store's operand 0, or the array whose elements-store field an element
// store's elements operand loads; `NoNode` for an elements operand that is no such load.
PeaStoredObject(g: &helios_ir.Graph, n: helios_ir.NodeId, elements_off: u64): helios_ir.NodeId {
    op := g.Op(n)
    if g.InputCount(n) != (if op == helios_ir.Op.StoreField { 2 } else { 3 }) {
        return helios_ir.NoNode
    }
    o := g.Input(n, 0)
    if op == helios_ir.Op.StoreField {
        return o
    }
    if o == helios_ir.NoNode || !helios_ir.IsLiveNode(g, o) || g.Op(o) != helios_ir.Op.LoadField || g.RepOf(o) != helios_ir.Rep.Index32 || g.NodeAt(o).imm != elements_off || g.InputCount(o) != 1 {
        return helios_ir.NoNode
    }
    obj := g.Input(o, 0)
    return if obj != helios_ir.NoNode && helios_ir.IsLiveNode(g, obj) && g.Op(obj) == helios_ir.Op.AllocArray { obj } else { helios_ir.NoNode }
}
