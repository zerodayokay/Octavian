// Counted loop global-store, CaptureCell & poll strip-mining (`LoptGlobalSink`, / ):
//
// Runs after `LoptLicm` and before `LoptUnroll` in O2: strip-mines straight-line jump-chain counted, call-free loops
// (`step == 1`, `cmp == Lt`, `h -> b_0 -> ... -> b_{k-1} -> h`, keeping every block ID intact for J25 `InlineFrame`
// entries) with chunk stride `GlobalSinkStride` (1024), moving `StoreGlobal`, `CaptureCellValue` scalar-promoted
// updates (when the inner chunk is check-free after hoisting entry guards, J24), and `Poll` to the outer chunk latch
// so every `Poll` / interrupt / exit observes 100% exact values while the inner chunk loop runs register-only and
// unrolls 4x.

import helios_ir
import layout

/// Inner-loop chunk bound for `LoptGlobalSink` strip-mining (bounds worst-case time between `Poll` checks to <1 us).
export const GlobalSinkStride: u64 = 1024

// Max recursion/worklist depth for inspecting and remapping PEA `RematObject`/`RematArguments` frame-state recipes.
const SinkRematDepthLimit: int = 16

// Matched `CaptureCellValue` scalar-promotion candidate inside a strip-mined loop body chain.
struct SinkCellPromo {
    valid: bool
    cell_idx: helios_ir.NodeId
    load_node: helios_ir.NodeId
    store_node: helios_ir.NodeId
    unbox_node: helios_ir.NodeId
    add_node: helios_ir.NodeId
    one_node: helios_ir.NodeId
    tag_test: helios_ir.NodeId
    tag_check: helios_ir.NodeId
    hole_check: helios_ir.NodeId
    ov_guard: helios_ir.NodeId
    ov_fits: helios_ir.NodeId
    ov_is_checked: bool
}

SinkNoCellPromo(): SinkCellPromo {
    return SinkCellPromo(
        valid: false,
        cell_idx: helios_ir.NoNode,
        load_node: helios_ir.NoNode,
        store_node: helios_ir.NoNode,
        unbox_node: helios_ir.NoNode,
        add_node: helios_ir.NoNode,
        one_node: helios_ir.NoNode,
        tag_test: helios_ir.NoNode,
        tag_check: helios_ir.NoNode,
        hole_check: helios_ir.NoNode,
        ov_guard: helios_ir.NoNode,
        ov_fits: helios_ir.NoNode,
        ov_is_checked: false,
    )
}

// How a sunk value (stored global or Poll frame-state entry) is materialized at `outer_latch` from inner-header phis.
enum SinkValKind: u8 {
    Invariant
    PhiDirect
    PhiBoxed
}

struct SinkValSpec {
    kind: SinkValKind
    // For `Invariant`: the invariant node; for `PhiDirect`/`PhiBoxed`: index into `h_phis`.
    ref: u32
    // For `PhiBoxed`: the box op (`BoxInt32`, `BoxFloat64`, `BoxUint32`, `BoxBit`, `BoxIndex`) and its imm.
    box_op: helios_ir.Op
    box_imm: u64
}

struct SinkStoreDesc {
    slot: u64
    flags: u8
    val: SinkValSpec
}

/// Strip-mines counted, guard-free, call-free `StoreGlobal` loops with chunk stride `GlobalSinkStride` so
/// `StoreGlobal` and `Poll` run once per chunk (1024 iterations) and the inner loop runs register-only.
export view struct LoptGlobalSink {
    arena: &Arena
    facts: LoptFacts
    headers: []helios_ir.BlockId
    next: int
    sunk: int
    stale: bool
    skip_blocks: []bool
    scratch: List[helios_ir.NodeId]
}

const SinkNoSkip: []bool = []

/// Creates a `LoptGlobalSink` pass over `g` in `a`.
export LoptGlobalSink.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LoptGlobalSink from a {
    return try LoptGlobalSink.NewWithSkipBlocks(a, g, SinkNoSkip)
}

/// Like `LoptGlobalSink.New`, skipping any loop containing a block marked in `skip_blocks`.
export LoptGlobalSink.NewWithSkipBlocks(a: &Arena, g: &helios_ir.Graph, skip_blocks: []bool): layout.CompileError!LoptGlobalSink from a, skip_blocks {
    facts := try LoptFacts.Build(a, g)
    headers := try LoptInnermostHeaders(&facts.tree, a)
    return LoptGlobalSink(
        arena: a,
        facts: facts,
        headers: headers,
        next: 0,
        sunk: 0,
        stale: false,
        skip_blocks: skip_blocks,
        scratch: List[helios_ir.NodeId].New(a),
    )
}

/// Number of loops strip-mined by `LoptGlobalSink`.
export LoptGlobalSink.Sunk(&self): int {
    return self.sunk
}

LoptGlobalSink.LoopHasSkippedBlock(&self, l: LoopId): bool {
    for bi in 0..self.skip_blocks.Len() {
        if self.skip_blocks[bi] && self.facts.tree.Contains(l, Trunc[u32](bi)) {
            return true
        }
    }
    return false
}

impl SteppedPass for LoptGlobalSink {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.next < self.headers.Len() {
            h := self.headers[self.next]
            self.next += 1
            left -= 1
            if self.stale {
                self.facts = try LoptFacts.Build(self.arena, &*g)
                self.stale = false
            }
            l := LoptLoopOf(&*g, &self.facts.tree, h)
            if l == NoLoop || self.LoopHasSkippedBlock(l) {
                continue
            }
            if try self.TryStripMine(g, l) {
                self.sunk += 1
                self.stale = true
                left = 0
            }
        }
        return if self.next < self.headers.Len() { StepResult.More } else { StepResult.Done }
    }
}

const SinkDetachedWalkCap: int = 8

// True when `v` is a non-phi, non-zero-input-pure-const node placed in outer header `h`, or a detached node whose
// pure operand DAG reaches one (bounded walk <= 8, fail-closed on non-pure or depth overflow; ).
// The inner chunk loop (`ih <-> body`) does not re-execute `h`, so any body operand or latch value referencing such a
// header computation would read a stale value across inner iterations .
SinkUsesHeaderNode(g: &helios_ir.Graph, h: helios_ir.BlockId, v: helios_ir.NodeId): bool {
    if v == helios_ir.NoNode || g.IsDead(v) {
        return false
    }
    var stack: [SinkDetachedWalkCap]helios_ir.NodeId = [0; SinkDetachedWalkCap]
    var top := 0
    var steps := 0
    stack[0] = v
    top = 1
    for top > 0 {
        top -= 1
        x := stack[top]
        if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) {
            continue
        }
        nd := g.NodeAt(x)
        is_zero_const := nd.effect == helios_ir.Effect.Pure && g.InputCount(x) == 0
        if nd.block == helios_ir.NoBlock {
            if is_zero_const {
                continue
            }
            if nd.effect != helios_ir.Effect.Pure || steps >= SinkDetachedWalkCap {
                return true
            }
            steps += 1
            for ki in 0..g.InputCount(x) {
                if top >= SinkDetachedWalkCap {
                    return true
                }
                stack[top] = g.Input(x, ki)
                top += 1
            }
            continue
        }
        if nd.block == h && nd.op != helios_ir.Op.Phi && !is_zero_const {
            return true
        }
    }
    return false
}

// Verifies that every header phi reverse-mapped by `poll_fs` (`PhiDirect`/`PhiBoxed` or invariant collision)
// is unambiguous (`[B2]`): rejects duplicate `IvStrip(latch_vals)` matched by `poll_fs` and invariant latch
// values matched by `poll_fs` whose entry input differs from their latch input, while ignoring unused/dead
// invariant PEA phis that `poll_fs` never references .
SinkPollBijectionOk(
    g: &helios_ir.Graph,
    tree: &LoopTree,
    l: LoopId,
    h_phis: []helios_ir.NodeId,
    latch_vals: []helios_ir.NodeId,
    poll_fs: helios_ir.FrameStateId,
): bool {
    entry_slot := IvEntryEdge(g, tree, l) else { return false }
    var stack: [SinkRematDepthLimit]helios_ir.NodeId = [0; SinkRematDepthLimit]
    fst := g.FrameStateAt(poll_fs)
    for fi_v in 0..int(fst.nvalues) {
        v := g.FrameStateValue(poll_fs, fi_v)
        if v == helios_ir.NoNode {
            continue
        }
        var top := 1
        var steps := 0
        stack[0] = v
        for top > 0 {
            top -= 1
            cur := stack[top]
            if cur == helios_ir.NoNode {
                continue
            }
            if int(cur) >= g.NodeCount() || g.IsDead(cur) {
                return false
            }
            steps += 1
            if steps > SinkRematDepthLimit {
                return false
            }
            op := g.Op(cur)
            if op == helios_ir.Op.RematObject || op == helios_ir.Op.RematArguments {
                for fi in 0..g.InputCount(cur) {
                    f := g.Input(cur, fi)
                    if f != helios_ir.NoNode {
                        if top >= SinkRematDepthLimit {
                            return false
                        }
                        stack[top] = f
                        top += 1
                    }
                }
                continue
            }
            x := IvStrip(g, cur)
            if x == helios_ir.NoNode || g.IsDead(x) {
                return false
            }
            var targets: [2]helios_ir.NodeId = [x, helios_ir.NoNode]
            var nt := 1
            xop := g.Op(x)
            is_box := match xop {
                .BoxInt32 | .BoxFloat64 | .BoxUint32 | .BoxBit | .BoxIndex { true }
                _ { false }
            }
            if is_box && g.InputCount(x) == 1 {
                targets[1] = IvStrip(g, g.Input(x, 0))
                nt = 2
            }
            for ti in 0..nt {
                tgt := targets[ti]
                if tgt == helios_ir.NoNode {
                    continue
                }
                var cnt := 0
                var hit_m := -1
                for m in 0..latch_vals.Len() {
                    if IvStrip(g, latch_vals[m]) == tgt {
                        cnt += 1
                        hit_m = m
                    }
                }
                if cnt > 1 {
                    return false
                }
                if cnt == 1 {
                    lv_m := latch_vals[hit_m]
                    if IvIsInvariant(g, tree, l, lv_m) {
                        if entry_slot < 0 || entry_slot >= g.InputCount(h_phis[hit_m]) ||
                            g.Input(h_phis[hit_m], entry_slot) != lv_m {
                            return false
                        }
                    }
                    break
                }
            }
        }
    }
    return true
}

// Classifies value `v` (used by a sunk `StoreGlobal` or `Poll` frame state in `body`) in terms of loop-invariant
// values or `latch_vals[m]` (the back-edge inputs of `h`'s phis).
SinkClassifyVal(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, v: helios_ir.NodeId, latch_vals: []helios_ir.NodeId): ?SinkValSpec {
    if v == helios_ir.NoNode || g.IsDead(v) {
        return none
    }
    x := IvStrip(g, v)
    if x == helios_ir.NoNode || g.IsDead(x) {
        return none
    }
    if IvIsInvariant(g, tree, l, x) {
        return some(SinkValSpec(kind: SinkValKind.Invariant, ref: x, box_op: helios_ir.Op.Copy, box_imm: 0))
    }
    for m in 0..latch_vals.Len() {
        if IvStrip(g, latch_vals[m]) == x {
            return some(SinkValSpec(kind: SinkValKind.PhiDirect, ref: Trunc[u32](m), box_op: helios_ir.Op.Copy, box_imm: 0))
        }
    }
    op := g.Op(x)
    is_box := match op {
        .BoxInt32 | .BoxFloat64 | .BoxUint32 | .BoxBit | .BoxIndex { true }
        _ { false }
    }
    if is_box && g.InputCount(x) == 1 {
        inner := IvStrip(g, g.Input(x, 0))
        for m in 0..latch_vals.Len() {
            if IvStrip(g, latch_vals[m]) == inner {
                return some(SinkValSpec(kind: SinkValKind.PhiBoxed, ref: Trunc[u32](m), box_op: op, box_imm: g.NodeAt(x).imm))
            }
        }
    }
    return none
}

// Materializes `spec` in block `blk` (no terminator yet) using `ip_phis`, ensuring any in-loop pure constant
// is hoisted to `preheader` before its terminator so it dominates `blk`.
SinkMaterialize(g: mut helios_ir.Graph, tree: &LoopTree, l: LoopId, blk: helios_ir.BlockId, spec: SinkValSpec, ip_phis: []helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    return match spec.kind {
        .Invariant {
            pre := tree.LoopAt(l).preheader
            if pre != helios_ir.NoBlock && !g.BlockAt(pre).dead {
                pt := g.Terminator(pre)
                if pt != helios_ir.NoNode {
                    try LoptEnsureConstsBefore(g, tree, l, spec.ref, pt)
                }
            }
            spec.ref
        }
        .PhiDirect { ip_phis[int(spec.ref)] }
        .PhiBoxed {
            if spec.box_op == helios_ir.Op.BoxIndex {
                try g.AddImm(blk, spec.box_op, helios_ir.Rep.Tagged, spec.box_imm, [ip_phis[int(spec.ref)]][..])
            } else {
                try g.Add(blk, spec.box_op, helios_ir.Rep.Tagged, [ip_phis[int(spec.ref)]][..])
            }
        }
    }
}

// True when frame-state value `v` (recursively through PEA `RematObject`/`RematArguments`, depth <= 16) can be
// materialized at `outer_latch` from `latch_vals` and loop-invariant values.
SinkCheckFsVal(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, v: helios_ir.NodeId, latch_vals: []helios_ir.NodeId): bool {
    if v == helios_ir.NoNode {
        return true
    }
    var stack: [SinkRematDepthLimit]helios_ir.NodeId = [0; SinkRematDepthLimit]
    var top := 0
    var steps := 0
    stack[0] = v
    top = 1
    for top > 0 {
        top -= 1
        x := stack[top]
        if x == helios_ir.NoNode {
            continue
        }
        if int(x) >= g.NodeCount() || g.IsDead(x) {
            return false
        }
        steps += 1
        if steps > SinkRematDepthLimit {
            return false
        }
        op := g.Op(x)
        if op == helios_ir.Op.RematObject || op == helios_ir.Op.RematArguments {
            for fi in 0..g.InputCount(x) {
                f := g.Input(x, fi)
                if f != helios_ir.NoNode {
                    if top >= SinkRematDepthLimit {
                        return false
                    }
                    stack[top] = f
                    top += 1
                }
            }
            continue
        }
        if SinkClassifyVal(g, tree, l, x, latch_vals).IsNone() {
            return false
        }
    }
    return true
}

// Rebuilds frame-state value `v` (cloning modified PEA `RematObject`/`RematArguments`, bounded depth <= 16) in `blk`.
SinkRebuildFsVal(g: mut helios_ir.Graph, tree: &LoopTree, l: LoopId, v: helios_ir.NodeId, latch_vals: []helios_ir.NodeId, ip_phis: []helios_ir.NodeId, blk: helios_ir.BlockId, depth: int): layout.CompileError!helios_ir.NodeId {
    if v == helios_ir.NoNode {
        return helios_ir.NoNode
    }
    if depth >= SinkRematDepthLimit {
        fail layout.CompileError.Internal()
    }
    op := g.Op(v)
    if op == helios_ir.Op.RematObject || op == helios_ir.Op.RematArguments {
        nin := g.InputCount(v)
        if nin > SinkRematDepthLimit {
            fail layout.CompileError.Internal()
        }
        var buf: [SinkRematDepthLimit]helios_ir.NodeId = [0; SinkRematDepthLimit]
        var changed := false
        for fi in 0..nin {
            old_f := g.Input(v, fi)
            new_f := try SinkRebuildFsVal(g, tree, l, old_f, latch_vals, ip_phis, blk, depth + 1)
            buf[fi] = new_f
            if new_f != old_f {
                changed = true
            }
        }
        if !changed {
            return v
        }
        return try g.AddImm(helios_ir.NoBlock, op, g.RepOf(v), g.NodeAt(v).imm, buf[0..nin])
    }
    spec := SinkClassifyVal(&*g, tree, l, v, latch_vals) else { fail layout.CompileError.Internal() }
    return try SinkMaterialize(g, tree, l, blk, spec, ip_phis)
}

// Validates that `poll`'s frame state is an outer-frame state (`code == 0`, `parent == NoFrameState`, preserving J25)
// and that every node it mentions can be materialized at `outer_latch`.
SinkCheckFrameState(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, fs: helios_ir.FrameStateId, latch_vals: []helios_ir.NodeId): bool {
    if fs == helios_ir.NoFrameState || int(fs) >= g.FrameStateCount() {
        return false
    }
    st := g.FrameStateAt(fs)
    if st.parent != helios_ir.NoFrameState || st.code != 0 || st.pending != helios_ir.NoReg {
        return false
    }
    for k in 0..int(st.nvalues) {
        v := g.FrameStateValue(fs, k)
        if v != helios_ir.NoNode && !SinkCheckFsVal(g, tree, l, v, latch_vals) {
            return false
        }
    }
    return true
}

// Re-interns `poll`'s frame-state chain for `outer_latch` (or `chunk_prep`), materializing any boxed entries in `blk`.
SinkRebuildFrameState(g: mut helios_ir.Graph, tree: &LoopTree, l: LoopId, fs: helios_ir.FrameStateId, latch_vals: []helios_ir.NodeId, ip_phis: []helios_ir.NodeId, blk: helios_ir.BlockId, vals: mut List[helios_ir.NodeId]): layout.CompileError!helios_ir.FrameStateId {
    var chain: [RngMaxFrames]helios_ir.FrameStateId = [0; RngMaxFrames]
    var depth := 0
    var cur := fs
    for cur != helios_ir.NoFrameState {
        chain[depth] = cur
        depth += 1
        cur = g.FrameStateAt(cur).parent
    }
    var parent := helios_ir.NoFrameState
    var d := depth
    for d > 0 {
        d -= 1
        st := *g.FrameStateAt(chain[d])
        vals.Clear()
        for k in 0..int(st.nvalues) {
            v := g.FrameStateValue(chain[d], k)
            mv := try SinkRebuildFsVal(g, tree, l, v, latch_vals, ip_phis, blk, 0)
            vals.Push(mv) else { fail LoopOom() }
        }
        parent = try g.InternFrameState(st.code, st.offset, parent, st.pending, vals.Items())
    }
    return parent
}

// True when `root` (or any field reachable through PEA `RematObject`/`RematArguments`, bounded iterative stack <= 16)
// references a non-phi, non-const node placed in outer header `h` or an unremapped non-const detached node.
SinkValUsesHeaderNode(g: &helios_ir.Graph, h: helios_ir.BlockId, root: helios_ir.NodeId): bool {
    if root == helios_ir.NoNode {
        return false
    }
    var stack: [SinkRematDepthLimit]helios_ir.NodeId = [0; SinkRematDepthLimit]
    var top := 0
    var steps := 0
    stack[0] = root
    top = 1
    for top > 0 {
        top -= 1
        x := stack[top]
        if x == helios_ir.NoNode {
            continue
        }
        if int(x) >= g.NodeCount() || g.IsDead(x) {
            return true
        }
        steps += 1
        if steps > SinkRematDepthLimit {
            return true
        }
        op := g.Op(x)
        if op == helios_ir.Op.RematObject || op == helios_ir.Op.RematArguments {
            for fi in 0..g.InputCount(x) {
                f := g.Input(x, fi)
                if f != helios_ir.NoNode {
                    if top >= SinkRematDepthLimit {
                        return true
                    }
                    stack[top] = f
                    top += 1
                }
            }
            continue
        }
        if SinkUsesHeaderNode(g, h, x) {
            return true
        }
    }
    return false
}

// True when any value in `fs0`'s frame-state chain (including recursively inside `RematObject`/`RematArguments`)
// references a non-phi, non-const node placed in outer header `h`.
SinkFsUsesHeaderNode(g: &helios_ir.Graph, h: helios_ir.BlockId, fs0: helios_ir.FrameStateId): bool {
    var cur := fs0
    var depth := 0
    for cur != helios_ir.NoFrameState {
        if int(cur) >= g.FrameStateCount() || depth >= RngMaxFrames {
            return true
        }
        st := g.FrameStateAt(cur)
        for k in 0..int(st.nvalues) {
            v := g.FrameStateValue(cur, k)
            if v != helios_ir.NoNode && SinkValUsesHeaderNode(g, h, v) {
                return true
            }
        }
        cur = st.parent
        depth += 1
    }
    return false
}

// Remaps outer header phis `h_phis[m]` -> `ip_phis[m]` inside `v`, recursively cloning modified PEA
// `RematObject`/`RematArguments` and detached pure nodes (bounded depth <= 16) so shared pre-loop recipes are never
// mutated in place .
SinkRemapVal(g: mut helios_ir.Graph, v: helios_ir.NodeId, h_phis: []helios_ir.NodeId, ip_phis: []helios_ir.NodeId, depth: int): layout.CompileError!helios_ir.NodeId {
    if v == helios_ir.NoNode {
        return helios_ir.NoNode
    }
    if depth >= SinkRematDepthLimit {
        fail layout.CompileError.Internal()
    }
    for m in 0..h_phis.Len() {
        if v == h_phis[m] {
            return ip_phis[m]
        }
    }
    op := g.NodeAt(v).op
    imm := g.NodeAt(v).imm
    is_detached_pure := g.NodeAt(v).block == helios_ir.NoBlock && g.NodeAt(v).effect == helios_ir.Effect.Pure && g.InputCount(v) > 0
    if op == helios_ir.Op.RematObject || op == helios_ir.Op.RematArguments || is_detached_pure {
        nin := g.InputCount(v)
        if nin > SinkRematDepthLimit {
            fail layout.CompileError.Internal()
        }
        var buf: [SinkRematDepthLimit]helios_ir.NodeId = [0; SinkRematDepthLimit]
        var changed := false
        for fi in 0..nin {
            old_f := g.Input(v, fi)
            new_f := try SinkRemapVal(g, old_f, h_phis, ip_phis, depth + 1)
            buf[fi] = new_f
            if new_f != old_f {
                changed = true
            }
        }
        if !changed {
            return v
        }
        return try g.AddImm(helios_ir.NoBlock, op, g.RepOf(v), imm, buf[0..nin])
    }
    return v
}

// Re-interns frame-state chain `fs0` of an in-body check, replacing every outer header phi `h_phis[m]` (including
// inside PEA `RematObject`/`RematArguments`) with `ip_phis[m]` so mid-chunk exits report exact iteration state.
SinkRemapFrameState(g: mut helios_ir.Graph, fs0: helios_ir.FrameStateId, h_phis: []helios_ir.NodeId, ip_phis: []helios_ir.NodeId, vals: mut List[helios_ir.NodeId]): layout.CompileError!helios_ir.FrameStateId {
    var chain: [RngMaxFrames]helios_ir.FrameStateId = [0; RngMaxFrames]
    var depth := 0
    var cur := fs0
    for cur != helios_ir.NoFrameState {
        if int(cur) >= g.FrameStateCount() || depth >= RngMaxFrames {
            fail layout.CompileError.Internal()
        }
        chain[depth] = cur
        depth += 1
        cur = g.FrameStateAt(cur).parent
    }
    var parent := helios_ir.NoFrameState
    var d := depth
    for d > 0 {
        d -= 1
        st := *g.FrameStateAt(chain[d])
        vals.Clear()
        for k in 0..int(st.nvalues) {
            v := try SinkRemapVal(g, g.FrameStateValue(chain[d], k), h_phis, ip_phis, 0)
            vals.Push(v) else { fail LoopOom() }
        }
        parent = try g.InternFrameState(st.code, st.offset, parent, st.pending, vals.Items())
    }
    return parent
}

// True when every live use of `target` in `g` (nodes and frame states) is in `{a0, a1, a2, a3}`.
SinkOnlyUsedBy(g: &helios_ir.Graph, target: helios_ir.NodeId, a0: helios_ir.NodeId, a1: helios_ir.NodeId, a2: helios_ir.NodeId, a3: helios_ir.NodeId): bool {
    for ni in 0..g.NodeCount() {
        n := Trunc[u32](ni)
        if !helios_ir.IsLiveNode(g, n) {
            continue
        }
        allowed := n == a0 || n == a1 || n == a2 || n == a3
        if !allowed {
            for k in 0..g.InputCount(n) {
                if g.Input(n, k) == target {
                    return false
                }
            }
        }
        fs := g.NodeAt(n).frame_state
        if fs != helios_ir.NoFrameState && LoptFrameStateMentions(g, fs, target) {
            return false
        }
    }
    return true
}

// Recognizes a single `CaptureCellValue` `Int32` `+1` read-modify-write chain across `body_chain` with loop-invariant
// `cell_idx` and zero aliasing reads/writes of `CaptureCellValue`.
SinkMatchCaptureCell(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, h: helios_ir.BlockId, body_chain: []helios_ir.BlockId): SinkCellPromo {
    cell_off := u64(layout.CaptureCellValue)
    cell_locs := helios_ir.LocSet.Field(0, Trunc[u32](layout.CaptureCellValue))
    var load_node := helios_ir.NoNode
    var store_node := helios_ir.NoNode
    var cell_idx := helios_ir.NoNode
    var seen_poll := false
    for bi in 0..body_chain.Len() {
        var n := g.First(body_chain[bi])
        for n != helios_ir.NoNode {
            nd := g.NodeAt(n)
            if nd.op == helios_ir.Op.Poll {
                seen_poll = true
            } else if nd.op == helios_ir.Op.LoadField && nd.imm == cell_off && nd.rep == helios_ir.Rep.Tagged && g.InputCount(n) == 1 {
                if seen_poll || load_node != helios_ir.NoNode || store_node != helios_ir.NoNode ||
                    (nd.flags & helios_ir.LoadSharedMem) != 0 || nd.locs.bits != cell_locs.bits {
                    return SinkNoCellPromo()
                }
                ci := g.Input(n, 0)
                if ci == helios_ir.NoNode || g.IsDead(ci) || g.RepOf(ci) != helios_ir.Rep.Index32 ||
                    !IvIsInvariant(g, tree, l, ci) || SinkUsesHeaderNode(g, h, ci) {
                    return SinkNoCellPromo()
                }
                load_node = n
                cell_idx = ci
            } else if nd.op == helios_ir.Op.StoreField && nd.imm == cell_off && g.InputCount(n) == 2 {
                if seen_poll || load_node == helios_ir.NoNode || store_node != helios_ir.NoNode ||
                    g.Input(n, 0) != cell_idx ||
                    (nd.flags & helios_ir.StoreSharedStruct) != 0 || nd.locs.bits != cell_locs.bits {
                    return SinkNoCellPromo()
                }
                store_node = n
            } else if (nd.effect == helios_ir.Effect.Read || nd.effect == helios_ir.Effect.Write) && nd.locs.MayAlias(cell_locs) {
                return SinkNoCellPromo()
            }
            n = g.Next(n)
        }
    }
    if load_node == helios_ir.NoNode || store_node == helios_ir.NoNode {
        return SinkNoCellPromo()
    }
    // Stored value must be `BoxInt32(add_node)`.
    boxed := IvStrip(g, g.Input(store_node, 1))
    if boxed == helios_ir.NoNode || g.IsDead(boxed) || g.Op(boxed) != helios_ir.Op.BoxInt32 || g.InputCount(boxed) != 1 {
        return SinkNoCellPromo()
    }
    add_node := IvStrip(g, g.Input(boxed, 0))
    if add_node == helios_ir.NoNode || g.IsDead(add_node) || g.RepOf(add_node) != helios_ir.Rep.Int32 || g.InputCount(add_node) != 2 {
        return SinkNoCellPromo()
    }
    add_op := g.Op(add_node)
    if add_op != helios_ir.Op.Int32Add && add_op != helios_ir.Op.Int32AddChecked {
        return SinkNoCellPromo()
    }
    // Identify `(unbox_node, one_node)` with constant step `+1`.
    var unbox_node := helios_ir.NoNode
    var one_node := helios_ir.NoNode
    for k in 0..2 {
        opd := IvStrip(g, g.Input(add_node, k))
        other := g.Input(add_node, 1 - k)
        if opd != helios_ir.NoNode && !g.IsDead(opd) && g.Op(opd) == helios_ir.Op.UnboxInt32 &&
            g.InputCount(opd) == 1 && IvStrip(g, g.Input(opd, 0)) == load_node {
            if c := IvConstOf(g, IvStrip(g, other)) {
                if c == 1 {
                    unbox_node = opd
                    one_node = other
                    break
                }
            }
        }
    }
    if unbox_node == helios_ir.NoNode {
        return SinkNoCellPromo()
    }
    // Locate optional `CheckTag(Int32)` / `TagTest+Guard`, `CheckNotHole`, and skeleton-split `Int32AddFits+Guard`.
    var tag_test := helios_ir.NoNode
    var tag_check := helios_ir.NoNode
    var hole_check := helios_ir.NoNode
    var ov_fits := helios_ir.NoNode
    var ov_guard := if add_op == helios_ir.Op.Int32AddChecked { add_node } else { helios_ir.NoNode }
    for bi in 0..body_chain.Len() {
        var n := g.First(body_chain[bi])
        for n != helios_ir.NoNode {
            op := g.Op(n)
            if op == helios_ir.Op.CheckTag && g.InputCount(n) == 1 && IvStrip(g, g.Input(n, 0)) == load_node &&
                g.NodeAt(n).imm == u64(u8(helios_ir.TagKind.Int32)) && tag_check == helios_ir.NoNode {
                tag_check = n
            } else if op == helios_ir.Op.TagTest && g.InputCount(n) == 1 && IvStrip(g, g.Input(n, 0)) == load_node &&
                g.NodeAt(n).imm == u64(u8(helios_ir.TagKind.Int32)) && tag_test == helios_ir.NoNode {
                tag_test = n
            } else if op == helios_ir.Op.Guard && g.InputCount(n) == 1 && tag_test != helios_ir.NoNode &&
                g.Input(n, 0) == tag_test && tag_check == helios_ir.NoNode {
                tag_check = n
            } else if op == helios_ir.Op.CheckNotHole && g.InputCount(n) == 1 && IvStrip(g, g.Input(n, 0)) == load_node &&
                hole_check == helios_ir.NoNode {
                hole_check = n
            } else if op == helios_ir.Op.Int32AddFits && g.InputCount(n) == 2 && add_op == helios_ir.Op.Int32Add && ov_fits == helios_ir.NoNode {
                a := IvStrip(g, g.Input(n, 0))
                b := IvStrip(g, g.Input(n, 1))
                c1 := IvConstOf(g, b)
                c0 := IvConstOf(g, a)
                if (a == unbox_node && c1.IsSome() && (c1 else { 0 }) == 1) ||
                    (b == unbox_node && c0.IsSome() && (c0 else { 0 }) == 1) {
                    ov_fits = n
                }
            } else if op == helios_ir.Op.Guard && g.InputCount(n) == 1 && ov_fits != helios_ir.NoNode &&
                g.Input(n, 0) == ov_fits && g.NodeAt(n).check == helios_ir.CheckKind.NoOverflow && ov_guard == helios_ir.NoNode {
                ov_guard = n
            }
            n = g.Next(n)
        }
    }
    if !SinkOnlyUsedBy(g, load_node, unbox_node, tag_test, tag_check, hole_check) {
        return SinkNoCellPromo()
    }
    if tag_test != helios_ir.NoNode &&
        (tag_check == helios_ir.NoNode || !SinkOnlyUsedBy(g, tag_test, tag_check, helios_ir.NoNode, helios_ir.NoNode, helios_ir.NoNode)) {
        return SinkNoCellPromo()
    }
    return SinkCellPromo(
        valid: true,
        cell_idx: cell_idx,
        load_node: load_node,
        store_node: store_node,
        unbox_node: unbox_node,
        add_node: add_node,
        one_node: one_node,
        tag_test: tag_test,
        tag_check: tag_check,
        hole_check: hole_check,
        ov_guard: ov_guard,
        ov_fits: ov_fits,
        ov_is_checked: add_op == helios_ir.Op.Int32AddChecked,
    )
}

// Strip-mines loop `l` when it is a straight-line jump-chain (`h -> b_0 -> ... -> b_{k-1} -> h`) counted, call-free
// `StoreGlobal` / `CaptureCell` / `Poll` loop (`step == 1`, `Lt`). Preserves every `b_j` block ID intact for J25.
// When `body_chain` contains remaining `Effect.Check` or `LoadGlobal`, sinks ONLY `Op.Poll` (keeping `StoreGlobal`
// and `CaptureCell` stores in place for J24 soundness while making the inner chunk loop safepoint-free!).
LoptGlobalSink.TryStripMine(mut self, g: mut helios_ir.Graph, l: LoopId): layout.CompileError!bool {
    tree := &self.facts.tree
    lp := tree.LoopAt(l)
    if lp.size != 1 || !LoptShaped(&*g, tree, l) || tree.Exits(l).Len() != 1 || tree.Latches(l).Len() != 1 || tree.Body(l).Len() < 2 {
        return false
    }
    h := lp.header
    latch := tree.Latches(l)[0]
    exit := tree.Exits(l)[0]
    ht := g.Terminator(h)
    if exit.from != h || exit.succ > 1 || ht == helios_ir.NoNode || g.Op(ht) != helios_ir.Op.Branch || g.Succs(h).Len() != 2 {
        return false
    }
    b0 := g.Succs(h)[1 - int(exit.succ)]
    // Walk linear jump chain `h -> b_0 -> b_1 -> ... -> b_{k-1} -> h`, keeping every block ID intact for J25.
    var body_chain := List[helios_ir.BlockId].New(self.arena)
    var cur_b := b0
    max_body := tree.Body(l).Len() - 1
    for body_chain.Len() < max_body {
        if cur_b == h || !tree.Contains(l, cur_b) || g.Preds(cur_b).Len() != 1 || g.FirstPhi(cur_b) != helios_ir.NoNode {
            return false
        }
        ct := g.Terminator(cur_b)
        if ct == helios_ir.NoNode || g.Op(ct) != helios_ir.Op.Jump || g.Succs(cur_b).Len() != 1 {
            return false
        }
        body_chain.Push(cur_b) else { fail LoopOom() }
        nxt := g.Succs(cur_b)[0]
        if nxt == h {
            if cur_b != latch {
                return false
            }
            break
        }
        cur_b = nxt
    }
    if body_chain.Len() != max_body || body_chain[body_chain.Len() - 1] != latch {
        return false
    }
    // Header must contain only pure nodes (compares, etc.) so chunk_prep runs cleanly after header's branch.
    var hn := g.First(h)
    for hn != helios_ir.NoNode {
        if g.NodeAt(hn).effect != helios_ir.Effect.Pure {
            return false
        }
        hn = g.Next(hn)
    }
    // Find a basic Int32 IV with step == 1, cmp == Lt, tested at header `h` on the phi itself.
    var iv_idx := NoIv
    var phi := g.FirstPhi(h)
    for phi != helios_ir.NoNode {
        k := self.facts.ivs.BasicOf(&*g, phi)
        if k != NoIv {
            iv := self.facts.ivs.At(k)
            if iv.test_block == h && !iv.on_next && iv.step == 1 && iv.cmp == helios_ir.CmpCode.Lt &&
                g.RepOf(iv.phi) == helios_ir.Rep.Int32 && iv.bound != helios_ir.NoNode && !g.IsDead(iv.bound) &&
                g.RepOf(iv.bound) == helios_ir.Rep.Int32 && IvIsBoundAvailable(&*g, tree, l, iv.bound) &&
                iv.stay < 2 && g.Succs(h)[int(iv.stay)] == b0 && exit.succ == 1 - iv.stay {
                iv_idx = k
                break
            }
        }
        phi = g.Next(phi)
    }
    if iv_idx == NoIv {
        return false
    }
    iv := *self.facts.ivs.At(iv_idx)
    latch_slot := g.PredIndex(h, latch) else { return false }

    // Collect all header phis and their back-edge inputs from `latch`.
    var h_phis := List[helios_ir.NodeId].New(self.arena)
    var latch_vals := List[helios_ir.NodeId].New(self.arena)
    var iv_phi_pos := -1
    phi = g.FirstPhi(h)
    for phi != helios_ir.NoNode {
        if phi == iv.phi {
            iv_phi_pos = h_phis.Len()
        }
        lv := g.Input(phi, latch_slot)
        if SinkUsesHeaderNode(&*g, h, lv) {
            return false
        }
        h_phis.Push(phi) else { fail LoopOom() }
        latch_vals.Push(lv) else { fail LoopOom() }
        phi = g.Next(phi)
    }
    if iv_phi_pos < 0 {
        return false
    }
    // Ensure IV back-edge step is unchecked and placed outside `h` .
    iv_step_node := IvStrip(&*g, latch_vals[iv_phi_pos])
    if iv_step_node == helios_ir.NoNode || g.Op(iv_step_node) != helios_ir.Op.Int32Add || SinkUsesHeaderNode(&*g, h, iv_step_node) {
        return false
    }

    // Pre-match an eligible `CaptureCellValue` scalar-promotion candidate across `body_chain`.
    var cell := SinkMatchCaptureCell(&*g, tree, l, h, body_chain.Items())
    var store_latch_vals := List[helios_ir.NodeId].New(self.arena)
    for lv in latch_vals.Items() {
        store_latch_vals.Push(lv) else { fail LoopOom() }
    }
    if cell.valid {
        store_latch_vals.Push(cell.add_node) else { fail LoopOom() }
    }

    // Verify `body_chain` has zero non-Poll calls, allocs, raw/atomic ops, header-placed operands, non-StoreGlobal
    // reads/writes aliasing Globals, or side effects/checks after `Poll` .
    var stores := List[SinkStoreDesc].New(self.arena)
    var store_nodes := List[helios_ir.NodeId].New(self.arena)
    var poll_node := helios_ir.NoNode
    var has_check := false
    var has_load_global := false
    var cell_chk_bad_fs := false
    for bi in 0..body_chain.Len() {
        var n := g.First(body_chain[bi])
        for n != helios_ir.NoNode {
            for ki in 0..g.InputCount(n) {
                if SinkUsesHeaderNode(&*g, h, g.Input(n, ki)) {
                    return false
                }
            }
            nd := g.NodeAt(n)
            if nd.op == helios_ir.Op.Poll {
                if poll_node != helios_ir.NoNode {
                    return false
                }
                if nd.frame_state == helios_ir.NoFrameState || int(nd.frame_state) >= g.FrameStateCount() {
                    return false
                }
                pst := g.FrameStateAt(nd.frame_state)
                if pst.parent != helios_ir.NoFrameState || pst.code != 0 {
                    return false
                }
                // `prep_fs` / `outer_latch` map `latch_vals[m]` back to `h_phis[m]`: require an unambiguous bijection
                // for every header phi actually referenced by `poll_fs` (`[B2]`), ignoring unused PEA phis .
                if !SinkPollBijectionOk(&*g, tree, l, h_phis.Items(), latch_vals.Items(), nd.frame_state) {
                    return false
                }
                if !SinkCheckFrameState(&*g, tree, l, nd.frame_state, latch_vals.Items()) {
                    return false
                }
                poll_node = n
                n = g.Next(n)
                continue
            }
            if nd.op == helios_ir.Op.StoreGlobal {
                if poll_node != helios_ir.NoNode || nd.imm == OsrDepCell || g.InputCount(n) != 1 {
                    return false
                }
                if !has_check && !has_load_global {
                    if spec := SinkClassifyVal(&*g, tree, l, g.Input(n, 0), store_latch_vals.Items()) {
                        var found := false
                        for si in 0..stores.Len() {
                            if stores[si].slot == nd.imm {
                                stores[si] = SinkStoreDesc(slot: nd.imm, flags: nd.flags, val: spec)
                                found = true
                                break
                            }
                        }
                        if !found {
                            stores.Push(SinkStoreDesc(slot: nd.imm, flags: nd.flags, val: spec)) else { fail LoopOom() }
                        }
                        store_nodes.Push(n) else { fail LoopOom() }
                    } else {
                        has_check = true
                    }
                }
                n = g.Next(n)
                continue
            }
            if nd.effect == helios_ir.Effect.Check {
                if poll_node != helios_ir.NoNode {
                    return false
                }
                is_cell_chk := cell.valid && (n == cell.tag_check || n == cell.hole_check || n == cell.ov_guard)
                if is_cell_chk {
                    if SinkFsUsesHeaderNode(&*g, h, nd.frame_state) {
                        cell_chk_bad_fs = true
                    }
                } else {
                    if SinkFsUsesHeaderNode(&*g, h, nd.frame_state) {
                        return false
                    }
                    has_check = true
                }
                n = g.Next(n)
                continue
            }
            if nd.op == helios_ir.Op.LoadGlobal {
                if poll_node != helios_ir.NoNode || nd.imm == OsrDepCell {
                    return false
                }
                has_load_global = true
                n = g.Next(n)
                continue
            }
            if nd.effect == helios_ir.Effect.Alloc || nd.effect == helios_ir.Effect.Call ||
                g.IsSafepoint(n) || nd.op == helios_ir.Op.LoadRaw ||
                nd.op == helios_ir.Op.StoreRaw || nd.op == helios_ir.Op.Atomic {
                return false
            }
            if nd.effect == helios_ir.Effect.Read || nd.effect == helios_ir.Effect.Write {
                if poll_node != helios_ir.NoNode || nd.locs.MayAlias(helios_ir.LocSet.Globals()) {
                    return false
                }
            }
            n = g.Next(n)
        }
    }
    // J24 soundness: CaptureCell promotion requires ZERO remaining mid-chunk `Effect.Check`s, no `LoadGlobal`,
    // and a valid `Poll` (providing `chunk_prep`'s outer-header entry frame state).
    if cell.valid && (has_check || has_load_global || poll_node == helios_ir.NoNode) {
        if cell_chk_bad_fs {
            return false
        }
        if cell.tag_check != helios_ir.NoNode || cell.hole_check != helios_ir.NoNode || cell.ov_guard != helios_ir.NoNode {
            has_check = true
        }
        cell.valid = false
    }
    if has_check || has_load_global {
        stores.Clear()
        store_nodes.Clear()
    }
    if !cell.valid && stores.Len() == 0 && poll_node == helios_ir.NoNode {
        return false
    }

    // Save `poll_node` metadata and `cell` check sites before mutating `body_chain`.
    var poll_fs := helios_ir.NoFrameState
    var poll_flags: u8 = 0
    var poll_locs := helios_ir.LocSet.Empty()
    var poll_site_code: u32 = 0
    var poll_site_off: u32 = 0
    var poll_has_site := false
    if poll_node != helios_ir.NoNode {
        pnd := g.NodeAt(poll_node)
        poll_fs = pnd.frame_state
        poll_flags = pnd.flags
        poll_locs = pnd.locs
        if pnd.site != helios_ir.NoSite {
            ps := g.SiteOf(poll_node)
            poll_site_code = ps.code
            poll_site_off = ps.offset
            poll_has_site = true
        }
    }
    var tag_site_code: u32 = 0
    var tag_site_off: u32 = 0
    var tag_has_site := false
    var ov_site_code: u32 = 0
    var ov_site_off: u32 = 0
    var ov_has_site := false
    if cell.valid {
        tag_src := if cell.tag_check != helios_ir.NoNode { cell.tag_check } else { cell.load_node }
        if g.NodeAt(tag_src).site != helios_ir.NoSite {
            ts := g.SiteOf(tag_src)
            tag_site_code = ts.code
            tag_site_off = ts.offset
            tag_has_site = true
        }
        if cell.ov_guard != helios_ir.NoNode && g.NodeAt(cell.ov_guard).site != helios_ir.NoSite {
            os := g.SiteOf(cell.ov_guard)
            ov_site_code = os.code
            ov_site_off = os.offset
            ov_has_site = true
        }
        // Ensure `cell.cell_idx` and `iv.bound` constants are available in `preheader` before `chunk_prep`/`outer_latch`.
        pt := g.Terminator(lp.preheader)
        try LoptEnsureConstsBefore(g, tree, l, cell.cell_idx, pt)
    }
    try LoptEnsureConstsBefore(g, tree, l, iv.bound, g.Terminator(lp.preheader))

    // Build CFG blocks: `h -> chunk_prep -> ih -> (b_0 -> ... -> latch -> ih), ih -> outer_latch -> h`.
    chunk_prep := try g.AddBlock()
    ih := try g.AddBlock()
    outer_latch := try g.AddBlock()

    // Redirect `h`'s staying edge to `chunk_prep`, preserving `exit.to`'s phi edge.
    h_cond := g.Input(ht, 0)
    try LoptSaveEdge(&*g, h, exit.to, mut self.scratch)
    if iv.stay == 0 {
        _ = try g.SetBranch(h, h_cond, chunk_prep, exit.to)
    } else {
        _ = try g.SetBranch(h, h_cond, exit.to, chunk_prep)
    }
    try LoptFillEdge(g, h, exit.to, self.scratch.Items())

    // `chunk_prep`: compute overflow-proof `chunk_end = iv + min_u64(bound - iv, GlobalSinkStride)`.
    iv64 := try g.Add(chunk_prep, helios_ir.Op.Int32ToWord64, helios_ir.Rep.Word64, [iv.phi][..])
    b64 := try g.Add(chunk_prep, helios_ir.Op.Int32ToWord64, helios_ir.Rep.Word64, [iv.bound][..])
    rem := try g.Add(chunk_prep, helios_ir.Op.Word64Sub, helios_ir.Rep.Word64, [b64, iv64][..])
    kspan := try g.AddImm(chunk_prep, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, GlobalSinkStride, helios_ir.NoInputs)
    lt_span := try g.Add(chunk_prep, helios_ir.Op.Word64Lt, helios_ir.Rep.Bit, [rem, kspan][..])
    take := try g.Add(chunk_prep, helios_ir.Op.Select, helios_ir.Rep.Word64, [lt_span, rem, kspan][..])
    end64 := try g.Add(chunk_prep, helios_ir.Op.Word64Add, helios_ir.Rep.Word64, [iv64, take][..])
    chunk_end := try g.Add(chunk_prep, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [end64][..])

    // If promoting a `CaptureCellValue`, load + tag-check + unbox + hoist chunk overflow guard in `chunk_prep`.
    var n_outer := helios_ir.NoNode
    if cell.valid {
        prep_fs := try SinkRebuildFrameState(g, tree, l, poll_fs, latch_vals.Items(), h_phis.Items(), chunk_prep, mut self.scratch)
        n_tagged := try g.AddImm(chunk_prep, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, u64(layout.CaptureCellValue), [cell.cell_idx][..])
        try g.SetLocs(n_tagged, helios_ir.LocSet.Field(0, Trunc[u32](layout.CaptureCellValue)))
        tag_chk := try g.AddImm(chunk_prep, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [n_tagged][..])
        try g.SetCheckKind(tag_chk, helios_ir.CheckKind.Hoist)
        try g.SetFrameState(tag_chk, prep_fs)
        if tag_has_site {
            try g.SetSite(tag_chk, tag_site_code, tag_site_off)
        }
        n_outer = try g.Add(chunk_prep, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [n_tagged][..])
        if cell.ov_guard != helios_ir.NoNode {
            // Exact signed 32-bit overflow proof for `step == +1`: `1 <= take32 <= 1024`, so
            // `n_outer <= INT32_MAX - take32` guarantees `n_outer + t` stays in `Int32` for all `1 <= t <= take32`.
            take32 := try g.Add(chunk_prep, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [take][..])
            max_i32 := try g.AddImm(chunk_prep, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0x7FFF_FFFF, helios_ir.NoInputs)
            ov_lim := try g.Add(chunk_prep, helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, [max_i32, take32][..])
            ov_ok := try g.Add(chunk_prep, helios_ir.Op.Int32Le, helios_ir.Rep.Bit, [n_outer, ov_lim][..])
            ov_gd := try g.Add(chunk_prep, helios_ir.Op.Guard, helios_ir.Rep.None, [ov_ok][..])
            try g.SetCheckKind(ov_gd, helios_ir.CheckKind.Hoist)
            try g.SetFrameState(ov_gd, prep_fs)
            if ov_has_site {
                try g.SetSite(ov_gd, ov_site_code, ov_site_off)
            }
        }
    }
    _ = try g.SetJump(chunk_prep, ih)

    // `ih`: create one inner header phi per outer header phi (plus `ip_cell_phi` if promoting a `CaptureCell`),
    // then test `ip_iv < chunk_end`.
    var ip_phis := List[helios_ir.NodeId].New(self.arena)
    for m in 0..h_phis.Len() {
        ip := try g.AddPhi(ih, g.RepOf(h_phis[m]))
        ip_phis.Push(ip) else { fail LoopOom() }
    }
    var ip_cell_phi := helios_ir.NoNode
    if cell.valid {
        ip_cell_phi = try g.AddPhi(ih, helios_ir.Rep.Int32)
    }
    icond := try g.Add(ih, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [ip_phis[iv_phi_pos], chunk_end][..])
    _ = try g.SetBranch(ih, icond, b0, outer_latch)

    // `outer_latch`: emit sunk `StoreGlobal`s, sunk `CaptureCellValue` `StoreField` with `StoreBarrier`, and rebuild
    // `Poll` frame state BEFORE mutating `body_chain` (`h_phis -> ip_phis`) or removing sunk nodes .
    var store_ip_phis := List[helios_ir.NodeId].New(self.arena)
    for ip in ip_phis.Items() {
        store_ip_phis.Push(ip) else { fail LoopOom() }
    }
    if cell.valid {
        store_ip_phis.Push(ip_cell_phi) else { fail LoopOom() }
    }
    for si in 0..stores.Len() {
        sd := stores[si]
        sv := try SinkMaterialize(g, tree, l, outer_latch, sd.val, store_ip_phis.Items())
        st := try g.AddImm(outer_latch, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, sd.slot, [sv][..])
        try g.SetFlags(st, sd.flags)
        try g.SetLocs(st, helios_ir.LocSet.Globals())
    }
    if cell.valid {
        cell_box := try g.Add(outer_latch, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ip_cell_phi][..])
        cell_st := try g.AddImm(outer_latch, helios_ir.Op.StoreField, helios_ir.Rep.None, u64(layout.CaptureCellValue), [cell.cell_idx, cell_box][..])
        try g.SetFlags(cell_st, helios_ir.StoreBarrier)
        try g.SetLocs(cell_st, helios_ir.LocSet.Field(0, Trunc[u32](layout.CaptureCellValue)))
    }
    if poll_node != helios_ir.NoNode {
        fs_out := try SinkRebuildFrameState(g, tree, l, poll_fs, latch_vals.Items(), ip_phis.Items(), outer_latch, mut self.scratch)
        npoll := try g.Add(outer_latch, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
        try g.SetFlags(npoll, poll_flags)
        try g.SetLocs(npoll, poll_locs)
        try g.SetFrameState(npoll, fs_out)
        if poll_has_site {
            try g.SetSite(npoll, poll_site_code, poll_site_off)
        }
    }
    _ = try g.SetJump(outer_latch, h)

    // Remove sunk `StoreGlobal`s, `Poll`, and promoted `CaptureCell` memory/check nodes from `body_chain`.
    for sn in store_nodes.Items() {
        try g.Remove(sn)
    }
    if poll_node != helios_ir.NoNode {
        try g.Remove(poll_node)
    }
    var cell_back := helios_ir.NoNode
    if cell.valid {
        try g.ReplaceUses(cell.unbox_node, ip_cell_phi)
        if cell.ov_is_checked {
            new_add := try g.InsertBefore(cell.add_node, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ip_cell_phi, cell.one_node][..])
            try g.ReplaceUses(cell.add_node, new_add)
            for m in 0..latch_vals.Len() {
                if latch_vals[m] == cell.add_node {
                    latch_vals[m] = new_add
                }
            }
            try g.Remove(cell.add_node)
            cell_back = new_add
        } else {
            cell_back = cell.add_node
            if cell.ov_guard != helios_ir.NoNode {
                try g.Remove(cell.ov_guard)
            }
            if cell.ov_fits != helios_ir.NoNode && SinkOnlyUsedBy(&*g, cell.ov_fits, helios_ir.NoNode, helios_ir.NoNode, helios_ir.NoNode, helios_ir.NoNode) {
                try g.Remove(cell.ov_fits)
            }
        }
        try g.Remove(cell.store_node)
        if cell.tag_check != helios_ir.NoNode {
            try g.Remove(cell.tag_check)
        }
        if cell.hole_check != helios_ir.NoNode {
            try g.Remove(cell.hole_check)
        }
        if cell.tag_test != helios_ir.NoNode {
            try g.Remove(cell.tag_test)
        }
        try g.Remove(cell.unbox_node)
        try g.Remove(cell.load_node)
    }

    // Remap uses of `h_phis` (including detached pure nodes and `RematObject`s in frame states) across all blocks of
    // `body_chain` to `ip_phis`, and redirect `latch`'s back-edge from `h` to `ih` .
    for bi in 0..body_chain.Len() {
        var bn := g.First(body_chain[bi])
        for bn != helios_ir.NoNode {
            for ki in 0..g.InputCount(bn) {
                opd := g.Input(bn, ki)
                new_opd := try SinkRemapVal(g, opd, h_phis.Items(), ip_phis.Items(), 0)
                if new_opd != opd {
                    try g.SetInput(bn, ki, new_opd)
                }
            }
            bfs := g.NodeAt(bn).frame_state
            if bfs != helios_ir.NoFrameState {
                nfs := try SinkRemapFrameState(g, bfs, h_phis.Items(), ip_phis.Items(), mut self.scratch)
                try g.SetFrameState(bn, nfs)
            }
            bn = g.Next(bn)
        }
    }
    _ = try g.SetJump(latch, ih)

    // Fill `ih`'s phi inputs for `chunk_prep` and `latch` (remapping direct outer-phi pass-throughs and detached pure
    // wrappers to `ip_phis`).
    prep_slot := g.PredIndex(ih, chunk_prep) else { fail layout.CompileError.Internal() }
    body_slot := g.PredIndex(ih, latch) else { fail layout.CompileError.Internal() }
    for m in 0..h_phis.Len() {
        try g.SetInput(ip_phis[m], prep_slot, h_phis[m])
        bv := try SinkRemapVal(g, latch_vals[m], h_phis.Items(), ip_phis.Items(), 0)
        try g.SetInput(ip_phis[m], body_slot, bv)
    }
    if cell.valid {
        try g.SetInput(ip_cell_phi, prep_slot, n_outer)
        try g.SetInput(ip_cell_phi, body_slot, cell_back)
    }

    // Fill `h`'s phi inputs for `outer_latch`.
    outer_slot := g.PredIndex(h, outer_latch) else { fail layout.CompileError.Internal() }
    for m in 0..h_phis.Len() {
        try g.SetInput(h_phis[m], outer_slot, ip_phis[m])
    }
    return true
}
