// Why: Sink redundant per-iteration global stores and polls out of hot Helios O2 loops to exit edges and strip-mined chunks.
// What: Global store sinking and strip-mining pass for Helios O2 loops.
// How: Splits hot counted loops into bounded inner chunks without per-iteration polls and rebuilds deopt frame states on exit blocks.

// Counted loop global-store & poll strip-mining:

// Runs after `LoptLicm` and before `LoptUnroll` in O2: strip-mines single-body counted, guard-free, call-free loops
// (`step == 1`, `cmp == Lt`) with chunk stride `GlobalSinkStride` (1024), moving `StoreGlobal` and `Poll` to the
// outer chunk latch so every `Poll` / interrupt / exit observes 100% exact global values while the inner chunk loop
// runs register-only and unrolls 4x.

import helios_ir
import layout

/// Inner-loop chunk bound for `LoptGlobalSink` strip-mining (bounds worst-case time between `Poll` checks to <1 us).
export const GlobalSinkStride: u64 = 1024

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

// True when `v` is a non-phi, non-zero-input-pure-const node placed in outer header `h` (or a non-const detached node).
// The inner chunk loop (`ih <-> body`) does not re-execute `h`, so any body operand or latch value referencing such a
// header computation would read a stale value across inner iterations (``).
SinkUsesHeaderNode(g: &helios_ir.Graph, h: helios_ir.BlockId, v: helios_ir.NodeId): bool {
    if v == helios_ir.NoNode || g.IsDead(v) {
        return false
    }
    nd := g.NodeAt(v)
    is_zero_const := nd.effect == helios_ir.Effect.Pure && g.InputCount(v) == 0
    if nd.block == helios_ir.NoBlock {
        return !is_zero_const
    }
    if nd.block == h {
        return nd.op != helios_ir.Op.Phi && !is_zero_const
    }
    return false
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

// Materializes `spec` in block `blk` (no terminator yet) using `ip_phis`.
SinkMaterialize(g: mut helios_ir.Graph, blk: helios_ir.BlockId, spec: SinkValSpec, ip_phis: []helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    return match spec.kind {
        .Invariant { spec.ref }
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

// Validates that every node in `poll`'s frame-state chain can be materialized at `outer_latch`.
SinkCheckFrameState(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, fs: helios_ir.FrameStateId, latch_vals: []helios_ir.NodeId): bool {
    var cur := fs
    var depth := 0
    for cur != helios_ir.NoFrameState {
        if int(cur) >= g.FrameStateCount() || depth >= RngMaxFrames {
            return false
        }
        st := g.FrameStateAt(cur)
        if st.pending != helios_ir.NoReg {
            return false
        }
        for k in 0..int(st.nvalues) {
            v := g.FrameStateValue(cur, k)
            if v != helios_ir.NoNode && SinkClassifyVal(g, tree, l, v, latch_vals).IsNone() {
                return false
            }
        }
        cur = st.parent
        depth += 1
    }
    return true
}

// Re-interns `poll`'s frame-state chain for `outer_latch`, materializing any boxed entries in `outer_latch`.
SinkRebuildFrameState(g: mut helios_ir.Graph, tree: &LoopTree, l: LoopId, fs: helios_ir.FrameStateId, latch_vals: []helios_ir.NodeId, ip_phis: []helios_ir.NodeId, outer_latch: helios_ir.BlockId, vals: mut List[helios_ir.NodeId]): layout.CompileError!helios_ir.FrameStateId {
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
            if v == helios_ir.NoNode {
                vals.Push(helios_ir.NoNode) else { fail LoopOom() }
            } else {
                spec := SinkClassifyVal(&*g, tree, l, v, latch_vals) else { fail layout.CompileError.Internal() }
                mv := try SinkMaterialize(g, outer_latch, spec, ip_phis)
                vals.Push(mv) else { fail LoopOom() }
            }
        }
        parent = try g.InternFrameState(st.code, st.offset, parent, st.pending, vals.Items())
    }
    return parent
}

// True when any value in `fs0`'s frame-state chain is a non-phi, non-const node placed in outer header `h`.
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
            if v != helios_ir.NoNode && SinkUsesHeaderNode(g, h, v) {
                return true
            }
        }
        cur = st.parent
        depth += 1
    }
    return false
}

// Re-interns frame-state chain `fs0` of an in-body check, replacing every outer header phi `h_phis[m]` with
// the corresponding inner chunk phi `ip_phis[m]` so mid-chunk exits report the exact current iteration's state.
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
            var v := g.FrameStateValue(chain[d], k)
            if v != helios_ir.NoNode {
                for m in 0..h_phis.Len() {
                    if v == h_phis[m] {
                        v = ip_phis[m]
                        break
                    }
                }
            }
            vals.Push(v) else { fail LoopOom() }
        }
        parent = try g.InternFrameState(st.code, st.offset, parent, st.pending, vals.Items())
    }
    return parent
}

// Strip-mines loop `l` when it is a single-body counted, call-free `StoreGlobal` / `Poll` loop (`step == 1`, `Lt`).
// When `body` contains `Effect.Check` or `LoadGlobal`, sinks ONLY `Op.Poll` (keeping `StoreGlobal` in `body` so
// mid-chunk check deopts and global reads observe exact values while making the inner chunk loop safepoint-free!).
LoptGlobalSink.TryStripMine(mut self, g: mut helios_ir.Graph, l: LoopId): layout.CompileError!bool {
    tree := &self.facts.tree
    lp := tree.LoopAt(l)
    if lp.size != 1 || !LoptShaped(&*g, tree, l) || tree.Exits(l).Len() != 1 || tree.Latches(l).Len() != 1 || tree.Body(l).Len() != 2 {
        return false
    }
    h := lp.header
    body := tree.Latches(l)[0]
    if body == h || g.Preds(body).Len() != 1 || g.FirstPhi(body) != helios_ir.NoNode {
        return false
    }
    ht := g.Terminator(h)
    bt := g.Terminator(body)
    if ht == helios_ir.NoNode || g.Op(ht) != helios_ir.Op.Branch || g.Succs(h).Len() != 2 || bt == helios_ir.NoNode || g.Op(bt) != helios_ir.Op.Jump {
        return false
    }
    exit := tree.Exits(l)[0]
    if exit.from != h {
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
                iv.stay < 2 && g.Succs(h)[int(iv.stay)] == body && exit.succ == 1 - iv.stay {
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
    latch_slot := g.PredIndex(h, body) else { return false }

    // Collect all header phis and their back-edge inputs from `body`.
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
    // Ensure IV back-edge step is unchecked and placed outside `h` (``).
    iv_step_node := IvStrip(&*g, latch_vals[iv_phi_pos])
    if iv_step_node == helios_ir.NoNode || g.Op(iv_step_node) != helios_ir.Op.Int32Add || SinkUsesHeaderNode(&*g, h, iv_step_node) {
        return false
    }

    // Verify `body` has zero non-Poll calls, allocs, raw/atomic ops, header-placed operands, non-StoreGlobal
    // reads/writes aliasing Globals, or side effects/checks after `Poll`.
    // `Effect.Check` and `LoadGlobal` are allowed for `Poll`-only strip-mining (any `StoreGlobal` stays in `body`).
    var stores := List[SinkStoreDesc].New(self.arena)
    var store_nodes := List[helios_ir.NodeId].New(self.arena)
    var poll_node := helios_ir.NoNode
    var has_check := false
    var has_load_global := false
    var n := g.First(body)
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
                if spec := SinkClassifyVal(&*g, tree, l, g.Input(n, 0), latch_vals.Items()) {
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
                    // Cannot sink this StoreGlobal; fall back to Poll-only strip-mining.
                    has_check = true
                }
            }
            n = g.Next(n)
            continue
        }
        if nd.effect == helios_ir.Effect.Check {
            if poll_node != helios_ir.NoNode || SinkFsUsesHeaderNode(&*g, h, nd.frame_state) {
                return false
            }
            has_check = true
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
    if has_check || has_load_global {
        stores.Clear()
        store_nodes.Clear()
    }
    if stores.Len() == 0 && poll_node == helios_ir.NoNode {
        return false
    }

    // Save `poll_node` metadata before unlinking/removing it from `body`.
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

    // Build CFG blocks: `h -> chunk_prep -> ih -> (body <-> ih), ih -> outer_latch -> h`.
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
    _ = try g.SetJump(chunk_prep, ih)

    // `ih`: create one inner header phi per outer header phi, then test `ip_iv < chunk_end`.
    var ip_phis := List[helios_ir.NodeId].New(self.arena)
    for m in 0..h_phis.Len() {
        ip := try g.AddPhi(ih, g.RepOf(h_phis[m]))
        ip_phis.Push(ip) else { fail LoopOom() }
    }
    icond := try g.Add(ih, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [ip_phis[iv_phi_pos], chunk_end][..])
    _ = try g.SetBranch(ih, icond, body, outer_latch)

    // `outer_latch`: emit sunk `StoreGlobal`s and rebuild `Poll` frame state BEFORE mutating `body`'s inputs
    // (`h_phis -> ip_phis`) or removing `store_nodes`/`poll_node`, so `SinkClassifyVal` sees unmodified `body` (``).
    for si in 0..stores.Len() {
        sd := stores[si]
        sv := try SinkMaterialize(g, outer_latch, sd.val, ip_phis.Items())
        st := try g.AddImm(outer_latch, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, sd.slot, [sv][..])
        try g.SetFlags(st, sd.flags)
        try g.SetLocs(st, helios_ir.LocSet.Globals())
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

    // Remove sunk `StoreGlobal`s and `Poll` from `body`, remap uses of `h_phis` inside `body` to `ip_phis`,
    // and redirect `body`'s back-edge from `h` to `ih`.
    for sn in store_nodes.Items() {
        try g.Remove(sn)
    }
    if poll_node != helios_ir.NoNode {
        try g.Remove(poll_node)
    }
    var bn := g.First(body)
    for bn != helios_ir.NoNode {
        for ki in 0..g.InputCount(bn) {
            opd := g.Input(bn, ki)
            for m in 0..h_phis.Len() {
                if opd == h_phis[m] {
                    try g.SetInput(bn, ki, ip_phis[m])
                    break
                }
            }
        }
        bfs := g.NodeAt(bn).frame_state
        if bfs != helios_ir.NoFrameState {
            nfs := try SinkRemapFrameState(g, bfs, h_phis.Items(), ip_phis.Items(), mut self.scratch)
            try g.SetFrameState(bn, nfs)
        }
        bn = g.Next(bn)
    }
    _ = try g.SetJump(body, ih)

    // Fill `ih`'s phi inputs for `chunk_prep` and `body` (remapping direct outer-phi pass-throughs to `ip_phis`).
    prep_slot := g.PredIndex(ih, chunk_prep) else { fail layout.CompileError.Internal() }
    body_slot := g.PredIndex(ih, body) else { fail layout.CompileError.Internal() }
    for m in 0..h_phis.Len() {
        try g.SetInput(ip_phis[m], prep_slot, h_phis[m])
        var bv := latch_vals[m]
        for j in 0..h_phis.Len() {
            if bv == h_phis[j] {
                bv = ip_phis[j]
                break
            }
        }
        try g.SetInput(ip_phis[m], body_slot, bv)
    }

    // Fill `h`'s phi inputs for `outer_latch`.
    outer_slot := g.PredIndex(h, outer_latch) else { fail layout.CompileError.Internal() }
    for m in 0..h_phis.Len() {
        try g.SetInput(h_phis[m], outer_slot, ip_phis[m])
    }
    return true
}
