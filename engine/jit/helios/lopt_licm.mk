// Invariant code motion of skeleton loads (engine docs 6.9's fourth row; 04 14.7;, ; L7-11). Pure
// nodes move by elaboration (6.5); this pass moves loads, which stay in the skeleton. A load moves to its loop's
// preheader when:
//
// 1. it runs on every iteration: its block dominates every latch (a load on some paths only, and its guards, are
// peeling's case: lopt_peel.mk);
// 2. its address is invariant: every operand is placed outside the loop or detached over invariant operands
// (iv.mk's `IvIsInvariant`), and none is an `Addr` (J26 keeps an address in its block);
// 3. no node in the loop may write its alias class: the loop's `Write` and `Call` nodes' location sets, plus every
// typed-array view class when the loop holds an `Atomic` node or any `Call` (04 14.7: such a node counts as a
// write of every typed-array class whose buffer is not proved unshared, and `LocSet` proves no buffer unshared:
// the fan-out's R4 fallback). A typed-array load is tested with every view class, since views of different kinds
// can share one buffer;
// 4. every guard that may make it valid moves with it. OCTAVIAN: "the guards that make a load valid" is read as every
// check or branch earlier on the load's path through the loop whose subjects meet the load's dependences
// (lopt_keys.mk), and, in turn, the dependences of each check that moves. Each such check must have invariant
// operands and, when it reads memory (shape, elements kind, function, realm, detachment, brand), a location set
// the loop does not write; a related branch (a test that leaves the loop, `typeof o == "object"` say) cannot
// move, so it keeps the load in the loop. A load hoisted above a guard it relies on would read the cage at an
// address no check vouched for (a fault on an attacker-chosen index, G1), so the relation errs towards keeping.
//
// The guards move first, in their order, each becoming a check of kind `Hoist` with the loop entry's frame state (the
// header's, from the loop's `Poll`, its phis read on the entry edge: lopt.mk's `LoptEntryState`) at its own site, so
// one that fails exits at the loop entry and the next compile keeps it in the loop (6.8). A load that needs a guard
// moved and has no entry state stays. Loops are visited innermost first, so a load moved to an inner preheader can
// move again out of its outer loop. Unit of step budget: one loop. O(loop nodes x guards on the path).

import helios_ir
import layout
import oct_heap.cage
import oct_object.elements

/// The skeleton-load motion pass's state (see the file comment).
export view struct LoptLicm {
    facts: LoptFacts
    uses: helios_ir.UseIndex
    // The next loop to visit, counting down: innermost first.
    next: int
    moved: int
    hoisted: int
    // The guards met so far on the loop's every-iteration path, in order, with their subjects.
    seen: List[LoptGuard]
    // The guards that move with the load being decided, last first.
    related: List[helios_ir.NodeId]
    // The every-iteration blocks of the loop, header last.
    chain: List[helios_ir.BlockId]
    vals: List[helios_ir.NodeId]
    // Scratch storage for validating elements-pointer user motion without aliasing `seen`/`vals`.
    tmp_guards: List[LoptGuard]
    tmp_vals: List[helios_ir.NodeId]
    entry_fs: helios_ir.FrameStateId
    entry_fs_done: bool
    preserve_spectre: bool
    after_mask_unroll: bool
    orig_nodes: int
}

// A guard met on the path: a check, or a `Branch` or `Switch` ending a block of the path (`branch`), which cannot
// move.
struct LoptGuard {
    node: helios_ir.NodeId
    branch: bool
    subjects: LoptKeys
}

/// The pass's state for `g` in `a`.
export LoptLicm.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LoptLicm from a {
    return try LoptLicm.NewWithSpectre(a, g, false)
}

/// LICM pass with explicit `preserve_spectre`: never hoists a Spectre-masked load past its mask or bounds guard.
export LoptLicm.NewWithSpectre(a: &Arena, g: &helios_ir.Graph, preserve_spectre: bool): layout.CompileError!LoptLicm from a {
    facts := try LoptFacts.Build(a, g)
    uses := try helios_ir.BuildUseIndex(g, a)
    count := facts.tree.Count()
    return LoptLicm(
        facts: facts,
        uses: uses,
        next: count,
        moved: 0,
        hoisted: 0,
        seen: List[LoptGuard].New(a),
        related: List[helios_ir.NodeId].New(a),
        chain: List[helios_ir.BlockId].New(a),
        vals: List[helios_ir.NodeId].New(a),
        tmp_guards: List[LoptGuard].New(a),
        tmp_vals: List[helios_ir.NodeId].New(a),
        entry_fs: helios_ir.NoFrameState,
        entry_fs_done: false,
        preserve_spectre: preserve_spectre,
        after_mask_unroll: false,
        orig_nodes: g.NodeCount(),
    )
}

/// The number of loads moved to a preheader.
export LoptLicm.Moved(&self): int {
    return self.moved
}

/// The number of guards moved with them (now of kind `Hoist`).
export LoptLicm.Hoisted(&self): int {
    return self.hoisted
}

impl SteppedPass for LoptLicm {
    /// Visits up to `budget` loops, innermost first.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.next > 0 {
            self.next -= 1
            left -= 1
            l := Trunc[u32](self.next)
            lp := self.facts.tree.LoopAt(l)
            if !lp.irreducible && lp.preheader != helios_ir.NoBlock && !g.BlockAt(lp.preheader).dead && g.Terminator(lp.preheader) != helios_ir.NoNode {
                try self.VisitLoop(g, l)
            }
        }
        return if self.next > 0 { StepResult.More } else { StepResult.Done }
    }
}

// Fills `chain` with loop `l`'s blocks that dominate every latch, the header last: the dominator-tree path up from
// the latches' nearest common dominator to the header.
LoptLicm.Chain(mut self, l: LoopId): layout.CompileError!void {
    self.chain.Clear()
    h := self.facts.tree.LoopAt(l).header
    latches := self.facts.tree.Latches(l)
    if latches.Len() == 0 {
        return
    }
    limit := self.facts.rpo.order.Len() + 1
    var c := latches[0]
    var steps := 0
    for i in 1..latches.Len() {
        for c != h && c != helios_ir.NoBlock && !self.facts.dom.Dominates(c, latches[i]) {
            if steps >= limit {
                fail layout.CompileError.Internal()
            }
            steps += 1
            c = self.facts.dom.Idom(c)
        }
    }
    steps = 0
    for c != h && c != helios_ir.NoBlock {
        if steps >= limit {
            fail layout.CompileError.Internal()
        }
        steps += 1
        self.chain.Push(c) else { fail LoopOom() }
        c = self.facts.dom.Idom(c)
    }
    self.chain.Push(h) else { fail LoopOom() }
}

// True for pure total non-mask ops safe to hoist standalone out of a loop when all operands are loop-invariant.
// Note: `Index32ToWord64` is NEVER hoisted standalone (B-9 / `rows_shared_mem.mk` requires it to stay in the same
// block as every use with zero intervening safepoints); it is hoisted only atomically via `TryHoistIndex32Group`.
LoptIsHoistablePure(op: helios_ir.Op, preserve_spectre: bool): bool {
    if preserve_spectre {
        return match op {
            .Int32ToUint32 | .Uint32ToWord64 | .Word64Eq | .BitNot | .TagTest { true }
            _ { false }
        }
    }
    return match op {
        .Int32ToUint32 | .Uint32ToWord64 | .Word64ToInt32 | .Int32ToWord64 |
            .Int32ToFloat64 | .Uint32ToFloat64 | .BitToInt32 | .Uint32ToInt32 | .TagTest |
            .Word64Eq | .Word64Lt | .Word64Le | .Int32Eq | .Int32Ne | .Int32Lt | .Int32Le |
            .Uint32Eq | .Uint32Lt | .Uint32Le | .BitNot | .BitAnd | .BitOr | .BitXor |
            .Int32Add | .Int32Sub | .Int32Mul | .Int32And | .Int32Or | .Int32Xor | .Int32Not |
            .Int32Shl | .Int32Sar | .Int32Shr | .Word64Add | .Word64Sub | .Word64And |
            .Word64Or | .Word64Xor | .Word64Shl | .Word64Shr | .IndexClamp | .Copy { true }
        _ { false }
    }
}

// Ensures any placed zero-input pure constant operand of `n` still sitting inside loop `l` is hoisted before `t`.
LoptEnsureNodeConsts(g: mut helios_ir.Graph, tree: &LoopTree, l: LoopId, n: helios_ir.NodeId, t: helios_ir.NodeId): layout.CompileError!void {
    for k in 0..g.InputCount(n) {
        try LoptEnsureConstsBefore(g, tree, l, g.Input(n, k), t)
    }
}

// True when `x` is placed outside loop `l` (or floating), after any constant operand hoisting.
LoptPlacedOutside(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, x: helios_ir.NodeId): bool {
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) {
        return false
    }
    b := g.NodeAt(x).block
    return b == helios_ir.NoBlock || (b != helios_ir.DeadBlock && !tree.Contains(l, b))
}

// True when `arr[0..len]` already contains `x`.
LoptHasId(arr: []helios_ir.NodeId, len: int, x: helios_ir.NodeId): bool {
    for i in 0..len {
        if arr[i] == x {
            return true
        }
    }
    return false
}

// Atomically hoists `n = Index32ToWord64(elems)` together with ALL of its live users (`Word64Eq` -> optional `BitNot`
// -> `Guard`) into `preheader` with zero intervening safepoints, strictly preserving B-9 (`rows_shared_mem.mk`).
LoptLicm.TryHoistIndex32Group(mut self, g: mut helios_ir.Graph, l: LoopId, n: helios_ir.NodeId, eff: LoptEffects): layout.CompileError!bool {
    if g.InputCount(n) != 1 || !LoptInvariantOperands(&*g, &self.facts.tree, l, n) {
        return false
    }
    b := g.NodeAt(n).block
    pre := self.facts.tree.LoopAt(l).preheader
    w_users := self.uses.Users(n)
    if w_users.Len() == 0 || w_users.Len() > 8 {
        return false
    }
    var eqs: [8]helios_ir.NodeId = [0; 8]
    var neqs := 0
    var nots: [8]helios_ir.NodeId = [0; 8]
    var nnots := 0
    var guards: [8]helios_ir.NodeId = [0; 8]
    var nguards := 0
    for ui in 0..w_users.Len() {
        u := w_users[ui]
        if u == helios_ir.NoNode || int(u) >= g.NodeCount() || g.IsDead(u) ||
            g.Op(u) != helios_ir.Op.Word64Eq || g.NodeAt(u).block != b ||
            g.NodeAt(u).frame_state != helios_ir.NoFrameState || g.InputCount(u) != 2 {
            return false
        }
        // Verify `u` follows `n` in `b` with zero intervening safepoints.
        var found := false
        var cur := g.Next(n)
        for cur != helios_ir.NoNode {
            if cur == u {
                found = true
                break
            }
            if g.IsSafepoint(cur) || g.Op(cur) == helios_ir.Op.Poll {
                return false
            }
            cur = g.Next(cur)
        }
        if !found {
            return false
        }
        for k in 0..2 {
            opd := g.Input(u, k)
            if opd != n {
                if opd == helios_ir.NoNode || int(opd) >= g.NodeCount() || g.IsDead(opd) ||
                    g.RepOf(opd) == helios_ir.Rep.Addr || !IvIsInvariant(&*g, &self.facts.tree, l, opd) {
                    return false
                }
            }
        }
        if !LoptHasId(&eqs, neqs, u) {
            if neqs >= 8 {
                return false
            }
            eqs[neqs] = u
            neqs += 1
        }
        eq_users := self.uses.Users(u)
        if eq_users.Len() == 0 {
            return false
        }
        for ei in 0..eq_users.Len() {
            eu := eq_users[ei]
            if eu == helios_ir.NoNode || int(eu) >= g.NodeCount() || g.IsDead(eu) {
                return false
            }
            if g.Op(eu) == helios_ir.Op.BitNot {
                if g.NodeAt(eu).block != b || g.NodeAt(eu).frame_state != helios_ir.NoFrameState || g.InputCount(eu) != 1 || g.Input(eu, 0) != u {
                    return false
                }
                if !LoptHasId(&nots, nnots, eu) {
                    if nnots >= 8 {
                        return false
                    }
                    nots[nnots] = eu
                    nnots += 1
                }
                not_users := self.uses.Users(eu)
                if not_users.Len() == 0 {
                    return false
                }
                for gi in 0..not_users.Len() {
                    gu := not_users[gi]
                    if gu == helios_ir.NoNode || int(gu) >= g.NodeCount() || g.IsDead(gu) ||
                        g.Op(gu) != helios_ir.Op.Guard || g.NodeAt(gu).block != b || g.InputCount(gu) != 1 || g.Input(gu, 0) != eu {
                        return false
                    }
                    ck := g.NodeAt(gu).check
                    if ck == helios_ir.CheckKind.SameRealm || ck == helios_ir.CheckKind.Function ||
                        ck == helios_ir.CheckKind.Unreached || (self.preserve_spectre && ck == helios_ir.CheckKind.Bounds) {
                        return false
                    }
                    if !LoptHasId(&guards, nguards, gu) {
                        if nguards >= 8 {
                            return false
                        }
                        guards[nguards] = gu
                        nguards += 1
                    }
                }
            } else {
                if g.Op(eu) != helios_ir.Op.Guard || g.NodeAt(eu).block != b || g.InputCount(eu) != 1 || g.Input(eu, 0) != u {
                    return false
                }
                ck := g.NodeAt(eu).check
                if ck == helios_ir.CheckKind.SameRealm || ck == helios_ir.CheckKind.Function ||
                    ck == helios_ir.CheckKind.Unreached || (self.preserve_spectre && ck == helios_ir.CheckKind.Bounds) {
                    return false
                }
                if !LoptHasId(&guards, nguards, eu) {
                    if nguards >= 8 {
                        return false
                    }
                    guards[nguards] = eu
                    nguards += 1
                }
            }
        }
    }
    if nguards == 0 {
        return false
    }
    // Collect any earlier guards in `self.seen` that must move with `elems` before hoisting.
    self.related.Clear()
    var needs := LoptKeys.Of(&*g, n, true)
    var si := self.seen.Len()
    for si > 0 {
        si -= 1
        c := self.seen[si].node
        if g.IsDead(c) || g.NodeAt(c).block == pre || !self.seen[si].subjects.Meets(&needs) {
            continue
        }
        if self.seen[si].branch || !LoptInvariantOperands(&*g, &self.facts.tree, l, c) {
            return false
        }
        if LoptCheckReads(g.Op(c)) && !self.CheckCanHoist(&*g, l, c, eff, helios_ir.NoNode, helios_ir.NoNode) {
            return false
        }
        needs.AddClosure(&*g, c, true)
        self.related.Push(c) else { fail LoopOom() }
    }
    if !self.entry_fs_done {
        self.entry_fs = try LoptEntryState(g, &self.facts.tree, l, mut self.vals)
        self.entry_fs_done = true
    }
    if self.entry_fs == helios_ir.NoFrameState {
        return false
    }
    t := g.Terminator(pre)
    // Hoist related checks first, then `Index32ToWord64`, then all `Word64Eq` (zero safepoints in between),
    // then `BitNot` and `Guard`s.
    var k := self.related.Len()
    for k > 0 {
        k -= 1
        c := self.related[k]
        try LoptEnsureNodeConsts(g, &self.facts.tree, l, c, t)
        site := g.SiteOf(c)
        try g.Unlink(c)
        try g.PlaceBefore(c, t)
        try g.SetSite(c, site.code, site.offset)
        try g.SetCheckKind(c, helios_ir.CheckKind.Hoist)
        try g.SetFrameState(c, self.entry_fs)
        self.hoisted += 1
    }
    try LoptEnsureNodeConsts(g, &self.facts.tree, l, n, t)
    for i in 0..neqs {
        try LoptEnsureNodeConsts(g, &self.facts.tree, l, eqs[i], t)
    }
    try g.Unlink(n)
    try g.PlaceBefore(n, t)
    for i in 0..neqs {
        try g.Unlink(eqs[i])
        try g.PlaceBefore(eqs[i], t)
    }
    for i in 0..nnots {
        try g.Unlink(nots[i])
        try g.PlaceBefore(nots[i], t)
    }
    for i in 0..nguards {
        gu := guards[i]
        site := g.SiteOf(gu)
        try g.Unlink(gu)
        try g.PlaceBefore(gu, t)
        try g.SetSite(gu, site.code, site.offset)
        try g.SetCheckKind(gu, helios_ir.CheckKind.Hoist)
        try g.SetFrameState(gu, self.entry_fs)
        self.hoisted += 1
    }
    return true
}

// Reassociates wrapping `Int32Add(Int32Add(v, inv1), inv2)` -> `Int32Add(v, Int32Add(inv1, inv2))`, hoisting the
// invariant sum to `preheader` (never touches `Int32AddChecked` or floating-point adds).
LoptLicm.TryReassocInt32Add(mut self, g: mut helios_ir.Graph, l: LoopId, n: helios_ir.NodeId): layout.CompileError!bool {
    if self.preserve_spectre || g.Op(n) != helios_ir.Op.Int32Add || g.InputCount(n) != 2 || g.RepOf(n) != helios_ir.Rep.Int32 {
        return false
    }
    a := g.Input(n, 0)
    b := g.Input(n, 1)
    if a == helios_ir.NoNode || b == helios_ir.NoNode || g.IsDead(a) || g.IsDead(b) {
        return false
    }
    a_inv := g.RepOf(a) == helios_ir.Rep.Int32 && IvIsInvariant(&*g, &self.facts.tree, l, a)
    b_inv := g.RepOf(b) == helios_ir.Rep.Int32 && IvIsInvariant(&*g, &self.facts.tree, l, b)
    if a_inv == b_inv {
        return false
    }
    inv2 := if a_inv { a } else { b }
    inner := if a_inv { b } else { a }
    if g.Op(inner) != helios_ir.Op.Int32Add || g.InputCount(inner) != 2 || g.RepOf(inner) != helios_ir.Rep.Int32 {
        return false
    }
    ia := g.Input(inner, 0)
    ib := g.Input(inner, 1)
    if ia == helios_ir.NoNode || ib == helios_ir.NoNode || g.IsDead(ia) || g.IsDead(ib) {
        return false
    }
    ia_inv := g.RepOf(ia) == helios_ir.Rep.Int32 && IvIsInvariant(&*g, &self.facts.tree, l, ia)
    ib_inv := g.RepOf(ib) == helios_ir.Rep.Int32 && IvIsInvariant(&*g, &self.facts.tree, l, ib)
    if ia_inv == ib_inv {
        return false
    }
    inv1 := if ia_inv { ia } else { ib }
    v := if ia_inv { ib } else { ia }
    if g.RepOf(v) != helios_ir.Rep.Int32 {
        return false
    }
    t := g.Terminator(self.facts.tree.LoopAt(l).preheader)
    try LoptEnsureConstsBefore(g, &self.facts.tree, l, inv1, t)
    try LoptEnsureConstsBefore(g, &self.facts.tree, l, inv2, t)
    if !LoptPlacedOutside(&*g, &self.facts.tree, l, inv1) || !LoptPlacedOutside(&*g, &self.facts.tree, l, inv2) {
        return false
    }
    inv_sum := try g.InsertBefore(t, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, &[inv1, inv2])
    try g.SetInputs(n, &[v, inv_sum])
    return true
}

const LicmDepWalkCap: int = 32

// True when `root` depends on header phi `target` within loop `l` (bounded backward walk <= 32, fail-closed).
LicmDependsOnInLoop(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, root: helios_ir.NodeId, target: helios_ir.NodeId): bool {
    if root == helios_ir.NoNode || target == helios_ir.NoNode {
        return false
    }
    var stack: [LicmDepWalkCap]helios_ir.NodeId = [0; LicmDepWalkCap]
    var top := 1
    var steps := 0
    stack[0] = root
    for top > 0 {
        top -= 1
        x := stack[top]
        if x == target {
            return true
        }
        if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) {
            continue
        }
        nd := g.NodeAt(x)
        if nd.block != helios_ir.NoBlock && !tree.Contains(l, nd.block) {
            continue
        }
        if nd.op == helios_ir.Op.Phi {
            continue
        }
        steps += 1
        if steps > LicmDepWalkCap {
            return true
        }
        for ki in 0..g.InputCount(x) {
            if top >= LicmDepWalkCap {
                return true
            }
            stack[top] = g.Input(x, ki)
            top += 1
        }
    }
    return false
}

// Reassociates wrapping 32-bit loop-carried recurrence chains on a header `Phi:Int32` `s_phi` so the
// non-recurrent delta `a +/- b` executes in parallel off the loop-carried critical path :
// - `(s_phi + a) - b` / `(a + s_phi) - b` -> `s_phi + (a - b)`
// - `(s_phi + a) + b` (and commutative) -> `s_phi + (a + b)`
// - `(s_phi - a) - b` -> `s_phi - (a + b)`
// Pure mod-2^32 two's-complement identities; never touches `*Checked` or floating-point ops.
LoptLicm.TryReassocLoopRecurrence(mut self, g: mut helios_ir.Graph, l: LoopId, n: helios_ir.NodeId): layout.CompileError!bool {
    op := g.Op(n)
    if self.preserve_spectre || (op != helios_ir.Op.Int32Add && op != helios_ir.Op.Int32Sub) ||
        g.InputCount(n) != 2 || g.RepOf(n) != helios_ir.Rep.Int32 {
        return false
    }
    h := self.facts.tree.LoopAt(l).header
    nb := g.NodeAt(n).block
    in0 := g.Input(n, 0)
    in1 := g.Input(n, 1)
    if in0 == helios_ir.NoNode || in1 == helios_ir.NoNode || g.IsDead(in0) || g.IsDead(in1) {
        return false
    }
    var inner := helios_ir.NoNode
    var b_val := helios_ir.NoNode
    if op == helios_ir.Op.Int32Sub {
        inner = in0
        b_val = in1
    } else {
        // `Int32Add` is commutative: prefer whichever side is an in-block single-user `Int32Add` on a header `Phi`.
        if g.Op(in0) == helios_ir.Op.Int32Add && g.NodeAt(in0).block == nb {
            inner = in0
            b_val = in1
        } else if g.Op(in1) == helios_ir.Op.Int32Add && g.NodeAt(in1).block == nb {
            inner = in1
            b_val = in0
        } else {
            return false
        }
    }
    iop := g.Op(inner)
    if (iop != helios_ir.Op.Int32Add && iop != helios_ir.Op.Int32Sub) ||
        g.NodeAt(inner).block != nb || g.InputCount(inner) != 2 || g.RepOf(inner) != helios_ir.Rep.Int32 {
        return false
    }
    if op == helios_ir.Op.Int32Add && iop != helios_ir.Op.Int32Add {
        return false
    }
    if int(inner) >= self.orig_nodes {
        return false
    }
    i_users := self.uses.Users(inner)
    if i_users.Len() != 1 || i_users[0] != n {
        return false
    }
    ia := g.Input(inner, 0)
    ib := g.Input(inner, 1)
    if ia == helios_ir.NoNode || ib == helios_ir.NoNode || g.IsDead(ia) || g.IsDead(ib) {
        return false
    }
    ia_is_phi := g.Op(ia) == helios_ir.Op.Phi && g.NodeAt(ia).block == h && g.RepOf(ia) == helios_ir.Rep.Int32
    ib_is_phi := g.Op(ib) == helios_ir.Op.Phi && g.NodeAt(ib).block == h && g.RepOf(ib) == helios_ir.Rep.Int32
    var s_phi := helios_ir.NoNode
    var a_val := helios_ir.NoNode
    if iop == helios_ir.Op.Int32Sub {
        if !ia_is_phi || ib_is_phi {
            return false
        }
        s_phi = ia
        a_val = ib
    } else {
        if ia_is_phi && !ib_is_phi {
            s_phi = ia
            a_val = ib
        } else if ib_is_phi && !ia_is_phi {
            s_phi = ib
            a_val = ia
        } else {
            return false
        }
    }
    if g.RepOf(a_val) != helios_ir.Rep.Int32 || g.RepOf(b_val) != helios_ir.Rep.Int32 {
        return false
    }
    if LicmDependsOnInLoop(&*g, &self.facts.tree, l, a_val, s_phi) ||
        LicmDependsOnInLoop(&*g, &self.facts.tree, l, b_val, s_phi) {
        return false
    }
    if op == helios_ir.Op.Int32Sub && iop == helios_ir.Op.Int32Add {
        // `(s_phi + a) - b` -> `s_phi + (a - b)`.
        ab := try g.InsertBefore(n, helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, &[a_val, b_val])
        new_n := try g.InsertBefore(n, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, &[s_phi, ab])
        try g.ReplaceUses(n, new_n)
        try g.Remove(n)
        return true
    }
    // `(s_phi + a) + b` -> `s_phi + (a + b)` OR `(s_phi - a) - b` -> `s_phi - (a + b)`.
    ab := try g.InsertBefore(n, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, &[a_val, b_val])
    try g.SetInputs(n, &[s_phi, ab])
    return true
}

// True for unbox ops that may hoist together with their dominating `CheckTag` guards.
LoptIsUnbox(op: helios_ir.Op): bool {
    return match op {
        .UnboxIndex | .UnboxInt32 | .UnboxFloat64 | .UnboxBit { true }
        _ { false }
    }
}

// True for checks that may hoist standalone (`CheckShape`/`CheckElementsKind`/`CheckNotDetached`/`CheckBrandRange`,
// plus invariant `Guard`s in safepoint-free loops whose check kind is not realm/function/unreached).
LoptIsStandaloneCheck(g: &helios_ir.Graph, n: helios_ir.NodeId, eff: LoptEffects): bool {
    op := g.Op(n)
    if op == helios_ir.Op.Guard {
        if eff.safepoint {
            return false
        }
        return match g.NodeAt(n).check {
            .SameRealm | .Function | .Unreached { false }
            _ { true }
        }
    }
    return match op {
        .CheckShape | .CheckElementsKind | .CheckNotDetached | .CheckBrandRange { true }
        _ { false }
    }
}

// Moves every load of loop `l` that the file comment allows, walking the chain from the header down in execution
// order and noting each guard met. Also hoists loop-invariant unboxes (behind their moving `CheckTag` guards),
// standalone shape/kind/detachment/brand checks, and invariant pure helpers to unlock dense-array and `StoreField` LICM.
LoptLicm.VisitLoop(mut self, g: mut helios_ir.Graph, l: LoopId): layout.CompileError!void {
    try self.Chain(l)
    eff := LoptEffectsOf(&*g, &self.facts.tree, l)
    self.entry_fs = helios_ir.NoFrameState
    self.entry_fs_done = false
    self.seen.Clear()
    var ci := self.chain.Len()
    for ci > 0 {
        ci -= 1
        b := self.chain[ci]
        var n := g.First(b)
        for n != helios_ir.NoNode {
            prev := g.Prev(n)
            var next := g.Next(n)
            op := g.Op(n)
            var moved_multi := false
            if g.NodeAt(n).effect == helios_ir.Effect.Check {
                if self.after_mask_unroll && op == helios_ir.Op.LoadPropPoly && !eff.has_write && !eff.safepoint &&
                    g.InputCount(n) == 1 && g.Input(n, 0) != helios_ir.NoNode &&
                    g.NodeAt(g.Input(n, 0)).block == self.facts.tree.LoopAt(l).preheader {
                    if proof := LoptPackedProof(&*g, self.facts.tree.LoopAt(l).preheader, g.Input(n, 0)) {
                        self.related.Clear()
                        try self.MoveCheck(g, l, n, proof)
                        moved_multi = true
                    } else {
                        try self.Note(&*g, n, false)
                    }
                } else if LoptIsStandaloneCheck(&*g, n, eff) && (try self.MovableStandaloneCheck(&*g, l, n, eff)) {
                    if !self.entry_fs_done {
                        self.entry_fs = try LoptEntryState(g, &self.facts.tree, l, mut self.vals)
                        self.entry_fs_done = true
                    }
                    if self.entry_fs != helios_ir.NoFrameState {
                        try self.MoveCheck(g, l, n, self.entry_fs)
                        moved_multi = true
                    } else {
                        try self.Note(&*g, n, false)
                    }
                } else {
                    try self.Note(&*g, n, false)
                }
            } else if LoptIsUnbox(op) && (try self.MovableUnboxIndex(&*g, l, n, eff)) {
                if self.related.Len() > 0 && !self.entry_fs_done {
                    self.entry_fs = try LoptEntryState(g, &self.facts.tree, l, mut self.vals)
                    self.entry_fs_done = true
                }
                if self.related.Len() == 0 || self.entry_fs != helios_ir.NoFrameState {
                    try self.MoveNode(g, l, n, self.entry_fs, false)
                    moved_multi = true
                }
            } else if LoptIsLoad(op) && (try self.Movable(g, l, n, ci, eff)) {
                if self.related.Len() > 0 && !self.entry_fs_done {
                    self.entry_fs = try LoptEntryState(g, &self.facts.tree, l, mut self.vals)
                    self.entry_fs_done = true
                }
                if self.related.Len() == 0 || self.entry_fs != helios_ir.NoFrameState {
                    try self.MoveNode(g, l, n, self.entry_fs, true)
                    moved_multi = true
                }
            } else if op == helios_ir.Op.Index32ToWord64 {
                if try self.TryHoistIndex32Group(g, l, n, eff) {
                    moved_multi = true
                }
            } else if g.NodeAt(n).effect == helios_ir.Effect.Pure && g.InputCount(n) == 0 &&
                helios_ir.Info(op).pure && g.RepOf(n) != helios_ir.Rep.Addr {
                t := g.Terminator(self.facts.tree.LoopAt(l).preheader)
                try g.Unlink(n)
                try g.PlaceBefore(n, t)
            } else if g.NodeAt(n).effect == helios_ir.Effect.Pure && g.InputCount(n) > 0 &&
                g.RepOf(n) != helios_ir.Rep.Addr && LoptIsHoistablePure(op, self.preserve_spectre) &&
                LoptInvariantOperands(&*g, &self.facts.tree, l, n) {
                t := g.Terminator(self.facts.tree.LoopAt(l).preheader)
                try LoptEnsureNodeConsts(g, &self.facts.tree, l, n, t)
                try g.Unlink(n)
                try g.PlaceBefore(n, t)
                moved_multi = true
            } else if op == helios_ir.Op.Int32Add {
                if try self.TryReassocInt32Add(g, l, n) {
                    moved_multi = true
                } else {
                    _ = try self.TryReassocLoopRecurrence(g, l, n)
                }
            } else if op == helios_ir.Op.Int32Sub {
                _ = try self.TryReassocLoopRecurrence(g, l, n)
            }
            if moved_multi {
                if g.NodeAt(n).block == b {
                    next = g.Next(n)
                } else {
                    next = if prev == helios_ir.NoNode || g.NodeAt(prev).block != b { g.First(b) } else { g.Next(prev) }
                }
            }
            n = next
        }
        t := g.Terminator(b)
        if t != helios_ir.NoNode && (g.Op(t) == helios_ir.Op.Branch || g.Op(t) == helios_ir.Op.Switch) {
            try self.Note(&*g, t, true)
        }
    }
}

// True when standalone memory check `n` (`CheckShape`, `CheckElementsKind`, `CheckNotDetached`, `CheckBrandRange`)
// has invariant operands, passes `CheckCanHoist`, and every earlier guard on its subjects can move with it.
LoptLicm.MovableStandaloneCheck(mut self, g: &helios_ir.Graph, l: LoopId, n: helios_ir.NodeId, eff: LoptEffects): layout.CompileError!bool {
    self.related.Clear()
    if !LoptInvariantOperands(g, &self.facts.tree, l, n) || !self.CheckCanHoist(g, l, n, eff, helios_ir.NoNode, helios_ir.NoNode) {
        return false
    }
    pre := self.facts.tree.LoopAt(l).preheader
    var needs := LoptKeys.Of(g, n, true)
    var i := self.seen.Len()
    for i > 0 {
        i -= 1
        c := self.seen[i].node
        if g.IsDead(c) || g.NodeAt(c).block == pre || !self.seen[i].subjects.Meets(&needs) {
            continue
        }
        if self.seen[i].branch || !LoptInvariantOperands(g, &self.facts.tree, l, c) {
            return false
        }
        if LoptCheckReads(g.Op(c)) && !self.CheckCanHoist(g, l, c, eff, helios_ir.NoNode, helios_ir.NoNode) {
            return false
        }
        needs.AddClosure(g, c, true)
        self.related.Push(c) else { fail LoopOom() }
    }
    return true
}

// Moves standalone check `n` and its related earlier checks to the preheader under `CheckKind.Hoist` with `fs`.
LoptLicm.MoveCheck(mut self, g: mut helios_ir.Graph, l: LoopId, n: helios_ir.NodeId, fs: helios_ir.FrameStateId): layout.CompileError!void {
    t := g.Terminator(self.facts.tree.LoopAt(l).preheader)
    var k := self.related.Len()
    for k > 0 {
        k -= 1
        c := self.related[k]
        try LoptEnsureNodeConsts(g, &self.facts.tree, l, c, t)
        site := g.SiteOf(c)
        try g.Unlink(c)
        try g.PlaceBefore(c, t)
        try g.SetSite(c, site.code, site.offset)
        try g.SetCheckKind(c, helios_ir.CheckKind.Hoist)
        try g.SetFrameState(c, fs)
        self.hoisted += 1
    }
    try LoptEnsureNodeConsts(g, &self.facts.tree, l, n, t)
    site := g.SiteOf(n)
    try g.Unlink(n)
    try g.PlaceBefore(n, t)
    try g.SetSite(n, site.code, site.offset)
    try g.SetCheckKind(n, helios_ir.CheckKind.Hoist)
    try g.SetFrameState(n, fs)
    self.hoisted += 1
}

// True when `n` (`Op.UnboxIndex`) has an invariant operand and every guard on its operand in `self.seen` can move
// to the preheader with it (so `UnboxIndex` never moves ahead of its `CheckTag(Object)` guard, J26).
LoptLicm.MovableUnboxIndex(mut self, g: &helios_ir.Graph, l: LoopId, n: helios_ir.NodeId, eff: LoptEffects): layout.CompileError!bool {
    self.related.Clear()
    if !LoptInvariantOperands(g, &self.facts.tree, l, n) {
        return false
    }
    pre := self.facts.tree.LoopAt(l).preheader
    var needs := LoptKeys.Of(g, n, true)
    var i := self.seen.Len()
    for i > 0 {
        i -= 1
        c := self.seen[i].node
        if g.IsDead(c) || g.NodeAt(c).block == pre || !self.seen[i].subjects.Meets(&needs) {
            continue
        }
        if self.seen[i].branch || !LoptInvariantOperands(g, &self.facts.tree, l, c) {
            return false
        }
        if LoptCheckReads(g.Op(c)) && !self.CheckCanHoist(g, l, c, eff, helios_ir.NoNode, helios_ir.NoNode) {
            return false
        }
        needs.AddClosure(g, c, true)
        self.related.Push(c) else { fail LoopOom() }
    }
    return true
}

// Notes guard `n` (a branch when `branch`) as met on the path.
LoptLicm.Note(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId, branch: bool): layout.CompileError!void {
    self.seen.Push(LoptGuard(node: n, branch: branch, subjects: LoptKeys.Of(g, n, true))) else { fail LoopOom() }
}

// True for the loads this pass moves (a `LoadRaw` reads an `Addr`, which J26 keeps in its block).
LoptIsLoad(op: helios_ir.Op): bool {
    return match op {
        .LoadField | .LoadElement | .LoadTypedArray | .LoadGlobal | .LoadIntrinsic | .StringLength | .StringCodeUnit { true }
        _ { false }
    }
}

// The classes an access to `locs` may touch: every view class when it touches one (views share buffers).
LoptReach(locs: helios_ir.LocSet): helios_ir.LocSet {
    if locs.MayAlias(helios_ir.LocSet.TypedArrays()) {
        return locs.Union(helios_ir.LocSet.TypedArrays())
    }
    return locs
}

// Effective location classes of load `nd`, defaulting empty sets where semantics dictate a location.
LoptLoadLocs(nd: &helios_ir.Node): helios_ir.LocSet {
    if nd.op == helios_ir.Op.LoadGlobal && nd.locs.IsEmpty() {
        return helios_ir.LocSet.Globals()
    }
    if nd.op == helios_ir.Op.LoadTypedArray || (nd.flags & helios_ir.LoadSharedMem) != 0 {
        return nd.locs.Union(helios_ir.LocSet.TypedArrays())
    }
    return LoptReach(nd.locs)
}

// Effective location classes of check `nd`: `Builder.Speculate` leaves memory checks with `LocSet.Empty`, so give
// each its semantic location class when `nd.locs` is empty (preserving explicit non-empty sets).
LoptCheckLocs(nd: &helios_ir.Node): helios_ir.LocSet {
    if !nd.locs.IsEmpty() {
        return nd.locs
    }
    return match nd.op {
        .CheckShape | .CheckBrandRange { helios_ir.LocSet.Field(0, Trunc[u32](cage.OffShapeId)) }
        .CheckElementsKind { helios_ir.LocSet.Field(0, Trunc[u32](cage.OffAux8)) }
        .CheckNotDetached { helios_ir.LocSet.BufferState() }
        .CheckFunction | .CheckSameRealm { helios_ir.LocSet.Globals() }
        .LoadPropPoly | .LoadPropMega { helios_ir.LocSet.Unknown() }
        _ { nd.locs }
    }
}

// True for the checks that read memory (the rest test pure values).
LoptCheckReads(op: helios_ir.Op): bool {
    return match op {
        .CheckShape | .CheckElementsKind | .CheckFunction | .CheckSameRealm | .CheckNotDetached | .CheckBrandRange | .LoadPropPoly | .LoadPropMega { true }
        _ { false }
    }
}

// True when every operand of `n` is invariant in loop `l` and none is an `Addr`.
LoptInvariantOperands(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, n: helios_ir.NodeId): bool {
    for k in 0..g.InputCount(n) {
        x := g.Input(n, k)
        if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) || g.RepOf(x) == helios_ir.Rep.Addr || !IvIsInvariant(g, tree, l, x) {
            return false
        }
    }
    return true
}

// True when `fs` or any parent frame state mentions `target` (conservatively true on invalid or too-deep chains).
LoptFrameStateMentions(g: &helios_ir.Graph, fs: helios_ir.FrameStateId, target: helios_ir.NodeId): bool {
    var x := fs
    var depth := 0
    for x != helios_ir.NoFrameState && depth < RngMaxFrames {
        if int(x) >= g.FrameStateCount() {
            return true
        }
        st := g.FrameStateAt(x)
        for k in 0..int(st.nvalues) {
            if g.FrameStateValue(x, k) == target {
                return true
            }
        }
        x = st.parent
        depth += 1
    }
    return depth >= RngMaxFrames
}

// True when `u` appears strictly after `anchor` along `chain` (at chain index `<= anchor_ci`). Returns `u`'s chain
// index via `u_ci`, or -1 when not found after `anchor` on the every-iteration path.
LoptChainPosAfter(g: &helios_ir.Graph, chain: &List[helios_ir.BlockId], anchor: helios_ir.NodeId, anchor_ci: int, u: helios_ir.NodeId): int {
    ub := g.NodeAt(u).block
    var uci := -1
    var k := anchor_ci
    for k >= 0 {
        if (*chain)[k] == ub {
            uci = k
            break
        }
        k -= 1
    }
    if uci < 0 {
        return -1
    }
    if uci == anchor_ci {
        var cur := g.Next(anchor)
        for cur != helios_ir.NoNode {
            if cur == u {
                return uci
            }
            cur = g.Next(cur)
        }
        return -1
    }
    return uci
}

// True when `u` is a `LoadElement` whose operands (apart from `allow_elems` in slot 0) are invariant in `l` and
// whose memory class does not alias `writes`.
LoptLoadElementMovable(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, u: helios_ir.NodeId, allow_elems: helios_ir.NodeId, writes: helios_ir.LocSet): bool {
    if g.InputCount(u) < 1 || LoptLoadLocs(g.NodeAt(u)).MayAlias(writes) {
        return false
    }
    for k in 0..g.InputCount(u) {
        opd := g.Input(u, k)
        if k == 0 && allow_elems != helios_ir.NoNode && opd == allow_elems {
            continue
        }
        if opd == helios_ir.NoNode || int(opd) >= g.NodeCount() || g.IsDead(opd) || g.RepOf(opd) == helios_ir.Rep.Addr || !IvIsInvariant(g, tree, l, opd) {
            return false
        }
    }
    return true
}

// True when memory check `c` may move out of loop `l`. Under a safepoint (`E6`), `CheckElementsKind` stays whenever
// any `StoreElement` or any other `LoadElement` will remain inside `l`.
LoptLicm.CheckCanHoist(&self, g: &helios_ir.Graph, l: LoopId, c: helios_ir.NodeId, eff: LoptEffects, current_le: helios_ir.NodeId, allow_elems: helios_ir.NodeId): bool {
    if LoptReach(LoptCheckLocs(g.NodeAt(c))).MayAlias(eff.writes) {
        return false
    }
    op := g.Op(c)
    match op {
        .LoadPropPoly | .LoadPropMega {
            return false
        }
        .CheckShape | .CheckBrandRange {
            if eff.writes_header {
                return false
            }
        }
        .CheckNotDetached {
            if eff.kills_attached {
                return false
            }
        }
        .CheckFunction | .CheckSameRealm {
            if eff.calls || eff.has_string_concat {
                return false
            }
        }
        .CheckElementsKind {
            if eff.writes_header {
                return false
            }
            if eff.safepoint {
                if eff.has_store_elements || current_le == helios_ir.NoNode {
                    return false
                }
                // Find `current_le`'s chain index so any earlier or off-chain `LoadElement` is known to remain.
                var cur_ci := -1
                for idx in 0..self.chain.Len() {
                    if self.chain[idx] == g.NodeAt(current_le).block {
                        cur_ci = idx
                        break
                    }
                }
                if cur_ci < 0 {
                    return false
                }
                for bb in self.facts.tree.Body(l) {
                    var m := g.First(bb)
                    for m != helios_ir.NoNode {
                        if g.Op(m) == helios_ir.Op.LoadElement && m != current_le {
                            // If `allow_elems` is set, `CanHoistElementsPtr` proves every user of `allow_elems` moves.
                            if allow_elems == helios_ir.NoNode || g.InputCount(m) < 1 || g.Input(m, 0) != allow_elems {
                                m_ci := LoptChainPosAfter(g, &self.chain, current_le, cur_ci, m)
                                if m_ci < 0 || !LoptLoadElementMovable(g, &self.facts.tree, l, m, allow_elems, eff.writes) {
                                    return false
                                }
                                // Refuse if any branch or unhoistable check between `current_le` and `m` touches `m`.
                                m_needs := LoptKeys.Of(g, m, true)
                                var j := cur_ci
                                for j >= m_ci {
                                    blk := self.chain[j]
                                    var cur := if j == cur_ci { g.Next(current_le) } else { g.First(blk) }
                                    for cur != helios_ir.NoNode && !(j == m_ci && cur == m) {
                                        if g.NodeAt(cur).effect == helios_ir.Effect.Check && LoptKeys.Of(g, cur, true).Meets(&m_needs) {
                                            cop := g.Op(cur)
                                            if cop == helios_ir.Op.LoadPropPoly || cop == helios_ir.Op.LoadPropMega ||
                                                !LoptInvariantOperands(g, &self.facts.tree, l, cur) ||
                                                (LoptCheckReads(cop) && LoptReach(LoptCheckLocs(g.NodeAt(cur))).MayAlias(eff.writes)) {
                                                return false
                                            }
                                        }
                                        cur = g.Next(cur)
                                    }
                                    if j > m_ci {
                                        t := g.Terminator(blk)
                                        if t != helios_ir.NoNode && (g.Op(t) == helios_ir.Op.Branch || g.Op(t) == helios_ir.Op.Switch) {
                                            if LoptKeys.Of(g, t, true).Meets(&m_needs) {
                                                return false
                                            }
                                        }
                                    }
                                    j -= 1
                                }
                            }
                        }
                        m = g.Next(m)
                    }
                }
            }
        }
        _ {}
    }
    return true
}

// True when pure `Index32ToWord64` node `u` feeds only into null-check comparisons (`Word64Eq` -> `BitNot` -> `Guard`)
// that will hoist with `OffStoreLength`/`LoadElement` (so hoisting `elems` leaves zero in-loop uses of `elems`).
LoptLicm.IsMovableElemsNullCheck(&self, g: &helios_ir.Graph, l: LoopId, elems: helios_ir.NodeId, u: helios_ir.NodeId, ci: int): bool {
    if LoptFrameStateMentions(g, g.NodeAt(u).frame_state, elems) {
        return false
    }
    w_users := self.uses.Users(u)
    if w_users.Len() == 0 {
        return false
    }
    for i in 0..w_users.Len() {
        eq := w_users[i]
        if eq == helios_ir.NoNode || int(eq) >= g.NodeCount() || g.IsDead(eq) || g.Op(eq) != helios_ir.Op.Word64Eq {
            return false
        }
        for k in 0..g.InputCount(eq) {
            opd := g.Input(eq, k)
            if opd != u && !IvIsInvariant(g, &self.facts.tree, l, opd) {
                return false
            }
        }
        eq_users := self.uses.Users(eq)
        if eq_users.Len() == 0 {
            return false
        }
        for j in 0..eq_users.Len() {
            var gnode := eq_users[j]
            if gnode == helios_ir.NoNode || int(gnode) >= g.NodeCount() || g.IsDead(gnode) {
                return false
            }
            if g.Op(gnode) == helios_ir.Op.BitNot {
                not_users := self.uses.Users(gnode)
                if not_users.Len() != 1 {
                    return false
                }
                gnode = not_users[0]
            }
            if gnode == helios_ir.NoNode || int(gnode) >= g.NodeCount() || g.IsDead(gnode) || g.Op(gnode) != helios_ir.Op.Guard {
                return false
            }
            if LoptChainPosAfter(g, &self.chain, elems, ci, gnode) < 0 {
                return false
            }
        }
    }
    return true
}

// True when hoisting `n = LoadField:X(obj, OffElements)` out of a safepoint loop (`E7`) will leave zero uses of
// `n` inside or after `l`: every user must be a movable `LoadElement`, a movable `LoadField(OffStoreLength)`,
// or an `Index32ToWord64` used solely by `n`'s movable null-check guard along `chain`.
LoptLicm.CanHoistElementsPtr(mut self, g: mut helios_ir.Graph, l: LoopId, n: helios_ir.NodeId, ci: int, eff: LoptEffects): layout.CompileError!bool {
    if eff.has_store_elements {
        return false
    }
    pre := self.facts.tree.LoopAt(l).preheader
    users := self.uses.Users(n)
    for ui in 0..users.Len() {
        u := users[ui]
        if u == helios_ir.NoNode || int(u) >= g.NodeCount() || g.IsDead(u) {
            return false
        }
        uop := g.Op(u)
        if uop == helios_ir.Op.Index32ToWord64 {
            if !self.IsMovableElemsNullCheck(&*g, l, n, u, ci) {
                return false
            }
            continue
        }
        is_len := uop == helios_ir.Op.LoadField && g.NodeAt(u).imm == elements.OffStoreLength &&
            !LoptLoadAliasesEffects(g.NodeAt(u), &eff)
        if uop != helios_ir.Op.LoadElement && !is_len {
            return false
        }
        if LoptFrameStateMentions(&*g, g.NodeAt(u).frame_state, n) {
            return false
        }
        if g.InputCount(u) < 1 || g.Input(u, 0) != n {
            return false
        }
        if uop == helios_ir.Op.LoadElement && !LoptLoadElementMovable(&*g, &self.facts.tree, l, u, n, eff.writes) {
            return false
        }
        uci := LoptChainPosAfter(&*g, &self.chain, n, ci, u)
        if uci < 0 {
            return false
        }
        // Collect checks and branches strictly between `n` and `u` along `chain` so we check the full path up to `u`.
        self.tmp_guards.Clear()
        var cur := g.Next(n)
        for cur != helios_ir.NoNode && !(uci == ci && cur == u) {
            if g.NodeAt(cur).effect == helios_ir.Effect.Check {
                self.tmp_guards.Push(LoptGuard(node: cur, branch: false, subjects: LoptKeys.Of(&*g, cur, true))) else { fail LoopOom() }
            }
            cur = g.Next(cur)
        }
        if uci < ci {
            t0 := g.Terminator(self.chain[ci])
            if t0 != helios_ir.NoNode && (g.Op(t0) == helios_ir.Op.Branch || g.Op(t0) == helios_ir.Op.Switch) {
                self.tmp_guards.Push(LoptGuard(node: t0, branch: true, subjects: LoptKeys.Of(&*g, t0, true))) else { fail LoopOom() }
            }
            var j := ci - 1
            for j >= uci {
                blk := self.chain[j]
                cur = g.First(blk)
                for cur != helios_ir.NoNode && !(j == uci && cur == u) {
                    if g.NodeAt(cur).effect == helios_ir.Effect.Check {
                        self.tmp_guards.Push(LoptGuard(node: cur, branch: false, subjects: LoptKeys.Of(&*g, cur, true))) else { fail LoopOom() }
                    }
                    cur = g.Next(cur)
                }
                if j > uci {
                    tj := g.Terminator(blk)
                    if tj != helios_ir.NoNode && (g.Op(tj) == helios_ir.Op.Branch || g.Op(tj) == helios_ir.Op.Switch) {
                        self.tmp_guards.Push(LoptGuard(node: tj, branch: true, subjects: LoptKeys.Of(&*g, tj, true))) else { fail LoopOom() }
                    }
                }
                j -= 1
            }
        }
        u_le := if uop == helios_ir.Op.LoadElement { u } else { helios_ir.NoNode }
        var u_needs := LoptKeys.Of(&*g, u, true)
        var u_needs_fs := false
        var ti := self.tmp_guards.Len()
        for ti > 0 {
            ti -= 1
            gd := self.tmp_guards[ti]
            c := gd.node
            if g.IsDead(c) || g.NodeAt(c).block == pre || !gd.subjects.Meets(&u_needs) {
                continue
            }
            if gd.branch || !LoptInvariantOperands(&*g, &self.facts.tree, l, c) {
                return false
            }
            if LoptCheckReads(g.Op(c)) && !self.CheckCanHoist(&*g, l, c, eff, u_le, n) {
                return false
            }
            u_needs.AddClosure(&*g, c, true)
            u_needs_fs = true
        }
        var si := self.seen.Len()
        for si > 0 {
            si -= 1
            gd := self.seen[si]
            c := gd.node
            if g.IsDead(c) || g.NodeAt(c).block == pre || !gd.subjects.Meets(&u_needs) {
                continue
            }
            if gd.branch || !LoptInvariantOperands(&*g, &self.facts.tree, l, c) {
                return false
            }
            if LoptCheckReads(g.Op(c)) && !self.CheckCanHoist(&*g, l, c, eff, u_le, n) {
                return false
            }
            u_needs.AddClosure(&*g, c, true)
            u_needs_fs = true
        }
        if u_needs_fs {
            if (try LoptEntryState(g, &self.facts.tree, l, mut self.tmp_vals)) == helios_ir.NoFrameState {
                return false
            }
        }
    }
    return true
}

// True when load `nd` may alias any write/call effect in `eff` (using per-slot global aliasing for `LoadGlobal`).
LoptLoadAliasesEffects(nd: &helios_ir.Node, eff: &LoptEffects): bool {
    if nd.op == helios_ir.Op.LoadGlobal {
        if nd.imm == OsrDepCell {
            return true
        }
        if eff.global_writes.MayAliasSlot(nd.imm) {
            return true
        }
        return LoptLoadLocs(nd).WithoutGlobals().MayAlias(eff.writes)
    }
    locs := LoptLoadLocs(nd)
    if locs.MayAlias(eff.writes) {
        return true
    }
    if locs.MayAlias(helios_ir.LocSet.Globals()) && !eff.global_writes.IsEmpty() {
        return true
    }
    return false
}

// True when earlier guard `gd` blocks hoisting a zero-operand `LoadGlobal` or `LoadIntrinsic` out of loop `l`.
// Non-header branches, realm/function checks, and unreached/speculation guards block hoisting; unrelated value checks
// (`CheckTag`, `CheckShape`, `CheckBounds`, `NoOverflow`, etc.) cannot affect the validity of a VC7 global cell or
// realm intrinsic load.
LoptBlocksZeroOpLoad(g: &helios_ir.Graph, h: helios_ir.BlockId, pre: helios_ir.BlockId, gd: LoptGuard, is_intrinsic: bool): bool {
    c := gd.node
    if g.IsDead(c) || g.NodeAt(c).block == pre {
        return false
    }
    if gd.branch {
        return g.NodeAt(c).block != h
    }
    op := g.Op(c)
    if op == helios_ir.Op.CheckSameRealm || op == helios_ir.Op.CheckFunction {
        return true
    }
    return match g.NodeAt(c).check {
        .SameRealm | .Function | .Unreached { true }
        .IcMiss { !is_intrinsic }
        _ { false }
    }
}

// True when load `n` may move (conditions 2 to 4 plus E6/E7 safepoint rules), leaving in `related` (last first) the
// guards still in the loop that move with it. The guards are walked last first, so a guard that a moving check relies
// on, which comes before that check, is met after the check's dependences joined the load's.
LoptLicm.Movable(mut self, g: mut helios_ir.Graph, l: LoopId, n: helios_ir.NodeId, ci: int, eff: LoptEffects): layout.CompileError!bool {
    self.related.Clear()
    if g.RepOf(n) == helios_ir.Rep.Addr {
        return false
    }
    if LoptLoadAliasesEffects(g.NodeAt(n), &eff) || !LoptInvariantOperands(&*g, &self.facts.tree, l, n) {
        return false
    }
    if g.Op(n) == helios_ir.Op.LoadField && eff.safepoint {
        imm := g.NodeAt(n).imm
        if imm < cage.OffElements {
            return false
        }
        if imm == cage.OffElements && g.RepOf(n) == helios_ir.Rep.Index32 {
            if !(try self.CanHoistElementsPtr(g, l, n, ci, eff)) {
                return false
            }
        }
    }
    h := self.facts.tree.LoopAt(l).header
    pre := self.facts.tree.LoopAt(l).preheader
    if self.after_mask_unroll && !eff.has_write && !eff.safepoint && LoptPackedProof(&*g, pre, n).IsSome() {
        return true
    }
    if g.InputCount(n) == 0 {
        is_intr := g.Op(n) == helios_ir.Op.LoadIntrinsic
        for gi in 0..self.seen.Len() {
            if LoptBlocksZeroOpLoad(&*g, h, pre, self.seen[gi], is_intr) {
                return false
            }
        }
    }
    var needs := LoptKeys.Of(&*g, n, true)
    current_le := if g.Op(n) == helios_ir.Op.LoadElement { n } else { helios_ir.NoNode }
    var i := self.seen.Len()
    for i > 0 {
        i -= 1
        c := self.seen[i].node
        if g.IsDead(c) || g.NodeAt(c).block == pre || !self.seen[i].subjects.Meets(&needs) {
            continue
        }
        if self.seen[i].branch || !LoptInvariantOperands(&*g, &self.facts.tree, l, c) {
            return false
        }
        if LoptCheckReads(g.Op(c)) && !self.CheckCanHoist(&*g, l, c, eff, current_le, helios_ir.NoNode) {
            return false
        }
        needs.AddClosure(&*g, c, true)
        self.related.Push(c) else { fail LoopOom() }
    }
    if self.preserve_spectre && HeliosIsSpectreAccess(g.Op(n)) {
        if g.InputCount(n) < 2 {
            return false
        }
        m := HeliosMatchSpectreMask(&*g, g.Input(n, 1)) else { return false }
        if !g.IsFloating(m.mask_node) && !g.IsDead(m.mask_node) {
            if self.facts.tree.Contains(l, g.NodeAt(m.mask_node).block) {
                return false
            }
        }
        if self.related.Len() > 0 {
            return false
        }
    }
    return true
}

// Moves `n`'s related checks, in their order, then `n`, to the end of loop `l`'s preheader; the checks become `Hoist`
// checks with entry state `fs` at their own sites.
LoptLicm.MoveNode(mut self, g: mut helios_ir.Graph, l: LoopId, n: helios_ir.NodeId, fs: helios_ir.FrameStateId, count_load: bool): layout.CompileError!void {
    t := g.Terminator(self.facts.tree.LoopAt(l).preheader)
    var k := self.related.Len()
    for k > 0 {
        k -= 1
        c := self.related[k]
        try LoptEnsureNodeConsts(g, &self.facts.tree, l, c, t)
        site := g.SiteOf(c)
        try g.Unlink(c)
        try g.PlaceBefore(c, t)
        try g.SetSite(c, site.code, site.offset)
        try g.SetCheckKind(c, helios_ir.CheckKind.Hoist)
        try g.SetFrameState(c, fs)
        self.hoisted += 1
    }
    try LoptEnsureNodeConsts(g, &self.facts.tree, l, n, t)
    try g.Unlink(n)
    try g.PlaceBefore(n, t)
    if count_load {
        self.moved += 1
    }
}
