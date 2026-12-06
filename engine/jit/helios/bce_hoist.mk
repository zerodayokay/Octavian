// Why: Hoists loop-varying bounds checks whose index is a +1 basic induction variable into a single preheader guard when the bound itself cannot be proved.
// What: `BceHoistRecheck` and internal planning, frame-state re-interning, and `Hoist` guard emission helpers on `Bce`.
// How: Emits `n <= start || (n - 1) <u len` in the preheader using the loop `Poll`'s frame state rewritten with entry-edge phi values so empty loops pass and failing loops exit at loop entry; skips loops lacking a preheader, valid `Poll` state, or preheader-available operands.

import helios_ir
import layout

// A hoisted guard, shared by the checks of one loop with one bound/start/length or one masked-index bound/length.
struct BceHoisted {
    loop: LoopId
    bound: helios_ir.NodeId
    start: helios_ir.NodeId
    length: helios_ir.NodeId
    mask: u32
    is_masked: bool
    guard: helios_ir.NodeId
}

// What hoisting one masked-index (`x & mask`, `mask >= 0`) check needs.
struct BceMaskedHoistPlan {
    loop: LoopId
    preheader: helios_ir.BlockId
    mask: u32
    length: helios_ir.NodeId
}

// Returns non-negative bitmask `m` when `idx` (through Copy/Refine) is `Int32And(x, ConstInt32(m))` with `m >= 0`,
// proving `0 <= (x & m) <= m` for all 32-bit inputs `x`.
BceMaskedIndexOf(g: &helios_ir.Graph, idx: helios_ir.NodeId): ?u32 {
    x := IvStrip(g, idx)
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) || g.Op(x) != helios_ir.Op.Int32And || g.InputCount(x) != 2 {
        return none
    }
    for k in 0..2 {
        if c := IvConstOf(g, IvStrip(g, g.Input(x, k))) {
            if c >= 0 {
                return some(Trunc[u32](c))
            }
        }
    }
    return none
}

// The plan for hoisting a masked-index (`x & mask`) check in `block`, or none.
BceMaskedPlanOf(f: &BceFacts, g: &helios_ir.Graph, block: helios_ir.BlockId, b: BceBounds): ?BceMaskedHoistPlan {
    if b.index == helios_ir.NoNode || b.length == helios_ir.NoNode || g.IsDead(b.index) || g.IsDead(b.length) {
        return none
    }
    if g.RepOf(b.index) != helios_ir.Rep.Int32 || g.RepOf(b.length) != helios_ir.Rep.Uint32 {
        return none
    }
    if block == helios_ir.NoBlock || int(block) >= g.BlockCount() || g.BlockAt(block).dead || !f.rpo.Reachable(block) {
        return none
    }
    mask := BceMaskedIndexOf(g, b.index) else { return none }
    l := f.tree.InnermostOf(block)
    if l == NoLoop {
        return none
    }
    p := f.tree.LoopAt(l).preheader
    if p == helios_ir.NoBlock || int(p) >= g.BlockCount() || g.BlockAt(p).dead || g.Terminator(p) == helios_ir.NoNode {
        return none
    }
    if !RngAvailableAt(f, g, b.length, p) {
        return none
    }
    return some(BceMaskedHoistPlan(loop: l, preheader: p, mask: mask, length: b.length))
}

// What hoisting one check needs: the variable, its loop's preheader and the guard's operands.
struct BceHoistPlan {
    phi: helios_ir.NodeId
    loop: LoopId
    preheader: helios_ir.BlockId
    bound: helios_ir.NodeId
    start: helios_ir.NodeId
    length: helios_ir.NodeId
}

// True when `n` can be read at the end of block `p`: a constant, or placed in a block dominating `p`.
RngAvailableAt(f: &BceFacts, g: &helios_ir.Graph, n: helios_ir.NodeId, p: helios_ir.BlockId): bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return false
    }
    b := g.NodeAt(n).block
    if b == helios_ir.DeadBlock {
        return false
    }
    if b == helios_ir.NoBlock {
        return RngIsConst(g, n)
    }
    if int(b) >= g.BlockCount() || g.BlockAt(b).dead {
        return false
    }
    return f.dom.Dominates(b, p)
}

// True when `n` is a constant or placed before node `limit` (either in a strict dominator block or earlier in
// `limit`'s own block).
RngAvailableBefore(f: &BceFacts, g: &helios_ir.Graph, n: helios_ir.NodeId, limit: helios_ir.NodeId): bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return false
    }
    nb := g.NodeAt(n).block
    if nb == helios_ir.DeadBlock {
        return false
    }
    if nb == helios_ir.NoBlock {
        return RngIsConst(g, n)
    }
    lb := g.NodeAt(limit).block
    if nb != lb {
        return f.dom.Dominates(nb, lb)
    }
    var cur := g.Prev(limit)
    for cur != helios_ir.NoNode {
        if cur == n {
            return true
        }
        cur = g.Prev(cur)
    }
    return false
}

// The plan for hoisting the check at `block` testing `b`, or none (see the file comment).
BceHoistPlanOf(f: &BceFacts, g: &helios_ir.Graph, block: helios_ir.BlockId, b: BceBounds): ?BceHoistPlan {
    k := BceInductionShape(f, g, block, b) else { return none }
    iv := f.ivs.At(k)
    p := f.tree.LoopAt(iv.loop).preheader
    if p == helios_ir.NoBlock || int(p) >= g.BlockCount() || g.BlockAt(p).dead || g.Terminator(p) == helios_ir.NoNode {
        return none
    }
    if !RngAvailableAt(f, g, iv.bound, p) || !RngAvailableAt(f, g, b.length, p) || !RngAvailableAt(f, g, iv.start, p) {
        return none
    }
    return some(BceHoistPlan(phi: iv.phi, loop: iv.loop, preheader: p, bound: iv.bound, start: iv.start, length: b.length))
}

// The frame state of loop `l`'s first `Poll` in `l`'s own blocks (`InnermostOf == l`, never a nested loop's), or
// `NoFrameState`.
RngPollState(f: &BceFacts, g: &helios_ir.Graph, l: LoopId): helios_ir.FrameStateId {
    for b in f.tree.Body(l) {
        if f.tree.InnermostOf(b) != l {
            continue
        }
        var n := g.First(b)
        for n != helios_ir.NoNode {
            if g.Op(n) == helios_ir.Op.Poll && g.NodeAt(n).frame_state != helios_ir.NoFrameState {
                return g.NodeAt(n).frame_state
            }
            n = g.Next(n)
        }
    }
    return helios_ir.NoFrameState
}

// Value `v` of the header's frame state as the preheader sees it: a header phi's entry operand, a value from outside
// the loop as it is, `NoNode` as it is; none for another value of the loop.
RngEntryValue(f: &BceFacts, g: &helios_ir.Graph, l: LoopId, entry: int, v: helios_ir.NodeId): ?helios_ir.NodeId {
    if v == helios_ir.NoNode {
        return some(v)
    }
    if int(v) >= g.NodeCount() || g.IsDead(v) {
        return none
    }
    h := f.tree.LoopAt(l).header
    nd := g.NodeAt(v)
    if nd.op == helios_ir.Op.Phi && nd.block == h {
        if entry < 0 || entry >= g.InputCount(v) {
            return none
        }
        ev := g.Input(v, entry)
        if ev == helios_ir.NoNode || g.IsDead(ev) {
            return none
        }
        return some(ev)
    }
    if IvIsInvariant(g, &f.tree, l, v) {
        return some(v)
    }
    return none
}

// The deepest frame-state chain hoisting re-interns.
const RngMaxFrames: int = 16

// The preheader's frame state for loop `l` (see the file comment), interned, or `NoFrameState`.
// Delegates to `LoptEntryState` so strip-mined inner chunk loops whose enclosing loop owns `Op.Poll` hoist too.
Bce.EntryState(mut self, g: mut helios_ir.Graph, l: LoopId): layout.CompileError!helios_ir.FrameStateId {
    return try LoptEntryState(g, &self.facts.tree, l, mut self.scratch)
}

// Hoists check `n` (testing `b`) by `plan`: the loop's shared guard, made in the preheader when it is the first.
// Returns the guard, or `NoNode` when the entry has no frame state (the check is kept).
Bce.Hoist(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, b: BceBounds, plan: BceHoistPlan): layout.CompileError!helios_ir.NodeId {
    len := IvStrip(&*g, plan.length)
    for h in self.hoisted.Items() {
        if !h.is_masked && h.loop == plan.loop && h.bound == plan.bound && h.start == plan.start && IvStrip(&*g, h.length) == len {
            return h.guard
        }
    }
    fs := try self.EntryState(g, plan.loop)
    if fs == helios_ir.NoFrameState {
        return helios_ir.NoNode
    }
    t := g.Terminator(plan.preheader)
    one := try g.InsertBefore(t, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, helios_ir.NoInputs)
    try g.SetImm(one, 1)
    last := try g.InsertBefore(t, helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, [plan.bound, one][..])
    u := try g.InsertBefore(t, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [last][..])
    inb := try g.InsertBefore(t, helios_ir.Op.Uint32Lt, helios_ir.Rep.Bit, [u, plan.length][..])
    skip := try g.InsertBefore(t, helios_ir.Op.Int32Le, helios_ir.Rep.Bit, [plan.bound, plan.start][..])
    ok := try g.InsertBefore(t, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [skip, inb][..])
    guard := try g.InsertBefore(t, helios_ir.Op.Guard, helios_ir.Rep.None, [ok][..])
    try g.SetCheckKind(guard, helios_ir.CheckKind.Hoist)
    try g.SetFrameState(guard, fs)
    site := g.SiteOf(n)
    try g.SetSite(guard, site.code, site.offset)
    _ = b
    self.hoisted.Push(BceHoisted(loop: plan.loop, bound: plan.bound, start: plan.start, length: plan.length, mask: 0, is_masked: false, guard: guard)) else { fail RngOom() }
    return guard
}

// Hoists a masked-index (`x & mask`) check to a single preheader `Guard(Uint32Lt(ConstUint32(mask), len))` (`Hoist`).
Bce.HoistMasked(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, plan: BceMaskedHoistPlan): layout.CompileError!helios_ir.NodeId {
    len := IvStrip(&*g, plan.length)
    for h in self.hoisted.Items() {
        if h.is_masked && h.loop == plan.loop && h.mask == plan.mask && IvStrip(&*g, h.length) == len {
            return h.guard
        }
    }
    fs := try self.EntryState(g, plan.loop)
    if fs == helios_ir.NoFrameState {
        return helios_ir.NoNode
    }
    t := g.Terminator(plan.preheader)
    km := try g.InsertBefore(t, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, helios_ir.NoInputs)
    try g.SetImm(km, u64(plan.mask))
    inb := try g.InsertBefore(t, helios_ir.Op.Uint32Lt, helios_ir.Rep.Bit, [km, plan.length][..])
    guard := try g.InsertBefore(t, helios_ir.Op.Guard, helios_ir.Rep.None, [inb][..])
    try g.SetCheckKind(guard, helios_ir.CheckKind.Hoist)
    try g.SetFrameState(guard, fs)
    site := g.SiteOf(n)
    try g.SetSite(guard, site.code, site.offset)
    self.hoisted.Push(BceHoisted(loop: plan.loop, bound: helios_ir.NoNode, start: helios_ir.NoNode, length: plan.length, mask: plan.mask, is_masked: true, guard: guard)) else { fail RngOom() }
    return guard
}

// True when `ok` is the hoisted condition `n <= s || (n - 1) <u len` over these values (renamed through `Copy` and
// `Refine`), in either order of the or.
RngHoistCondHolds(g: &helios_ir.Graph, ok: helios_ir.NodeId, n: helios_ir.NodeId, s: helios_ir.NodeId, len: helios_ir.NodeId): bool {
    if ok == helios_ir.NoNode || g.Op(ok) != helios_ir.Op.BitOr || g.InputCount(ok) != 2 {
        return false
    }
    for k in 0..2 {
        if RngIsSkip(g, g.Input(ok, k), n, s) && RngIsLastBelow(g, g.Input(ok, 1 - k), n, len) {
            return true
        }
    }
    return false
}

// True when `x` is `n <= s`.
RngIsSkip(g: &helios_ir.Graph, x: helios_ir.NodeId, n: helios_ir.NodeId, s: helios_ir.NodeId): bool {
    if x == helios_ir.NoNode || g.Op(x) != helios_ir.Op.Int32Le || g.InputCount(x) != 2 {
        return false
    }
    return IvStrip(g, g.Input(x, 0)) == IvStrip(g, n) && IvStrip(g, g.Input(x, 1)) == IvStrip(g, s)
}

// True when `x` is `Uint32Lt(Int32ToUint32(n - 1), len)`.
RngIsLastBelow(g: &helios_ir.Graph, x: helios_ir.NodeId, n: helios_ir.NodeId, len: helios_ir.NodeId): bool {
    if x == helios_ir.NoNode || g.IsDead(x) || g.Op(x) != helios_ir.Op.Uint32Lt || g.InputCount(x) != 2 || IvStrip(g, g.Input(x, 1)) != IvStrip(g, len) {
        return false
    }
    u := g.Input(x, 0)
    if u == helios_ir.NoNode || g.IsDead(u) || g.Op(u) != helios_ir.Op.Int32ToUint32 || g.InputCount(u) != 1 || g.RepOf(u) != helios_ir.Rep.Uint32 {
        return false
    }
    sub := g.Input(u, 0)
    if sub == helios_ir.NoNode || g.IsDead(sub) || g.Op(sub) != helios_ir.Op.Int32Sub || g.InputCount(sub) != 2 || g.RepOf(sub) != helios_ir.Rep.Int32 || IvStrip(g, g.Input(sub, 0)) != IvStrip(g, n) {
        return false
    }
    one := IvConstOf(g, IvStrip(g, g.Input(sub, 1))) else { return false }
    return one == 1
}

// True when every frame in `fs`'s chain has no pending register and only values available before `guard` in
// `preheader`.
RngHoistStateOk(f: &BceFacts, g: &helios_ir.Graph, fs: helios_ir.FrameStateId, guard: helios_ir.NodeId): bool {
    var x := fs
    var depth := 0
    for x != helios_ir.NoFrameState {
        if depth >= RngMaxFrames {
            return false
        }
        depth += 1
        st := g.FrameStateAt(x)
        if st.pending != helios_ir.NoReg {
            return false
        }
        for i in 0..int(st.nvalues) {
            v := g.FrameStateValue(x, i)
            if v != helios_ir.NoNode && !RngAvailableBefore(f, g, v, guard) {
                return false
            }
        }
        x = st.parent
    }
    return depth > 0
}

/// Re-checks a hoisted check: the guard is live in the variable's loop's preheader, of kind `Hoist`, with a frame
/// state whose values are all available before the guard, nothing non-pure follows the guard before the preheader's
/// jump (other than another `Hoist` guard), testing `n <= s || (n - 1) <u len` for the variable's bound, start and
/// the check's length, and the check still has proof 2's shape over that variable.
export BceHoistRecheck(f: &BceFacts, g: &helios_ir.Graph, p: &BceProof, b: BceBounds): bool {
    h := p.hoisted
    if h == helios_ir.NoNode || int(h) >= g.NodeCount() || !helios_ir.IsLiveNode(g, h) {
        return false
    }
    hd := g.NodeAt(h)
    if hd.op != helios_ir.Op.Guard || hd.check != helios_ir.CheckKind.Hoist || hd.frame_state == helios_ir.NoFrameState || g.InputCount(h) != 1 {
        return false
    }
    if p.iv == helios_ir.NoNode {
        // Masked-index hoist proof: `idx = x & mask` (`mask >= 0`) and preheader `Guard(Uint32Lt(ConstUint32(mask), len))`.
        mask := BceMaskedIndexOf(g, b.index) else { return false }
        l := f.tree.InnermostOf(p.block)
        if l == NoLoop {
            return false
        }
        pre := f.tree.LoopAt(l).preheader
        if pre == helios_ir.NoBlock || g.BlockAt(pre).dead || hd.block != pre {
            return false
        }
        if !RngAvailableBefore(f, g, b.length, h) || !RngHoistStateOk(f, g, hd.frame_state, h) {
            return false
        }
        var after := g.Next(h)
        for after != helios_ir.NoNode {
            and := g.NodeAt(after)
            if and.effect != helios_ir.Effect.Pure && !(and.op == helios_ir.Op.Guard && and.check == helios_ir.CheckKind.Hoist) {
                return false
            }
            after = g.Next(after)
        }
        ok := g.Input(h, 0)
        if !RngAvailableBefore(f, g, ok, h) || g.Op(ok) != helios_ir.Op.Uint32Lt || g.InputCount(ok) != 2 {
            return false
        }
        km := IvStrip(g, g.Input(ok, 0))
        if km == helios_ir.NoNode || g.IsDead(km) || g.Op(km) != helios_ir.Op.ConstUint32 || g.NodeAt(km).imm != u64(mask) {
            return false
        }
        return IvStrip(g, g.Input(ok, 1)) == IvStrip(g, b.length)
    }
    k := BceInductionShape(f, g, p.block, b) else { return false }
    iv := f.ivs.At(k)
    pre := f.tree.LoopAt(iv.loop).preheader
    if iv.phi != p.iv || pre == helios_ir.NoBlock || g.BlockAt(pre).dead || hd.block != pre {
        return false
    }
    if !RngAvailableBefore(f, g, iv.bound, h) || !RngAvailableBefore(f, g, iv.start, h) || !RngAvailableBefore(f, g, b.length, h) {
        return false
    }
    if !RngHoistStateOk(f, g, hd.frame_state, h) {
        return false
    }
    // No non-pure instruction or other check may follow the hoisted guard in the preheader (it cannot reorder side
    // effects or earlier traps).
    var after := g.Next(h)
    for after != helios_ir.NoNode {
        and := g.NodeAt(after)
        if and.effect != helios_ir.Effect.Pure && !(and.op == helios_ir.Op.Guard && and.check == helios_ir.CheckKind.Hoist) {
            return false
        }
        after = g.Next(after)
    }
    ok := g.Input(h, 0)
    if !RngAvailableBefore(f, g, ok, h) {
        return false
    }
    return RngHoistCondHolds(g, ok, iv.bound, iv.start, b.length)
}
