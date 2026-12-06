// Why: Linear scan assumes critical edges are split, loop blocks are ordered contiguously in RPO, and the IR graph is lifted to MachFunc.
// What: LsraLoopItem and Lsra methods SplitUnit, OrderAndLift, Prepare, StateValues, IsBlockStart, BlockOrder, and Append.
// How: Splits critical out-edges (including duplicate switch targets) so every edge has a dedicated move home, computes RPO and loop-contiguous block order, and lifts the IR to MachFunc.

import helios_ir
import layout

// Tags a loop in a block-order item list (the other items are block ids).
const LsraLoopItem: u32 = 0x8000_0000

// One unit of step 1's edge split: block `cursor`'s critical out-edges (to a block with several predecessors, from a
// block with several successors) each get a block of their own via `SplitEdge`, so every edge's moves have a
// place: the end of a single-successor source or the start of a single-predecessor target. A `Switch` naming one
// block twice is two edges, each split.
Lsra.SplitUnit(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    if self.cursor >= g.BlockCount() {
        self.Next(LsraPhase.Order)
        return
    }
    b := Trunc[u32](self.cursor)
    self.cursor += 1
    if g.BlockAt(b).dead {
        return
    }
    n := g.Succs(b).Len()
    if n < 2 {
        return
    }
    for k in 0..n {
        s := g.Succs(b)[k]
        if g.Preds(s).Len() > 1 {
            _ = try g.SplitEdge(b, k)
        }
    }
}

// Block ordering and lift as one unit: `ComputeRpo`, `ComputeDominators`, `LoopTree.Build`, and
// `MachLift` are not stepped.
// OCT: one unit of O(blocks + nodes) work, more than a unit's share, until those are stepped.
Lsra.OrderAndLift(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    gg := &*g
    rpo := try helios_ir.ComputeRpo(gg, self.a)
    dom := try helios_ir.ComputeDominators(gg, &rpo, self.a)
    tree := try LoopTree.Build(gg, &rpo, &dom, self.a)
    order := try LsraBlockOrder(&rpo, &tree, self.a)
    self.f = try helios_ir.MachLift(gg, order, self.abi, self.a)
    try self.Prepare(gg)
    self.Next(LsraPhase.Uses)
}

// Sizes every per-block, per-instruction and per-vreg list for the lifted function, and finds each instruction's
// first frame-state operand in `g` (its frame state's values are its last operands, mach_func.mk).
Lsra.Prepare(mut self, g: &helios_ir.Graph): layout.CompileError!void {
    f := &self.f
    self.block_start.Resize(f.InstCount() + 1, false) else { fail LsraOom() }
    for bi in 0..f.BlockCount() {
        self.block_start[int(f.BlockAt(Trunc[u32](bi)).insts_at)] = true
    }
    for ii in 0..f.InstCount() {
        ins := f.InstAt(Trunc[u32](ii))
        n := LsraStateValues(g, ins.state)
        if n > int(ins.nops) {
            fail LsraBad()
        }
        self.iv.state_at.Push(Trunc[u16](int(ins.nops) - n)) else { fail LsraOom() }
    }
    try self.live.Size(f)
    try self.iv.Size(f)
    try self.ps.Size(f)
    try self.scan.Size(f)
    try self.slots.Size(f)
}

// The number of values frame state `fs`'s chain names (the lift's frame-state operands: `NoNode` entries skipped).
LsraStateValues(g: &helios_ir.Graph, fs: helios_ir.FrameStateId): int {
    var n := 0
    var s := fs
    for s != helios_ir.NoFrameState {
        st := g.FrameStateAt(s)
        for k in 0..int(st.nvalues) {
            if g.FrameStateValue(s, k) != helios_ir.NoNode {
                n += 1
            }
        }
        s = st.parent
    }
    return n
}

// True when point `p` is the first point of a block (a piece boundary there is resolved on the edges into it).
Lsra.IsBlockStart(&self, p: u32): bool {
    return (p & 1) == 0 && self.block_start[int(p >> 1)]
}

// The reachable blocks of `g` in reverse post-order with each loop's blocks contiguous after its header (12 5.12 step
// 1), in `a`. Each loop (and the root) gets the list of its items in RPO order: its own blocks, and each child loop at
// its header's position (a header precedes its loop's body in RPO, since it dominates it); the order is the
// depth-first expansion of the root's list, by an explicit stack (12 8.3). O(blocks + loops).
LsraBlockOrder(rpo: &helios_ir.Rpo, tree: &LoopTree, a: &Arena): layout.CompileError![]helios_ir.BlockId from a {
    nl := tree.Count()
    nr := rpo.order.Len()
    var head := a.Slice[u32](nl + 1) else { fail LsraOom() }
    var tail := a.Slice[u32](nl + 1) else { fail LsraOom() }
    head.Fill(LsraNone)
    tail.Fill(LsraNone)
    var items := LsraItems(item: List[u32].New(a), next: List[u32].New(a))
    for b in rpo.order {
        l := tree.InnermostOf(b)
        own := if l == NoLoop { nl } else { int(l) }
        if l != NoLoop && tree.LoopAt(l).header == b {
            p := tree.LoopAt(l).parent
            try items.Append(head, tail, if p == NoLoop { nl } else { int(p) }, LsraLoopItem | l)
        }
        try items.Append(head, tail, own, b)
    }
    var order := a.Slice[helios_ir.BlockId](nr) else { fail LsraOom() }
    var k := 0
    var stack := List[u32].New(a)
    stack.Push(head[nl]) else { fail LsraOom() }
    for stack.Len() > 0 {
        top := stack.Len() - 1
        c := stack[top]
        if c == LsraNone {
            _ = stack.Pop()
            continue
        }
        stack[top] = items.next[int(c)]
        it := items.item[int(c)]
        if (it & LsraLoopItem) != 0 {
            stack.Push(head[int(it & ~LsraLoopItem)]) else { fail LsraOom() }
        } else if k < nr {
            order[k] = it
            k += 1
        }
    }
    if k != nr {
        fail LsraBad()
    }
    return order[..]
}

// The item lists of LsraBlockOrder: one linked list per loop (and the root), through `next`.
view struct LsraItems {
    item: List[u32]
    next: List[u32]
}

// Appends item `it` to list `l`.
LsraItems.Append(mut self, head: mut []u32, tail: mut []u32, l: int, it: u32): layout.CompileError!void {
    at := Trunc[u32](self.item.Len())
    self.item.Push(it) else { fail LsraOom() }
    self.next.Push(LsraNone) else { fail LsraOom() }
    if head[l] == LsraNone {
        head[l] = at
    } else {
        self.next[int(tail[l])] = at
    }
    tail[l] = at
}
