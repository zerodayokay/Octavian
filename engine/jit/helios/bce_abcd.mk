// Why: Proves `index < length` for non-negative indices via demand-driven difference-constraint search when simple intervals are insufficient.
// What: `BceAbcdBudget`, `BceSearch` (`New`, `Prove`), and internal difference-constraint helpers over `Copy`, `Refine`, conversions, `min`, `&`, and non-wrapping `+`/`-`.
// How: Evaluates `v - t <= c` using an explicit arena stack bounded by `BceAbcdBudget` (1,000 expansions), treating revisited phi nodes with non-shrinking budget as reduced non-amplifying cycles.

import helios_ir
import layout
import std.math

/// The steps a check's search may take before it gives up.
export const BceAbcdBudget: int = 1000

// No budget recorded: a node not on the search's path.
const RngInactive: i64 = 9223372036854775807

// One node of the search: proving `v - t <= c`. `phi` frames need every alternative (operands), others one.
struct RngFrame {
    v: helios_ir.NodeId
    c: i64
    phi: bool
    // The next alternative to try.
    next: u32
}

// One constraint `v <= w + k`.
struct RngEdge {
    w: helios_ir.NodeId
    k: i64
}

/// ABCD's scratch state, reused across the checks of one graph: the path's budgets per node and the stack.
export view struct BceSearch {
    active: mut []i64
    stack: List[RngFrame]
    // Expansions in the current search.
    steps: int
}

/// The search state for a graph of `nodes` nodes, in `a`.
export BceSearch.New(a: &Arena, nodes: int): layout.CompileError!BceSearch from a {
    var active := a.Slice[i64](nodes) else { fail RngOom() }
    active.Fill(RngInactive)
    return BceSearch(active: active, stack: List[RngFrame].New(a), steps: 0)
}

/// Proof 3 for a check testing `b` (see the file comment): true when the index's interval is non-negative and the
/// search proves `index - length <= -1` within the budget.
export BceSearch.Prove(mut self, f: &BceFacts, g: &helios_ir.Graph, b: BceBounds): layout.CompileError!bool {
    if b.index == helios_ir.NoNode || b.length == helios_ir.NoNode || g.IsDead(b.index) || g.IsDead(b.length) {
        return false
    }
    if (g.RepOf(b.index) != helios_ir.Rep.Int32 && g.RepOf(b.index) != helios_ir.Rep.Uint32) || g.RepOf(b.length) != helios_ir.Rep.Uint32 {
        return false
    }
    ri := f.ranges.RangeOf(b.index)
    if ri.IsEmpty() || ri.lo < 0 || ri.hi > RangeUint32Max {
        return false
    }
    t := IvStrip(g, b.length)
    if t == helios_ir.NoNode || g.IsDead(t) || g.RepOf(t) != helios_ir.Rep.Uint32 {
        return false
    }
    rt := f.ranges.RangeOf(t)
    if rt.IsEmpty() || rt.lo < 0 || rt.hi > RangeUint32Max {
        return false
    }
    ok := try self.Search(f, g, b.index, t)
    // Clear the path's marks (only nodes still on the stack carry them).
    for fr in self.stack.Items() {
        if int(fr.v) < self.active.Len() {
            self.active[int(fr.v)] = RngInactive
        }
    }
    self.stack.Clear()
    return ok
}

// Whether `v - t <= c` holds at once (`some`), or must be expanded (`none`).
RngSettled(f: &BceFacts, g: &helios_ir.Graph, v: helios_ir.NodeId, t: helios_ir.NodeId, c: i64): ?bool {
    if v == helios_ir.NoNode {
        return some(false)
    }
    if IvStrip(g, v) == t && c >= 0 {
        return some(true)
    }
    rv := f.ranges.RangeOf(v)
    rt := f.ranges.RangeOf(t)
    if !rv.IsEmpty() && !rt.IsEmpty() {
        d := math.SubOverflow[i64](rv.hi, rt.lo)
        if !d.overflow && d.value <= c {
            return some(true)
        }
    }
    return none
}

// The depth-first search from `root` with budget -1 (see the file comment). The stack holds the path; a frame's
// result is handed to its parent, which tries its next alternative or finishes.
BceSearch.Search(mut self, f: &BceFacts, g: &helios_ir.Graph, root: helios_ir.NodeId, t: helios_ir.NodeId): layout.CompileError!bool {
    self.steps = 0
    // The result of the frame just finished, for its parent; none while the top frame is to try an alternative.
    var result: ?bool = try self.Enter(f, g, root, t, -1)
    for self.stack.Len() > 0 {
        top := self.stack.Len() - 1
        fr := self.stack[top]
        if r := result {
            // A child finished: an or-frame is done on success, an and-frame (phi) on failure.
            if r != fr.phi {
                self.Leave()
                continue
            }
            result = none
        }
        if fr.next >= RngAltCount(g, fr.v) {
            // Out of alternatives: an and-frame has proved every one, an or-frame none.
            self.Leave()
            result = some(fr.phi)
            continue
        }
        self.stack[top].next = fr.next + 1
        // An alternative that does not apply to this node is skipped.
        edge := RngEdgeOf(f, g, fr.v, fr.next) else { continue }
        c := math.SubOverflow[i64](fr.c, edge.k)
        if c.overflow {
            result = some(false)
            continue
        }
        result = try self.Enter(f, g, edge.w, t, c.value)
    }
    return result else { false }
}
// Visits `v` with budget `c`: settles it (`some`), or pushes its frame (`none`).
BceSearch.Enter(mut self, f: &BceFacts, g: &helios_ir.Graph, v: helios_ir.NodeId, t: helios_ir.NodeId, c: i64): layout.CompileError!?bool {
    if s := RngSettled(f, g, v, t, c) {
        return some(s)
    }
    if v == helios_ir.NoNode || int(v) >= self.active.Len() || g.IsDead(v) || c == RngInactive {
        return some(false)
    }
    if self.active[int(v)] != RngInactive {
        // On the path already: a reduced cycle through at least one phi holds, a non-phi or amplifying cycle fails.
        var has_phi := false
        var j := self.stack.Len() - 1
        for j >= 0 {
            fr := self.stack[j]
            if fr.phi {
                has_phi = true
            }
            if fr.v == v {
                break
            }
            j -= 1
        }
        return some(has_phi && c >= self.active[int(v)])
    }
    is_phi := g.Op(v) == helios_ir.Op.Phi
    if is_phi && g.InputCount(v) == 0 {
        return some(false)
    }
    self.steps += 1
    if self.steps > BceAbcdBudget {
        return some(false)
    }
    self.active[int(v)] = c
    self.stack.Push(RngFrame(v: v, c: c, phi: is_phi, next: 0)) else { fail RngOom() }
    return none
}

// Pops the top frame and clears its mark.
BceSearch.Leave(mut self) {
    fr := self.stack.Pop() else { return }
    self.active[int(fr.v)] = RngInactive
}

// The number of alternatives of node `v`: a phi's operands (all needed), or the two constraint numbers of any other
// node (one is enough).
RngAltCount(g: &helios_ir.Graph, v: helios_ir.NodeId): u32 {
    if g.Op(v) == helios_ir.Op.Phi {
        return Trunc[u32](g.InputCount(v))
    }
    return 2
}

// Alternative `k` of node `v`: a phi's operand k, or constraint number k of any other node; none when it does not
// apply.
RngEdgeOf(f: &BceFacts, g: &helios_ir.Graph, v: helios_ir.NodeId, k: u32): ?RngEdge {
    op := g.Op(v)
    if op == helios_ir.Op.Phi {
        if int(k) >= g.InputCount(v) {
            return none
        }
        return some(RngEdge(w: g.Input(v, int(k)), k: 0))
    }
    return RngConstraint(f, g, v, op, k)
}
// Constraint number `i` (0 or 1) of non-phi node `v` with op `op`, or none when it has none of that number.
RngConstraint(f: &BceFacts, g: &helios_ir.Graph, v: helios_ir.NodeId, op: helios_ir.Op, i: u32): ?RngEdge {
    if g.InputCount(v) == 0 {
        return none
    }
    w0 := g.Input(v, 0)
    rw0 := f.ranges.RangeOf(w0)
    rv := f.ranges.RangeOf(v)
    return match op {
        .Copy | .Int32ToWord64 {
            if i == 0 { some(RngEdge(w: w0, k: 0)) } else { none }
        }
        .Uint32ToInt32 | .Uint32ToWord64 {
            if i == 0 && !rw0.IsEmpty() && rw0.Within(Interval.Uint32()) { some(RngEdge(w: w0, k: 0)) } else { none }
        }
        .Int32ToUint32 {
            if i == 0 && !rw0.IsEmpty() && rw0.lo >= 0 && rw0.hi <= RangeInt32Max { some(RngEdge(w: w0, k: 0)) } else { none }
        }
        .Word64ToInt32 {
            if i == 0 && !rw0.IsEmpty() && rw0.Within(Interval.Int32()) { some(RngEdge(w: w0, k: 0)) } else { none }
        }
        .Refine {
            if i == 0 { some(RngEdge(w: w0, k: 0)) } else if g.InputCount(v) == 2 { RngRefineEdge(f, g, v, rv) } else { none }
        }
        .Int32Add | .Int32AddChecked | .Word64Add { RngAddEdge(f, g, v, op, i) }
        .Int32Sub | .Int32SubChecked | .Word64Sub {
            if i == 0 { RngSubEdge(f, g, v, op) } else { none }
        }
        .Int32Min {
            if g.InputCount(v) == 2 { some(RngEdge(w: g.Input(v, int(i)), k: 0)) } else { none }
        }
        .Int32And {
            if g.InputCount(v) == 2 && f.ranges.RangeOf(g.Input(v, int(i))).lo >= 0 && !f.ranges.RangeOf(g.Input(v, int(i))).IsEmpty() {
                some(RngEdge(w: g.Input(v, int(i)), k: 0))
            } else {
                none
            }
        }
        _ { none }
    }
}

// A validated refinement's bound: `v <= w - 1` for `Lt`, `v <= w` for `Le` and `Eq`, the unsigned codes when both
// sides are non-negative.
RngRefineEdge(f: &BceFacts, g: &helios_ir.Graph, v: helios_ir.NodeId, rv: Interval): ?RngEdge {
    if !RangeRefineHolds(g, v) {
        return none
    }
    w := g.Input(v, 1)
    if w == helios_ir.NoNode || g.RepOf(v) != g.RepOf(w) {
        return none
    }
    // INVARIANT RNG1: RangeRefineHolds checked imm <= 7.
    code := Cast[helios_ir.CmpCode](Trunc[u8](g.NodeAt(v).imm))
    rw := f.ranges.RangeOf(w)
    unsigned_ok := !rv.IsEmpty() && rv.lo >= 0 && !rw.IsEmpty() && rw.lo >= 0
    return match code {
        .Lt { some(RngEdge(w: w, k: -1)) }
        .Le | .Eq { some(RngEdge(w: w, k: 0)) }
        .ULt { if unsigned_ok { some(RngEdge(w: w, k: -1)) } else { none } }
        .ULe { if unsigned_ok { some(RngEdge(w: w, k: 0)) } else { none } }
        _ { none }
    }
}

// `v = w + x` (operand `i` as w): `v <= w + x.hi` unless the sum may wrap downward.
RngAddEdge(f: &BceFacts, g: &helios_ir.Graph, v: helios_ir.NodeId, op: helios_ir.Op, i: u32): ?RngEdge {
    if g.InputCount(v) != 2 {
        return none
    }
    w := g.Input(v, int(i))
    x := g.Input(v, int(1 - i))
    rw := f.ranges.RangeOf(w)
    rx := f.ranges.RangeOf(x)
    if rw.IsEmpty() || rx.IsEmpty() {
        return none
    }
    if op != helios_ir.Op.Int32AddChecked {
        // The least exact sum; below the representation's bound it would wrap upward.
        least := rw.Add(Interval.Const(rx.lo))
        if least.Same(Interval.Full()) || least.lo < Interval.ForRep(g.RepOf(v)).lo {
            return none
        }
    }
    return some(RngEdge(w: w, k: rx.hi))
}

// `v = w - x`: `v <= w - x.lo` unless the difference may wrap downward.
RngSubEdge(f: &BceFacts, g: &helios_ir.Graph, v: helios_ir.NodeId, op: helios_ir.Op): ?RngEdge {
    if g.InputCount(v) != 2 {
        return none
    }
    w := g.Input(v, 0)
    rw := f.ranges.RangeOf(w)
    rx := f.ranges.RangeOf(g.Input(v, 1))
    if rw.IsEmpty() || rx.IsEmpty() || rx.lo == Interval.Full().lo {
        return none
    }
    if op != helios_ir.Op.Int32SubChecked {
        least := rw.Sub(Interval.Const(rx.hi))
        if least.Same(Interval.Full()) || least.lo < Interval.ForRep(g.RepOf(v)).lo {
            return none
        }
    }
    return some(RngEdge(w: w, k: -rx.lo))
}
