// Why: Feeds live, unforwarded pure IR nodes from the Helios graph into the acyclic e-graph in topological operand order.
// What: `SteppedPass` implementation for `Egraph` and internal helpers (`EgIsPure`, `EgPayloadFree`, `IsProtected`, `OperandId`, `Enter`).
// How: Uses an explicit stack to enter operands before users when `ReplaceUses` disrupted IR id order, inserts impure or protected nodes (including pinned `Refine` nodes) as opaque leaves to preserve acyclicity, and latches errors if any step exceeds limits.

import helios_ir
import layout

// True when IR node `n` can move, so it enters as an e-node. A `Refine` is pinned to its branch's path.
EgIsPure(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    return helios_ir.Info(g.Op(n)).pure
}

// True when pure-op node `nd` carries no effect payload: its effect is `Pure` and it has
// no frame state, flags or locations. A node that does (built so by hand: `Graph.SetOp` clears a frame state its new
// op cannot use) could exit or touch memory where it stands, so it is never value-numbered or moved.
EgPayloadFree(nd: &helios_ir.Node): bool {
    return nd.effect == helios_ir.Effect.Pure && nd.frame_state == helios_ir.NoFrameState && nd.flags == 0 && nd.locs.IsEmpty()
}

Egraph.IsProtected(&self, n: helios_ir.NodeId): bool {
    return int(n) < self.protected.Len() && self.protected[int(n)]
}

// The id of IR operand `d` if it has one, making it a leaf when it is a skeleton value or protected; `EgraphNone`
// when `d` is an unprotected pure node not entered yet.
Egraph.OperandId(mut self, g: &helios_ir.Graph, d: helios_ir.NodeId): layout.CompileError!EgraphId {
    if d == helios_ir.NoNode || int(d) >= g.NodeCount() || !helios_ir.IsLiveNode(g, d) {
        // An unfilled or removed operand of a pure node: the verifier's SSA rows reject the graph.
        fail layout.CompileError.Internal()
    }
    c := self.classes[int(d)]
    // Detached (`IsFloating`) nodes must still enter the e-graph so `Elaborate` can place them; placed protected
    // nodes stay opaque `Leaf`s so rewrite rules cannot fold or hoist Spectre masks.
    if c != EgraphNone || (EgIsPure(g, d) && (!self.IsProtected(d) || g.IsFloating(d))) {
        return c
    }
    leaf := try self.MakeLeaf(d, g.Op(d), g.RepOf(d))
    self.classes[int(d)] = leaf
    return leaf
}

// Enters pure IR node `n` when its operands have ids, and returns true; otherwise pushes the first operand without
// one and returns false. A node with an effect payload is invalid and fails verification.
Egraph.Enter(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!bool {
    nd := g.NodeAt(n)
    if !EgPayloadFree(nd) {
        fail layout.CompileError.Verify()
    }
    var args: [3]EgraphId = [EgraphNone; 3]
    k := g.InputCount(n)
    if k > 3 {
        fail layout.CompileError.Internal()
    }
    for i in 0..k {
        d := g.Input(n, i)
        c := try self.OperandId(g, d)
        if c == EgraphNone {
            if self.stack.Len() > g.NodeCount() {
                // A cycle of pure nodes: only a phi may close one (7.1's SSA rows).
                fail layout.CompileError.Internal()
            }
            self.stack.Push(d) else { fail EgLimit() }
            return false
        }
        args[i] = c
    }
    self.classes[int(n)] = try self.Make(nd.op, nd.rep, nd.imm, args[0..k])
    return true
}

impl SteppedPass for Egraph {
    /// Enters up to `budget` units of `g`, the graph the e-graph was made for. Fails on an e-graph a step failed
    /// before.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        if self.failed || g.NodeCount() != self.classes.Len() {
            fail layout.CompileError.Internal()
        }
        onerr {
            self.failed = true
        }
        var left := budget
        nn := g.NodeCount()
        for left > 0 {
            if self.stack.Len() > 0 {
                top := self.stack[self.stack.Len() - 1]
                if self.classes[int(top)] != EgraphNone {
                    _ = self.stack.Pop()
                    continue
                }
                if try self.Enter(&*g, top) {
                    _ = self.stack.Pop()
                }
                // One unit: the node entered, or the operand it pushed.
                left -= 1
                continue
            }
            if self.cursor == nn {
                return StepResult.Done
            }
            n := Trunc[u32](self.cursor)
            self.cursor += 1
            left -= 1
            // A node `ReplaceUses` forwarded has no uses left (every use resolves past it), so it does not enter.
            if self.classes[int(n)] == EgraphNone && helios_ir.IsLiveNode(&*g, n) && g.Resolve(n) == n && EgIsPure(&*g, n) && (!self.IsProtected(n) || g.IsFloating(n)) {
                self.stack.Push(n) else { fail EgLimit() }
            }
        }
        return StepResult.More
    }
}
