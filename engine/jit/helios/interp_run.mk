// Why: Drives block execution, phi transfers, lazy detached-node evaluation, fuel bounding, and exit frame construction in the Helios IR interpreter.
// What: `Run` and internal `InterpMachine` control-flow and value-resolution methods.
// How: Walks blocks along terminators, resolves predecessor-edge phis simultaneously, caches evaluated detached pure nodes per block visit, and boxes frame-state exit values by node representation to match compiled exit recipes.

import helios_ir
import layout
import oct_heap.word

// A run's state: each node's value, whether a placed node has run, and the block visit a detached node was last
// evaluated in (a detached node's operands may change between visits of a loop).
view struct InterpMachine {
    vals: mut []u64
    ran: mut []bool
    memo: mut []u32
    visit: u32
    stack: List[helios_ir.NodeId]
    temps: List[u64]
    inputs: []u64
}

// Where control goes after a block: to a block through one of its predecessor edges, or out of the run.
enum InterpFlow {
    Goto(block: helios_ir.BlockId, edge: int)
    Stop(o: Outcome)
}

// What executing a node gave: go on, or the run's outcome.
enum InterpStep {
    Next
    Halt(o: Outcome)
}

const InterpNoFrames: []ExitFrame = []

// An outcome of `kind` at `n` with no value.
InterpEnded(kind: OutcomeKind, n: helios_ir.NodeId, why: str): Outcome {
    return Outcome(kind: kind, value: 0, check: helios_ir.CheckKind.Unreached, node: n, frames: InterpNoFrames, why: why)
}

// A malformed outcome at `n`; `why` names the rule broken and starts with InterpSentinel's text.
InterpMalformed(n: helios_ir.NodeId, why: str): Outcome {
    return InterpEnded(OutcomeKind.Malformed, n, why)
}

/// Runs `g` from its entry block with `inputs` as its parameters (`Param` slot i reads `inputs[i]`, `undefined`
/// past the end) over model `m`, until it returns, exits, runs out of `m.fuel`, or reaches a node it cannot run.
/// The outcome's frames live in `a`. Fails only when `a` is exhausted.
export Run(a: &Arena, g: &helios_ir.Graph, inputs: []u64, m: mut Model): layout.CompileError!Outcome from a {
    nn := g.NodeCount()
    var vals := a.Slice[u64](nn) else { fail helios_ir.LimitError() }
    var ran := a.Slice[bool](nn) else { fail helios_ir.LimitError() }
    var memo := a.Slice[u32](nn) else { fail helios_ir.LimitError() }
    var mc := InterpMachine(
        vals: vals,
        ran: ran,
        memo: memo,
        visit: 0,
        stack: List[helios_ir.NodeId].New(a),
        temps: List[u64].New(a),
        inputs: inputs,
    )
    if g.BlockCount() == 0 {
        return InterpMalformed(helios_ir.NoNode, "HELIOS_IR_INTERP_SENTINEL: no entry block")
    }
    var b := helios_ir.EntryBlock
    var edge := -1
    for {
        flow := try mc.RunBlock(a, g, m, b, edge)
        match flow {
            .Goto(block, edge: e) {
                b = block
                edge = e
            }
            .Stop(o) {
                return o
            }
        }
    }
}

// Runs block `b`, entered through predecessor edge `edge` (-1 for the entry), and says where control goes.
InterpMachine.RunBlock(mut self, a: &Arena, g: &helios_ir.Graph, m: mut Model, b: helios_ir.BlockId, edge: int): layout.CompileError!InterpFlow from a {
    if int(b) >= g.BlockCount() || g.BlockAt(b).dead || g.Terminator(b) == helios_ir.NoNode {
        return InterpFlow.Stop(o: InterpMalformed(helios_ir.NoNode, "HELIOS_IR_INTERP_SENTINEL: a dead block or one with no terminator"))
    }
    self.visit +%= 1
    if bad := try self.EnterPhis(a, g, b, edge) {
        return InterpFlow.Stop(o: bad)
    }
    var n := g.First(b)
    for n != helios_ir.NoNode {
        step := try self.Exec(a, g, m, n)
        match step {
            .Halt(o) {
                return InterpFlow.Stop(o: o)
            }
            .Next {}
        }
        n = g.Next(n)
    }
    return try self.Transfer(a, g, m, b, g.Terminator(b))
}

// Gives every phi of `b` its operand for predecessor edge `edge`, all read before any is written.
InterpMachine.EnterPhis(mut self, a: &Arena, g: &helios_ir.Graph, b: helios_ir.BlockId, edge: int): layout.CompileError!?Outcome from a {
    first := g.FirstPhi(b)
    if first == helios_ir.NoNode {
        return none
    }
    if edge < 0 {
        return some(InterpMalformed(first, "HELIOS_IR_INTERP_SENTINEL: the entry block has phis"))
    }
    self.temps.Clear()
    var phi := first
    for phi != helios_ir.NoNode {
        if edge >= g.InputCount(phi) {
            return some(InterpMalformed(phi, "HELIOS_IR_INTERP_SENTINEL: a phi with no operand for the edge taken"))
        }
        v := try self.Value(g, g.Input(phi, edge)) else { return some(InterpMalformed(phi, "HELIOS_IR_INTERP_SENTINEL: a phi operand with no value")) }
        self.temps.Push(v) else { fail helios_ir.LimitError() }
        phi = g.Next(phi)
    }
    phi = first
    var i := 0
    for phi != helios_ir.NoNode {
        v := self.temps[i]
        self.Set(g, phi, v)
        i += 1
        phi = g.Next(phi)
    }
    return none
}

// Records `v`, masked to `n`'s representation, as `n`'s value.
InterpMachine.Set(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId, v: u64) {
    self.vals[int(n)] = InterpMasked(g.RepOf(n), v)
    self.ran[int(n)] = true
}

// `v` cut to representation `r`: 32-bit values in the low half, a Bit 0 or 1.
InterpMasked(r: helios_ir.Rep, v: u64): u64 {
    return match r {
        .Int32 | .Uint32 | .Index32 { v & 0xFFFF_FFFF }
        .Bit { v & 1 }
        _ { v }
    }
}

// The value of operand `d` where it is used, or none when it has none: unset, removed, a placed node that has not
// run, or a detached node that is not pure.
InterpMachine.Value(mut self, g: &helios_ir.Graph, d: helios_ir.NodeId): layout.CompileError!?u64 {
    if d == helios_ir.NoNode || int(d) >= g.NodeCount() || g.IsDead(d) {
        return none
    }
    if !g.IsFloating(d) {
        return if self.ran[int(d)] { some(self.vals[int(d)]) } else { none }
    }
    return try self.EvalDetached(g, d)
}

// Evaluates detached node `root` and the detached nodes it uses, by an explicit-stack post-order, each once per
// block visit.
InterpMachine.EvalDetached(mut self, g: &helios_ir.Graph, root: helios_ir.NodeId): layout.CompileError!?u64 {
    if self.memo[int(root)] == self.visit && self.ran[int(root)] {
        return some(self.vals[int(root)])
    }
    base := self.stack.Len()
    self.stack.Push(root) else { fail helios_ir.LimitError() }
    for self.stack.Len() > base {
        n := self.stack[self.stack.Len() - 1]
        // Push the first detached operand not yet evaluated in this visit; a cycle is too deep to finish.
        var pushed := false
        for k in 0..g.InputCount(n) {
            d := g.Input(n, k)
            if d != helios_ir.NoNode && int(d) < g.NodeCount() && g.IsFloating(d) && !g.IsDead(d) && self.memo[int(d)] != self.visit {
                if self.stack.Len() - base > g.NodeCount() {
                    self.stack.Truncate(base)
                    return none
                }
                self.stack.Push(d) else { fail helios_ir.LimitError() }
                pushed = true
                break
            }
        }
        if pushed {
            continue
        }
        _ = self.stack.Pop()
        v := try self.PureValue(g, n) else {
            self.stack.Truncate(base)
            return none
        }
        self.Set(g, n, v)
        self.memo[int(n)] = self.visit
    }
    return some(self.vals[int(root)])
}

// The value of pure (or rematerialization-recipe) node `n` from its operands' values, or none when an operand has
// none or the op is not one the pure semantics evaluates.
InterpMachine.PureValue(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!?u64 {
    if !InterpArityOk(g, n) {
        return none
    }
    op := g.Op(n)
    nd := g.NodeAt(n)
    if op == helios_ir.Op.Param {
        return some(self.Param(nd.imm))
    }
    if op == helios_ir.Op.RematObject || op == helios_ir.Op.RematArguments {
        // A recipe has no machine value: it stands for its shape and fields, which this digest names.
        var h := InterpMix(nd.imm ^ u64(u16(op)))
        for k in 0..g.InputCount(n) {
            v := try self.Value(g, g.Input(n, k)) else { return none }
            h = InterpMix(h ^ v)
        }
        return some(h)
    }
    var ops: [3]u64 = [0; 3]
    for k in 0..g.InputCount(n) {
        if k >= 3 {
            return none
        }
        ops[k] = try self.Value(g, g.Input(n, k)) else { return none }
    }
    return EvalPure(op, nd.imm, ops[0], ops[1], ops[2])
}

// The value of parameter slot `slot`: the run's input, or `undefined` past the inputs.
InterpMachine.Param(&self, slot: u64): u64 {
    if slot < u64(Trunc[u32](self.inputs.Len())) {
        return self.inputs[int(Trunc[u32](slot))]
    }
    return word.Undefined
}

// The index of the predecessor edge of `s` that successor slot `k` of `b` is: the occurrence of `b` among `s`'s
// predecessors that matches the number of earlier slots of `b` naming `s`.
InterpEdgeInto(g: &helios_ir.Graph, b: helios_ir.BlockId, k: int): int {
    succs := g.Succs(b)
    s := succs[k]
    var nth := 0
    for i in 0..k {
        if succs[i] == s {
            nth += 1
        }
    }
    for i, p in g.Preds(s) {
        if p == b {
            if nth == 0 {
                return i
            }
            nth -= 1
        }
    }
    return -1
}

// Where `b`'s terminator `t` sends control.
InterpMachine.Transfer(mut self, a: &Arena, g: &helios_ir.Graph, m: mut Model, b: helios_ir.BlockId, t: helios_ir.NodeId): layout.CompileError!InterpFlow from a {
    m.fuel -= 1
    if m.fuel < 0 {
        return InterpFlow.Stop(o: InterpEnded(OutcomeKind.OutOfFuel, t, ""))
    }
    nsucc := g.Succs(b).Len()
    op := g.Op(t)
    // `Graph.Input` does not bound its index: a terminator with another operand count than its op's is malformed (G1).
    if !InterpArityOk(g, t) {
        return InterpFlow.Stop(o: InterpMalformed(t, "HELIOS_IR_INTERP_SENTINEL: a terminator with another operand count than its op's"))
    }
    var k := -1
    match op {
        .Jump {
            k = 0
        }
        .Branch {
            c := try self.Value(g, g.Input(t, 0)) else { return InterpFlow.Stop(o: InterpMalformed(t, "HELIOS_IR_INTERP_SENTINEL: a branch condition with no value")) }
            k = if c != 0 { 0 } else { 1 }
        }
        .Switch {
            key := try self.Value(g, g.Input(t, 0)) else { return InterpFlow.Stop(o: InterpMalformed(t, "HELIOS_IR_INTERP_SENTINEL: a switch key with no value")) }
            cases := g.ExtraRun(g.NodeAt(t).imm)
            k = cases.Len()
            for i, c in cases {
                if u64(c) == (key & 0xFFFF_FFFF) {
                    k = i
                    break
                }
            }
        }
        .Return {
            v := try self.Value(g, g.Input(t, 0)) else { return InterpFlow.Stop(o: InterpMalformed(t, "HELIOS_IR_INTERP_SENTINEL: a returned value with no value")) }
            o := Outcome(kind: OutcomeKind.Returned, value: v, check: helios_ir.CheckKind.Unreached, node: t, frames: InterpNoFrames, why: "")
            return InterpFlow.Stop(o: o)
        }
        .ReturnSentinel {
            o := Outcome(kind: OutcomeKind.Sentinel, value: g.NodeAt(t).imm, check: helios_ir.CheckKind.Unreached, node: t, frames: InterpNoFrames, why: "")
            return InterpFlow.Stop(o: o)
        }
        .Exit {
            return InterpFlow.Stop(o: try self.ExitAt(a, g, t, g.NodeAt(t).check))
        }
        _ {
            return InterpFlow.Stop(o: InterpMalformed(t, "HELIOS_IR_INTERP_SENTINEL: a terminator that is no terminator op"))
        }
    }
    if k < 0 || k >= nsucc {
        return InterpFlow.Stop(o: InterpMalformed(t, "HELIOS_IR_INTERP_SENTINEL: a successor the block does not have"))
    }
    edge := InterpEdgeInto(g, b, k)
    if edge < 0 {
        return InterpFlow.Stop(o: InterpMalformed(t, "HELIOS_IR_INTERP_SENTINEL: an edge its successor does not list"))
    }
    return InterpFlow.Goto(block: g.Succs(b)[k], edge: edge)
}

// The value word an exit writes for a frame-state value `v` of representation `r`: exit recipes box by
// representation (`SlotI32`, `SlotU32`, `SlotF64` canonicalizing NaN, `SlotBit`), so two graphs that hold one
// value in two representations exit alike. An `Index32`, `Word64`, `Addr` or `Vec` value stays raw.
InterpExitWord(r: helios_ir.Rep, v: u64): u64 {
    return match r {
        .Int32 { word.BoxInt32(InterpAsI32(v)) }
        .Uint32 { InterpBoxU32(InterpAsU32(v)) }
        .Float64 { word.Box(InterpAsF64(v)) }
        .Bit { word.BoxBool(v != 0) }
        _ { v }
    }
}

// The exit outcome of `n` with kind `kind`: its frame state's frames, innermost first, each value evaluated and
// boxed as the exit writes it, or a malformed outcome when a value has none or `n` has no frame state.
InterpMachine.ExitAt(mut self, a: &Arena, g: &helios_ir.Graph, n: helios_ir.NodeId, kind: helios_ir.CheckKind): layout.CompileError!Outcome from a {
    var frames := List[ExitFrame].New(a)
    var fs := g.NodeAt(n).frame_state
    if fs == helios_ir.NoFrameState {
        return InterpMalformed(n, "HELIOS_IR_INTERP_SENTINEL: an exit with no frame state")
    }
    for fs != helios_ir.NoFrameState {
        if int(fs) >= g.FrameStateCount() {
            return InterpMalformed(n, "HELIOS_IR_INTERP_SENTINEL: a frame state that is not interned")
        }
        st := g.FrameStateAt(fs)
        var values := a.Slice[u64](int(st.nvalues)) else { fail helios_ir.LimitError() }
        for k in 0..int(st.nvalues) {
            d := g.FrameStateValue(fs, k)
            values[k] = if d == helios_ir.NoNode {
                word.OptimizedOut
            } else {
                v := try self.Value(g, d) else { return InterpMalformed(n, "HELIOS_IR_INTERP_SENTINEL: a frame-state value with no value") }
                InterpExitWord(g.RepOf(d), v)
            }
        }
        frames.Push(ExitFrame(code: st.code, offset: st.offset, pending: st.pending, values: values[..])) else { fail helios_ir.LimitError() }
        fs = st.parent
    }
    return Outcome(kind: OutcomeKind.Exited, value: 0, check: kind, node: n, frames: frames.Done()[..], why: "")
}
