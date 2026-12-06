// Why: loop dominance and TDZ dataflow passes need a compact control-flow graph with bounded exception
// edges.
//
// What: Cfg view struct and control-flow graph builder over verified decoded instructions.
//
// How: splits basic blocks at jumps, switches, handler bounds, and terminators, linking forward edges,
// at most one Loop back-edge, and one innermost exception edge per block.

import lumen
import lumen.rows
import spectrum.ops
import spectrum.sem

// No block: the absent Loop or exception edge.
const NoBlock: u32 = 0xFFFF_FFFF

// The graph's buffers, reused across records.
view struct Cfg {
    leader_rank: List[u32]
    reach: List[u64]
    last_pc: List[u32]
    succ_start: List[u32]
    succs: List[u32]
    loop_target: List[u32]
    exc_target: List[u32]
    ev_start: List[u32]
    ev_last: List[u32]
}

// Empty buffers in `a`.
Cfg.New(a: &Arena): Cfg {
    return Cfg(
        leader_rank: List[u32].New(a),
        reach: List[u64].New(a),
        last_pc: List[u32].New(a),
        succ_start: List[u32].New(a),
        succs: List[u32].New(a),
        loop_target: List[u32].New(a),
        exc_target: List[u32].New(a),
        ev_start: List[u32].New(a),
        ev_last: List[u32].New(a),
    )
}

// The number of blocks of the last graph built.
Cfg.BlockCount(&self): int {
    return self.last_pc.Len()
}

// The forward successors of block `b`, Loop and exception edges apart.
Cfg.Successors(&self, b: int): []u32 from self {
    starts := self.succ_start.Items()
    return self.succs.Items()[int(starts[b])..int(starts[b + 1])]
}

// Whether block `b` is reachable from block 0. A Loop edge reaches only its target, which LV13
// makes dominate it, so the forward and exception edges decide reachability.
Cfg.Reachable(&self, b: int): bool {
    return HasBit(self.reach.Items(), b)
}

// Marks the blocks reachable from block 0 in one sweep in block order, which every forward and
// exception edge follows. O(blocks + edges).
Cfg.MarkReachable(mut self): OutOfMemory!void {
    n := self.BlockCount()
    try Refill(mut self.reach, WordsFor(n), 0)
    starts := self.succ_start.Items()
    succs := self.succs.Items()
    exc := self.exc_target.Items()
    reach := self.reach.ItemsMut()
    SetBit(reach, 0)
    for b in 0..n {
        if !HasBit(reach[..], b) {
            continue
        }
        for j in int(starts[b])..int(starts[b + 1]) {
            SetBit(reach, int(succs[j]))
        }
        if exc[b] != NoBlock {
            SetBit(reach, int(exc[b]))
        }
    }
}

// The block that starts at `pc`, a leader.
Verifier.BlockOf(&self, pc: int): u32 {
    return Trunc[u32](RankOf(self.leaders.Items(), self.cfg.leader_rank.Items(), pc))
}

// LV13's dominator rule and LV14, over the graph. A record with no Loop and no TDZ register
// has nothing to check here: LV13's direction rules ran on the targets, and LV14 then reduces to
// the structural pass's rule that LdHole writes only a TDZ register. Only a Loop needs the
// dominator tree; LV14 needs reachability, and the tree's loop depth for its bound.
Verifier.CheckFlow(mut self, rec: &lumen.CodeRecord): VerifyError!void {
    if !self.has_loop && self.tdz.count == 0 {
        return
    }
    try self.BuildCfg(rec)
    try self.cfg.MarkReachable()
    if self.has_loop {
        try self.dom.Compute(&self.cfg)
        try self.CheckLoops()
    }
    if self.tdz.count == 0 {
        return
    }
    var bound := 2
    if self.has_loop {
        bound += try self.dom.LoopDepth(&self.cfg)
    }
    try self.RunTdz(bound)
}

// LV13: each Loop's target dominates the Loop (a Loop in unreachable code is never run).
// With every other edge forward, removing the Loop edges leaves an acyclic graph.
Verifier.CheckLoops(mut self): Rejected!void {
    for b in 0..self.cfg.BlockCount() {
        h := self.cfg.loop_target.Items()[b]
        if h != NoBlock && self.cfg.Reachable(b) && !self.dom.Dominates(int(h), b) {
            at := self.cfg.last_pc.Items()[b]
            try self.Reject(Rule.BackEdges, at)
            return
        }
    }
}

// Resets the graph for `blocks` blocks.
Cfg.Reset(mut self, blocks: int): OutOfMemory!void {
    self.last_pc.Clear()
    self.succ_start.Clear()
    self.succs.Clear()
    self.ev_start.Clear()
    self.ev_last.Clear()
    try Refill(mut self.loop_target, blocks, NoBlock)
    try Refill(mut self.exc_target, blocks, NoBlock)
}

// Builds the graph, and the TDZ events of every block when the record has TDZ registers, in a
// second decode of the code. Each instruction decoded in ScanCode, so decoding cannot fail here.
Verifier.BuildCfg(mut self, rec: &lumen.CodeRecord): VerifyError!void {
    SetBit(self.leaders.ItemsMut(), 0)
    try BuildRank(self.leaders.Items(), mut self.cfg.leader_rank)
    try self.cfg.Reset(CountBits(self.leaders.Items()))
    self.flow.events.Clear()
    self.open.Clear()
    code := rec.code.Items()
    n := code.Len()
    table := &rows.OpRows
    var next_handler := 0
    var site := 0
    var b := -1
    var pc := 0
    for pc < n {
        if HasBit(self.leaders.Items(), pc) {
            b += 1
            try self.cfg.succ_start.Push(Trunc[u32](self.cfg.succs.Len()))
            try self.cfg.ev_start.Push(Trunc[u32](self.flow.events.Len()))
            next_handler = try self.EnterBlock(rec, b, pc, next_handler)
        }
        ins := lumen.DecodeInstruction(code, Trunc[u32](pc)) else {
            try self.Reject(Rule.Decoding, Trunc[u32](pc))
            return
        }
        row := &table[int(OpcodeAt(code, pc))]
        ev_first := self.flow.events.Len()
        if self.tdz.count > 0 {
            try self.EmitEvents(&ins, row, mut site)
        }
        next := pc + int(ins.len)
        if next >= n || HasBit(self.leaders.Items(), next) {
            try self.cfg.ev_last.Push(Trunc[u32](ev_first))
            try self.cfg.last_pc.Push(ins.pc)
            try self.AddEdges(rec, b, &ins, row, next)
        }
        pc = next
    }
    try self.cfg.succ_start.Push(Trunc[u32](self.cfg.succs.Len()))
    try self.cfg.ev_start.Push(Trunc[u32](self.flow.events.Len()))
}

// Starts block `b` at `pc`: updates the open exception entries (sorted by CheckHandlers) and
// gives the block its exception edge to the innermost one. Returns the next entry to open.
Verifier.EnterBlock(mut self, rec: &lumen.CodeRecord, b: int, pc: int, next_handler: int): OutOfMemory!int {
    p := Trunc[u32](pc)
    for self.open.Len() > 0 && self.open.Items()[self.open.Len() - 1].end <= p {
        _ = self.open.Pop()
    }
    var k := next_handler
    order := self.handler_order.Items()
    for k < order.Len() && order[k].start <= p {
        try self.open.Push(order[k])
        k += 1
    }
    if self.open.Len() > 0 {
        inner := self.open.Items()[self.open.Len() - 1]
        h := rec.handlers.Items()[int(inner.idx)].handler_pc
        self.cfg.exc_target.ItemsMut()[b] = self.BlockOf(int(h))
    }
    return k
}

// Adds the edges that leave block `b`, whose last instruction is `ins`: the fall-through, each
// Jump operand's target (a Loop's apart), and every switch-table target.
Verifier.AddEdges(mut self, rec: &lumen.CodeRecord, b: int, ins: &lumen.DecodedInstr, row: &sem.OperandRow, next: int): OutOfMemory!void {
    if ops.OpFallsThrough(ins.op) && next < rec.code.Len() {
        try self.cfg.succs.Push(self.BlockOf(next))
    }
    for i in 0..int(ins.operand_count) {
        match row.operands[i] {
            sem.OperandKind.Jump {
                to := self.BlockOf(int(i64(ins.pc) + ins.operands[i].val))
                if row.is_backward_jump {
                    self.cfg.loop_target.ItemsMut()[b] = to
                } else {
                    try self.cfg.succs.Push(to)
                }
            }
            sem.OperandKind.Const {
                if IsSwitch(ins.op) {
                    try self.AddSwitchEdges(rec, Trunc[u32](ins.operands[i].val))
                }
            }
            _ {}
        }
    }
}

// Adds an edge to every target of the switch table at pool index `idx`, which LV5 checked.
Verifier.AddSwitchEdges(mut self, rec: &lumen.CodeRecord, idx: u32): OutOfMemory!void {
    e := rec.consts.Get(idx) else { return }
    blob := rec.consts.BlobSlice(e)
    for i in 0..(int(e.u32_b) + 1) {
        try self.cfg.succs.Push(self.BlockOf(int(SwitchTarget(blob, e, i))))
    }
}
