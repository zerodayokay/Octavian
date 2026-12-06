// Why: Implements the stepped prepass methods on `BuildCfg` for leader discovery, block construction, liveness iteration, RPO ordering, and live-table generation.
// What: `BuildCfg.IsHandler` and internal `BuildCfg` prepass methods (`BeginLeaders`, `LeaderStep`, `BlockStep`, `LiveStep`, `Order`, `RowStep`).
// How: Executes each prepass unit deterministically under the compile budget using explicit stacks for DFS reverse post-order, treating `Loop` slots as non-execution-evidence and propagating handler liveness across throwing instructions.

import helios_ir
import layout
import oct_base.bits
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import std.math

// Resets `l` to `n` copies of `v`.
BldFill[T: Plain](l: mut List[T], n: int, v: T into l): layout.CompileError!void {
    l.Clear()
    l.Resize(n, v) else { fail BldOom() }
}

// True when the instruction ends its block: a terminator, a jump, or a switch (derived from `ops.OpSpecs`).
BldEndsBlock(ins: &lumen.DecodedInstr): bool {
    return ops.OpEndsBlock(ins.op)
}

// True when control may go on to the instruction after `ins` (derived from `ops.OpSpecs`; includes `SwitchCompletion`).
BldFalls(ins: &lumen.DecodedInstr): bool {
    return ops.OpFallsThrough(ins.op)
}

// Marks `pc` a leader, failing past the code (pc == the code's length is the end, not a leader).
BuildCfg.MarkLeader(mut self, pc: i64): layout.CompileError!void {
    if pc < 0 || pc > i64(self.code_len) {
        fail BldBad()
    }
    if pc < i64(self.code_len) {
        BldSet(self.leaders.ItemsMut(), int(pc))
    }
}

/// Readies the leader bitset: pc 0, and every exception range's bounds and handler.
BuildCfg.BeginLeaders(mut self, rec: &lumen.CodeRecord): layout.CompileError!void {
    if self.code_len == 0 {
        fail BldBad()
    }
    try BldFill(mut self.leaders, (self.code_len + 64) / 64, 0)
    try self.MarkLeader(0)
    for h in rec.handlers.Items() {
        try self.MarkLeader(i64(h.start_pc))
        try self.MarkLeader(i64(h.end_pc))
        try self.MarkLeader(i64(h.handler_pc))
    }
}

// Decodes raw `SwitchInt` table metadata from `rec.consts` without arena allocation (G1-safe).
BldSwitchIntBlob(rec: &lumen.CodeRecord, ins: &lumen.DecodedInstr): ?(default_pc: u32, count: int, blob: []u8) from rec {
    if ins.op != ops.Op.SwitchInt || ins.operand_count != 2 || ins.operands[1].val < 0 {
        return none
    }
    ent := rec.consts.Get(Trunc[u32](ins.operands[1].val)) else { return none }
    if ent.tag != lumen.ConstTag.SwitchTable {
        return none
    }
    bs := rec.consts.BlobSlice(ent)
    count := Cast[int](ent.u32_b)
    if count < 0 || bs.Len() != count * 9 {
        return none
    }
    return some((default_pc: ent.u32_a, count: count, blob: bs))
}

/// Marks the leaders instruction `pc` makes (its jump targets, switch targets, and the next instruction after a jump
/// or a terminator), and records its offset. Returns the next instruction's offset.
BuildCfg.LeaderStep(mut self, rec: &lumen.CodeRecord, pc: u32): layout.CompileError!u32 {
    ins := lumen.DecodeInstruction(rec.code.Items(), pc) else { fail BldBad() }
    self.pcs.Push(pc) else { fail BldOom() }
    row := BldRow(&ins)
    for i in 0..int(ins.operand_count) {
        if row.operands[i] == sem.OperandKind.Jump {
            try self.MarkLeader(i64(pc) + ins.operands[i].val)
        }
    }
    if ins.op == ops.Op.SwitchInt {
        sw := BldSwitchIntBlob(rec, &ins) else { fail BldBad() }
        try self.MarkLeader(i64(sw.default_pc))
        for i in 0..sw.count {
            base := i * 9
            if sw.blob[base] != 0 {
                fail BldBad()
            }
            tgt := bits.ReadU32LE(sw.blob, base + 5) else { fail BldBad() }
            try self.MarkLeader(i64(tgt))
        }
    }
    next := pc + ins.len
    if BldEndsBlock(&ins) {
        try self.MarkLeader(i64(next))
    }
    return next
}

/// Builds the leader rank (BlockOf's) and readies the block lists for `nblocks` blocks.
BuildCfg.FinishLeaders(mut self): layout.CompileError!void {
    self.rank.Clear()
    var total: u32 = 0
    for w in self.leaders.Items() {
        self.rank.Push(total) else { fail BldOom() }
        total += Trunc[u32](math.OnesCount64(w))
    }
    nb := int(total)
    try BldFill(mut self.uses, nb * self.words, 0)
    try BldFill(mut self.kill, nb * self.words, 0)
    try BldFill(mut self.hkill, nb * self.words, 0)
    try BldFill(mut self.live_in, nb * self.words, 0)
    try BldFill(mut self.live_out, nb * self.words, 0)
    self.blocks.Clear()
}

/// Adds instruction index `k` (at its offset) to the blocks: a leader starts a block; its reads and writes join the
/// block's gen and kill sets; its site's ledger word is recorded from `input`; the block's last instruction gives
/// the block its edges.
BuildCfg.BlockStep(mut self, input: &CompileInput, code: u32, k: int): layout.CompileError!void {
    rec := input.rec
    pc := self.pcs[k]
    if BldHas(self.leaders.Items(), int(pc)) {
        b := BldBc(first: Trunc[u32](k), count: 0, succ_at: 0, nsucc: 0, loop_to: BuildNoBc, handler: BuildNoBc, header: false, is_handler: false, throws: false, nsites: 0, ran: false, held_unreached: false, first_site: BuildNoBc)
        self.blocks.Push(b) else { fail BldOom() }
    }
    bi := self.blocks.Len() - 1
    if bi < 0 {
        fail BldBad()
    }
    ins := lumen.DecodeInstruction(rec.code.Items(), pc) else { fail BldBad() }
    self.blocks[bi].count += 1
    u := try BldUseDef(&ins, self.nregs)
    if u.throws && !self.blocks[bi].throws {
        // The block's first throwing instruction: what was written before it hides the handler's registers.
        self.blocks[bi].throws = true
        at := bi * self.words
        for j in at..at + self.words {
            self.hkill[j] = self.kill[j]
        }
    }
    self.AddUseDef(bi, &u)
    try self.AddSite(input, code, bi, &ins)
    next := pc + ins.len
    if int(next) >= self.code_len || BldHas(self.leaders.Items(), int(next)) {
        try self.AddEdges(rec, bi, &ins, next)
    }
}

// Joins one instruction's reads (those not yet killed) to block `bi`'s gen set and its writes to its kill set.
BuildCfg.AddUseDef(mut self, bi: int, u: &BldUse) {
    at := bi * self.words
    for j in 0..u.n {
        for r in int(u.lo[j])..int(u.hi[j]) {
            w := at + (r >> 6)
            bit := u64(1) << Trunc[u64](r & 63)
            if self.kill[w] & bit == 0 {
                self.uses[w] = self.uses[w] | bit
            }
        }
    }
    for j in 0..u.wn {
        for r in int(u.wlo[j])..int(u.whi[j]) {
            w := at + (r >> 6)
            self.kill[w] = self.kill[w] | (u64(1) << Trunc[u64](r & 63))
        }
    }
}

// Records the ledger word of the instruction's site, if it has one, and the site in block `bi`'s summary.
BuildCfg.AddSite(mut self, input: &CompileInput, code: u32, bi: int, ins: &lumen.DecodedInstr): layout.CompileError!void {
    row := BldRow(ins)
    for i in 0..int(ins.operand_count) {
        if row.operands[i] != sem.OperandKind.Slot {
            continue
        }
        slot := int(ins.operands[i].val)
        if slot < 0 || slot >= input.rec.slots.Len() || input.rec.slots[slot] != row.slot_kind {
            fail BldBad()
        }
        prof := input.Profile(Trunc[u32](slot))
        self.ledger.Push(BuildSiteLedger(code: code, offset: ins.pc, bits: prof.ledger)) else { fail BldOom() }
        if row.slot_kind == sem.SlotKind.Loop {
            // A `Loop` slot is written only when its OSR state changes, so it never shows that its block
            // ran: no evidence for cold-block detection, and never the site an `Unreached` exit records.
            return
        }
        self.blocks[bi].nsites += 1
        self.blocks[bi].ran = self.blocks[bi].ran || prof.Ran()
        self.blocks[bi].held_unreached = self.blocks[bi].held_unreached || (prof.ledger & BuildLedgerBit(helios_ir.CheckKind.Unreached)) != 0
        if self.blocks[bi].first_site == BuildNoBc {
            self.blocks[bi].first_site = ins.pc
        }
        return
    }
}

// The edges of block `bi`, whose last instruction is `ins` (the next one at `next`): the fall-through, each Jump
// operand's target (a `Loop`'s as the block's loop edge), or `SwitchInt`'s case + default targets.
BuildCfg.AddEdges(mut self, rec: &lumen.CodeRecord, bi: int, ins: &lumen.DecodedInstr, next: u32): layout.CompileError!void {
    row := BldRow(ins)
    if ops.OpIsSwitch(ins.op) {
        if ins.op != ops.Op.SwitchInt {
            // OCT: `SwitchStr` and `SwitchCompletion` remain unsupported until string-switch lowering lands.
            fail BldUnsupported()
        }
        sw := BldSwitchIntBlob(rec, ins) else { fail BldBad() }
        self.blocks[bi].succ_at = Trunc[u32](self.succs.Len())
        for i in 0..sw.count {
            tgt := bits.ReadU32LE(sw.blob, i * 9 + 5) else { fail BldBad() }
            to := self.BlockOf(tgt)
            if to == BuildNoBc {
                fail BldBad()
            }
            self.succs.Push(to) else { fail BldOom() }
        }
        def_to := self.BlockOf(sw.default_pc)
        if def_to == BuildNoBc {
            fail BldBad()
        }
        self.succs.Push(def_to) else { fail BldOom() }
        self.blocks[bi].nsucc = Trunc[u32](self.succs.Len()) - self.blocks[bi].succ_at
        return
    }
    self.blocks[bi].succ_at = Trunc[u32](self.succs.Len())
    if BldFalls(ins) && int(next) < self.code_len {
        self.succs.Push(self.BlockOf(next)) else { fail BldOom() }
    }
    for i in 0..int(ins.operand_count) {
        if row.operands[i] != sem.OperandKind.Jump {
            continue
        }
        to := self.BlockOf(Trunc[u32](i64(ins.pc) + ins.operands[i].val))
        if to == BuildNoBc {
            fail BldBad()
        }
        if row.is_backward_jump {
            self.blocks[bi].loop_to = to
            continue
        }
        self.succs.Push(to) else { fail BldOom() }
    }
    self.blocks[bi].nsucc = Trunc[u32](self.succs.Len()) - self.blocks[bi].succ_at
}

/// After the last block: marks the loop headers, and gives each block its innermost handler (first match
/// over the innermost-first table; the leaders put every range bound at a block start, so a block is wholly inside
/// or outside each range). O(blocks x handlers).
BuildCfg.FinishBlocks(mut self, rec: &lumen.CodeRecord): layout.CompileError!void {
    // A leader that starts no instruction (a jump into one, which the bytecode verifier rejects) leaves fewer blocks
    // than leaders, and every block index would be off.
    if self.blocks.Len() * self.words != self.live_in.Len() {
        fail BldBad()
    }
    // The live table: a row before each instruction and one live-out row per block.
    try BldFill(mut self.table, (self.pcs.Len() + self.blocks.Len()) * self.words, 0)
    for bi in 0..self.blocks.Len() {
        if self.blocks[bi].loop_to != BuildNoBc {
            self.blocks[int(self.blocks[bi].loop_to)].header = true
        }
        pc := self.pcs[int(self.blocks[bi].first)]
        for h in rec.handlers.Items() {
            if h.start_pc <= pc && pc < h.end_pc {
                hb := self.BlockOf(h.handler_pc)
                if hb == BuildNoBc {
                    fail BldBad()
                }
                self.blocks[bi].handler = hb
                self.blocks[int(hb)].is_handler = true
                break
            }
        }
    }
}

/// One block of a liveness sweep: live-out is the union of its successors' and its loop target's;
/// live-in is gen, plus live-out less kill, plus, when the block can throw, its handler's live-in less what it
/// writes before its first throwing instruction (build_cfg.mk), with `this` in both. Returns true when live-in
/// grew. O(words x successors).
BuildCfg.LiveStep(mut self, bi: int): bool {
    w := self.words
    at := bi * w
    blk := self.blocks[bi]
    for j in 0..w {
        var out: u64 = 0
        for s in self.succs.Items()[int(blk.succ_at)..int(blk.succ_at + blk.nsucc)] {
            out = out | self.live_in[int(s) * w + j]
        }
        if blk.loop_to != BuildNoBc {
            out = out | self.live_in[int(blk.loop_to) * w + j]
        }
        // `this` is live everywhere (build_cfg.mk).
        self.live_out[at + j] = if j == 0 { out | 1 } else { out }
    }
    var grew := false
    for j in 0..w {
        var x := self.uses[at + j] | (self.live_out[at + j] & ~self.kill[at + j])
        if blk.throws && blk.handler != BuildNoBc {
            x = x | (self.live_in[int(blk.handler) * w + j] & ~self.hkill[at + j])
        }
        if j == 0 {
            x = x | 1
        }
        if x != self.live_in[at + j] {
            self.live_in[at + j] = x
            grew = true
        }
    }
    return grew
}

/// The reverse post-order of the blocks reachable from block `start`, over forward, loop and exception edges, by an
/// explicit-stack depth-first search. O(blocks + edges).
BuildCfg.Order(mut self, a: &Arena, start: u32): layout.CompileError!void {
    nb := self.blocks.Len()
    if int(start) >= nb {
        fail BldBad()
    }
    var seen := a.Slice[bool](nb) else { fail BldOom() }
    var next_edge := a.Slice[u32](nb) else { fail BldOom() }
    var post := List[u32].New(a)
    var stack := List[u32].New(a)
    stack.Push(start) else { fail BldOom() }
    seen[int(start)] = true
    for stack.Len() > 0 {
        b := stack[stack.Len() - 1]
        s := self.EdgeAt(b, int(next_edge[int(b)]))
        if s == BuildNoBc {
            _ = stack.Pop()
            post.Push(b) else { fail BldOom() }
            continue
        }
        next_edge[int(b)] += 1
        if s != BldNoEdge && !seen[int(s)] {
            seen[int(s)] = true
            stack.Push(s) else { fail BldOom() }
        }
    }
    self.rpo.Clear()
    var i := post.Len() - 1
    for i >= 0 {
        self.rpo.Push(post[i]) else { fail BldOom() }
        i -= 1
    }
}

// An absent loop or exception edge in EdgeAt's order.
const BldNoEdge: u32 = 0xFFFF_FFFE

// Edge `e` of block `b` in the search's order: its forward successors, then its loop edge, then its exception
// edge; `BldNoEdge` for an absent loop or exception edge, `BuildNoBc` past the last.
BuildCfg.EdgeAt(&self, b: u32, e: int): u32 {
    blk := &self.blocks[int(b)]
    n := int(blk.nsucc)
    if e < n {
        return self.succs[int(blk.succ_at) + e]
    }
    if e == n {
        return if blk.loop_to == BuildNoBc { BldNoEdge } else { blk.loop_to }
    }
    if e == n + 1 {
        return if blk.handler == BuildNoBc { BldNoEdge } else { blk.handler }
    }
    return BuildNoBc
}

/// True when block `b` is an exception handler's entry.
export BuildCfg.IsHandler(&self, b: u32): bool {
    return self.blocks[int(b)].is_handler
}

/// Begins block `b`'s rows of the live table with its live-out row, and returns its instruction count (at least 1).
BuildCfg.RowsBegin(mut self, b: u32): int {
    w := self.words
    n := int(self.blocks[int(b)].count)
    at := (int(self.blocks[int(b)].first) + int(b) + n) * w
    for j in 0..w {
        self.table[at + j] = self.live_out[int(b) * w + j]
    }
    return n
}

/// Row `k` of block `b` in the live table (per-bytecode liveness sets) from row `k + 1`: the
/// instruction's writes leave, its reads enter, and, when it can throw, its handler's live-in (build_cfg.mk).
/// O(operands + words).
BuildCfg.RowStep(mut self, rec: &lumen.CodeRecord, b: u32, k: int): layout.CompileError!void {
    w := self.words
    first := int(self.blocks[int(b)].first)
    hl := self.blocks[int(b)].handler
    at := (first + int(b) + k) * w
    ins := lumen.DecodeInstruction(rec.code.Items(), self.pcs[first + k]) else { fail BldBad() }
    u := try BldUseDef(&ins, self.nregs)
    for j in 0..w {
        self.table[at + j] = self.table[at + w + j]
    }
    BldStepBack(&u, mut self.table.ItemsMut()[at..at + w])
    if u.throws && hl != BuildNoBc {
        for j in 0..w {
            self.table[at + j] = self.table[at + j] | self.live_in[int(hl) * w + j]
        }
    }
}
