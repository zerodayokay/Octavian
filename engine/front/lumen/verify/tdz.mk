// Why: uninitialized let/const/class registers holding the internal hole value must never escape to
// unchecked instructions or captures.
//
// What: TdzMap and Verifier TDZ dataflow pass (LV14).
//
// How: maps TDZ registers densely into bitsets and runs a monotonic forward dataflow over basic blocks
// and exception edges, rejecting reads or by-value captures that may see the hole.

import lumen
import spectrum.ops
import spectrum.sem

// The TDZ set of a record: bit i is register 1 + A + i (unified numbering, 2.2), as the
// generator's CodeBuilder.MarkTdzReg takes it, with per-word ranks for dense numbering.
view struct TdzMap {
    words: List[u64]
    rank: List[u32]
    base: int
    regs: int
    count: int
}

// An empty map in `a`.
TdzMap.New(a: &Arena): TdzMap {
    return TdzMap(words: List[u64].New(a), rank: List[u32].New(a), base: 0, regs: 0, count: 0)
}

// Loads the TDZ bitmap of `rec`, which LV1 sized to R bits.
TdzMap.Build(mut self, rec: &lumen.CodeRecord): OutOfMemory!void {
    self.base = 1 + int(rec.param_count)
    self.regs = int(rec.reg_count)
    try Refill(mut self.words, WordsFor(self.regs), 0)
    w := self.words.ItemsMut()
    tdz := rec.tdz_bitmap.Items()
    for i in 0..tdz.Len() {
        w[i >> 3] = w[i >> 3] | (u64(tdz[i]) << ((i & 7) * 8))
    }
    try BuildRank(self.words.Items(), mut self.rank)
    self.count = CountBits(self.words.Items())
}

// The dense index of register `reg`, or none when it is not in the TDZ set.
TdzMap.Dense(&self, reg: i64): ?int {
    local := reg - i64(self.base)
    if local < 0 || local >= i64(self.regs) {
        return none
    }
    i := int(local)
    if !HasBit(self.words.Items(), i) {
        return none
    }
    return some(RankOf(self.words.Items(), self.rank.Items(), i))
}

// The number of TDZ registers below register `reg`, clamped to the set.
TdzMap.RankBelow(&self, reg: i64): int {
    local := reg - i64(self.base)
    if local <= 0 {
        return 0
    }
    if local >= i64(self.regs) {
        return self.count
    }
    return RankOf(self.words.Items(), self.rank.Items(), int(local))
}

// What an instruction does to the TDZ state, in order: reads are checked before the writes of
// the same instruction take effect.
enum EventKind {
    // Dense registers [a, b) must not hold the hole (pc names the reader).
    Read
    // Register a may hold the hole (LdHole).
    Set
    // Register a does not hold the hole (any other write; CheckTdz's fall-through).
    Clear
    // Register a holds what register b holds (a move between TDZ registers).
    Copy
}

// One TDZ event of one instruction.
struct Event {
    kind: EventKind
    a: u32
    b: u32
    pc: u32
}

// The dataflow's buffers, reused across records.
view struct TdzFlow {
    events: List[Event]
    in_sets: List[u64]
    cur: List[u64]
    exc: List[u64]
    // The rounds the last record's dataflow took and the bound it was held to (its loop depth
    // plus two); both 0 when that record skipped LV14.
    rounds: int
    bound: int
}

// Empty buffers in `a`.
TdzFlow.New(a: &Arena): TdzFlow {
    return TdzFlow(
        events: List[Event].New(a),
        in_sets: List[u64].New(a),
        cur: List[u64].New(a),
        exc: List[u64].New(a),
        rounds: 0,
        bound: 0,
    )
}

// Whether `op` may read the hole (moves are handled apart).
ReadsHole(op: ops.Op): bool {
    return op == ops.Op.CheckTdz || op == ops.Op.StCellChecked || op == ops.Op.NewCell
}

// Appends a Read of the TDZ registers among unified registers [lo, hi), if any.
Verifier.ReadRun(mut self, lo: i64, hi: i64, pc: u32): OutOfMemory!void {
    a := self.tdz.RankBelow(lo)
    b := self.tdz.RankBelow(hi)
    if a < b {
        try self.flow.events.Push(Event(kind: EventKind.Read, a: Trunc[u32](a), b: Trunc[u32](b), pc: pc))
    }
}

// Appends a one-register event for `reg` if it is a TDZ register.
Verifier.MarkReg(mut self, kind: EventKind, reg: i64, pc: u32): OutOfMemory!void {
    if d := self.tdz.Dense(reg) {
        try self.flow.events.Push(Event(kind: kind, a: Trunc[u32](d), b: 0, pc: pc))
    }
}

// Appends the TDZ events of one instruction: its reads, the parent registers its closure site
// captures by value (`site` is the cursor into `sites`), then its writes. An iteration opcode's
// `rec` operand stands for its three-register run, which it reads whole or, for GetIterator and
// GetAsyncIterator, writes whole.
Verifier.EmitEvents(mut self, ins: &lumen.DecodedInstr, row: &sem.OperandRow, site: mut int): OutOfMemory!void {
    pc := ins.pc
    if ins.op == ops.Op.Mov {
        try self.EmitMove(ins.operands[0].val, ins.operands[1].val, pc)
        return
    }
    rec_at := RecOperand(ins.op) else { -1 }
    hole_ok := ReadsHole(ins.op)
    for i in 0..int(ins.operand_count) {
        opr := ins.operands[i]
        match row.operands[i] {
            sem.OperandKind.Reg {
                if i != rec_at && row.write_mask & (u8(1) << i) == 0 && !hole_ok {
                    try self.ReadRun(opr.val, opr.val + 1, pc)
                }
            }
            sem.OperandKind.RegRun {
                try self.ReadRun(opr.val, opr.val + i64(opr.count), pc)
            }
            _ {}
        }
    }
    if rec_at >= 0 && !WritesRec(ins.op) {
        start := ins.operands[rec_at].val
        try self.ReadRun(start, start + 3, pc)
    }
    try self.EmitSiteReads(pc, site)
    try self.EmitWrites(ins, row, rec_at)
}

// A move: between TDZ registers it copies the state; from a TDZ register to any other it is a
// read that must not see the hole (the write would put a hole outside the set).
Verifier.EmitMove(mut self, d: i64, s: i64, pc: u32): OutOfMemory!void {
    src := self.tdz.Dense(s) else {
        try self.MarkReg(EventKind.Clear, d, pc)
        return
    }
    dst := self.tdz.Dense(d) else {
        try self.ReadRun(s, s + 1, pc)
        return
    }
    try self.flow.events.Push(Event(kind: EventKind.Copy, a: Trunc[u32](dst), b: Trunc[u32](src), pc: pc))
}

// CreateClosure (and CreateClass's constructor) reads every parent register a value capture of
// the callee names, so a hole captured by value is an error.
Verifier.EmitSiteReads(mut self, pc: u32, site: mut int): OutOfMemory!void {
    for *site < self.sites.Len() && self.sites.Items()[*site].pc == pc {
        k := *site
        lo := if k == 0 { 0 } else { int(self.site_read_end.Items()[k - 1]) }
        hi := int(self.site_read_end.Items()[k])
        for j in lo..hi {
            d := self.site_reads.Items()[j]
            try self.flow.events.Push(Event(kind: EventKind.Read, a: d, b: d + 1, pc: pc))
        }
        *site = k + 1
    }
}

// The writes of one instruction: LdHole sets its register; every other write clears it, and
// CheckTdz clears its operand on the fall-through path. `rec_at` is the operand index of an
// iteration opcode's `rec` run, or -1.
Verifier.EmitWrites(mut self, ins: &lumen.DecodedInstr, row: &sem.OperandRow, rec_at: int): OutOfMemory!void {
    pc := ins.pc
    if ins.op == ops.Op.CheckTdz {
        try self.MarkReg(EventKind.Clear, ins.operands[0].val, pc)
        return
    }
    kind := if ins.op == ops.Op.LdHole { EventKind.Set } else { EventKind.Clear }
    for i in 0..int(ins.operand_count) {
        if i != rec_at && row.operands[i] == sem.OperandKind.Reg && row.write_mask & (u8(1) << i) != 0 {
            try self.MarkReg(kind, ins.operands[i].val, pc)
        }
    }
    if WritesRec(ins.op) {
        start := ins.operands[rec_at].val
        for r in start..(start + 3) {
            try self.MarkReg(EventKind.Clear, r, pc)
        }
    }
}

// Applies event `e` to `cur`; a Read that may see the hole returns false.
ApplyEvent(cur: mut []u64, e: &Event): bool {
    match e.kind {
        EventKind.Read {
            return !AnyInRange(cur[..], int(e.a), int(e.b))
        }
        EventKind.Set {
            SetBit(mut cur[..], int(e.a))
        }
        EventKind.Clear {
            ClearBit(mut cur[..], int(e.a))
        }
        EventKind.Copy {
            if HasBit(cur[..], int(e.b)) {
                SetBit(mut cur[..], int(e.a))
            } else {
                ClearBit(mut cur[..], int(e.a))
            }
        }
    }
    return true
}

// Runs LV14's dataflow over the reachable blocks in block order, a topological order of every
// edge but the Loop edges. One round carries each state across every forward and exception edge,
// so only a Loop edge that grows its header's state calls for another round: the round that would
// only confirm the fixpoint is never run, and a record without a Loop takes one round. States only
// grow, so a read that may see the hole in some round still may at the fixpoint, and the record is
// rejected at once. LV14 also fails when `bound` rounds do not reach the fixpoint.
// The bound (loop depth + 2) holds while each register's state is set or cleared on its
// own; a move between TDZ registers copies one state into another, and a chain of such moves
// written against pc order inside one loop can need a round per move.
Verifier.RunTdz(mut self, bound: int): VerifyError!void {
    words := WordsFor(self.tdz.count)
    blocks := self.cfg.BlockCount()
    try Refill(mut self.flow.in_sets, blocks * words, 0)
    try Refill(mut self.flow.cur, words, 0)
    try Refill(mut self.flow.exc, words, 0)
    self.flow.bound = bound
    self.flow.rounds = 0
    for {
        self.flow.rounds += 1
        if self.flow.rounds > bound {
            try self.Reject(Rule.Tdz, 0)
            return
        }
        var looped := false
        for b in 0..blocks {
            if !self.cfg.Reachable(b) {
                continue
            }
            bad := self.FlowBlock(b, words)
            if bad >= 0 {
                try self.Reject(Rule.Tdz, Trunc[u32](bad))
                return
            }
            looped = self.PushOut(b, words) || looped
        }
        if !looped {
            return
        }
    }
}

// Runs block `b`'s events from its in-state into `cur`, gathering into `exc` the union of the
// states before each of its instructions, which its exception edge carries (CheckTdz clears
// only on its fall-through). Returns the pc of the first read that may see the hole, or -1.
Verifier.FlowBlock(mut self, b: int, words: int): i64 {
    cur := self.flow.cur.ItemsMut()
    exc := self.flow.exc.ItemsMut()
    ins := self.flow.in_sets.Items()
    for k in 0..words {
        cur[k] = ins[b * words + k]
        exc[k] = cur[k]
    }
    // A block outside every try range has no exception edge, so it gathers nothing.
    last := if self.cfg.exc_target.Items()[b] == NoBlock { 0 } else { int(self.cfg.ev_last.Items()[b]) }
    evs := self.flow.events.Items()
    for e in int(self.cfg.ev_start.Items()[b])..int(self.cfg.ev_start.Items()[b + 1]) {
        ev := &evs[e]
        if !ApplyEvent(mut cur[..], ev) {
            return i64(ev.pc)
        }
        if e < last && ev.kind != EventKind.Read && HasBit(cur[..], int(ev.a)) {
            SetBit(mut exc[..], int(ev.a))
        }
    }
    return -1
}

// ORs `cur` into the in-state of each successor of `b` and `exc` into its handler's. Returns
// whether the Loop edge grew its header's in-state, the one merge that no later block of the
// round consumes.
Verifier.PushOut(mut self, b: int, words: int): bool {
    starts := self.cfg.succ_start.Items()
    for j in int(starts[b])..int(starts[b + 1]) {
        _ = self.MergeInto(int(self.cfg.succs.Items()[j]), words, false)
    }
    h := self.cfg.exc_target.Items()[b]
    if h != NoBlock {
        _ = self.MergeInto(int(h), words, true)
    }
    lp := self.cfg.loop_target.Items()[b]
    return lp != NoBlock && self.MergeInto(int(lp), words, false)
}

// ORs `cur` (or `exc`) into block `s`'s in-state.
Verifier.MergeInto(mut self, s: int, words: int, from_exc: bool): bool {
    src := if from_exc { self.flow.exc.Items() } else { self.flow.cur.Items() }
    all := self.flow.in_sets.ItemsMut()
    return OrInto(mut all[s * words..(s + 1) * words], src)
}
