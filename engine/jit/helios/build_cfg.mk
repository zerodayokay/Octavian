// Why: Derives basic blocks, control/exception edges, execution-site ledgers, and backward register liveness over a Lumen `CodeRecord`.
// What: `BuildNoBc` and `BuildCfg` (`New`, `RegCount`, `Words`, `BlockCount`, `Ledger`, `Rpo`, `BlockOf`, `StartPc`, `LiveIn`, `LiveOut`, `Handler`, `IsHeader`, `Succs`, `LoopTarget`, `Pcs`, `NextPc`, `NeverRan`, `HeldUnreached`, `LiveBefore`).
// How: Splits blocks at jump targets, exception boundaries, and terminators, maps each block to its innermost exception handler, keeps `this` (register 0) live everywhere, propagates handler live-ins only across throwing instructions, and builds a per-instruction live table.

import layout
import oct_front.lumen
import oct_front.lumen.rows
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import std.math

/// No bytecode block, or no pc.
export const BuildNoBc: u32 = 0xFFFF_FFFF

// One bytecode block of the prepass.
struct BldBc {
    // The index of the block's first instruction in `BuildCfg.pcs`.
    first: u32
    // The instruction count.
    count: u32
    // The first forward successor's index in `BuildCfg.succs`, and the count.
    succ_at: u32
    nsucc: u32
    // The target of the block's `Loop`, or `BuildNoBc`.
    loop_to: u32
    // The innermost handler block covering the block, or `BuildNoBc`.
    handler: u32
    // True when a `Loop` targets the block.
    header: bool
    // True when the block is an exception handler's entry.
    is_handler: bool
    // True when an instruction of the block can throw.
    throws: bool
    // The block's sites that show whether it ran: how many, whether one ran, whether one's ledger holds
    // `Unreached`, and the first's pc.
    nsites: u32
    ran: bool
    held_unreached: bool
    first_site: u32
}

// The register ranges one instruction reads and writes: at most one per operand (five), and the whole frame for an
// op that reads its own cells; and whether it can throw.
struct BldUse {
    lo: [6]u32
    hi: [6]u32
    n: int
    wlo: [5]u32
    whi: [5]u32
    wn: int
    throws: bool
}

/// The prepass's result for one code record: blocks in pc order, their edges, the sites' ledger words, the registers
/// live into and out of each block, and the live set before each instruction.
export view struct BuildCfg {
    nregs: int
    words: int
    code_len: int
    pcs: List[u32]
    leaders: List[u64]
    rank: List[u32]
    blocks: List[BldBc]
    succs: List[u32]
    uses: List[u64]
    kill: List[u64]
    hkill: List[u64]
    live_in: List[u64]
    live_out: List[u64]
    // The live table: block b's rows from `(first + b) * words`, row k before its instruction k and row `count`
    // its live-out.
    table: List[u64]
    ledger: List[BuildSiteLedger]
    rpo: List[u32]
}

// The error malformed bytecode, or a builder or hook misusing the builder, becomes.
BldBad(): layout.CompileError {
    return layout.CompileError.Internal()
}

// Whether bit `i` of `w` is set.
BldHas(w: []u64, i: int): bool {
    return (w[i >> 6] >> Trunc[u64](i & 63)) & 1 != 0
}

// Sets bit `i` of `w`.
BldSet(w: mut []u64, i: int) {
    w[i >> 6] = w[i >> 6] | (u64(1) << Trunc[u64](i & 63))
}

// Clears bit `i` of `w`.
BldClear(w: mut []u64, i: int) {
    w[i >> 6] = w[i >> 6] & ~(u64(1) << Trunc[u64](i & 63))
}

// The operand index of an iteration opcode's three-register record operand, or -1 (the verifier's rule,
// lumen/verify/structural.mk RecOperand).
BldRecOperand(op: ops.Op): int {
    return match op {
        ops.Op.GetIterator | ops.Op.GetAsyncIterator | ops.Op.IterClose | ops.Op.IterCloseQuiet { 0 }
        ops.Op.IterNext { 1 }
        _ { -1 }
    }
}

// The row of decoded instruction `ins`, borrowed from the generated table (a row is some 80 bytes, read several
// times per instruction).
BldRow(ins: &lumen.DecodedInstr): &sem.OperandRow {
    table := &rows.OpRows
    return &table[int(ops.OpCode(ins.op))]
}

/// The registers instruction `ins` reads and writes, as ranges, for a record of `nregs` registers: a `Reg`
/// operand is written when its row's `write_mask` says so and read otherwise; a `RegRun` is read; an iteration
/// record is three registers, written by `GetIterator` and read otherwise; an op that reads the frame's own cells
/// (`frame_cells`) reads every register, conservatively. Fails on a register past the frame.
BldUseDef(ins: &lumen.DecodedInstr, nregs: int): layout.CompileError!BldUse {
    row := BldRow(ins)
    var u := BldUse(lo: [0, 0, 0, 0, 0, 0], hi: [0, 0, 0, 0, 0, 0], n: 0, wlo: [0, 0, 0, 0, 0], whi: [0, 0, 0, 0, 0], wn: 0, throws: row.can_throw)
    rec_at := BldRecOperand(ins.op)
    for i in 0..int(ins.operand_count) {
        opr := ins.operands[i]
        var len: i64 = 0
        var writes := false
        match row.operands[i] {
            sem.OperandKind.Reg {
                len = if i == rec_at { 3 } else { 1 }
                writes = if i == rec_at { ins.op == ops.Op.GetIterator || ins.op == ops.Op.GetAsyncIterator } else { row.write_mask & (u8(1) << Trunc[u8](i)) != 0 }
            }
            sem.OperandKind.RegRun {
                len = i64(opr.count)
            }
            _ {}
        }
        if len == 0 {
            continue
        }
        if opr.val < 0 || opr.val + len > i64(nregs) {
            fail BldBad()
        }
        lo := Trunc[u32](opr.val)
        hi := Trunc[u32](opr.val + len)
        if writes {
            u.wlo[u.wn] = lo
            u.whi[u.wn] = hi
            u.wn += 1
        } else {
            u.lo[u.n] = lo
            u.hi[u.n] = hi
            u.n += 1
        }
    }
    if row.frame_cells {
        u.lo[u.n] = 0
        u.hi[u.n] = Trunc[u32](nregs)
        u.n += 1
    }
    return u
}

/// Applies one instruction backward to the live set `live` (after it on entry, before it on return): its writes
/// leave, then its reads enter. Register 0, `this`, stays live: it is a header cell every frame state names.
BldStepBack(u: &BldUse, live: mut []u64) {
    for k in 0..u.wn {
        for r in int(u.wlo[k])..int(u.whi[k]) {
            BldClear(live, r)
        }
    }
    for k in 0..u.n {
        for r in int(u.lo[k])..int(u.hi[k]) {
            BldSet(live, r)
        }
    }
    BldSet(live, 0)
}

/// An empty prepass in `a` for a record of `nregs` registers and `code_len` bytecode bytes.
export BuildCfg.New(a: &Arena, nregs: int, code_len: int): BuildCfg from a {
    return BuildCfg(
        nregs: nregs,
        words: (nregs + 63) / 64,
        code_len: code_len,
        pcs: List[u32].New(a),
        leaders: List[u64].New(a),
        rank: List[u32].New(a),
        blocks: List[BldBc].New(a),
        succs: List[u32].New(a),
        uses: List[u64].New(a),
        kill: List[u64].New(a),
        hkill: List[u64].New(a),
        live_in: List[u64].New(a),
        live_out: List[u64].New(a),
        table: List[u64].New(a),
        ledger: List[BuildSiteLedger].New(a),
        rpo: List[u32].New(a),
    )
}

/// The register count (1 + A + R).
export BuildCfg.RegCount(&self): int {
    return self.nregs
}

/// The words of one register bitset.
export BuildCfg.Words(&self): int {
    return self.words
}

/// The number of bytecode blocks.
export BuildCfg.BlockCount(&self): int {
    return self.blocks.Len()
}

/// The ledger words the prepass read, in bytecode order.
export BuildCfg.Ledger(&self): []BuildSiteLedger from self {
    return self.ledger.Items()
}

/// The bytecode blocks reachable from the start block, in reverse post-order.
export BuildCfg.Rpo(&self): []u32 from self {
    return self.rpo.Items()
}

/// The block holding bytecode offset `pc`, or `BuildNoBc` past the code. O(1).
export BuildCfg.BlockOf(&self, pc: u32): u32 {
    if int(pc) >= self.code_len || self.leaders.Len() == 0 {
        return BuildNoBc
    }
    // The leaders at or before pc, minus one: a rank over the leader bitset.
    i := int(pc) + 1
    below := if (i & 63) == 0 { u64(0) } else { self.leaders[i >> 6] & ((u64(1) << Trunc[u64](i & 63)) - 1) }
    return self.rank[i >> 6] + Trunc[u32](math.OnesCount64(below)) - 1
}

/// The bytecode offset block `b` starts at.
export BuildCfg.StartPc(&self, b: u32): u32 {
    return self.pcs[int(self.blocks[int(b)].first)]
}

/// The registers live into block `b`.
export BuildCfg.LiveIn(&self, b: u32): []u64 from self {
    at := int(b) * self.words
    return self.live_in.Items()[at..at + self.words]
}

/// The registers live out of block `b`.
export BuildCfg.LiveOut(&self, b: u32): []u64 from self {
    at := int(b) * self.words
    return self.live_out.Items()[at..at + self.words]
}

/// The innermost handler block covering block `b`, or `BuildNoBc`.
export BuildCfg.Handler(&self, b: u32): u32 {
    return self.blocks[int(b)].handler
}

/// True when a `Loop` targets block `b`.
export BuildCfg.IsHeader(&self, b: u32): bool {
    return self.blocks[int(b)].header
}

/// The forward successors of block `b` (the `Loop` and exception edges apart).
export BuildCfg.Succs(&self, b: u32): []u32 from self {
    blk := &self.blocks[int(b)]
    return self.succs.Items()[int(blk.succ_at)..int(blk.succ_at + blk.nsucc)]
}

/// The target of block `b`'s `Loop`, or `BuildNoBc`.
export BuildCfg.LoopTarget(&self, b: u32): u32 {
    return self.blocks[int(b)].loop_to
}

/// The instruction offsets of block `b`, in order.
export BuildCfg.Pcs(&self, b: u32): []u32 from self {
    blk := &self.blocks[int(b)]
    return self.pcs.Items()[int(blk.first)..int(blk.first + blk.count)]
}

/// The offset of the instruction after the one at instruction index `k` of block `b` (the code's end past the last).
export BuildCfg.NextPc(&self, b: u32, k: int): u32 {
    i := int(self.blocks[int(b)].first) + k + 1
    return if i < self.pcs.Len() { self.pcs[i] } else { Trunc[u32](self.code_len) }
}

/// True when block `b` has execution-tracking sites and none ran (a `Loop` slot tracks OSR state rather than execution).
export BuildCfg.NeverRan(&self, b: u32): bool {
    blk := &self.blocks[int(b)]
    return blk.nsites > 0 && !blk.ran
}

/// True when the ledger holds `Unreached` at one of block `b`'s sites, so it is compiled generically.
export BuildCfg.HeldUnreached(&self, b: u32): bool {
    return self.blocks[int(b)].held_unreached
}

/// The offset of block `b`'s first site that shows execution, or `BuildNoBc` (the site an `Unreached` exit of the
/// block records).
export BuildCfg.FirstSite(&self, b: u32): u32 {
    return self.blocks[int(b)].first_site
}

// The live set before instruction `k` of block `b` (`k` = its count: the block's live-out), from the live table.
BuildCfg.LiveRow(&self, b: u32, k: int): []u64 from self {
    at := (int(self.blocks[int(b)].first) + int(b) + k) * self.words
    return self.table.Items()[at..at + self.words]
}

/// The registers live before the instruction at `pc` (the set an eager exit there resumes with), into
/// `out` (`Words()` words), from the live table: O(log(block length) + words). `rec` is not read (the table holds
/// the sets); it stays in the signature the builder's callers use. Fails when `pc` starts no instruction.
export BuildCfg.LiveBefore(&self, rec: &lumen.CodeRecord, pc: u32, out: mut []u64): layout.CompileError!void {
    b := self.BlockOf(pc)
    if b == BuildNoBc || out.Len() != self.words {
        fail BldBad()
    }
    // The instruction's index in its block, by binary search over the block's offsets.
    pcs := self.Pcs(b)
    var lo := 0
    var hi := pcs.Len()
    for lo < hi {
        mid := lo + (hi - lo) / 2
        if pcs[mid] < pc {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    if lo == pcs.Len() || pcs[lo] != pc {
        fail BldBad()
    }
    for w, x in self.LiveRow(b, lo) {
        out[w] = x
    }
}
