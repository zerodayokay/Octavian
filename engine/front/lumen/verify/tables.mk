// Why: jump targets, exception handlers, suspend points, closure captures, and debug side tables
// cannot be checked until every instruction boundary is known.
//
// What: Verifier table pass methods (CheckTargets, CheckHandlers, CheckSuspends, CheckChildCaptures,
// CheckSideTables).
//
// How: validates queued jump/switch targets against the instruction-start bitmap (LV3), checks
// innermost-first non-crossing exception handlers (LV10), suspend bitmaps (LV11), captures (LV12), and
// side tables (LV15).

import oct_base.bits
import lumen
import spectrum.ops
import spectrum.sem

// Bytes of one switch-table case in a SwitchTable constant's blob: is_str (u8), key (u32),
// target pc (u32), as lumen's EncodeSwitchCases writes them. lumen has only an allocating
// decoder (ConstPool.DecodeSwitchTable); switch target checks decode entries in place without allocating.
const SwitchCaseBytes: int = 9

// An exception-table entry in the sort order of the nesting sweep: by start, outer (longer)
// first, then by table index, outer (later) first.
struct HandlerKey {
    start: u32
    end: u32
    idx: u32
}

// The nesting sweep's order (see HandlerKey).
HandlerKeyLess(a: &HandlerKey, b: &HandlerKey): bool {
    if a.start != b.start {
        return a.start < b.start
    }
    if a.end != b.end {
        return a.end > b.end
    }
    return a.idx > b.idx
}

// LV5 for a switch table, and queues its targets: every case target and the default (LV3, LV13).
// SwitchStr's keys are atoms; SwitchInt's and SwitchCompletion's are integers.
Verifier.QueueSwitchTargets(mut self, rec: &lumen.CodeRecord, ins: &lumen.DecodedInstr, e: lumen.ConstEntry): VerifyError!void {
    blob := rec.consts.BlobSlice(e)
    count := int(e.u32_b)
    if blob.Len() != count * SwitchCaseBytes {
        try self.Reject(Rule.Constants, ins.pc)
        return
    }
    want_str: u8 = if ins.op == ops.Op.SwitchStr { 1 } else { 0 }
    for i in 0..count {
        if blob[i * SwitchCaseBytes] != want_str {
            try self.Reject(Rule.Constants, ins.pc)
            return
        }
        try self.QueueTarget(rec, ins.pc, i64(SwitchTarget(blob, e, i)), false)
    }
    try self.QueueTarget(rec, ins.pc, i64(e.u32_a), false)
}

// Target `i` of a switch table whose blob LV5 checked: case i, or the default when i is the
// case count.
SwitchTarget(blob: []u8, e: lumen.ConstEntry, i: int): u32 {
    if i >= int(e.u32_b) {
        return e.u32_a
    }
    return bits.ReadU32LE(blob, i * SwitchCaseBytes + 5) else { 0 }
}

// LV3's range half and LV13's direction rule for the target `to` of the instruction at
// `from_pc`, which `back` says is a Loop: a target at or before its instruction is a Loop's, and
// a Loop's target is at or before it (switch tables are queued as forward). The target then waits
// for CheckTargets, which needs every instruction start.
Verifier.QueueTarget(mut self, rec: &lumen.CodeRecord, from_pc: u32, to: i64, back: bool): VerifyError!void {
    if to < 0 || to >= i64(rec.code.Len()) {
        try self.Reject(Rule.JumpTargets, from_pc)
        return
    }
    if back != (to <= i64(from_pc)) {
        try self.Reject(Rule.BackEdges, from_pc)
        return
    }
    try self.targets.Push(PendingTarget(from_pc: from_pc, to: Trunc[u32](to)))
}

// LV3: every queued target is an instruction start, and so a block leader.
Verifier.CheckTargets(mut self): Rejected!void {
    for t in self.targets.Items() {
        to := int(t.to)
        if !HasBit(self.starts.Items(), to) {
            try self.Reject(Rule.JumpTargets, t.from_pc)
            return
        }
        SetBit(self.leaders.ItemsMut(), to)
    }
}

// Whether `pc` is an instruction start, or the end of the code when `end_ok`.
Verifier.IsBoundary(&self, n: int, pc: int, end_ok: bool): bool {
    if pc == n {
        return end_ok
    }
    return pc < n && HasBit(self.starts.Items(), pc)
}

// LV10: each range lies on instruction starts with start < end; ranges nest properly, inner
// entries first (2.5); each handler starts with GetPending. LV3 for the handler offset, and
// LV13: it lies at or after its entry's end. Leaves `handler_order` sorted for the CFG sweep.
Verifier.CheckHandlers(mut self, rec: &lumen.CodeRecord): VerifyError!void {
    code := rec.code.Items()
    n := code.Len()
    self.handler_order.Clear()
    hs := rec.handlers.Items()
    for i in 0..hs.Len() {
        h := hs[i]
        s := int(h.start_pc)
        e := int(h.end_pc)
        hp := int(h.handler_pc)
        if s >= e || !self.IsBoundary(n, s, false) || !self.IsBoundary(n, e, true) {
            try self.Reject(Rule.ExceptionTable, h.start_pc)
            return
        }
        if !self.IsBoundary(n, hp, false) {
            try self.Reject(Rule.JumpTargets, h.start_pc)
            return
        }
        if hp < e {
            try self.Reject(Rule.BackEdges, h.start_pc)
            return
        }
        if OpcodeAt(code, hp) != ops.OpCode(ops.Op.GetPending) {
            try self.Reject(Rule.ExceptionTable, h.handler_pc)
            return
        }
        // Range bounds start blocks, so each block lies wholly inside or outside each range.
        SetBit(self.leaders.ItemsMut(), s)
        SetBit(self.leaders.ItemsMut(), hp)
        if e < n {
            SetBit(self.leaders.ItemsMut(), e)
        }
        try self.handler_order.Push(HandlerKey(start: h.start_pc, end: h.end_pc, idx: Trunc[u32](i)))
    }
    try self.CheckNesting()
}

// LV10's nesting, over `handler_order` sorted by HandlerKeyLess: each entry lies inside the
// innermost open entry and comes before it in the table. O(k log k) for k entries.
Verifier.CheckNesting(mut self): VerifyError!void {
    self.handler_order.Sort(HandlerKeyLess)
    self.open.Clear()
    for k in self.handler_order.Items() {
        for self.open.Len() > 0 && self.open.Items()[self.open.Len() - 1].end <= k.start {
            _ = self.open.Pop()
        }
        if self.open.Len() > 0 {
            outer := self.open.Items()[self.open.Len() - 1]
            if k.end > outer.end || k.idx > outer.idx {
                try self.Reject(Rule.ExceptionTable, k.start)
                return
            }
        }
        try self.open.Push(k)
    }
}

// LV11: suspend table validation:
// - Non-empty suspend table only in generator, async, async generator, async arrow, or module bodies.
// - One row per `Yield` and `Await` instruction in strict PC order, each naming its own row index.
// - `suspend_pc` matches the instruction start; `resume_pc` is the immediately following instruction
//   start inside `code` (never `code_len`).
// - After `Yield`, the instruction at `resume_pc` must be `GenResumeMode`.
// - Each row's live bitmap has exact width `R` (`rec.reg_count`) bits with zero padding bits above `R`.
Verifier.CheckSuspends(mut self, rec: &lumen.CodeRecord): Rejected!void {
    susp := rec.suspends.Items()
    seen := self.seen_suspends.Items()
    if susp.Len() > 0 && (self.kind_bit & (sem.FnMaskGenerator | sem.FnMaskAsync)) == 0 {
        try self.Reject(Rule.SuspendTable, susp[0].suspend_pc)
        return
    }
    if susp.Len() != seen.Len() {
        pc := if susp.Len() > seen.Len() { susp[seen.Len()].suspend_pc } else { seen[susp.Len()].pc }
        try self.Reject(Rule.SuspendTable, pc)
        return
    }
    code := rec.code.Items()
    n := code.Len()
    r := int(rec.reg_count)
    rem := r % 8
    bm := rec.suspend_bitmaps.Items()
    for i in 0..susp.Len() {
        s := susp[i]
        obs := seen[i]
        if obs.index != Trunc[u32](i) {
            try self.Reject(Rule.SuspendTable, obs.pc)
            return
        }
        if s.suspend_pc != obs.pc || s.resume_pc != obs.next_pc || !self.IsBoundary(n, int(s.resume_pc), false) {
            try self.Reject(Rule.SuspendTable, s.suspend_pc)
            return
        }
        if obs.is_yield && OpcodeAt(code, int(s.resume_pc)) != ops.OpCode(ops.Op.GenResumeMode) {
            try self.Reject(Rule.SuspendTable, s.resume_pc)
            return
        }
        if s.live_bitmap_bits != rec.reg_count {
            try self.Reject(Rule.SuspendTable, s.suspend_pc)
            return
        }
        if rem != 0 && r > 0 {
            last_byte := int(s.live_bitmap_off) + (r + 7) / 8 - 1
            if last_byte >= bm.Len() || (bm[last_byte] >> rem) != 0 {
                try self.Reject(Rule.SuspendTable, s.suspend_pc)
                return
            }
        }
        // Mark resume_pc as a block leader so CFG/dominators treat suspension boundaries explicitly.
        SetBit(self.leaders.ItemsMut(), int(s.resume_pc))
    }
}

// LV12: each capture descriptor of the function created at `pc` names a place of this record:
// a register for a value, a cell register (`names`, CellMap) for a cell, or one of this record's own
// captures of the same kind. Records the TDZ registers a value capture reads (LV14).
Verifier.CheckChildCaptures(mut self, rec: &lumen.CodeRecord, pc: u32, caps: []lumen.CaptureDesc): VerifyError!void {
    for d in caps {
        ok := match d.src_kind {
            lumen.CaptureSrc.ParentReg { d.kind == lumen.CaptureKind.Value && i64(d.index) < self.frame }
            lumen.CaptureSrc.ParentCell { d.kind == lumen.CaptureKind.Cell && i64(d.index) < self.frame && self.cells.IsCell(i64(d.index)) }
            lumen.CaptureSrc.ParentCapture {
                int(d.index) < rec.captures.Len() && rec.captures.Items()[int(d.index)].kind == d.kind
            }
            lumen.CaptureSrc.ImportCell {
                d.kind == lumen.CaptureKind.ImportCell && (rec.flags & lumen.FlagIsolated) != 0
            }
        }
        if !ok {
            try self.Reject(Rule.Captures, pc)
            return
        }
        if d.src_kind == lumen.CaptureSrc.ParentReg {
            if dense := self.tdz.Dense(i64(d.index)) {
                try self.site_reads.Push(Trunc[u32](dense))
            }
        }
    }
    try self.site_read_end.Push(Trunc[u32](self.site_reads.Len()))
}

// LV15: the position table names instruction starts in non-decreasing order, its encoded form
// agrees on the count, and each name names a declared register or capture.
Verifier.CheckSideTables(mut self, rec: &lumen.CodeRecord): Rejected!void {
    n := rec.code.Len()
    var last: u32 = 0
    for p in rec.positions.Items() {
        if p.pc < last || !self.IsBoundary(n, int(p.pc), false) {
            try self.Reject(Rule.SideTables, p.pc)
            return
        }
        last = p.pc
    }
    if rec.positions_encoded.Len() > 0 {
        count := bits.ReadU32LE(rec.positions_encoded.Items(), 0) else { 0xFFFF_FFFF }
        if int(count) != rec.positions.Len() {
            try self.Reject(Rule.SideTables, 0)
            return
        }
    }
    for nm in rec.names.Items() {
        ok := match nm.place {
            lumen.NamePlace.Reg | lumen.NamePlace.Cell { i64(nm.index) < self.frame }
            lumen.NamePlace.Capture { int(nm.index) < rec.captures.Len() }
            lumen.NamePlace.Private {
                rec.flags & lumen.FlagHasDirectEval != 0 && int(nm.index) < rec.captures.Len() &&
                    rec.captures.Items()[int(nm.index)].kind == lumen.CaptureKind.Value
            }
        }
        if !ok {
            try self.Reject(Rule.SideTables, 0)
            return
        }
    }
}
