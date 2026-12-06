// Why: old-space marking correctness needs an independent reachability oracle that traces from roots without trusting the collector's mark bitmap or worklist.
// What: `Unmarked`, `MarkReport`, `OracleInput`, and `CheckMarked`.
// How: performs a BFS from all roots using an arena-backed visited map and checks mark bits, start bits, and Immix line epochs on every reachable old cell.

import cage
import cx
import halo
import stack
import trusted
import word

/// Why a reachable old cell fails the oracle.
export enum Unmarked {
    /// Nothing found.
    None
    /// Its mark bit is clear.
    MarkClear
    /// A line it occupies does not carry the epoch (IM5).
    LineStale
    /// It has no start bit: the sweeper took it.
    NoStart
    /// A reference names no sizable cell.
    Unsizable
    /// The VM stack could not be walked.
    BadStack
}

/// What the oracle found.
export struct MarkReport {
    /// Reachable cells of old-private and mixed blocks.
    export reachable_old: u32
    /// Reachable nursery cells.
    export reachable_young: u32
    export failures: u32
    export first: u32
    export why: Unmarked
}

/// True when every reachable old cell is marked, started and carries the epoch.
export MarkReport.Ok(&self): bool {
    return self.failures == 0
}

MarkReport.Add(mut self, idx: u32, why: Unmarked) {
    if self.failures == 0 {
        self.first = idx
        self.why = why
    }
    self.failures = self.failures +% 1
}

/// The parts the oracle reads.
export view struct OracleInput[S: halo.RootSource] {
    export c: &cage.Cage
    export bt: &trusted.BlockTable
    export layouts: halo.Layouts
    export agent_cx: mut cx.Cx
    export vs: mut stack.VmStack
    export code_table: &trusted.CodeTable
    export source: mut S
}

/// Collects root words' cage indexes, writing nothing back.
view struct RootQueue {
    out: mut List[u32]
    oom: bool
}

impl halo.RootWords for RootQueue {
    Word(mut self, kind: halo.RootKind, w: word.Value): word.Value {
        _ = kind
        if word.IsReference(w) {
            self.out.Push(word.RefIndex(w)) else {
                self.oom = true
            }
        }
        return w
    }
}

/// HV1's oracle after a marking of epoch `epoch` (above).
export CheckMarked[S: halo.RootSource](a: &Arena, oi: mut OracleInput[S], epoch: u8): OutOfMemory!MarkReport {
    var report := MarkReport(reachable_old: 0, reachable_young: 0, failures: 0, first: 0, why: Unmarked.None)
    var queue := List[u32].New(a)
    var roots := RootQueue(out: mut queue, oom: false)
    _ = halo.ScanVmStack(&*oi.agent_cx, mut *oi.vs, oi.code_table, mut roots) else {
        report.Add(0, Unmarked.BadStack)
    }
    _ = halo.ScanPending(mut *oi.agent_cx, mut roots)
    _ = halo.ScanSource(mut *oi.source, halo.ScanScope.Full, mut roots)
    if roots.oom {
        fail OutOfMemory
    }
    var seen := Map[u32, bool].New(a)
    var at := 0
    for at < queue.Len() {
        idx := queue.Items()[at]
        at += 1
        if seen.Has(&idx) {
            continue
        }
        try seen.Set(idx, true)
        try VisitReachable(oi.c, oi.bt, oi.layouts, idx, epoch, mut queue, mut report)
    }
    return report
}

/// One reachable cell: checked if it is an old cell of this agent's kind of block, and its referents queued; cells of
/// public, image and free blocks are not followed (H2: a public cell names no private one).
VisitReachable(c: &cage.Cage, bt: &trusted.BlockTable, layouts: halo.Layouts, idx: u32, epoch: u8, queue: mut List[u32], report: mut MarkReport): OutOfMemory!void {
    state := bt.LoadState(idx >> 12)
    old := state == trusted.BlockStateOldPrivate || state == trusted.BlockStateMixed
    if !old && state != trusted.BlockStateNursery {
        return
    }
    if old && !bt.HasStartBit(idx) {
        report.Add(idx, Unmarked.NoStart)
        return
    }
    hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) else {
        report.Add(idx, Unmarked.Unsizable)
        return
    }
    limit := if old { halo.OldLimit(bt, idx) } else { (idx | (trusted.GranulesPerBlock -% 1)) +% 1 }
    plan := layouts.Plan(&hdr, idx, limit) else {
        report.Add(idx, Unmarked.Unsizable)
        return
    }
    if old {
        report.reachable_old = report.reachable_old +% 1
        CheckOldCell(bt, idx, plan.bytes, epoch, mut *report)
    } else {
        report.reachable_young = report.reachable_young +% 1
    }
    var refs := RefQueue(c: c, bt: bt, idx: idx, bytes: plan.bytes, out: mut *queue, oom: false)
    plan.Fields(0, 0xFFFF_FFFF_FFFF_FFFF, mut refs)
    if refs.oom {
        fail OutOfMemory
    }
}

/// The mark bit and the line marks of reachable old cell `idx` of `bytes` (IM3, IM5).
CheckOldCell(bt: &trusted.BlockTable, idx: u32, bytes: u64, epoch: u8, report: mut MarkReport) {
    if !bt.HasMarkBit(idx) {
        report.Add(idx, Unmarked.MarkClear)
        return
    }
    if bytes > halo.MediumMaxBytes {
        return
    }
    b := idx >> 12
    first := (idx & (trusted.GranulesPerBlock -% 1)) >> 5
    last := if bytes <= halo.LineBytes { first } else { ((idx & (trusted.GranulesPerBlock -% 1)) +% Trunc[u32](bytes >> 3) -% 1) >> 5 }
    var line := first
    for line <= last && line < trusted.LinesPerBlock {
        if bt.GetLineMark(b, line) != epoch {
            report.Add(idx, Unmarked.LineStale)
            return
        }
        line = line +% 1
    }
}

/// Queues the referent of every traced field of one cell.
view struct RefQueue {
    c: &cage.Cage
    bt: &trusted.BlockTable
    idx: u32
    bytes: u64
    out: mut List[u32]
    oom: bool
}

impl halo.FieldVisitor for RefQueue {
    ValueField(mut self, off: u64) {
        w := self.bt.CellLoadValue(self.c, self.idx, self.bytes, off)
        if word.IsReference(w) {
            self.Queue(word.RefIndex(w))
        }
    }

    Ref32Field(mut self, off: u64) {
        t := self.bt.CellLoadRef32(self.c, self.idx, self.bytes, off)
        if t != 0 {
            self.Queue(t)
        }
    }
}

RefQueue.Queue(mut self, idx: u32) {
    self.out.Push(idx) else {
        self.oom = true
    }
}
