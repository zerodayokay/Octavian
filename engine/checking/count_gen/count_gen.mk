// Why: counting execution needs exact Spectrum case-id offsets matching coverage tables and safe counter helpers.
// What: CountGenSentinel, CountSpectrumLimit, CountOpBase, CountSlots, Layer, CaseIndexTable, BuildCaseIndexTable, CounterTable, TablesEqual, and ValidateCountingTable.
// How: derives per-opcode case bases from spectrum.build and ops.AllOps to match cov.CovOpBase and bounds-checks every counter update.

import cov
import oct_exec.rt
import oct_exec.runtime
import oct_front.spectrum.build
import oct_front.spectrum.gens
import oct_front.spectrum.ops
import oct_front.spectrum.sem

// OCT: `oct_front.spectrum/gens` does not yet export `RayCounting`, so this module derives the
// identical Spectrum case-id table from `build.Build` + `ops.AllOps`, matching `cov.CovOpBase` /
// `cov.CovSpectrumCases`, and provides the safe counter table and recording helpers that `oct_checking.count` formats.

/// Sentinel identifying `oct_checking.count_gen` in checking binaries.
export const CountGenSentinel: str = "OCT_CHECKING_COUNT_GEN_L1_91"

/// First id past Spectrum's cases, where `oct_exec.runtime`'s slow-path ids start.
export const CountSpectrumLimit: int = gens.CovSpectrumLimit

/// First opcode counter slot, immediately after the runtime's slow-path coverage ids.
export const CountOpBase: u32 = runtime.CovEnd

/// Total number of u64 counter slots in one run's counting table (`CovEnd + ops.OpCount`).
export const CountSlots: int = Cast[int](CountOpBase) + ops.OpCount

/// Layer witness connecting `cov`, `oct_exec.rt`, and `oct_front.spectrum/gens`.
export Layer(): int {
    return 1 + cov.Layer() + rt.Layer() + gens.Layer()
}

/// Spectrum case-id base table matching `cov.CovOpBase` and `cov.CovSpectrumCases`.
/// Op `k` (in `ops.AllOps` order) owns case ids `[bases[k], next_base)`.
export struct CaseIndexTable {
    /// First case id of each opcode in `ops.AllOps` order.
    export bases: [ops.OpCount]u32
    /// Total number of Spectrum cases across all opcodes.
    export cases: u32
}

/// Builds the Spectrum case-id table deterministically by inspecting every op in `ops.AllOps` via `build.Build`.
/// Returns `none` if any definition fails to build or total cases reach `CountSpectrumLimit` (G1).
export BuildCaseIndexTable(a: &Arena): ?CaseIndexTable {
    var bases: [ops.OpCount]u32 = [0; ops.OpCount]
    var s := sem.Sem.New(a)
    var total: int = 0
    for k in 0..ops.OpCount {
        op := ops.AllOps[k]
        build.Build(mut s, op)
        if s.Failed() {
            return none
        }
        bases[k] = Trunc[u32](total)
        total += s.CaseCount()
        if total >= CountSpectrumLimit {
            return none
        }
    }
    return some(CaseIndexTable(bases: bases, cases: Trunc[u32](total)))
}

/// Returns the global case counter slot for `(op, case_idx)`, or `none` if `case_idx` is out of range for `op` (G1).
export CaseIndexTable.SlotOf(&self, op: ops.Op, case_idx: u32): ?u32 {
    k := Cast[int](ops.OpCode(op))
    if k < 0 || k >= ops.OpCount {
        return none
    }
    lo := self.bases[k]
    hi := if k + 1 < ops.OpCount { self.bases[k + 1] } else { self.cases }
    if case_idx >= hi -% lo {
        return none
    }
    return some(lo +% case_idx)
}

/// Returns the number of Spectrum cases defined for `op`.
export CaseIndexTable.OpCaseCount(&self, op: ops.Op): u32 {
    k := Cast[int](ops.OpCode(op))
    if k < 0 || k >= ops.OpCount {
        return 0
    }
    lo := self.bases[k]
    hi := if k + 1 < ops.OpCount { self.bases[k + 1] } else { self.cases }
    return hi -% lo
}

/// Safe arena-backed counter table for one counting run (`CountSlots` u64 slots, laid out for `oct_checking.count`).
export view struct CounterTable {
    slots: mut []u64
}

/// Allocates a zero-initialized `CounterTable` of `CountSlots` entries in `a`.
export CounterTable.New(a: &Arena): OutOfMemory!CounterTable from a {
    s := try a.Slice[u64](CountSlots)
    for i in 0..CountSlots {
        s[i] = 0
    }
    return CounterTable(slots: s)
}

/// Zeroes all counters in the table.
export CounterTable.Reset(mut self) {
    for i in 0..self.slots.Len() {
        self.slots[i] = 0
    }
}

/// Increments the bytecode execution counter for raw opcode byte `opcode`; returns false if out of range (G1).
export CounterTable.CountOpCode(mut self, opcode: u8): bool {
    idx := Cast[int](CountOpBase) + Cast[int](opcode)
    if idx < Cast[int](CountOpBase) || idx >= self.slots.Len() {
        return false
    }
    self.slots[idx] = self.slots[idx] +% 1
    return true
}

/// Increments the bytecode execution counter for `op`.
export CounterTable.CountOp(mut self, op: ops.Op): bool {
    return self.CountOpCode(ops.OpCode(op))
}

/// Increments the Spectrum case counter for `(op, case_idx)`; returns false if out of range (G1).
export CounterTable.CountCase(mut self, idx: &CaseIndexTable, op: ops.Op, case_idx: u32): bool {
    slot := idx.SlotOf(op, case_idx) else {
        return false
    }
    i := Cast[int](slot)
    if i < 0 || i >= Cast[int](runtime.CovRuntimeBase) || i >= self.slots.Len() {
        return false
    }
    self.slots[i] = self.slots[i] +% 1
    return true
}

/// Increments the runtime slow-path counter for coverage id `cov_id` in `[CovRuntimeBase, CovEnd)` (G1).
export CounterTable.CountSlow(mut self, cov_id: u32): bool {
    if cov_id < runtime.CovRuntimeBase || cov_id >= runtime.CovEnd {
        return false
    }
    i := Cast[int](cov_id)
    if i >= self.slots.Len() {
        return false
    }
    self.slots[i] = self.slots[i] +% 1
    return true
}

/// Returns the counter value at `slot`, or 0 if out of range (G1).
export CounterTable.Get(&self, slot: int): u64 {
    if slot < 0 || slot >= self.slots.Len() {
        return 0
    }
    return self.slots[slot]
}

/// Returns the sum of all opcode execution counters in `[CountOpBase, CountSlots)`.
export CounterTable.TotalBytecodes(&self): u64 {
    var total: u64 = 0
    start := Cast[int](CountOpBase)
    end := start + ops.OpCount
    if end > self.slots.Len() {
        return 0
    }
    for i in start..end {
        total = total +% self.slots[i]
    }
    return total
}

/// Borrows the underlying `[]u64` slice for `count.CountLines` and `count.CaseLines`.
export CounterTable.Slots(&self): []u64 from self {
    return self.slots[..]
}

/// Returns true iff `a` and `b` have identical lengths and identical slot counts across all entries.
export TablesEqual(a: []u64, b: []u64): bool {
    if a.Len() != b.Len() {
        return false
    }
    for i in 0..a.Len() {
        if a[i] != b[i] {
            return false
        }
    }
    return true
}

/// Validates that a raw counter slice and case-id base table satisfy `oct_checking.count` range invariants.
export ValidateCountingTable(table: []u64, bases: []u32, cases: u32): bool {
    if table.Len() < CountSlots || bases.Len() != ops.OpCount {
        return false
    }
    if Cast[int](cases) >= CountSpectrumLimit || Cast[int](cases) > Cast[int](runtime.CovRuntimeBase) {
        return false
    }
    if bases[0] != 0 {
        return false
    }
    for i in 1..ops.OpCount {
        if bases[i] < bases[i - 1] {
            return false
        }
    }
    return bases[ops.OpCount - 1] <= cases
}
