// Why: checking runs need deterministic, comparable summaries of executed bytecodes, Spectrum cases, and slow paths.
// What: CountOpBase, CountSlots, Layer, CountLines, and CaseLines.
// How: slices a flat per-run u64 counter table into fixed-order Spectrum case, runtime slow-path, and opcode sections.

import count_gen
import oct_exec.rt
import oct_exec.runtime
import oct_front.spectrum.ops

/// The first opcode slot: past the runtime's coverage ids.
export const CountOpBase: u32 = runtime.CovEnd

/// The table's length in u64 slots.
export const CountSlots: int = Cast[int](CountOpBase) + ops.OpCount

// The slow paths' names, by coverage id from CovRuntimeBase (oct_exec.runtime's cov.mk order; a test checks the
// length against the runtime's ids).
const SlowNames: [11]str = [
    "GetNamed",
    "GetKeyed",
    "SetNamed",
    "SetKeyed",
    "DefineKeyed",
    "DefineNamed",
    "DeleteNamed",
    "DeleteKeyed",
    "HasKeyed",
    "Call",
    "Construct",
]

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + count_gen.Layer() + rt.Layer()
}

/// The lines `octavian_check --count` prints for `table`, each `count | <counter> | <n>`: `bytecodes`, the
/// sum over opcodes; `op <Name>` for every opcode in opcode order; `slow <Name>` for every slow path in id order.
/// Every counter is printed, zero or not, so a budget never reads a count that fell to zero as one the run did not
/// report (PF5). Allocates in a; empty text for a table shorter than CountSlots.
export CountLines(a: &Arena, table: []u64): OutOfMemory!str from a {
    var t := Text.New(a)
    if table.Len() < CountSlots {
        return t.Done()
    }
    ops_at := Cast[int](CountOpBase)
    var total: u64 = 0
    for k in 0..ops.OpCount {
        total +%= table[ops_at + k]
    }
    try t.Push(try a.Fmt("count | bytecodes | {n}\n", (n: total)))
    for k in 0..ops.OpCount {
        try t.Push(try a.Fmt("count | op {o} | {n}\n", (o: ops.OpName(ops.AllOps[k]), n: table[ops_at + k])))
    }
    slow_at := Cast[int](runtime.CovRuntimeBase)
    for i in 0..SlowNames.Len() {
        try t.Push(try a.Fmt("count | slow {s} | {n}\n", (s: SlowNames[i], n: table[slow_at + i])))
    }
    return t.Done()
}

/// The lines `--dump=cases` prints for `table`: each Spectrum case the run took, `case | <Op> <i> | <n>`, in
/// id order; `bases` is each op's first case id by opcode and `cases` the number of case ids (count_gen's id table).
/// Allocates in a; empty text when the table or the id table is short.
export CaseLines(a: &Arena, table: []u64, bases: []u32, cases: u32): OutOfMemory!str from a {
    var t := Text.New(a)
    if table.Len() < CountSlots || bases.Len() != ops.OpCount || Cast[int](cases) > Cast[int](runtime.CovRuntimeBase) {
        return t.Done()
    }
    for k in 0..ops.OpCount {
        lo := bases[k]
        hi := if k + 1 < ops.OpCount { bases[k + 1] } else { cases }
        var id := lo
        for id < hi {
            n := table[Cast[int](id)]
            if n != 0 {
                try t.Push(try a.Fmt("case | {o} {i} | {n}\n", (o: ops.OpName(ops.AllOps[k]), i: id - lo, n: n)))
            }
            id += 1
        }
    }
    return t.Done()
}
