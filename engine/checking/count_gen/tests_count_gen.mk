// Why: generated case-index tables and CounterTable bounds checks must agree with cov and runtime.
// What: tests for CountGenSentinel, BuildCaseIndexTable, CaseIndexTable.SlotOf, and CounterTable.
// How: compares every opcode base in BuildCaseIndexTable against cov.CovOpBase and verifies out-of-range inputs are rejected safely.

import cov
import oct_exec.runtime
import oct_front.spectrum.ops

test "count_gen layer witness and range constants agree with runtime and cov" {
    Assert(Layer() > 0)
    Assert(CountGenSentinel == "OCT_CHECKING_COUNT_GEN_L1_91")
    Assert(CountOpBase == runtime.CovEnd)
    Assert(CountSlots == Cast[int](runtime.CovEnd) + ops.OpCount)
    Assert(CountSpectrumLimit == Cast[int](runtime.CovRuntimeBase))
}

test "BuildCaseIndexTable matches cov.CovOpBase and cov.CovSpectrumCases across all ops" (sys: &System) {
    idx := BuildCaseIndexTable(sys.arena).Must()
    Assert(idx.cases == cov.CovSpectrumCases)
    for k in 0..ops.OpCount {
        Assert(idx.bases[k] == cov.CovOpBase[k])
    }
    // Add has at least 2 cases; SlotOf validates case bounds safely.
    add_count := idx.OpCaseCount(ops.Op.Add)
    Assert(add_count >= 2)
    add_base := idx.bases[Cast[int](ops.OpCode(ops.Op.Add))]
    Assert(idx.SlotOf(ops.Op.Add, 0).Must() == add_base)
    Assert(idx.SlotOf(ops.Op.Add, add_count -% 1).Must() == add_base +% (add_count -% 1))
    Assert(idx.SlotOf(ops.Op.Add, add_count).IsNone())
}

test "CounterTable records opcodes, cases, slow paths, and rejects out-of-range inputs safely" (sys: &System) {
    idx := BuildCaseIndexTable(sys.arena).Must()
    var tbl := CounterTable.New(sys.arena).Must()
    Assert(ValidateCountingTable(tbl.Slots(), idx.bases[..], idx.cases))

    Assert(tbl.CountOp(ops.Op.Add))
    Assert(tbl.CountOp(ops.Op.Add))
    Assert(tbl.CountOp(ops.Op.Mov))
    Assert(tbl.TotalBytecodes() == 3)

    // Invalid raw opcode byte past OpCount is rejected without panicking.
    if ops.OpCount < 255 {
        Assert(!tbl.CountOpCode(254))
    }

    // Valid case & slow-path increments.
    Assert(tbl.CountCase(&idx, ops.Op.Add, 0))
    Assert(!tbl.CountCase(&idx, ops.Op.Add, 999))
    Assert(tbl.CountSlow(runtime.CovCall))
    Assert(!tbl.CountSlow(0))
    Assert(!tbl.CountSlow(runtime.CovEnd))

    add_slot := Cast[int](CountOpBase) + Cast[int](ops.OpCode(ops.Op.Add))
    Assert(tbl.Get(add_slot) == 2)
    Assert(tbl.Get(Cast[int](runtime.CovCall)) == 1)
    Assert(tbl.Get(-1) == 0 && tbl.Get(CountSlots + 5) == 0)

    // Determinism comparison and reset.
    var tbl2 := CounterTable.New(sys.arena).Must()
    Assert(!TablesEqual(tbl.Slots(), tbl2.Slots()))
    Assert(tbl2.CountOp(ops.Op.Add))
    Assert(tbl2.CountOp(ops.Op.Add))
    Assert(tbl2.CountOp(ops.Op.Mov))
    Assert(tbl2.CountCase(&idx, ops.Op.Add, 0))
    Assert(tbl2.CountSlow(runtime.CovCall))
    Assert(TablesEqual(tbl.Slots(), tbl2.Slots()))

    tbl.Reset()
    Assert(tbl.TotalBytecodes() == 0)
    Assert(tbl.Get(Cast[int](runtime.CovCall)) == 0)
}
