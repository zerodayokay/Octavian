// Why: coverage case ids must remain monotonic by opcode and strictly disjoint from runtime slow-path ids.
// What: tests verifying AllOps opcode ordering, CovOpBase monotonicity, CovSpectrumCases bounds, and runtime.CovRuntimeBase alignment.
// How: asserts every opcode index matches OpCode(AllOps[i]) and runtime coverage ids begin at gens.CovSpectrumLimit.

import oct_exec.runtime
import oct_front.spectrum.gens
import oct_front.spectrum.ops

test "coverage id table: each op's cases get their own ids by opcode, below the runtime's, which follow (17 6.2)" {
    // The opcode order is the table's: AllOps lists the ops by opcode.
    for i in 0..ops.OpCount {
        Assert(Cast[int](ops.OpCode(ops.AllOps[i])) == i)
    }
    Assert(CovOpBase[0] == 0)
    for i in 1..ops.OpCount {
        Assert(CovOpBase[i - 1] <= CovOpBase[i])
    }
    // Add has its int32 and double cases at least, so ids are handed out, and the last op's fit the count.
    add := Cast[int](ops.OpCode(ops.Op.Add))
    Assert(CovOpBase[add + 1] - CovOpBase[add] >= 2)
    Assert(CovOpBase[ops.OpCount - 1] <= CovSpectrumCases)
    Assert(Cast[int](CovSpectrumCases) < gens.CovSpectrumLimit)
    // The runtime's ids start where Spectrum's range ends, and its slow functions' ids are distinct and in range.
    Assert(Cast[int](runtime.CovRuntimeBase) == gens.CovSpectrumLimit)
    Assert(runtime.CovGetNamed == runtime.CovRuntimeBase && runtime.CovConstruct + 1 == runtime.CovEnd)
}
