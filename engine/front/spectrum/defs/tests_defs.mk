// Why: verify that shared builder helpers in spectrum/defs produce valid Sem definitions.
//
// What: unit test exercising BinArithWithBigInt and BinCompare.
//
// How: builds Sub and Lt via the shared helpers and asserts expected case counts and fallbacks.

import spectrum.ops
import spectrum.sem

test "spectrum/defs shared builders record valid Sem without errors" (sys: &System) {
    Assert(Layer() == 3)
    var s := sem.Sem.New(sys.arena)
    BinArithWithBigInt(mut s, ops.Op.Sub, sem.StepOp.SubOverflow, sem.StepOp.SubF, "BigIntSub", "GenericSub")
    Assert(!s.Failed())
    Assert(s.CaseCount() == 3)
    Assert(s.Fallback() == "GenericSub")

    BinCompare(mut s, ops.Op.Lt, sem.StepOp.CmpLtI, sem.StepOp.CmpLtF, "GenericLt")
    Assert(!s.Failed())
    Assert(s.CaseCount() == 4)
    Assert(s.Fallback() == "GenericLt")
}
