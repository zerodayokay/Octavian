// Why: verify that fallback naming conventions and MayRunScript frame-form promotion stay consistent
// across all 159 Spectrum ops.
//
// What: unit tests for Generic<Op> naming, DebugBreak exception, IsGenericOf, and FallbackRunsScript.
//
// How: builds every opcode definition and validates fallback name patterns and RtEffects lookup.

import spectrum.build
import spectrum.ops
import spectrum.sem

test "Every definition but Break's names Generic<Op> as its Otherwise, the name FormOf's MayRunScript rule reads" (sys: &System) {
    var s := sem.Sem.New(sys.arena)
    for op in ops.AllOps {
        build.Build(mut s, op)
        Assert(!s.Failed())
        if op == ops.Op.Break {
            Assert(s.Fallback() == "DebugBreak" && !IsGenericOf(s.Fallback(), ops.OpName(op)))
            continue
        }
        Assert(IsGenericOf(s.Fallback(), ops.OpName(op)))
        // The rule: a fallback whose RtEffects row may run script takes the frame form, whatever its inputs.
        effects := sem.LookupRtEffects(s.Fallback()).Must()
        if (effects & sem.EffMayRunScript) != 0 {
            Assert(FormOf(&ops.OpMetaOf(op)).Must().frame)
        }
    }
}

test "IsGenericOf matches Generic<op> exactly, and FallbackRunsScript reads the RtEffects row" {
    Assert(IsGenericOf("GenericAdd", "Add"))
    Assert(!IsGenericOf("GenericAddImm", "Add") && !IsGenericOf("GenericAdd", "AddImm"))
    Assert(!IsGenericOf("GenericAdd", "Sub") && !IsGenericOf("Add", "Add") && !IsGenericOf("GenerixAdd", "Add"))
    // GenericAdd may run script (valueOf); GenericStrictEq, GenericLdInt and GenericTypeOfGlobal do not; Break has
    // no Generic row.
    Assert(FallbackRunsScript("Add") && FallbackRunsScript("GetNamed") && FallbackRunsScript("Call"))
    Assert(!FallbackRunsScript("StrictEq") && !FallbackRunsScript("LdInt") && !FallbackRunsScript("TypeOfGlobal"))
    Assert(!FallbackRunsScript("Break") && !FallbackRunsScript("NoSuchOp"))
}
