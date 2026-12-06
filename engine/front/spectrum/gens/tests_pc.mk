// Why: verify that Ray emits `cx.lumen_pc` stores if and only if a step or fallback may throw or run
// script.
//
// What: CaseStores helper and unit tests over all Spectrum definitions.
//
// How: inspects step and fallback effect masks via StoresPc across simple fast-path ops and
// throwing/script-calling fallbacks.

import spectrum.build
import spectrum.ops
import spectrum.sem

// Ray stores `cx.lumen_pc` before a step or fallback whose declared effects include
// MayThrow or MayRunScript, read from the effect bits (StoresPc), never from a list of ops.

// True iff a non-IC step of case `cid` of `s` would store the pc.
CaseStores(s: &sem.Sem, cid: int): bool {
    for st in s.Steps() {
        if Cast[int](st.case_id) == cid && StoresPc(st.effects) {
            return true
        }
    }
    return false
}

test "RQ1 K1: every runtime call that may throw or run script stores the pc, from its RtEffects row" (sys: &System) {
    var s := sem.Sem.New(sys.arena)
    var calls: int = 0
    for op in ops.AllOps {
        build.Build(mut s, op)
        Assert(!s.Failed())
        cases := s.Cases()
        for st in s.Steps() {
            if st.op != sem.StepOp.CallRuntime || cases[Cast[int](st.case_id)].is_ic {
                continue
            }
            // A step's effects are its runtime function's row, so the store follows the table.
            row := sem.LookupRtEffects(st.name).Must()
            Assert(st.effects == row)
            Assert(StoresPc(st.effects) == ((row & (sem.EffMayThrow | sem.EffMayRunScript)) != 0))
            calls += 1
        }
    }
    // The inline calls VERIFY named store: StringConcat (Add's string case) and the BigInt operations, both
    // MayThrow; a String comparison, which only reads, does not.
    Assert(calls > 0)
    Assert(StoresPc(sem.LookupRtEffects("StringConcat").Must()) && StoresPc(sem.LookupRtEffects("BigIntAdd").Must()))
    Assert(StoresPc(sem.LookupRtEffects("ToPrimitive").Must()) && StoresPc(sem.LookupRtEffects("DebugBreak").Must()))
    Assert(!StoresPc(sem.LookupRtEffects("StringEq").Must()) && !StoresPc(sem.LookupRtEffects("BigIntCompare").Must()))
}

test "RQ1 K1: the E-L1-1 simple ops store nothing on their cases, and LdConst and Mov nothing on their fallbacks" (sys: &System) {
    var s := sem.Sem.New(sys.arena)
    for op in [ops.Op.LdConst, ops.Op.Mov, ops.Op.Loop] {
        build.Build(mut s, op)
        for ci in 0..s.CaseCount() {
            Assert(!CaseStores(&s, ci))
        }
    }
    build.Build(mut s, ops.Op.LdConst)
    Assert(!StoresPc(FallbackEffects(&s)))
    build.Build(mut s, ops.Op.Mov)
    Assert(!StoresPc(FallbackEffects(&s)))
    // Add's int32 case, its first, stores nothing; its string case does (StringConcat), and so does its fallback,
    // which may run valueOf, on the slow path only.
    build.Build(mut s, ops.Op.Add)
    Assert(s.Cases()[0].name == "int32" && !CaseStores(&s, 0))
    var string_case := false
    for ci in 0..s.CaseCount() {
        string_case = CaseStores(&s, ci) || string_case
    }
    Assert(string_case && StoresPc(FallbackEffects(&s)))
}
