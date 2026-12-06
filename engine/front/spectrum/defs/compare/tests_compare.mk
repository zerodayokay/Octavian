// Why: verify that all defs/compare definitions record valid Sem with expected case counts and
// fallbacks.
//
// What: unit test exercising Eq, StrictEq, Ne, StrictNe, Lt, Le, Gt, Ge, IsUndefOrNull, and IsUndef.
//
// How: invokes each builder and asserts zero errors, expected case counts, and Generic* fallback
// names.

import spectrum.sem

test "defs/compare builds all 8 definitions cleanly with distinct semantics and fallbacks" (sys: &System) {
    Assert(Layer() >= 1)
    var s := sem.Sem.New(sys.arena)
    Eq(mut s)
    Assert(!s.Failed() && s.CaseCount() == 5 && s.Fallback() == "GenericEq")
    StrictEq(mut s)
    Assert(!s.Failed() && s.CaseCount() == 7 && s.Fallback() == "GenericStrictEq")
    Ne(mut s)
    Assert(!s.Failed() && s.CaseCount() == 5 && s.Fallback() == "GenericNe")
    StrictNe(mut s)
    Assert(!s.Failed() && s.CaseCount() == 7 && s.Fallback() == "GenericStrictNe")
    Lt(mut s)
    Assert(!s.Failed() && s.CaseCount() == 4 && s.Fallback() == "GenericLt")
    Le(mut s)
    Assert(!s.Failed() && s.CaseCount() == 4 && s.Fallback() == "GenericLe")
    Gt(mut s)
    Assert(!s.Failed() && s.CaseCount() == 4 && s.Fallback() == "GenericGt")
    Ge(mut s)
    Assert(!s.Failed() && s.CaseCount() == 4 && s.Fallback() == "GenericGe")
    IsUndefOrNull(mut s)
    Assert(!s.Failed() && s.CaseCount() == 2 && s.Fallback() == "GenericIsUndefOrNull")
    IsUndef(mut s)
    Assert(!s.Failed() && s.CaseCount() == 2 && s.Fallback() == "GenericIsUndef")
}
