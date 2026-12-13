// Why: verify that all defs/iteration definitions record valid Sem, iteration slot kinds, and
// fallbacks.
//
// What: unit test exercising all 7 iteration opcode definitions.
//
// How: builds each definition and asserts zero errors, SlotKind.Iter where configured, and Generic*
// fallback names.

import spectrum.sem

test "defs/iteration builds all 8 iteration definitions cleanly" (sys: &System) {
    Assert(Layer() >= 1)
    var s := sem.Sem.New(sys.arena)
    GetIterator(mut s)
    Assert(!s.Failed() && s.SlotKindVal() == sem.SlotKind.Iter && s.Fallback() == "GenericGetIterator")
    GetAsyncIterator(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericGetAsyncIterator")
    CheckIterResult(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericCheckIterResult")
    IterNext(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericIterNext")
    IterClose(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericIterClose")
    IterCloseQuiet(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericIterCloseQuiet")
    ForInPrepare(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericForInPrepare")
    ForInNext(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericForInNext")
}
