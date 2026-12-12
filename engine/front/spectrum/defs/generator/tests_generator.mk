// Why: verify that all defs/generator definitions record valid Sem and distinct fallbacks.
//
// What: unit test exercising GenStart, Yield, Await, GenResumeMode, AsyncReturn, and AsyncThrow.
//
// How: builds each definition and asserts zero errors and expected Generic* fallback names.

import spectrum.sem

test "defs/generator builds all 7 L3-stub generator/async definitions cleanly" (sys: &System) {
    Assert(Layer() >= 1)
    var s := sem.Sem.New(sys.arena)
    GenStart(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericGenStart")
    YieldResult(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericYieldResult")
    Yield(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericYield")
    Await(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericAwait")
    GenResumeMode(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericGenResumeMode")
    AsyncReturn(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericAsyncReturn")
    AsyncThrow(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericAsyncThrow")
}
