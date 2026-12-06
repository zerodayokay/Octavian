// Why: verify that all defs/call definitions record valid Sem, expected slot kinds, and fast-path
// cases.
//
// What: unit tests exercising all 28 call, closure, cell, TDZ, and scope definitions.
//
// How: runs each builder on a fresh Sem and verifies error-free recording, fallback names, and
// LdCallee's frame-cell fast case.

import spectrum.sem

test "defs/call builds the 23 L0/L1 call, closure, cell, and TDZ definitions cleanly" (sys: &System) {
    Assert(Layer() >= 1)
    var s := sem.Sem.New(sys.arena)
    LdCapture(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericLdCapture")
    LdCell(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericLdCell")
    StCell(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericStCell")
    LdCellChecked(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericLdCellChecked")
    StCellChecked(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericStCellChecked")
    NewCell(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericNewCell")
    LdLocalCell(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericLdLocalCell")
    StLocalCell(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericStLocalCell")
    CheckTdz(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericCheckTdz")
    CreateClosure(mut s)
    Assert(!s.Failed() && s.SlotKindVal() == sem.SlotKind.Alloc && s.Fallback() == "GenericCreateClosure")
    CreateArgs(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericCreateArgs")
    CreateRest(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericCreateRest")
    BindThis(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericBindThis")
    CoerceThis(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericCoerceThis")
    Call(mut s)
    Assert(!s.Failed() && s.SlotKindVal() == sem.SlotKind.Call && s.Fallback() == "GenericCall")
    CallUndefThis(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericCallUndefThis")
    CallSpread(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericCallSpread")
    New(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericNew")
    NewSpread(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericNewSpread")
    SuperCall(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericSuperCall")
    SuperCallSpread(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericSuperCallSpread")
    CallIntrinsic(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericCallIntrinsic")
    CallRuntime(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericCallRuntime")
}

test "defs/call's ops-gaps definitions: LdCallee's case is one frame-cell load returned; the checked cell pair is fallback-only" (sys: &System) {
    var s := sem.Sem.New(sys.arena)
    LdCallee(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericLdCallee" && s.CaseCount() == 1)
    steps := s.Steps()
    Assert(steps.Len() == 2 && steps[0].op == sem.StepOp.LoadCallee && steps[1].op == sem.StepOp.ReturnVal)
    Assert(steps[1].args[0].id == steps[0].result.id)
    LdLocalCellChecked(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericLdLocalCellChecked" && s.CaseCount() == 0)
    StLocalCellChecked(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericStLocalCellChecked" && s.CaseCount() == 0)
}
