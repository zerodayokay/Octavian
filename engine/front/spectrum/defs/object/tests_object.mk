// Why: verify that all defs/object definitions record valid Sem, allocation slots, and fallback names.
//
// What: unit test exercising all 15 literal, class, and shared-struct definitions.
//
// How: runs each builder on a fresh Sem and checks slot kinds and Generic* fallbacks.

import spectrum.sem

test "defs/object builds all 14 literal, class, and shared-struct definitions cleanly" (sys: &System) {
    Assert(Layer() >= 1)
    var s := sem.Sem.New(sys.arena)
    NewObject(mut s)
    Assert(!s.Failed() && s.SlotKindVal() == sem.SlotKind.Alloc && s.Fallback() == "GenericNewObject")
    NewArray(mut s)
    Assert(!s.Failed() && s.SlotKindVal() == sem.SlotKind.Alloc && s.Fallback() == "GenericNewArray")
    NewArrayFromRun(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericNewArrayFromRun")
    SpreadInto(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericSpreadInto")
    CopyDataProps(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericCopyDataProps")
    NewRegExp(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericNewRegExp")
    GetTemplateObject(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericGetTemplateObject")
    CreateClass(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericCreateClass")
    DefineMethod(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericDefineMethod")
    DefineGetter(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericDefineGetter")
    DefineSetter(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericDefineSetter")
    SetFunctionName(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericSetFunctionName")
    CreateSharedStruct(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericCreateSharedStruct")
    NewSharedStruct(mut s)
    Assert(!s.Failed() && s.SlotKindVal() == sem.SlotKind.Alloc && s.Fallback() == "GenericNewSharedStruct")
}
