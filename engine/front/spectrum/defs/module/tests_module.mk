// Why: verify that all defs/module definitions record valid Sem and expected fallback names.
//
// What: unit test exercising LdModuleVar, StModuleVar, ImportMeta, DynamicImport, and ImportCell.
//
// How: builds each definition and checks error-free Sem recording and fallback names.

import spectrum.sem

test "defs/module builds all 4 L3-stub module definitions cleanly" (sys: &System) {
    Assert(Layer() >= 1)
    var s := sem.Sem.New(sys.arena)
    LdModuleVar(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericLdModuleVar")
    StModuleVar(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericStModuleVar")
    ImportMeta(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericImportMeta")
    DynamicImport(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericDynamicImport")
    ImportCell(mut s)
    Assert(!s.Failed() && s.Fallback() == "GenericLdCellChecked")
}
