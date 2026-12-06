// Why: Tests the built-in `oct_tsconf` TypeScript/TSX/Lumen conformance suite and file-extension classification.
// What: Two `test` blocks exercising `AppendBuiltinCorpus`, `RunSuite`, and `SourceKindForPath`.
// How: Asserts 100% pass rate with zero failures across at least 40 compiled and verified code records.

import oct_front.prism

test "oct_tsconf built-in TS, TSX, and O05A Lumen+Verify conformance suite passes 100%" (sys: &System) {
    a := sys.arena
    var cases := List[ConfCase].New(a)
    AppendBuiltinCorpus(a, mut cases) else {
        Assert(false)
        return
    }
    Assert(cases.Len() >= 40)
    rep := RunSuite(a, cases.Items()) else {
        Assert(false)
        return
    }
    for fl in rep.failures.Items() {
        sys.PrintErr("tsconf failure {n}: {d}\n", (n: fl.name, d: fl.detail)) else {}
    }
    Assert(rep.failed == 0)
    Assert(rep.passed == cases.Len())
    Assert(rep.records_verified >= 40)
}

test "oct_tsconf SourceKindForPath classifies TS, TSX, and JS extensions" (sys: &System) {
    _ = sys
    ts_k := SourceKindForPath("a/b.ts").Must()
    Assert(ts_k.kind == prism.SourceKind.TypeScript && ts_k.goal == prism.ParseGoal.ScriptGoal)
    mts_k := SourceKindForPath("m.mts").Must()
    Assert(mts_k.kind == prism.SourceKind.TypeScriptModule && mts_k.goal == prism.ParseGoal.ModuleGoal)
    tsx_k := SourceKindForPath("ui/App.tsx").Must()
    Assert(tsx_k.kind == prism.SourceKind.Tsx && tsx_k.goal == prism.ParseGoal.ScriptGoal)
    mtsx_k := SourceKindForPath("ui/App.mtsx").Must()
    Assert(mtsx_k.kind == prism.SourceKind.TsxModule && mtsx_k.goal == prism.ParseGoal.ModuleGoal)
    Assert(SourceKindForPath("README.md").IsNone())
}
