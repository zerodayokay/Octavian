// Why: Tests `IsRawTypeInSignature` and `CheckExportsFile` handling of flow clauses vs raw pointer types.
// What: One `test` block verifying `*into` flow clauses are not misclassified as raw `*T` pointer parameters.
// How: Runs `CheckExportsFile` on signatures with multiple flow clauses and raw pointer parameters.

test "exports SX4: a second flow clause `*name into x` is not a raw pointer, a raw pointer parameter is" (sys: &System) {
    // The shape of tools/bench/main/counts.mk's CompareCounts: two flow clauses, the second after a comma.
    flow := "export CompareCounts(a: &Arena, base: &CountFile, head: &CountFile): OutOfMemory!List[CountDiff] from a, base, head *base into a, *head into a {"
    Assert(!IsRawTypeInSignature(flow, ""))
    // A raw pointer parameter after a comma is still found, and so is one in a signature with a flow clause.
    Assert(IsRawTypeInSignature("export Leak(n: int, p: *u8) {", ""))
    Assert(IsRawTypeInSignature("export Leak(a: &Arena, p: *into): str from a *a into a {", ""))
    Assert(IsRawTypeInSignature("export Leak(a: &Arena, p: *u8): str from a, *a into a {", ""))

    // Through the file rule: the flow clauses give no finding, the raw parameter gives one.
    var acc_ok := ExportsAcc(raw_perim_exports: List[RawPerimExport].New(sys.arena), query_items: List[ExportQueryItem].New(sys.arena), findings: List[Finding].New(sys.arena))
    sf_ok := MakeSrc("oct_bench", "main", "tools/bench/main/counts.mk", "counts.mk", false, false, "/// Doc.\nexport CompareCounts(a: &Arena, base: &CountFile, head: &CountFile): OutOfMemory!List[CountDiff] from a, base, head *base into a, *head into a {\n    return List[CountDiff].New(a)\n}\n")
    CheckExportsFile(sys.arena, &sf_ok, mut acc_ok).Must()
    Assert(acc_ok.findings.Items().Len() == 0)

    var acc_raw := ExportsAcc(raw_perim_exports: List[RawPerimExport].New(sys.arena), query_items: List[ExportQueryItem].New(sys.arena), findings: List[Finding].New(sys.arena))
    sf_raw := MakeSrc("oct_bench", "main", "tools/bench/main/counts.mk", "counts.mk", false, false, "/// Doc.\nexport Leak(n: int, p: *u8) {}\n")
    CheckExportsFile(sys.arena, &sf_raw, mut acc_raw).Must()
    Assert(acc_raw.findings.Items().Len() == 1 && acc_raw.findings.Items()[0].rule == "exports")
}
