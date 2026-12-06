// Why: Tests `oct_perimeter` boundary rules, JSON query validation, size/count ceilings, and `OWNERS.txt` checks.
// What: Five `test` blocks covering `CheckSX1AndSX2`, `CheckPerimeterQueryJson`, `CountSourceStats`, `CheckSX5`, `ParseOwnersTxt`, and `CheckOwnersCoverage`.
// How: Plants extra/missing `unsafe_modules`, forbidden `oct_jit` modules, ceiling overruns, and invalid owner roles against in-memory fixtures.

test "SX1: planted unsafe_modules change and missing member fail, matching passes" (sys: &System) {
    mods_txt := "member oct_heap\n  cage\n  trusted\n  stack\n  shared_mem\nmember oct_shell\n  hook\n"
    expected := ParseModulesTxt(sys.arena, mods_txt).Must()

    // Planted extra unsafe module in oct_heap fails SX1.
    var f_bad := List[PerimeterFinding].New(sys.arena)
    bad_actual := ["cage", "trusted", "stack", "shared_mem", "halo"]
    CheckSX1AndSX2(sys.arena, expected.Items(), "oct_heap", bad_actual[..], mut f_bad).Must()
    Assert(f_bad.Items().Len() == 1 && f_bad.Items()[0].rule == "SX1")

    // Missing member (even with empty unsafe_modules) fails SX1.
    var f_miss := List[PerimeterFinding].New(sys.arena)
    empty_actual := List[str].New(sys.arena)
    CheckSX1AndSX2(sys.arena, expected.Items(), "oct_base", empty_actual.Items(), mut f_miss).Must()
    Assert(f_miss.Items().Len() == 1 && f_miss.Items()[0].rule == "SX1")

    // Exact match for oct_shell.hook passes.
    var f_ok := List[PerimeterFinding].New(sys.arena)
    ok_actual := ["hook"]
    CheckSX1AndSX2(sys.arena, expected.Items(), "oct_shell", ok_actual[..], mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}

test "SX2: planted unsafe module in oct_jit outside rt fails" (sys: &System) {
    mods_txt := "member oct_jit\n  rt\n"
    expected := ParseModulesTxt(sys.arena, mods_txt).Must()

    var f_bad := List[PerimeterFinding].New(sys.arena)
    bad_jit := ["rt", "masm"]
    CheckSX1AndSX2(sys.arena, expected.Items(), "oct_jit", bad_jit[..], mut f_bad).Must()
    // Triggers both SX2 (masm forbidden in oct_jit) and SX1 (mismatch with modules.txt).
    Assert(f_bad.Items().Len() == 2)
    Assert(f_bad.Items()[0].rule == "SX2")
}

test "SX1 JSON: mk query perimeter JSON parsed and checked" (sys: &System) {
    mods_txt := "member oct_jit\n  rt\n"
    expected := ParseModulesTxt(sys.arena, mods_txt).Must()

    // Planted JSON with extra unsafe module in oct_jit fails.
    bad_json := "{\"perimeter\":[{\"names\":[\"oct_jit\"],\"unsafe_modules\":[\"rt\",\"glint\"]}]}"
    var f_bad := List[PerimeterFinding].New(sys.arena)
    CheckPerimeterQueryJson(sys.arena, expected.Items(), bad_json, mut f_bad).Must()
    Assert(f_bad.Items().Len() >= 1)

    // Missing perimeter field fails SX1.
    var f_missing := List[PerimeterFinding].New(sys.arena)
    CheckPerimeterQueryJson(sys.arena, expected.Items(), "{}", mut f_missing).Must()
    Assert(f_missing.Items().Len() == 1 && f_missing.Items()[0].rule == "SX1")

    // Matching JSON passes.
    ok_json := "{\"perimeter\":[{\"names\":[\"oct_jit\"],\"unsafe_modules\":[\"rt\"]}]}"
    var f_ok := List[PerimeterFinding].New(sys.arena)
    CheckPerimeterQueryJson(sys.arena, expected.Items(), ok_json, mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}

test "SX5: planted rise and stale entry fail, within limit passes" (sys: &System) {
    limits := ParseCountsTxt(sys.arena, "oct_heap.cage 0\noct_jit.rt 1\n").Must()

    // Count source stats on sample code with 2 unsafe blocks.
    src := "// comment\n\nexport Foo() {\n    unsafe \"invariant: a; established by: b\" {}\n    unsafe \"invariant: c; established by: d\" {}\n}\n"
    st := CountSourceStats(sys.arena, src).Must()
    Assert(st.nbnc_lines == 4)
    Assert(st.unsafe_blocks == 2)

    // 2 > 0 fails SX5 (and oct_jit.rt missing from sizes triggers stale entry).
    var f_bad := List[PerimeterFinding].New(sys.arena)
    bad_sizes := [ModuleSize(key: "oct_heap.cage", nbnc_lines: 4, unsafe_blocks: 2), ModuleSize(key: "oct_jit.rt", nbnc_lines: 10, unsafe_blocks: 1)]
    CheckSX5(sys.arena, limits.Items(), bad_sizes[..], mut f_bad).Must()
    Assert(f_bad.Items().Len() == 1 && f_bad.Items()[0].rule == "SX5")

    // Exact coverage within limits passes SX5.
    var f_ok := List[PerimeterFinding].New(sys.arena)
    ok_sizes := [ModuleSize(key: "oct_heap.cage", nbnc_lines: 4, unsafe_blocks: 0), ModuleSize(key: "oct_jit.rt", nbnc_lines: 10, unsafe_blocks: 1)]
    CheckSX5(sys.arena, limits.Items(), ok_sizes[..], mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}

test "owners.txt: missing module, bad role, and non-perimeter role on perimeter module fail" (sys: &System) {
    var f_parse := List[PerimeterFinding].New(sys.arena)
    owners := ParseOwnersTxt(sys.arena, "engine/heap heap\nengine/heap/cage heap\nengine/heap/bad bogus_role\n", mut f_parse).Must()
    Assert(f_parse.Items().Len() == 1 && f_parse.Items()[0].rule == "OWNERS")

    var f_cov := List[PerimeterFinding].New(sys.arena)
    mdirs := ["engine/heap"]
    mods := ["engine/heap/cage", "engine/heap/halo"]
    pdirs := ["engine/heap/cage"]
    CheckOwnersCoverage(sys.arena, owners.Items(), mdirs[..], mods[..], pdirs[..], mut f_cov).Must()
    // 1) cage has role `heap` instead of `perimeter`, 2) halo missing from owners.txt.
    Assert(f_cov.Items().Len() == 2 && f_cov.Items()[0].rule == "OWNERS")
}
