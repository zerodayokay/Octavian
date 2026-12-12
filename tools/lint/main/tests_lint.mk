// Unit tests for all 15 L0 lint rules of design/15-code-standards.md section 13 (L0-02).
// Every rule is tested with planted violations covering each sub-condition of plan/L0.md L0-02
// as well as clean passing cases.

import std.fs

MakeTestLayout(a: &Arena): OutOfMemory!WorkspaceLayout from a {
    sample := "MEMBERS = [\n    (\"engine/platform\", \"oct_platform\", \"1 platform\", [\"oct_base\"], [\"windows\", \"linux\", \"vm\"], [], [], []),\n    (\"engine/heap\", \"oct_heap\", \"2 heap\", [\"oct_base\", \"oct_platform\"], [\"cage\", \"shared_mem\"], [], [], []),\n    (\"engine/front\", \"oct_front\", \"4 front end\", [\"oct_heap\"], [], [], [], []),\n    (\"engine/jit\", \"oct_jit\", \"6 compilers\", [\"oct_heap\"], [\"rt\"], [], [], []),\n    (\"engine/capi\", \"oct_capi\", \"7 API\", [], [\"capi\"], [], [], []),\n    (\"cmd/octavian\", \"oct_shell\", \"8 programs\", [], [\"hook\"], [], [], []),\n]\nMODULES = [\n    (\"oct_platform\", \"native\", \"os\", []),\n    (\"oct_platform\", \"vm\", \"vm\", [\"native\"]),\n    (\"oct_heap\", \"word\", \"word\", []),\n    (\"oct_heap\", \"cage\", \"cage\", [\"word\"]),\n    (\"oct_heap\", \"shared_mem\", \"shm\", [\"cage\"]),\n    (\"oct_heap\", \"halo\", \"halo\", [\"cage\"]),\n    (\"oct_front\", \"lumen\", \"lumen\", []),\n    (\"oct_front\", \"lumen/rows\", \"rows\", [\"lumen\"]),\n    (\"oct_front\", \"lumen/verify\", \"verify\", [\"lumen\", \"lumen/rows\"]),\n    (\"oct_jit\", \"glint\", \"glint\", []),\n    (\"oct_jit\", \"rt\", \"rt\", [\"glint\"]),\n    (\"oct_capi\", \"capi\", \"capi\", []),\n    (\"oct_shell\", \"hook\", \"hook\", []),\n]\n"
    return try ParseMakeWorkspace(a, sample)
}

MakeSrc(member: str, mod_dir: str, rel_path: str, file_name: str, is_test: bool, is_perim: bool, text: str): SourceFile from member, mod_dir, rel_path, file_name, text {
    return SourceFile(
        member: member,
        member_dir: "engine/heap",
        layer: "2 heap",
        mod_dir: mod_dir,
        rel_path: rel_path,
        file_name: file_name,
        is_test: is_test,
        is_stub: HasPrefix(text, StubMarker),
        is_perimeter: is_perim,
        text: text,
    )
}

test "rule 1 layout: unlisted module, manifest mismatch, SC10 wasm, AS13 extern/export extern/std.linux" (sys: &System) {
    layout := MakeTestLayout(sys.arena) else { Panic("oom") }

    no_asm := List[str].New(sys.arena)
    // Unlisted module fails.
    var f1 := List[Finding].New(sys.arena)
    sf1 := MakeSrc("oct_heap", "bogus", "engine/heap/bogus/bogus.mk", "bogus.mk", false, false, "export Foo(): int { return 1 }\n")
    CheckLayoutSourceFile(sys.arena, &layout, &sf1, no_asm.Items(), mut f1).Must()
    Assert(f1.Items().Len() == 1 && f1.Items()[0].rule == "layout")

    // Unlisted wasm module still fails check (1) (SC10 global name ban retired in).
    var f2 := List[Finding].New(sys.arena)
    sf2 := MakeSrc("oct_heap", "wasm_rt", "engine/heap/wasm_rt/a.mk", "a.mk", false, false, "export Foo(): int { return 1 }\n")
    CheckLayoutSourceFile(sys.arena, &layout, &sf2, no_asm.Items(), mut f2).Must()
    Assert(f2.Items().Len() == 1 && f2.Items()[0].rule == "layout")

    // AS13: OS extern outside oct_platform.native fails (including inside tests_*.mk).
    var f3 := List[Finding].New(sys.arena)
    sf3 := MakeSrc("oct_heap", "cage", "engine/heap/cage/tests_cage.mk", "tests_cage.mk", true, true, "extern VirtualAlloc(): int\n")
    CheckLayoutSourceFile(sys.arena, &layout, &sf3, no_asm.Items(), mut f3).Must()
    Assert(f3.Items().Len() == 1 && f3.Items()[0].rule == "layout")

    // AS13: std.linux import outside oct_platform.native fails.
    var f3b := List[Finding].New(sys.arena)
    sf3b := MakeSrc("oct_heap", "cage", "engine/heap/cage/cage.mk", "cage.mk", false, true, "import std.linux\n")
    CheckLayoutSourceFile(sys.arena, &layout, &sf3b, no_asm.Items(), mut f3b).Must()
    Assert(f3b.Items().Len() == 1 && f3b.Items()[0].rule == "layout")

    // AS13: export extern outside capi/rt/hook fails.
    var f4 := List[Finding].New(sys.arena)
    sf4 := MakeSrc("oct_heap", "cage", "engine/heap/cage/cage.mk", "cage.mk", false, true, "export extern BadExport(): void {}\n")
    CheckLayoutSourceFile(sys.arena, &layout, &sf4, no_asm.Items(), mut f4).Must()
    Assert(f4.Items().Len() == 1 && f4.Items()[0].rule == "layout")

    // AS13: export extern var and export extern inside oct_jit.rt pass; asm .globl in shared_mem passes.
    var f5 := List[Finding].New(sys.arena)
    sf5 := MakeSrc("oct_jit", "rt", "engine/jit/rt/rt.mk", "rt.mk", false, true, "export extern __jit_debug_register_code(): void {}\nexport extern var __jit_debug_descriptor: u64 = 0\n")
    CheckLayoutSourceFile(sys.arena, &layout, &sf5, no_asm.Items(), mut f5).Must()
    Assert(f5.Items().Len() == 0)

    var asm_syms := List[str].New(sys.arena)
    CollectAsmGlobals(sys.arena, ".globl oct_sab_load_u32 # gas comment\n", mut asm_syms).Must()
    var f6 := List[Finding].New(sys.arena)
    sf6 := MakeSrc("oct_heap", "shared_mem", "engine/heap/shared_mem/shm.mk", "shm.mk", false, true, "extern oct_sab_load_u32(): u32\n")
    CheckLayoutSourceFile(sys.arena, &layout, &sf6, asm_syms.Items(), mut f6).Must()
    Assert(f6.Items().Len() == 0)

    // Manifest check: planted c_sources in engine member fails CS35 & layout.
    var f7 := List[Finding].New(sys.arena)
    bad_pkg := "const Package = pkg.Package(\n    name: \"oct_heap\",\n    deps: [\n        pkg.Dep(name: \"oct_base\", path: \"../base\"),\n        pkg.Dep(name: \"oct_platform\", path: \"../platform\"),\n    ],\n    c_sources: [\n        pkg.CSource(path: \"bad.c\"),\n    ],\n    unsafe_modules: [\"cage\", \"shared_mem\"],\n    mk: \"0.6\",\n)\n"
    CheckSingleMemberManifest(sys.arena, &layout.members.Items()[1], "engine/heap/pkg.mk", bad_pkg, mut f7).Must()
    Assert(f7.Items().Len() >= 2)
}

test "rule 2 dag: importing later module fails for flat and dotted subpaths, earlier passes" (sys: &System) {
    layout := MakeTestLayout(sys.arena) else { Panic("oom") }

    // word (order 0) importing cage (order 1) must fail.
    var f_bad := List[Finding].New(sys.arena)
    sf_bad := MakeSrc("oct_heap", "word", "engine/heap/word/word.mk", "word.mk", false, false, "import cage\n")
    CheckDagFile(sys.arena, &layout, &sf_bad, mut f_bad).Must()
    Assert(f_bad.Items().Len() == 1 && f_bad.Items()[0].rule == "dag")

    // Dotted subpath violation: lumen (order 0) importing lumen.rows (order 1) must fail.
    var f_dot_bad := List[Finding].New(sys.arena)
    sf_dot_bad := MakeSrc("oct_front", "lumen", "engine/front/lumen/lumen.mk", "lumen.mk", false, false, "import lumen.rows\n")
    CheckDagFile(sys.arena, &layout, &sf_dot_bad, mut f_dot_bad).Must()
    Assert(f_dot_bad.Items().Len() == 1 && f_dot_bad.Items()[0].rule == "dag")

    // Dotted subpath allowed: lumen/verify (order 2) importing lumen.rows (order 1) passes.
    var f_dot_ok := List[Finding].New(sys.arena)
    sf_dot_ok := MakeSrc("oct_front", "lumen/verify", "engine/front/lumen/verify/verify.mk", "verify.mk", false, false, "import lumen.rows\nimport oct_heap.cage\n")
    CheckDagFile(sys.arena, &layout, &sf_dot_ok, mut f_dot_ok).Must()
    Assert(f_dot_ok.Items().Len() == 0)

    // cage (order 1) importing word (order 0) passes.
    var f_ok := List[Finding].New(sys.arena)
    sf_ok := MakeSrc("oct_heap", "cage", "engine/heap/cage/cage.mk", "cage.mk", false, true, "import word\n")
    CheckDagFile(sys.arena, &layout, &sf_ok, mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}

test "rule 3 unsafe-reason: missing or empty clauses fail, complete reason passes" (sys: &System) {
    var f_bad := List[Finding].New(sys.arena)
    sf_bad := MakeSrc("oct_heap", "cage", "engine/heap/cage/cage.mk", "cage.mk", false, true, "F() {\n    unsafe \"invariant: ptr is valid\" {}\n}\n")
    CheckUnsafeReasonFile(sys.arena, &sf_bad, mut f_bad).Must()
    Assert(f_bad.Items().Len() == 1 && f_bad.Items()[0].rule == "unsafe-reason")

    var f_empty := List[Finding].New(sys.arena)
    sf_empty := MakeSrc("oct_heap", "cage", "engine/heap/cage/cage.mk", "cage.mk", false, true, "F() {\n    unsafe \"invariant: ; established by: \" {}\n}\n")
    CheckUnsafeReasonFile(sys.arena, &sf_empty, mut f_empty).Must()
    Assert(f_empty.Items().Len() == 1)

    var f_ok := List[Finding].New(sys.arena)
    sf_ok := MakeSrc("oct_heap", "cage", "engine/heap/cage/cage.mk", "cage.mk", false, true, "F() {\n    unsafe \"invariant: off <= 60; established by: check above\" {}\n}\n")
    CheckUnsafeReasonFile(sys.arena, &sf_ok, mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}

test "rule 4 globals: module-level var outside L-165 places fails" (sys: &System) {
    var f_bad := List[Finding].New(sys.arena)
    sf_bad := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "var counter: int = 0\n")
    CheckGlobalsFile(sys.arena, &sf_bad, mut f_bad).Must()
    Assert(f_bad.Items().Len() == 1 && f_bad.Items()[0].rule == "globals")

    // Disallowed in oct_platform.windows (not one of the published tables of).
    var f_nat := List[Finding].New(sys.arena)
    sf_nat := MakeSrc("oct_platform", "windows", "engine/platform/windows/native.mk", "native.mk", false, true, "var bad_global: int = 0\n")
    CheckGlobalsFile(sys.arena, &sf_nat, mut f_nat).Must()
    Assert(f_nat.Items().Len() == 1 && f_nat.Items()[0].rule == "globals")

    // Allowed in oct_platform.vm.
    var f_ok := List[Finding].New(sys.arena)
    sf_ok := MakeSrc("oct_platform", "vm", "engine/platform/vm/vm.mk", "vm.mk", false, true, "var carrier_table: int = 0\n")
    CheckGlobalsFile(sys.arena, &sf_ok, mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}

test "rule 5 defect-ids: closed, refused, or unknown MKH id fails; open hole passes" (sys: &System) {
    recs := "{\"records\":[{\"id\":\"MKH-01\",\"table\":{\"mk_state_table\":\"closed at Mk 0.6.0\"}},{\"id\":\"MKH-07\",\"table\":{\"mk_state_table\":\"no change: interfaces stay bounds\"}},{\"id\":\"MKH-33\",\"table\":{\"mk_state_table\":\"refused: become covers it\"}},{\"id\":\"MKH-41\",\"table\":{\"mk_state_table\":\"merged for running task; narrowed ask open\"}}]}"
    open_holes := ParseOpenHoles(sys.arena, recs) else { Panic("oom") }
    Assert(open_holes.Items().Len() == 1 && open_holes.Items()[0] == "MKH-41")

    var f_bad := List[Finding].New(sys.arena)
    sf_bad := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "// DEFECT MKH-01: closed hole\n// DEFECT MKH-07: refused hole\n")
    CheckDefectIdsFile(sys.arena, &sf_bad, open_holes.Items(), mut f_bad).Must()
    Assert(f_bad.Items().Len() == 2 && f_bad.Items()[0].rule == "defect-ids")

    var f_ok := List[Finding].New(sys.arena)
    sf_ok := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "// DEFECT MKH-41: stack bounds\n")
    CheckDefectIdsFile(sys.arena, &sf_ok, open_holes.Items(), mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}

test "rule 6 todo: bare TODO, unregistered BUG, and malformed bugs.txt fail; valid L-214 IDs pass" (sys: &System) {
    var bad_bugs_f := List[Finding].New(sys.arena)
    _ = ParseBugIdsValidated(sys.arena, "BUG-1 | not-a-date | desc | tools\n", mut bad_bugs_f).Must()
    Assert(bad_bugs_f.Items().Len() == 1 && bad_bugs_f.Items()[0].rule == "todo")

    var ok_bugs_f := List[Finding].New(sys.arena)
    bugs := ParseBugIdsValidated(sys.arena, "# header\nBUG-7 | 2026-11-24 | sample bug | tools\n", mut ok_bugs_f).Must()
    Assert(ok_bugs_f.Items().Len() == 0)

    // Bare TODO fails.
    var f1 := List[Finding].New(sys.arena)
    sf1 := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "// TODO: fix later\n")
    CheckTodoFile(sys.arena, &sf1, bugs.Items(), mut f1).Must()
    Assert(f1.Items().Len() == 1 && f1.Items()[0].rule == "todo")

    // Unregistered BUG-99 fails (even when paired with L1-10).
    var f2 := List[Finding].New(sys.arena)
    sf2 := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "// TODO(L1-10, BUG-99): missing from bugs.txt\n")
    CheckTodoFile(sys.arena, &sf2, bugs.Items(), mut f2).Must()
    Assert(f2.Items().Len() == 1 && f2.Items()[0].rule == "todo")

    // Registered BUG-7, task L1-10, and hole MKH-41 pass.
    var f3 := List[Finding].New(sys.arena)
    sf3 := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "// TODO(BUG-7): ok\n// TODO(L1-10): ok\n// TODO(MKH-41): ok\n")
    CheckTodoFile(sys.arena, &sf3, bugs.Items(), mut f3).Must()
    Assert(f3.Items().Len() == 0)
}

test "rule 7 cage-arith: checked op, var binding, chained read, or failing Cast fails; u64/wrapping passes" (sys: &System) {
    var f_bad := List[Finding].New(sys.arena)
    sf_bad := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "F(): u32 {\n    var n: u32 = cage.ReadU32(0)\n    return n + 1\n}\n")
    CheckCageArithFile(sys.arena, &sf_bad, mut f_bad).Must()
    Assert(f_bad.Items().Len() == 1 && f_bad.Items()[0].rule == "cage-arith")

    // Chained cage read using checked arithmetic on earlier cage var must fail.
    var f_chain := List[Finding].New(sys.arena)
    sf_chain := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "F(): u32 {\n    x := cage.ReadU32(0)\n    y := cage.ReadU32(x + 1)\n    return y\n}\n")
    CheckCageArithFile(sys.arena, &sf_chain, mut f_chain).Must()
    Assert(f_chain.Items().Len() == 1 && f_chain.Items()[0].rule == "cage-arith")

    var f_cast := List[Finding].New(sys.arena)
    sf_cast := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "F(): i32 {\n    n := cage.ReadU32(0)\n    return Cast[i32](n)\n}\n")
    CheckCageArithFile(sys.arena, &sf_cast, mut f_cast).Must()
    Assert(f_cast.Items().Len() == 1 && f_cast.Items()[0].rule == "cage-arith")

    var f_ok := List[Finding].New(sys.arena)
    sf_ok := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "F(): u64 {\n    n := Cast[u64](cage.ReadU32(0))\n    return n * 8 + 16\n}\nG(): u32 {\n    n := cage.ReadU32(0)\n    return n +% 1\n}\n")
    CheckCageArithFile(sys.arena, &sf_ok, mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}

test "rule 8 trusted-get: direct access via typed or inferred TrustedTable fails, Get passes" (sys: &System) {
    no_fields := List[TrustedField].New(sys.arena)
    var f_bad := List[Finding].New(sys.arena)
    sf_bad := MakeSrc("oct_heap", "trusted", "engine/heap/trusted/trusted.mk", "trusted.mk", false, true, "F(tbl: &TrustedTable[u32], i: u32): u32 {\n    _ = tbl.Get(i)\n    return tbl.entries[i]\n}\n")
    CheckTrustedGetFile(sys.arena, &sf_bad, no_fields.Items(), mut f_bad).Must()
    Assert(f_bad.Items().Len() >= 1 && f_bad.Items()[0].rule == "trusted-get")

    var f_inf := List[Finding].New(sys.arena)
    sf_inf := MakeSrc("oct_heap", "trusted", "engine/heap/trusted/trusted.mk", "trusted.mk", false, true, "F(i: u32): u32 {\n    tbl := TrustedTable[u32].New()\n    return tbl[i]\n}\n")
    CheckTrustedGetFile(sys.arena, &sf_inf, no_fields.Items(), mut f_inf).Must()
    Assert(f_inf.Items().Len() >= 1 && f_inf.Items()[0].rule == "trusted-get")

    var f_ok := List[Finding].New(sys.arena)
    sf_ok := MakeSrc("oct_heap", "trusted", "engine/heap/trusted/trusted.mk", "trusted.mk", false, true, "F(tbl: &TrustedTable[u32], i: u32): u32 {\n    return tbl.Get(i)\n}\n")
    CheckTrustedGetFile(sys.arena, &sf_ok, no_fields.Items(), mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}

test "rule 9 no-io: single-line, multi-line, and return Io below API layer fail unless allowed" (sys: &System) {
    allowed := ParseIoAllowed(sys.arena, "oct_platform.vm.CarrierTable | L-154 dedicated carriers\n") else { Panic("oom") }

    var f_bad := List[Finding].New(sys.arena)
    sf_bad := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "export BadFn(io: Io) {}\n")
    CheckNoIoFile(sys.arena, &sf_bad, allowed.Items(), mut f_bad).Must()
    Assert(f_bad.Items().Len() == 1 && f_bad.Items()[0].rule == "no-io")

    // Multi-line function signature taking Io and return type `?Io` must both fail.
    var f_ml := List[Finding].New(sys.arena)
    sf_ml := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "export MultiBad(\n    a: &Arena,\n    io: &Io,\n) {}\nexport BadRet(): ?Io { return none }\n")
    CheckNoIoFile(sys.arena, &sf_ml, allowed.Items(), mut f_ml).Must()
    Assert(f_ml.Items().Len() == 2 && f_ml.Items()[0].rule == "no-io")

    var f_ok := List[Finding].New(sys.arena)
    sf_ok := MakeSrc("oct_platform", "vm", "engine/platform/vm/vm.mk", "vm.mk", false, true, "struct CarrierTable {\n    io: Io\n}\n")
    CheckNoIoFile(sys.arena, &sf_ok, allowed.Items(), mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}

test "rule 10 invariant-marks: source scan, panics JSON, L-319 contracts, and complete=false" (sys: &System) {
    var f_bad := List[Finding].New(sys.arena)
    sf_bad := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "F(x: int) {\n    Assert(x > 0)\n}\n")
    CheckInvariantMarksSource(sys.arena, &sf_bad, mut f_bad).Must()
    Assert(f_bad.Items().Len() == 1 && f_bad.Items()[0].rule == "invariant-marks")

    var f_ok := List[Finding].New(sys.arena)
    sf_ok := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "F(x: int) {\n    // INVARIANT HV4: x is checked by caller\n    Assert(x > 0)\n}\ntest \"in test\" {\n    Assert(1 == 1)\n}\n")
    CheckInvariantMarksSource(sys.arena, &sf_ok, mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)

    // contract test through CheckInvariantMarksFromPanicsJson using temp files.
    tmp_dir := fs.TempDir(sys.arena, sys.io).Must()
    root := JoinPath(sys.arena, tmp_dir, "oct_lint_l319_test").Must()
    mod_dir := JoinPath(sys.arena, root, "m").Must()
    fs.RemoveAll(sys.io, root) else {}
    fs.MakeDirAll(sys.io, mod_dir).Must()
    defer {
        fs.RemoveAll(sys.io, root) else {}
    }

    ok_src := "export Good(x: int): int\n    // INVARIANT V2: caller proved nonzero\n    requires x > 0\n    ensures result >= 1 // INVARIANT V2: returns x >= 1\n{\n    return x\n}\n"
    fs.WriteAll(sys.io, JoinPath(sys.arena, mod_dir, "ok.mk").Must(), ok_src.AsBytes()).Must()
    ok_json := "{\"version\":1,\"complete\":true,\"sites\":[{\"file\":\"ok.mk\",\"line\":3,\"kind\":\"contract\",\"explicit\":true,\"function\":\"Good\",\"test\":false},{\"file\":\"ok.mk\",\"line\":6,\"kind\":\"contract\",\"explicit\":true,\"function\":\"Good\",\"test\":false}]}"
    var f_jok := List[Finding].New(sys.arena)
    CheckInvariantMarksFromPanicsJson(sys.arena, sys.io, root, "m", ok_json, mut f_jok).Must()
    Assert(f_jok.Items().Len() == 0)

    bad_src := "export Bad(x: int): int\n    // INVARIANT V2: marked requires\n    requires x > 0\n    ensures result >= 1\n{\n    return x\n}\n"
    fs.WriteAll(sys.io, JoinPath(sys.arena, mod_dir, "bad.mk").Must(), bad_src.AsBytes()).Must()
    bad_json := "{\"version\":1,\"complete\":true,\"sites\":[{\"file\":\"bad.mk\",\"line\":6,\"kind\":\"contract\",\"explicit\":true,\"function\":\"Bad\",\"test\":false}]}"
    var f_jbad := List[Finding].New(sys.arena)
    CheckInvariantMarksFromPanicsJson(sys.arena, sys.io, root, "m", bad_json, mut f_jbad).Must()
    Assert(f_jbad.Items().Len() == 1 && f_jbad.Items()[0].rule == "invariant-marks")

    // complete=false must fail.
    inc_json := "{\"version\":1,\"complete\":false,\"sites\":[]}"
    var f_inc := List[Finding].New(sys.arena)
    CheckInvariantMarksFromPanicsJson(sys.arena, sys.io, root, "m", inc_json, mut f_inc).Must()
    Assert(f_inc.Items().Len() == 1 && f_inc.Items()[0].rule == "invariant-marks")
}

test "rule 11 exports: multi-line raw pointer, mk query sig JSON, aliased perimeter import, and missing doc fail" (sys: &System) {
    layout := MakeTestLayout(sys.arena) else { Panic("oom") }

    // Multi-line non-perimeter raw pointer fails.
    var acc_raw := ExportsAcc(raw_perim_exports: List[RawPerimExport].New(sys.arena), query_items: List[ExportQueryItem].New(sys.arena), findings: List[Finding].New(sys.arena))
    sf_raw := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "/// Doc.\nexport Leak(\n    p: *u8,\n) {}\n")
    CheckExportsFile(sys.arena, &sf_raw, mut acc_raw).Must()
    Assert(acc_raw.findings.Items().Len() == 1 && acc_raw.findings.Items()[0].rule == "exports")

    // Missing `///` doc comment fails.
    var acc_doc := ExportsAcc(raw_perim_exports: List[RawPerimExport].New(sys.arena), query_items: List[ExportQueryItem].New(sys.arena), findings: List[Finding].New(sys.arena))
    sf_doc := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "export NoDoc(): int { return 1 }\n")
    CheckExportsFile(sys.arena, &sf_doc, mut acc_doc).Must()
    Assert(acc_doc.findings.Items().Len() == 1 && acc_doc.findings.Items()[0].rule == "exports")

    // `mk query sig --json` payload exposing raw pointer outside perimeter fails.
    var acc_sig := ExportsAcc(raw_perim_exports: List[RawPerimExport].New(sys.arena), query_items: List[ExportQueryItem].New(sys.arena), findings: List[Finding].New(sys.arena))
    qi := ExportQueryItem(member: "oct_heap", member_dir: "engine/heap", norm_mod: "halo", item: "Leak", rel_path: "engine/heap/halo/halo.mk", line: 2, is_perimeter: false, is_internal: false, is_stub: false, suspicious: true)
    sig_json := "{\"query\":\"sig\",\"subject\":\"halo.Leak\",\"found\":true,\"answer\":[\"export Leak(p: *u8): raw.Ptr\",\"module halo\",\"/// Doc.\"]}"
    CheckExportSigJson(sys.arena, &qi, sig_json, mut acc_sig).Must()
    Assert(acc_sig.findings.Items().Len() == 1 && acc_sig.findings.Items()[0].rule == "exports")

    // Aliased import of raw-signature perimeter export by non-perimeter module fails SX4.
    var acc_p := ExportsAcc(raw_perim_exports: List[RawPerimExport].New(sys.arena), query_items: List[ExportQueryItem].New(sys.arena), findings: List[Finding].New(sys.arena))
    sf_perim := MakeSrc("oct_heap", "cage", "engine/heap/cage/cage.mk", "cage.mk", false, true, "/// Raw helper.\nexport RawAddr(): *u8 { Panic(\"x\") }\n")
    CheckExportsFile(sys.arena, &sf_perim, mut acc_p).Must()
    sf_caller := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "import c = cage\nF() { _ = c.RawAddr() }\n")
    files := [sf_perim, sf_caller]
    CheckRawPerimeterImports(sys.arena, &layout, &files, acc_p.raw_perim_exports.Items(), mut acc_p.findings).Must()
    Assert(acc_p.findings.Items().Len() == 1 && acc_p.findings.Items()[0].rule == "exports")
}

test "rule 12 gen-leaf: function in module with gen line fails, multi-line const passes" (sys: &System) {
    var f_bad := List[Finding].New(sys.arena)
    sf_bad := MakeSrc("oct_exec", "ray_gen", "engine/exec/ray_gen/ray_gen.mk", "ray_gen.mk", false, false, "import gens\ngen gens.Emit() fuel 1_000_000\nHelper(): int { return 1 }\n")
    arr_bad := [sf_bad]
    CheckGenLeafModule(sys.arena, &arr_bad, mut f_bad).Must()
    Assert(f_bad.Items().Len() == 1 && f_bad.Items()[0].rule == "gen-leaf")

    var f_ok := List[Finding].New(sys.arena)
    sf_ok := MakeSrc("oct_exec", "ray_gen", "engine/exec/ray_gen/ray_gen.mk", "ray_gen.mk", false, false, "import gens\nconst Tags: [2]int = [\n    1,\n    2,\n]\ngen gens.Emit() fuel 1_000_000\n")
    arr_ok := [sf_ok]
    CheckGenLeafModule(sys.arena, &arr_ok, mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}

test "rule 12 gen-leaf: a struct its own gen json.Codec line targets passes, any other struct fails (L-371 (a))" (sys: &System) {
    var f_ok := List[Finding].New(sys.arena)
    sf_ok := MakeSrc("oct_tool_bench", "record", "tools/bench/record/record.mk", "record.mk", false, false, "import std.json\nexport struct Row {\n    name: str\n}\nstruct Inner {\n    n: int\n}\ngen json.Codec(Row) fuel 4_000_000\ngen json.Codec(Inner) fuel 4_000_000\n")
    arr_ok := [sf_ok]
    CheckGenLeafModule(sys.arena, &arr_ok, mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)

    var f_bad := List[Finding].New(sys.arena)
    sf_bad := MakeSrc("oct_tool_bench", "record", "tools/bench/record/record.mk", "record.mk", false, false, "import std.json\nexport struct Row {\n    name: str\n}\nexport struct Other {\n    n: int\n}\ngen json.Codec(Row) fuel 4_000_000\n")
    arr_bad := [sf_bad]
    CheckGenLeafModule(sys.arena, &arr_bad, mut f_bad).Must()
    Assert(f_bad.Items().Len() == 1 && f_bad.Items()[0].rule == "gen-leaf" && f_bad.Items()[0].line == 5)
}

test "rule 13 lock-table: unmarked, unknown, or stopword lock fails; listed lock and fn param pass" (sys: &System) {
    agents_md := "## Lock hierarchy\n| Rank | Lock | Where | Taken under it | Evidence |\n|---|---|---|---|---|\n| 2 | The process code-space lock | `oct_platform.vm` | None | L-166 |\n| leaf | Carrier table | `oct_platform.vm` | Only Mk | L-154 |\n"
    rows := ParseLockTable(sys.arena, agents_md) else { Panic("oom") }

    // Unmarked lock field fails.
    var f1 := List[Finding].New(sys.arena)
    sf1 := MakeSrc("oct_platform", "vm", "engine/platform/vm/vm.mk", "vm.mk", false, true, "struct S {\n    mu: sync.Mutex\n}\n")
    CheckLockTableFile(sys.arena, &sf1, rows.Items(), mut f1).Must()
    Assert(f1.Items().Len() == 1 && f1.Items()[0].rule == "lock-table")

    // Unknown lock name and generic stopword `lock` both fail.
    var f2 := List[Finding].New(sys.arena)
    sf2 := MakeSrc("oct_platform", "vm", "engine/platform/vm/vm.mk", "vm.mk", false, true, "struct S {\n    mu1: sync.Mutex // lock nonexistent_lock\n    mu2: sync.Mutex // lock lock\n}\n")
    CheckLockTableFile(sys.arena, &sf2, rows.Items(), mut f2).Must()
    Assert(f2.Items().Len() == 2 && f2.Items()[0].rule == "lock-table")

    // A single word inside a registered name can describe several locks.
    Assert(!LockNameInTable(sys.arena, "code", rows.Items()).Must())

    // Listed lock (hyphenated or spaced) and function param `&sync.Mutex` pass.
    var f3 := List[Finding].New(sys.arena)
    sf3 := MakeSrc("oct_platform", "vm", "engine/platform/vm/vm.mk", "vm.mk", false, true, "struct S {\n    // lock carrier-table\n    mu: sync.Mutex\n}\nHelper(mu: &sync.Mutex) {}\n")
    CheckLockTableFile(sys.arena, &sf3, rows.Items(), mut f3).Must()
    Assert(f3.Items().Len() == 0)
}

test "rule 14 gen-fuel: missing, non-imported gen fuel, and non-literal const fuel fail; valid pass" (sys: &System) {
    var f1 := List[Finding].New(sys.arena)
    sf1 := MakeSrc("oct_exec", "ray_gen", "engine/exec/ray_gen/ray_gen.mk", "ray_gen.mk", false, false, "import gens\ngen gens.Emit()\n")
    CheckGenFuelFile(sys.arena, &sf1, mut f1).Must()
    Assert(f1.Items().Len() == 1 && f1.Items()[0].rule == "gen-fuel")

    var f2 := List[Finding].New(sys.arena)
    sf2 := MakeSrc("oct_exec", "ray_gen", "engine/exec/ray_gen/ray_gen.mk", "ray_gen.mk", false, false, "import gens\ngen gens.Emit() fuel LocalFuel\nconst T = Build() fuel gens.RayFuel\n")
    CheckGenFuelFile(sys.arena, &sf2, mut f2).Must()
    Assert(f2.Items().Len() == 2 && f2.Items()[0].rule == "gen-fuel")

    var f3 := List[Finding].New(sys.arena)
    sf3 := MakeSrc("oct_exec", "ray_gen", "engine/exec/ray_gen/ray_gen.mk", "ray_gen.mk", false, false, "import gens\ngen gens.Emit() fuel 10_000_000\ngen gens.Emit2() fuel gens.RayFuel\nconst T = Build() fuel 500 section \".ro\"\n")
    CheckGenFuelFile(sys.arena, &sf3, mut f3).Must()
    Assert(f3.Items().Len() == 0)
}

test "rule 15 module-tests: implemented module without real test block fails, with test block passes" (sys: &System) {
    var f_bad := List[Finding].New(sys.arena)
    sf_impl := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "/// Implemented.\nexport Foo(): int { return 1 }\n")
    sf_fake := MakeSrc("oct_heap", "halo", "engine/heap/halo/tests_halo.mk", "tests_halo.mk", true, false, "// test \"commented out\" {}\n")
    arr_bad := [sf_impl, sf_fake]
    CheckModuleTests(sys.arena, "oct_heap", "halo", &arr_bad, mut f_bad).Must()
    Assert(f_bad.Items().Len() == 1 && f_bad.Items()[0].rule == "module-tests")

    var f_ok := List[Finding].New(sys.arena)
    sf_test := MakeSrc("oct_heap", "halo", "engine/heap/halo/tests_halo.mk", "tests_halo.mk", true, false, "test \"ok\" { Assert(true) }\n")
    arr_ok := [sf_impl, sf_test]
    CheckModuleTests(sys.arena, "oct_heap", "halo", &arr_ok, mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}
