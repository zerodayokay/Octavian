// Why: Verifies G1 fuzz-target table validation, `testing.Fuzz` conventions, `mk query stack` JSON bounds checking, and end-to-end `RunG1Check`.
// What: Four `test` blocks covering `CheckG1StaticTables`, `CheckFuzzConvention`, `CheckStackQueryJson`, and `RunG1Check`.
// How: Tests synthetic bounded, depth-bounded, audited, and unbounded stack reports alongside live `mk query stack` execution on the workspace and planted broken scratch roots.

import std.fs

test "G1 static tables reject missing testing.Fuzz or missing stack audit row (AES 2f)" (sys: &System) {
    // 1. Valid active target + audit row passes static checks.
    t_ok := "coll | engine/base | coll | FuzzColl | coll | engine/base/testdata/fuzz/coll | L1 | L1-08 | active\nparse | engine/front | prism | FuzzParse | parse | engine/front/testdata/fuzz/parse | L1 | L1-44 | planned\n"
    a_ok := "coll | engine/base | coll.FuzzColl | audited | 9 | Interface dispatch over fixed heap\n"
    var f_ok := List[CiFinding].New(sys.arena)
    _ = CheckG1StaticTables(sys.arena, t_ok, a_ok, mut f_ok).Must()
    Assert(f_ok.Len() == 0)

    // 2. Planted active target without a stack audit row MUST fail (AES 2f).
    t_planted := "coll | engine/base | coll | FuzzColl | coll | engine/base/testdata/fuzz/coll | L1 | L1-08 | active\ncharCodeAt | engine/object | string | FuzzCharCodeAt | charCodeAt | engine/object/testdata/fuzz/charCodeAt | L1 | L1-28 | active\n"
    var f_no_audit := List[CiFinding].New(sys.arena)
    _ = CheckG1StaticTables(sys.arena, t_planted, a_ok, mut f_no_audit).Must()
    Assert(f_no_audit.Len() == 1)
    Assert(ContainsSub(f_no_audit[0].detail, "charCodeAt") && ContainsSub(f_no_audit[0].detail, "stack-audit.txt"))

    // 3. Convention checker accepts matching `<fn>(data: []u8)` + `test "<name>" { testing.Fuzz(<fn>) }`,
    //    and rejects when either is missing (AES 2f).
    row := FuzzTargetRow(
        target: "coll",
        member_dir: "engine/base",
        module: "coll",
        fuzz_fn: "FuzzColl",
        test_name: "coll",
        corpus_dir: "engine/base/testdata/fuzz/coll",
        due_milestone: "L1",
        due_task: "L1-08",
        active: true,
    )
    good_names := ["fuzz.mk", "tests_coll.mk"]
    good_texts := [
        "export FuzzColl(data: []u8) {\n    _ = data.Len()\n}\n",
        "test \"coll\" {\n    testing.Fuzz(FuzzColl)\n}\n",
    ]
    var f_conv_ok := List[CiFinding].New(sys.arena)
    CheckModuleFuzzConvention(sys.arena, &row, good_names[..], good_texts[..], mut f_conv_ok).Must()
    Assert(f_conv_ok.Len() == 0)

    missing_test_texts := [
        "export FuzzColl(data: []u8) {\n    _ = data.Len()\n}\n",
        "test \"other\" {\n    Assert(true)\n}\n",
    ]
    var f_conv_bad := List[CiFinding].New(sys.arena)
    CheckModuleFuzzConvention(sys.arena, &row, good_names[..], missing_test_texts[..], mut f_conv_bad).Must()
    Assert(f_conv_bad.Len() == 1)
    Assert(ContainsSub(f_conv_bad[0].detail, "testing.Fuzz(FuzzColl)"))

    missing_fn_texts := [
        "// no fuzz fn here\n",
        "test \"coll\" {\n    testing.Fuzz(FuzzColl)\n}\n",
    ]
    var f_conv_nofn := List[CiFinding].New(sys.arena)
    CheckModuleFuzzConvention(sys.arena, &row, good_names[..], missing_fn_texts[..], mut f_conv_nofn).Must()
    Assert(f_conv_nofn.Len() == 1)
    Assert(ContainsSub(f_conv_nofn[0].detail, "FuzzColl"))

    // Single-line test block and multi-line wrapped FuzzColl signature must both pass.
    multiline_texts := [
        "export FuzzColl(\n    data: []u8,\n) {\n    _ = data.Len()\n}\n",
        "test \"coll\" { testing.Fuzz(FuzzColl) }\n",
    ]
    var f_conv_multi := List[CiFinding].New(sys.arena)
    CheckModuleFuzzConvention(sys.arena, &row, good_names[..], multiline_texts[..], mut f_conv_multi).Must()
    Assert(f_conv_multi.Len() == 0)
}

test "G1 stack query JSON validator enforces bounded, audited, recursion, and frame caps" (sys: &System) {
    ok_b := "{\"query\":\"stack\",\"subject\":\"word.FuzzBoxing\",\"found\":true,\"answer\":[\"bounded: no recursion and no indirect call\",\"deepest direct chain: 5 frame(s): FuzzBoxing\"],\"truncated\":0}"
    var f1 := List[CiFinding].New(sys.arena)
    CheckStackQueryJson(sys.arena, "boxing", ok_b, "bounded", 5, mut f1).Must()
    Assert(f1.Len() == 0)

    // Helper name containing 'Cycle' in deepest direct chain must not false-positive.
    ok_cycle_name := "{\"query\":\"stack\",\"subject\":\"word.FuzzBoxing\",\"found\":true,\"answer\":[\"bounded: no recursion and no indirect call\",\"deepest direct chain: 3 frame(s): FuzzBoxing -> CheckCycle\"],\"truncated\":0}"
    var f1b := List[CiFinding].New(sys.arena)
    CheckStackQueryJson(sys.arena, "boxing", ok_cycle_name, "bounded", 5, mut f1b).Must()
    Assert(f1b.Len() == 0)

    not_found := "{\"query\":\"stack\",\"subject\":\"missing\",\"found\":false,\"answer\":[\"no item\"],\"truncated\":0}"
    var f2 := List[CiFinding].New(sys.arena)
    CheckStackQueryJson(sys.arena, "missing", not_found, "bounded", 5, mut f2).Must()
    Assert(f2.Len() == 1)

    // Real mk query stack recursion output.
    rec_json := "{\"query\":\"stack\",\"subject\":\"r\",\"found\":true,\"answer\":[\"no static bound: recursion r -> r\"],\"truncated\":0}"
    var f3 := List[CiFinding].New(sys.arena)
    CheckStackQueryJson(sys.arena, "r", rec_json, "audited", 10, mut f3).Must()
    Assert(f3.Len() >= 1 && ContainsSub(f3[0].detail, "no static bound: recursion r -> r"))
}

test "G1 stack query JSON validator accepts depth-bounded recursion and refuses every unbounded form (MKH-180)" (sys: &System) {
    // The bounded header when a depth parameter bounds each recursion,
    // with its `depth-bounded recursion` lines, passes a `bounded` row; the words "recursion" and "cycle" in them are
    // not a finding.
    depth_b := "{\"query\":\"stack\",\"subject\":\"p.F\",\"found\":true,\"answer\":[\"bounded: no indirect call in the 7 function(s) F reaches, and a depth parameter bounds each of its 1 recursion(s)\",\"deepest direct chain: 260 frame(s): F -> Parse (depth-bounded, 256 frames)\",\"frame sizes are known after code generation (mk build); the bound here is in calls\",\"depth-bounded recursion Parse -> Parse: depth (u8) falls around every cycle, at most 256 frame(s)\"],\"truncated\":0}"
    var fb := List[CiFinding].New(sys.arena)
    CheckStackQueryJson(sys.arena, "p", depth_b, "bounded", 300, mut fb).Must()
    Assert(fb.Len() == 0)
    // The frame cap counts the bounded recursion at its bound.
    var fb_cap := List[CiFinding].New(sys.arena)
    CheckStackQueryJson(sys.arena, "p", depth_b, "bounded", 259, mut fb_cap).Must()
    Assert(fb_cap.Len() == 1 && ContainsSub(fb_cap[0].detail, "(260)"))

    // numconv's shape: indirect calls and depth-bounded recursions pass an `audited` row and fail a `bounded` one.
    ind := "{\"query\":\"stack\",\"subject\":\"num.FuzzNumconv\",\"found\":true,\"answer\":[\"no static bound: 8 indirect call(s), first std/core/mem_internal.mk:31\",\"deepest direct chain: 1295 frame(s): FuzzNumconv -> NumconvRunFixed -> ...\",\"depth-bounded recursion Karatsuba -> Karatsuba: depth (u8) falls around every cycle, at most 512 frame(s)\"],\"truncated\":4}"
    var fa := List[CiFinding].New(sys.arena)
    CheckStackQueryJson(sys.arena, "numconv", ind, "audited", 1400, mut fa).Must()
    Assert(fa.Len() == 0)
    var fa_b := List[CiFinding].New(sys.arena)
    CheckStackQueryJson(sys.arena, "numconv", ind, "bounded", 1400, mut fa_b).Must()
    Assert(fa_b.Len() == 1 && ContainsSub(fa_b[0].detail, "strictly"))

    // Planted unbounded outputs fail even an `audited` row: a recursion no depth parameter bounds, a cut walk, and an
    // unbounded recursion beside indirect calls.
    cut := "{\"query\":\"stack\",\"subject\":\"c\",\"found\":true,\"answer\":[\"no static bound: the walk stopped at 4096 functions\"],\"truncated\":0}"
    var fc := List[CiFinding].New(sys.arena)
    CheckStackQueryJson(sys.arena, "c", cut, "audited", 10, mut fc).Must()
    Assert(fc.Len() >= 1 && ContainsSub(fc[0].detail, "the walk stopped"))
    both := "{\"query\":\"stack\",\"subject\":\"m\",\"found\":true,\"answer\":[\"no static bound: 2 indirect call(s), first a.mk:1\",\"no static bound: recursion A -> B -> A\",\"deepest direct chain: 4 frame(s): m\"],\"truncated\":0}"
    var fm := List[CiFinding].New(sys.arena)
    CheckStackQueryJson(sys.arena, "m", both, "audited", 10, mut fm).Must()
    Assert(fm.Len() == 1 && ContainsSub(fm[0].detail, "recursion A -> B -> A"))

    // An answer with neither header nor chain (a subject that is no function) is named as such, not as indirect calls.
    none_fn := "{\"query\":\"stack\",\"subject\":\"p.K\",\"found\":true,\"answer\":[\"p.K is not a function\"],\"truncated\":0}"
    var fn_b := List[CiFinding].New(sys.arena)
    CheckStackQueryJson(sys.arena, "k", none_fn, "bounded", 10, mut fn_b).Must()
    Assert(fn_b.Len() == 2 && ContainsSub(fn_b[0].detail, "summary") && ContainsSub(fn_b[1].detail, "no deepest direct chain"))
}

test "G1 end-to-end RunG1Check passes real workspace and fails on planted missing target or audit (AES 2f)" (sys: &System) {
    root := FindTestWorkspaceRoot(sys.io).Must()
    mk_exe := ResolvePinnedMk(sys, root).Must().Must()
    abs_mk := fs.Absolute(sys.arena, sys.io, mk_exe).Must()
    abs_root := fs.Absolute(sys.arena, sys.io, root).Must()

    // 1. Real workspace passes RunG1Check (including live `mk query stack` calls).
    Assert(RunG1Check(sys, abs_mk, abs_root).Must())

    // 2. Planted scratch workspace where an active target lacks `testing.Fuzz` or lacks an audit row MUST fail.
    tmp_root := fs.TempDir(sys.arena, sys.io).Must()
    scratch := sys.arena.Fmt("{t}/oct_ci_test_g1_planted", (t: tmp_root)).Must()
    fs.RemoveAll(sys.io, scratch) else {}
    fuzz_dir := JoinPath(sys.arena, scratch, "tools/fuzz").Must()
    mod_dir := JoinPath(sys.arena, scratch, "engine/sample/mod").Must()
    corp_dir := JoinPath(sys.arena, scratch, "engine/sample/testdata/fuzz/sample").Must()
    fs.MakeDirAll(sys.io, fuzz_dir).Must()
    fs.MakeDirAll(sys.io, mod_dir).Must()
    fs.MakeDirAll(sys.io, corp_dir).Must()
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }

    pkg_mk := "const Package = pkg.Package(\n    name: \"oct_sample\",\n    mk: \"0.6\",\n)\n"
    mod_mk := "export FuzzSample(data: []u8) {\n    _ = data.Len()\n}\n"
    test_mk := "test \"sample_without_fuzz\" {\n    Assert(true)\n}\n"
    fs.WriteAll(sys.io, JoinPath(sys.arena, scratch, "engine/sample/pkg.mk").Must(), pkg_mk.AsBytes()).Must()
    fs.WriteAll(sys.io, JoinPath(sys.arena, mod_dir, "mod.mk").Must(), mod_mk.AsBytes()).Must()
    fs.WriteAll(sys.io, JoinPath(sys.arena, mod_dir, "tests_mod.mk").Must(), test_mk.AsBytes()).Must()
    fs.WriteAll(sys.io, JoinPath(sys.arena, corp_dir, "seed0").Must(), b"abc").Must()

    // Case A: active target missing `testing.Fuzz(FuzzSample)` fails RunG1Check.
    targets_a := "sample | engine/sample | mod | FuzzSample | sample | engine/sample/testdata/fuzz/sample | L1 | L1-95 | active\n"
    audits_a := "sample | engine/sample | mod.FuzzSample | bounded | 4 | sample bounded\n"
    fs.WriteAll(sys.io, JoinPath(sys.arena, fuzz_dir, "targets.txt").Must(), targets_a.AsBytes()).Must()
    fs.WriteAll(sys.io, JoinPath(sys.arena, fuzz_dir, "stack-audit.txt").Must(), audits_a.AsBytes()).Must()
    Assert(!RunG1Check(sys, abs_mk, scratch).Must())

    // Case B: active target with valid `testing.Fuzz` but missing stack-audit.txt row fails RunG1Check.
    test_mk_ok := "test \"sample\" {\n    testing.Fuzz(FuzzSample)\n}\n"
    fs.WriteAll(sys.io, JoinPath(sys.arena, mod_dir, "tests_mod.mk").Must(), test_mk_ok.AsBytes()).Must()
    fs.WriteAll(sys.io, JoinPath(sys.arena, fuzz_dir, "stack-audit.txt").Must(), b"# empty\n").Must()
    Assert(!RunG1Check(sys, abs_mk, scratch).Must())

    // Case C: active target with valid `testing.Fuzz`, valid corpus, AND valid `mk query stack` audit row passes!
    fs.WriteAll(sys.io, JoinPath(sys.arena, fuzz_dir, "stack-audit.txt").Must(), audits_a.AsBytes()).Must()
    Assert(RunG1Check(sys, abs_mk, scratch).Must())
}
