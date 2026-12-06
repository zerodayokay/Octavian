// Why: Verifies that `RunT1` executes `RunHeliosRulesCheck` directly after the dev build and that `oct_helios_rules --check` detects drifted matcher code.
// What: One `test` block checking `runner.mk` wiring, missing-executable failure handling, live workspace pass, and drifted `matcher.mk` rejection.
// How: Inspects `tools/ci/main/runner.mk` source order and runs `oct_helios_rules` against both the committed workspace and a mutated scratch copy.

import std.fs

test "T1 runner wires RunHeliosRulesCheck right after the dev build and executes oct_helios_rules --check" (sys: &System) {
    root := FindTestWorkspaceRoot(sys.io).Must()
    abs_root := fs.Absolute(sys.arena, sys.io, root).Must()

    // 1. Verify runner.mk calls RunHeliosRulesCheck right after `mk build ./... (dev)` in RunT1.
    runner_path := JoinPath(sys.arena, abs_root, "tools/ci/main/runner.mk").Must()
    runner_text := fs.ReadText(sys.arena, sys.io, runner_path).Must()
    dev_step := "if !(try RunStepInDir(sys, \"mk build ./... (dev)\", dev_dir, bld_dev[..])) { return false }"
    rules_step := "if !(try RunHeliosRulesCheck(sys, dev_dir, abs_root)) { return false }"
    dev_pos := FindSub(runner_text, dev_step, 0)
    rules_pos := FindSub(runner_text, rules_step, 0)
    Assert(dev_pos >= 0 && rules_pos > dev_pos)
    // Confirm no other RunStepInDir sits between the dev build and RunHeliosRulesCheck.
    next_step := FindSub(runner_text, "RunStepInDir(", dev_pos + dev_step.Len())
    Assert(next_step < 0 || rules_pos < next_step)

    // 2. Missing executable fails cleanly without panicking (G1).
    tmp_root := fs.TempDir(sys.arena, sys.io).Must()
    scratch := sys.arena.Fmt("{t}/oct_ci_test_helios_rules_step", (t: tmp_root)).Must()
    fs.RemoveAll(sys.io, scratch) else {}
    dev_dir := JoinPath(sys.arena, scratch, "dev").Must()
    drifted_root := JoinPath(sys.arena, scratch, "drifted").Must()
    fs.MakeDirAll(sys.io, dev_dir).Must()
    fs.MakeDirAll(sys.io, JoinPath(sys.arena, drifted_root, "engine/jit/data/helios").Must()).Must()
    fs.MakeDirAll(sys.io, JoinPath(sys.arena, drifted_root, "tests/proofs").Must()).Must()
    fs.MakeDirAll(sys.io, JoinPath(sys.arena, drifted_root, "engine/jit/helios").Must()).Must()
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }

    Assert(!RunHeliosRulesCheck(sys, dev_dir, abs_root).Must())

    // 3. Build oct_helios_rules into scratch/dev and check the committed workspace passes.
    mk_exe := ResolvePinnedMk(sys, root).Must().Must()
    abs_mk := fs.Absolute(sys.arena, sys.io, mk_exe).Must()
    rules_pkg := JoinPath(sys.arena, abs_root, "tools/helios_rules").Must()
    bld := [abs_mk, "build", rules_pkg]
    Assert(RunQuietInDir(sys, dev_dir, bld[..]).Must())
    Assert(RunHeliosRulesCheck(sys, dev_dir, abs_root).Must())

    // 4. Drifted matcher.mk in a scratch root fails RunHeliosRulesCheck.
    rel_files := [
        "engine/jit/data/helios/ir.rules",
        "engine/jit/data/helios/fuzz-only.txt",
        "tests/proofs/cache.txt",
    ]
    for rel in rel_files {
        src := fs.ReadBytes(sys.arena, sys.io, JoinPath(sys.arena, abs_root, rel).Must()).Must()
        fs.WriteAll(sys.io, JoinPath(sys.arena, drifted_root, rel).Must(), src).Must()
    }
    matcher_src := fs.ReadText(sys.arena, sys.io, JoinPath(sys.arena, abs_root, "engine/jit/helios/matcher.mk").Must()).Must()
    drifted_matcher := sys.arena.Fmt("{m}\n// drifted\n", (m: matcher_src)).Must()
    fs.WriteAll(sys.io, JoinPath(sys.arena, drifted_root, "engine/jit/helios/matcher.mk").Must(), drifted_matcher.AsBytes()).Must()
    Assert(!RunHeliosRulesCheck(sys, dev_dir, drifted_root).Must())
}
