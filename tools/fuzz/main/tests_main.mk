// Why: Tests `oct_fuzzdrive` CLI argument parsing and live workspace fuzz registry validation.
// What: `FindRoot` and one `test` block checking `ParseRootArg`, `VerifyFuzzRegistry`, `ParseTargetsTxt`, and `ParseReplayArgs`.
// How: Verifies `--root` parsing errors, checks that active workspace targets pass registry/corpus validation, and tests `replay` flag parsing.

import drive
import std.fs

FindRoot(io: Io): ?str {
    cands := [".", "..", "../.."]
    for c in cands {
        probe := if c == "." { "tools/fuzz/targets.txt" } else if c == ".." { "../tools/fuzz/targets.txt" } else { "../../tools/fuzz/targets.txt" }
        match fs.Stat(io, probe) {
            ok(_) { return some(c) }
            err(_) {}
        }
    }
    return none
}

test "oct_fuzzdrive CLI parsing and registry validation pass on workspace" (sys: &System) {
    _ = drive.Layer()
    empty_args := ["unused"]
    Assert(ParseRootArg(empty_args[0..0]).Must() == ".")
    r_args := ["--root", "alt"]
    Assert(ParseRootArg(r_args[..]).Must() == "alt")
    eq_args := ["--root=alt2"]
    Assert(ParseRootArg(eq_args[..]).Must() == "alt2")

    bad_args := ["--bogus"]
    var bad_cli := false
    _ = ParseRootArg(bad_args[..]) else { bad_cli = true }
    Assert(bad_cli)

    root := FindRoot(sys.io).Must()
    Assert(VerifyFuzzRegistry(sys.arena, sys.io, root).Must())
    // Verify at least 18 active fuzz targets are registered.
    tpath := JoinRoot(sys.arena, root, "tools/fuzz/targets.txt").Must()
    t_text := fs.ReadText(sys.arena, sys.io, tpath).Must()
    rows := drive.ParseTargetsTxt(sys.arena, t_text).Must()
    var active_cnt := 0
    for r in rows.Items() {
        if r.status == drive.TargetStatus.Active {
            active_cnt += 1
        }
    }
    Assert(active_cnt >= 18)

    // Replay CLI argument parsing & error handling (G1).
    rp_args := ["--root", root, "--target=cdp", "--timeout-ms=3000"]
    rp := ParseReplayArgs(rp_args[..]).Must()
    Assert(rp.root == root && rp.target_filter == "cdp" && rp.timeout_ms == 3000)
    bad_rp_args := ["--bogus"]
    var bad_rp := false
    _ = ParseReplayArgs(bad_rp_args[..]) else { bad_rp = true }
    Assert(bad_rp)
}
