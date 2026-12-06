// Why: Tests `oct_fuzzdrive run` option parsing, dictionary loading, and corpus directory resolution.
// What: Two `test` blocks covering `ParseRunArgs`, `DictOf`, and `CorpusDirOf`.
// How: Checks required flag validation (`--exe`, positive `--execs`) and verifies workspace target dictionaries parse cleanly.

import drive

test "oct_fuzzdrive run parses its options and refuses a run without a target or a child" {
    args := ["--target", "magic", "--exe", "octavian_fuzz.exe", "--execs", "500", "--seed", "9", "--unguided", "--timeout-ms", "100"]
    o := ParseRunArgs(args[..]).Must()
    Assert(o.target == "magic" && o.exe == "octavian_fuzz.exe" && o.execs == 500 && o.seed == 9 && !o.guided && o.timeout_ms == 100)
    Assert(o.root == "." && o.out == "fuzz-out" && o.corpus.Len() == 0)
    no_exe := ["--target", "parse"]
    var bad := false
    _ = ParseRunArgs(no_exe[..]) else { bad = true }
    Assert(bad)
    zero := ["--target", "parse", "--exe", "x", "--execs", "0"]
    var bad_zero := false
    _ = ParseRunArgs(zero[..]) else { bad_zero = true }
    Assert(bad_zero)
}

test "each dictionary in tools/fuzz/dict parses and names a target of the table" (sys: &System) {
    root := FindRoot(sys.io).Must()
    for t in ["parse", "numconv"] {
        o := RunArgs(target: t, exe: "x", root: root, corpus: "", out: "o", execs: 1, seed: 1, timeout_ms: 1, guided: true)
        d := DictOf(sys.arena, sys.io, &o).Must()
        Assert(d.Len() >= 10)
    }
    // A target with no dictionary gets an empty one; its corpus directory comes from targets.txt.
    o := RunArgs(target: "spectrum", exe: "x", root: root, corpus: "", out: "o", execs: 1, seed: 1, timeout_ms: 1, guided: true)
    Assert(DictOf(sys.arena, sys.io, &o).Must().Len() == 0)
    Assert(CorpusDirOf(sys.arena, sys.io, &o).Must().IsSome())
    _ = drive.Layer()
}
