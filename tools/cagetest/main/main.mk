// Why: Provides the CLI entry point for `oct_cagetest`.
// What: `Main`, delegating CLI arguments to `RunCageTestCli` and exiting non-zero on failure.
// How: Slices off `argv[0]`, forwards remaining arguments to `RunCageTestCli`, and exits `1` on out-of-memory or non-zero verdict.

import std.proc

/// Main runs `oct_cagetest` over K1..K7 across available engine configurations.
export Main(sys: &System) {
    rest := if sys.args.Len() > 1 {
        sys.args[1..sys.args.Len()]
    } else {
        sys.args[0..0]
    }
    code := RunCageTestCli(sys, rest) else {
        sys.PrintErr("oct_cagetest: out of memory\n") else {}
        proc.Exit(1)
        return
    }
    if code != 0 {
        proc.Exit(code)
    }
}
