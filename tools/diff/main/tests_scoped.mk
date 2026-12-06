// Why: Verifies that scoped-grammar generated programs execute cleanly to completion in `qjs` and `--grammar` is rejected for non-generator commands.
// What: Two `test` blocks running 500 `Grammar.Scoped` programs under `RunBatch` and checking `ParseArgs` rejection of invalid `--grammar` placement.
// How: Runs `qjs` with the global-state hash epilogue (`df1: true`) over seed 1 programs `0..500`.

import diff
import jsgen
import std.fs
import std.time

test "500 scoped programs of seed 1 run to their end in qjs" (sys: &System) {
    a := sys.arena
    work := TestWork(sys, "scoped")
    defer fs.RemoveAll(sys.io, work) else {}
    // With the global-state hash epilogue, so the forms' global vars are
    // compared too.
    configs := TestConfigs(sys, "base | octavian | hash | {peer:qjs} --script\n")
    src := Source.Generated(seed: 1, count: 500, gr: jsgen.Grammar.Scoped)
    results := RunBatch(a, sys.heap, sys.io, configs, &src, 8, work, time.Millis(10000)).Must()
    Assert(results.Len() == 500)
    for i, r in results {
        if r.failed || r.outcome != diff.Outcome.Agree || r.exit != diff.Exit.Normal {
            sys.PrintErr("scoped seed 1 program {i}: {o} {e}\n", (i, o: diff.OutcomeName(r.outcome), e: diff.ExitName(r.exit))) else {}
            Assert(false)
        }
    }
}

test "oct_diff takes --grammar only for generated programs" (sys: &System) {
    a := sys.arena
    args := ["oct_diff", "gen", "--seed", "3", "--grammar", "scoped"]
    Assert(ParseArgs(a, args[..]).Must().grammar == jsgen.Grammar.Scoped)
    Assert(ParseArgs(a, ["oct_diff", "gen-run", "--seed", "3"][..]).Must().grammar == jsgen.Grammar.Main)
    Assert(ParseArgs(a, ["oct_diff", "gen", "--seed", "3", "--grammar", "classes"][..]).IsNone())
    Assert(ParseArgs(a, ["oct_diff", "run", "--grammar", "scoped", "x.js"][..]).IsNone())
}
