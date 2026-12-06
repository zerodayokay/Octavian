// Why: Verifies `oct_diff` CLI argument parsing and invalid-option rejection across all subcommands.
// What: `Refuses` helper and one `test` block exercising `run`, `corpus`, `gen`, `gen-run`, and malformed flags.
// How: Passes valid and invalid argument vectors to `ParseArgs` and asserts parsed defaults, bounds, and rejection of zero counts or negative seeds.

// Refuses asserts that ParseArgs refuses args.
Refuses(sys: &System, args: []str) {
    if ParseArgs(sys.arena, args).IsSome() {
        sys.PrintErr("oct_diff accepted a command line of {n} words it should refuse\n", (n: args.Len())) else {}
        Assert(false)
    }
}

test "the command line: commands, options, and what each command refuses" (sys: &System) {
    a := sys.arena
    run_args := ["oct_diff", "run", "--configs", "ray-fallback,ray", "--jobs", "4", "a.js", "b.js"]
    run := ParseArgs(a, run_args[..]).Must()
    Assert(run.command == "run" && run.configs == "ray-fallback,ray" && run.jobs == 4 && run.inputs.Len() == 2)
    Assert(run.budget_ms == 10000 && run.table == "tools/diff/configs.txt" && run.peers == "tools/bench/peers.txt")
    gen_args := ["oct_diff", "gen-run", "--seed", "0", "--count", "5"]
    generated := ParseArgs(a, gen_args[..]).Must()
    Assert(generated.seed == 0 && generated.count == 5)
    Refuses(sys, ["oct_diff"][..])
    Refuses(sys, ["oct_diff", "walk", "a.js"][..])
    Refuses(sys, ["oct_diff", "run"][..])
    Refuses(sys, ["oct_diff", "run", "a.js", "--jobs"][..])
    Refuses(sys, ["oct_diff", "run", "--colour", "x", "a.js"][..])
    Refuses(sys, ["oct_diff", "corpus", "d1", "d2"][..])
    Refuses(sys, ["oct_diff", "gen", "--count", "3"][..])
    Refuses(sys, ["oct_diff", "gen", "--seed", "1", "a.js"][..])
    Refuses(sys, ["oct_diff", "run", "--seed", "1", "a.js"][..])
    // A budget, job count or program count of 0 runs nothing or times out
    // every program; a negative seed is no seed.
    Refuses(sys, ["oct_diff", "run", "--budget-ms", "0", "a.js"][..])
    Refuses(sys, ["oct_diff", "run", "--jobs", "0", "a.js"][..])
    Refuses(sys, ["oct_diff", "gen", "--seed", "1", "--count", "0"][..])
    Refuses(sys, ["oct_diff", "gen", "--seed", "-1"][..])
}
