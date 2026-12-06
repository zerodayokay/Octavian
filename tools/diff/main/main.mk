// Why: Provides the CLI entry point for `oct_diff`, dispatching differential `run`, `corpus`, `gen`, `gen-run`, and `xeng` subcommands.
// What: `Usage`, `Options`, `Main`, `ParseArgs`, `LoadConfigs`, `RunCommand`, and `GenCommand`.
// How: Parses CLI options (`--table`, `--configs`, `--peers`, `--budget-ms`, `--jobs`, `--work`, `--grammar`), resolves peer placeholders via `xeng`, runs `RunBatch`, and prints per-program verdicts and summary counts.

import diff
import jsgen
import std.fs
import std.time
import xeng

const Usage = "usage: oct_diff run|corpus [options] <file.js...|dir>\n       oct_diff xeng [--peers f] [--known f] [--peer-shells a,b] [--octavian exe] <file.js>...\n       oct_diff gen --seed <n> [--count <n>] [--grammar main|scoped] [--out <dir>]\n       oct_diff gen-run --seed <n> [--count <n>] [--grammar main|scoped] [options]\noptions: --table <file> --configs <a,b,...> --peers <file> --budget-ms <n> --jobs <n> --work <dir>\n"

/// The parsed command line.
struct Options {
    command: str
    table: str
    configs: str
    peers: str
    budget_ms: int
    jobs: int
    work: str
    seed: u64
    count: int
    grammar: jsgen.Grammar
    out: str
    inputs: List[str]
}

/// Main runs a oct_diff command and returns its exit status.
export Main(sys: &System): int {
    if sys.args.Len() >= 2 && sys.args[1] == "xeng" {
        return XengCommand(sys, sys.args)
    }
    opts := ParseArgs(sys.arena, sys.args) else {
        sys.PrintErr(Usage) else {}
        return 2
    }
    if opts.command == "gen" {
        return GenCommand(sys, &opts)
    }
    configs := LoadConfigs(sys, &opts) else {
        return 2
    }
    paths := Inputs(sys, &opts) else {
        return 2
    }
    src := if opts.command == "gen-run" {
        Source.Generated(seed: opts.seed, count: opts.count, gr: opts.grammar)
    } else {
        Source.Files(paths: paths)
    }
    return RunCommand(sys, &opts, configs, &src, paths)
}

// ParseArgs reads the command line; none on a usage error.
ParseArgs(a: &Arena, args: []str): ?Options from a, args {
    if args.Len() < 2 {
        return none
    }
    var o := Options(command: args[1], table: "tools/diff/configs.txt", configs: "", peers: "tools/bench/peers.txt", budget_ms: 10000, jobs: 1, work: "", seed: 0, count: 1000, grammar: jsgen.Grammar.Main, out: "", inputs: List[str].New(a))
    if o.command != "run" && o.command != "corpus" && o.command != "gen" && o.command != "gen-run" {
        return none
    }
    var seeded := false
    var i := 2
    for i < args.Len() {
        arg := args[i]
        if !arg.StartsWith("--") {
            o.inputs.Push(a.Dup(arg) else { return none }) else {
                return none
            }
            i += 1
            continue
        }
        if i + 1 >= args.Len() {
            return none
        }
        v := args[i + 1]
        i += 2
        match arg {
            "--table" { o.table = v }
            "--configs" { o.configs = v }
            "--peers" { o.peers = v }
            "--work" { o.work = v }
            "--out" { o.out = v }
            "--grammar" {
                o.grammar = match v {
                    "main" { jsgen.Grammar.Main }
                    "scoped" { jsgen.Grammar.Scoped }
                    _ { return none }
                }
            }
            "--budget-ms" { o.budget_ms = Decimal(v, 1) else { return none } }
            "--jobs" { o.jobs = Decimal(v, 1) else { return none } }
            "--count" { o.count = Decimal(v, 1) else { return none } }
            "--seed" {
                o.seed = Cast[u64](Decimal(v, 0) else { return none })
                seeded = true
            }
            _ { return none }
        }
    }
    generated := o.command == "gen" || o.command == "gen-run"
    if !generated && o.grammar != jsgen.Grammar.Main {
        return none
    }
    if generated != seeded || (generated && o.inputs.Len() > 0) || (!generated && o.inputs.Len() == 0) {
        return none
    }
    if o.command == "corpus" && o.inputs.Len() != 1 {
        return none
    }
    return some(o)
}

// Decimal parses a decimal number from min to 10^12: a budget, a job or
// program count of 0 is refused, since it would run nothing or time out
// every program; a seed may be 0.
Decimal(s: str, min: int): ?int {
    v := s.ParseInt() else {
        return none
    }
    if v < i64(min) || v > 1_000_000_000_000 {
        return none
    }
    return some(int(v))
}

// LoadConfigs reads the table and the peers, resolves `{peer:<shell>}`
// and picks the configurations --configs names, in its order.
LoadConfigs(sys: &System, opts: &Options): ?[]diff.Config from sys {
    a := sys.arena
    text := fs.ReadText(a, sys.io, opts.table) else e {
        sys.PrintErr("oct_diff: cannot read {t}: {e}\n", (t: opts.table, e)) else {}
        return none
    }
    var rows := diff.ParseTable(a, text) else e {
        sys.PrintErr("oct_diff: {t}: {e}\n", (t: opts.table, e)) else {}
        return none
    }
    peers_text := fs.ReadText(a, sys.io, opts.peers) else e {
        sys.PrintErr("oct_diff: cannot read {p}: {e}\n", (p: opts.peers, e)) else {}
        return none
    }
    peers := xeng.ParsePeers(a, peers_text) else e {
        sys.PrintErr("oct_diff: {p}: {e}\n", (p: opts.peers, e)) else {}
        return none
    }
    xeng.ResolvePeers(a, rows.ItemsMut(), peers) else e {
        sys.PrintErr("oct_diff: {t} names a peer {p} does not pin: {e}\n", (t: opts.table, p: opts.peers, e)) else {}
        return none
    }
    all := rows.Done()[..]
    if opts.configs.Len() == 0 {
        return some(all)
    }
    var picked := List[diff.Config].New(a)
    for name in opts.configs.Split(",") {
        c := diff.Find(all, name) else {
            sys.PrintErr("oct_diff: no configuration `{n}` in {t}\n", (n: name, t: opts.table)) else {}
            return none
        }
        picked.Push(c) else {
            return none
        }
    }
    return some(picked.Done()[..])
}

// Inputs lists the program files: the arguments of run, the `.js` files
// of corpus's directory sorted by name.
Inputs(sys: &System, opts: &Options): ?[]str from sys, opts {
    if opts.command != "corpus" {
        return some(opts.inputs.Items())
    }
    dir := opts.inputs[0]
    return some(ListPrograms(sys.arena, sys.io, dir) else e {
        sys.PrintErr("oct_diff: cannot list {d}: {e}\n", (d: dir, e)) else {}
        return none
    })
}

// RunCommand runs every program, prints a line for each and a summary.
RunCommand(sys: &System, opts: &Options, configs: []diff.Config, src: &Source, paths: []str): int {
    a := sys.arena
    work := WorkDir(sys, opts) else {
        return 2
    }
    results := RunBatch(a, sys.heap, sys.io, configs, src, opts.jobs, work, time.Millis(Cast[i64](opts.budget_ms))) else {
        sys.PrintErr("oct_diff: out of memory\n") else {}
        return 2
    }
    if opts.work.Len() == 0 {
        fs.RemoveAll(sys.io, work) else {}
    }
    var failures := 0
    var broken := 0
    var counts: [5]int = [0; 5]
    for i, r in results {
        what := if paths.Len() > 0 { paths[i] } else { a.Fmt("seed {s} program {i}", (s: opts.seed, i)) else { "" } }
        if r.failed {
            broken += 1
            sys.Print("runner-error - - {w}\n", (w: what)) else {}
            continue
        }
        counts[OutcomeIndex(r.outcome)] += 1
        name := if r.config >= 0 { configs[r.config].name } else { "" }
        verdict := diff.VerdictText(a, r.outcome, name, r.diff) else { "?" }
        sys.Print("{v} {w}\n", (v: verdict, w: what)) else {}
        if diff.IsFailure(r.outcome) {
            failures += 1
        } else if opts.command == "gen-run" && r.exit != diff.Exit.Normal {
            // gen-run also asks that every generated program runs to its end.
            sys.Print("not-run-to-end {e} {w}\n", (e: diff.ExitName(r.exit), w: what)) else {}
            failures += 1
        }
    }
    sys.Print("{n} programs: {g} agree, {m} mismatch, {i} inconclusive, {b} baseline-error, {d} nondeterministic, {x} runner-error\n", (n: results.Len(), g: counts[0], m: counts[1], i: counts[2], b: counts[3], d: counts[4], x: broken)) else {}
    return if broken > 0 { 2 } else if failures > 0 { 1 } else { 0 }
}

// OutcomeIndex orders the summary's counts.
OutcomeIndex(o: diff.Outcome): int {
    return match o {
        .Agree { 0 }
        .Mismatch { 1 }
        .Inconclusive { 2 }
        .BaselineError { 3 }
        .Nondeterministic { 4 }
    }
}

// WorkDir is --work, or a fresh directory under the temp directory.
WorkDir(sys: &System, opts: &Options): ?str from sys, opts {
    if opts.work.Len() > 0 {
        return some(opts.work)
    }
    dir := ScratchDir(sys.arena, sys.io, "oct_diff") else {
        sys.PrintErr("oct_diff: no scratch directory under the temp directory\n") else {}
        return none
    }
    return some(dir)
}

// ScratchDir is a new path under the temp directory, `<prefix>_<64 random
// bits in hex>`, so two runs at once never share one; none when the temp
// directory or the random bits cannot be had.
ScratchDir(a: &Arena, io: Io, prefix: str): ?str from a {
    var tag: [8]u8 = [0; 8]
    io.Random(mut tag[..]) else {
        return none
    }
    var x: u64 = 0
    for b in tag {
        x = (x << 8) | u64(b)
    }
    tmp := fs.TempDir(a, io) else {
        return none
    }
    return some(a.Fmt("{t}/{p}_{x:016x}", (t: tmp, p: prefix, x)) else { return none })
}

// GenCommand writes jsgen's programs: to stdout when --out is not given,
// else one file per program, `<seed>-<index>.js`.
GenCommand(sys: &System, opts: &Options): int {
    if opts.out.Len() > 0 {
        fs.MakeDirAll(sys.io, opts.out) else e {
            sys.PrintErr("oct_diff: cannot make {o}: {e}\n", (o: opts.out, e)) else {}
            return 2
        }
    }
    var arena := Arena.New(sys.heap) else {
        return 2
    }
    defer arena.Free()
    for i in 0..opts.count {
        text := jsgen.GenerateIn(&arena, opts.grammar, opts.seed, i) else {
            sys.PrintErr("oct_diff: out of memory\n") else {}
            return 2
        }
        if opts.out.Len() == 0 {
            sys.Print("{t}", (t: text)) else {}
        } else {
            path := arena.Fmt("{o}/{s}-{i}.js", (o: opts.out, s: opts.seed, i)) else {
                return 2
            }
            fs.WriteAll(sys.io, path, text.AsBytes()) else e {
                sys.PrintErr("oct_diff: cannot write {p}: {e}\n", (p: path, e)) else {}
                return 2
            }
        }
        arena.Reset()
    }
    return 0
}
