// Why: Parses CLI options and subcommands (`models`, `sim`, `replay`, `report`) for `oct_protosim`.
// What: `Usage`, `Command`, `Args`, and `ParseArgs`.
// How: Validates tier/seed/depth/milestone flags per subcommand and returns `none` on usage errors.

import models
import oct_heap.verify

/// The usage text, printed for any usage error (exit 2).
export const Usage: str = "usage: oct_protosim models [--root <repository>] [--milestone L<n>]\n       oct_protosim sim [--tier t1|t2 | --seeds <n>] [--first <seed>] [--depth <n>] [--protocol <name>]\n       oct_protosim replay --protocol <name> --seed <seed>\n       oct_protosim report [--root <repository>] [--milestone L<n>] [--tier t1|t2 | --seeds <n>] [--first <seed>] [--depth <n>]\n"

/// The subcommand.
export enum Command {
    /// External TLA+/GenMC models verification job.
    Models
    /// The registered simulations: a sweep and the exhaustive search.
    Sim
    /// One seed of one protocol, with its interleaving.
    Replay
    /// Per-protocol report combining simulations and external models.
    Report
}

/// A parsed command line.
export struct Args {
    export command: Command
    export root: str
    export milestone: u32
    /// The sweep, the search and the replay (`cfg.first` is the replayed seed).
    export cfg: models.RunConfig
    /// The one protocol to run; empty runs every registered one.
    export protocol: str
}

// Default milestone stage used when `--milestone` is omitted.
const DefaultMilestone: u32 = 8

// A count or seed: decimal, non-negative.
ParseCount(s: str): ?u64 {
    n := s.ParseInt() else {
        return none
    }
    if n < 0 {
        return none
    }
    return some(Cast[u64](n))
}

// Applies `flag` and its `value` to `out`; false when the command takes no such flag or the value is bad.
ApplyFlag(out: mut Args, flag: str, value: str into out): bool {
    jobs := out.command == Command.Models || out.command == Command.Report
    sweeps := out.command == Command.Sim || out.command == Command.Report
    if flag == "--root" && jobs {
        out.root = value
        return true
    }
    if flag == "--milestone" && jobs {
        out.milestone = ParseMilestone(value) else {
            return false
        }
        return true
    }
    if flag == "--tier" && sweeps {
        out.cfg.seeds = if value == "t1" { models.T1Seeds } else if value == "t2" { models.T2Seeds } else { return false }
        return true
    }
    if (flag == "--seeds" && sweeps) || (flag == "--first" && sweeps) || (flag == "--seed" && out.command == Command.Replay) {
        n := ParseCount(value) else {
            return false
        }
        if flag == "--seeds" {
            out.cfg.seeds = n
        } else {
            out.cfg.first = n
        }
        return true
    }
    if flag == "--depth" && sweeps {
        d := ParseCount(value) else {
            return false
        }
        if d > u64(verify.MaxExploreDepth) {
            return false
        }
        out.cfg.depth = Trunc[u32](d)
        return true
    }
    if flag == "--protocol" && (out.command == Command.Sim || out.command == Command.Replay) && models.RegisteredIndex(value).IsSome() {
        out.protocol = value
        return true
    }
    return false
}

/// Parses `args` (args[0] the program): returns `none` for a usage error. `sim` defaults to T1 seeds and `report` to T2 seeds, both
/// searching to depth 12; `replay` needs `--protocol` and `--seed`.
export ParseArgs(args: []str): ?Args from args {
    if args.Len() < 2 {
        return none
    }
    command := if args[1] == "models" {
        Command.Models
    } else if args[1] == "sim" {
        Command.Sim
    } else if args[1] == "replay" {
        Command.Replay
    } else if args[1] == "report" {
        Command.Report
    } else {
        return none
    }
    seeds := if command == Command.Report { models.T2Seeds } else { models.T1Seeds }
    depth := if command == Command.Replay { u32(0) } else { verify.ExhaustiveDepth }
    cfg := models.RunConfig(first: 1, seeds: seeds, depth: depth, replay: command == Command.Replay)
    var out := Args(command: command, root: ".", milestone: DefaultMilestone, cfg: cfg, protocol: "")
    var have_seed := false
    var i := 2
    for i < args.Len() {
        if i + 1 >= args.Len() || !ApplyFlag(mut out, args[i], args[i + 1]) {
            return none
        }
        have_seed = have_seed || args[i] == "--seed"
        i += 2
    }
    // A report of zero seeds would list each simulation as an entry that ran nothing.
    if out.cfg.seeds == 0 && (command == Command.Report || (command == Command.Sim && out.cfg.depth == 0)) {
        return none
    }
    if command == Command.Replay && (out.protocol.Len() == 0 || !have_seed) {
        return none
    }
    return some(out)
}
