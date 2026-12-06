// Why: CLI entry point for `oct_protosim` dispatching `models`, `sim`, `replay`, and `report` commands.
// What: `Main`, `RunJob`, `RunSims`, `RunReplay`, `RunReport`, and checker process runners.
// How: Executes pinned TLC/GenMC checks or `oct_heap.verify` protocol simulations and exits 0 only when all due models and simulations pass.

import std.fs
import std.proc

// The most output one checker run may write (both streams).
const OutputLimit: int = 67_108_864

/// Entry point: `oct_protosim models` runs external TLC/GenMC checks; `sim`, `replay`, and `report` run the
/// registered protocol simulations and combined status report. Exits 0 when everything run
/// passed and nothing due is missing, 1 otherwise, 2 for a usage or setup error.
export Main(sys: &System) {
    args := ParseArgs(sys.args[..]) else {
        sys.PrintErr("{u}", (u: Usage)) else {}
        proc.Exit(2)
        return
    }
    status := match args.command {
        .Models { RunJob(sys, args.root, args.milestone) }
        .Sim { RunSims(sys, &args) }
        .Replay { RunReplay(sys, &args) }
        .Report { RunReport(sys, &args) }
    }
    proc.Exit(status)
}

// The external models job: one `model |` line per row of the table and one `missing |` line per unmodelled protocol
// due by the milestone; returns the job exit status.
RunJob(sys: &System, root: str, milestone: u32): int {
    a := sys.arena
    rows := LoadTable(sys, root) else { return 2 }
    outcomes := RunModels(sys, root, rows.Items()) else { return 2 }
    pins := ReadPins(sys, root)
    for at in 0..rows.Len() {
        PrintModel(sys, &pins, &rows.Items()[at], outcomes.Items()[at])
    }
    missing := Missing(a, rows.Items(), DueProtocols[..], milestone) else { return 2 }
    for at in missing.Items() {
        sys.Print("missing | {p}\n", (p: DueProtocols[at].protocol)) else {}
    }
    return JobStatus(outcomes.Items(), missing.Len())
}

// Reads tools/models/models.txt under `root`, or reports why not.
LoadTable(sys: &System, root: str): ?List[ModelRow] from sys {
    a := sys.arena
    table_path := a.Fmt("{r}/tools/models/models.txt", (r: root)) else { return none }
    text := fs.ReadText(a, sys.io, table_path) else {
        sys.PrintErr("oct_protosim: cannot read {p}\n", (p: table_path)) else {}
        return none
    }
    rows := ParseModels(a, text) else err {
        sys.PrintErr("oct_protosim: {p}: malformed row\n", (p: table_path)) else {}
        _ = err
        return none
    }
    return some(rows)
}

// Runs every row's model; `outcomes[i]` is `rows[i]`'s.
RunModels(sys: &System, root: str, rows: []ModelRow): ?List[Outcome] from sys {
    var outcomes := List[Outcome].New(sys.arena)
    for row in rows {
        outcomes.Push(RunModel(sys, root, &row)) else { return none }
    }
    return some(outcomes)
}

// The checkers' pinned versions, read once per run.
struct Pins {
    tlc: str
    genmc: str
}

ReadPins(sys: &System, root: str): Pins from sys {
    return Pins(tlc: PinnedVersion(sys, root, "tlc"), genmc: PinnedVersion(sys, root, "genmc"))
}

// The checker's name and pinned version, as a report line prints them.
Pins.Of(&self, c: Checker): (tool: str, version: str) from self {
    return if c == Checker.Tlc { (tool: "tlc", version: self.tlc) } else { (tool: "genmc", version: self.genmc) }
}

// One `model | <protocol> | <outcome> | <checker> <version>` line.
PrintModel(sys: &System, pins: &Pins, row: &ModelRow, o: Outcome) {
    pin := pins.Of(row.checker)
    sys.Print("model | {p} | {o} | {c} {v}\n", (p: row.protocol, o: o.Word(), c: pin.tool, v: pin.version)) else {}
}

// The `version:` of tools/<tool>.version, or "unpinned".
PinnedVersion(sys: &System, root: str, tool: str): str from sys {
    path := sys.arena.Fmt("{r}/tools/{t}.version", (r: root, t: tool)) else { return "unpinned" }
    text := fs.ReadText(sys.arena, sys.io, path) else { return "unpinned" }
    return VersionField(text, "version") else { "unpinned" }
}

// Runs one model with its checker: TLC from the jar at OCT_TLC_JAR with the model's .cfg beside it, GenMC from
// OCT_GENMC or PATH under RC11. A checker that cannot start is an `Error`, which fails the job.
RunModel(sys: &System, root: str, row: &ModelRow): Outcome {
    a := sys.arena
    file := a.Fmt("{r}/tools/models/{f}", (r: root, f: row.file)) else { return Outcome.Error }
    match row.checker {
        .Tlc {
            jar := sys.Env("OCT_TLC_JAR") else { return Outcome.Error }
            if !file.EndsWith(".tla") {
                return Outcome.Error
            }
            cfg := a.Fmt("{b}.cfg", (b: file[0..file.Len() - 4])) else { return Outcome.Error }
            argv := ["java", "-cp", jar, "tlc2.TLC", "-workers", "auto", "-config", cfg, file]
            res := proc.Run(a, sys.io, argv[..], b"", OutputLimit) else { return Outcome.Error }
            return TlcOutcome(res.code, str.From(res.stdout) else { "" })
        }
        .Genmc {
            bin := sys.Env("OCT_GENMC") else { "genmc" }
            argv := [bin, "--rc11", file]
            res := proc.Run(a, sys.io, argv[..], b"", OutputLimit) else { return Outcome.Error }
            out := str.From(res.stdout) else { "" }
            err := str.From(res.stderr) else { "" }
            // GenMC reports a violation on either stream.
            if err.Has("Error detected") {
                return Outcome.Fail
            }
            return GenmcOutcome(res.code, out)
        }
    }
}
