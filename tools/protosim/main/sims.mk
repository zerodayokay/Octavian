// Why: Implements `sim`, `replay`, and `report` command handlers and trace formatting for `oct_protosim`.
// What: `PrintSim`, `TraceText`, `RunSims`, `RunReplay`, and `RunReport`.
// How: Runs exhaustive searches and seed sweeps via `models.RunAll`, prints failing seed replay commands and interleaving traces, and builds joined model+simulation reports.

import models

// One `sim |` line, and for a failure the seed and its replay command.
PrintSim(sys: &System, row: &models.SimRow, cfg: &models.RunConfig) {
    o := &row.outcome
    sys.Print(
        "sim | {p} | {w} | seeds {n} from {f} | exhaustive {e} {r} runs depth {d} | {s} seeds/s\n",
        (
            p: row.protocol,
            w: if row.Passed() { "pass" } else { "fail" },
            n: row.seeds,
            f: cfg.first,
            e: models.VerdictWord(row.explored.verdict),
            r: row.runs,
            d: cfg.depth,
            s: row.SeedsPerSecond(),
        ),
    ) else {}
    if !o.Passed() {
        sys.Print(
            "failing seed {s} | {w} code {c} after {n} steps | oct_protosim replay --protocol \"{p}\" --seed {s}\n",
            (s: o.seed, w: models.VerdictWord(o.verdict), c: o.code, n: o.steps, p: row.protocol),
        ) else {}
    }
    if !row.explored.Passed() {
        sys.Print(
            "exhaustive failure | {w} code {c} at run {r} | rerun the search to replay it\n",
            (w: models.VerdictWord(row.explored.verdict), c: row.explored.code, r: row.runs),
        ) else {}
    }
}

// The rows' status: 0 when every row passed.
SimStatus(rows: []models.SimRow): int {
    for row in rows {
        if !row.Passed() {
            return 1
        }
    }
    return 0
}

// `sim`: every registered protocol, or `--protocol`'s.
RunSims(sys: &System, args: &Args): int {
    rows := models.RunAll(sys.arena, sys.io, &args.cfg, args.protocol) else {
        sys.PrintErr("oct_protosim: out of memory\n") else {}
        return 2
    }
    for row in rows.Items() {
        PrintSim(sys, &row, &args.cfg)
    }
    return SimStatus(rows.Items())
}

// `replay`: one seed of one protocol, with the task of each step.
RunReplay(sys: &System, args: &Args): int {
    a := sys.arena
    var trace := List[u8].New(a)
    row := models.RunOne(a, sys.io, args.protocol, &args.cfg, mut trace) else {
        sys.PrintErr("oct_protosim: out of memory\n") else {}
        return 2
    }
    o := &row.outcome
    sys.Print(
        "replay | {p} | seed {s} | {w} code {c} after {n} steps\n",
        (p: row.protocol, s: o.seed, w: models.VerdictWord(o.verdict), c: o.code, n: o.steps),
    ) else {}
    text := TraceText(a, trace.Items()) else {
        return 2
    }
    sys.Print("trace | {t}\n", (t: text)) else {}
    return if o.Passed() { 0 } else { 1 }
}

const Digits: str = "0123456789"

/// The tasks of a run's steps, in decimal, space-separated (a task is below `verify.MaxTasks`, so two digits).
export TraceText(a: &Arena, trace: []u8): OutOfMemory!str from a {
    var t := Text.New(a)
    for at in 0..trace.Len() {
        if at > 0 {
            try t.Push(" ")
        }
        task := Cast[int](trace[at])
        if task >= 10 {
            try t.Push(Digits[task / 10 % 10..task / 10 % 10 + 1])
        }
        try t.Push(Digits[task % 10..task % 10 + 1])
    }
    return t.Done()
}

// `report`: runs simulations at the selected tier count, then external models, joined per protocol.
RunReport(sys: &System, args: &Args): int {
    a := sys.arena
    sims := models.RunAll(a, sys.io, &args.cfg, "") else { return 2 }
    rows := LoadTable(sys, args.root) else { return 2 }
    pins := ReadPins(sys, args.root)
    outcomes := RunModels(sys, args.root, rows.Items(), &pins) else { return 2 }
    due := DueProtocols
    lines := BuildReport(a, &due, args.milestone, sims.Items(), rows.Items(), outcomes.Items()) else {
        return 2
    }
    for line in lines.Items() {
        PrintLine(sys, &pins, &line, sims.Items(), rows.Items(), outcomes.Items())
    }
    return ReportStatus(lines.Items())
}

// One `protocol | <name> | seeds <n> <result> | model <result> <checker> <version> | <status>` line.
PrintLine(sys: &System, pins: &Pins, line: &ReportLine, sims: []models.SimRow, rows: []ModelRow, outcomes: []Outcome) {
    var seeds: u64 = 0
    var sim_word := "none"
    if line.sim >= 0 {
        s := &sims[line.sim]
        seeds = s.seeds
        sim_word = if s.Passed() { "pass" } else { "fail" }
    }
    var model_word := "none"
    var tool := ""
    var version := ""
    if line.model >= 0 {
        model_word = outcomes[line.model].Word()
        pin := pins.Of(rows[line.model].checker)
        tool = pin.tool
        version = pin.version
    }
    sys.Print(
        "protocol | {p} | seeds {n} {s} | model {m} {t} {v} | {w}\n",
        (p: line.protocol, n: seeds, s: sim_word, m: model_word, t: tool, v: version, w: line.status.Word()),
    ) else {}
}
