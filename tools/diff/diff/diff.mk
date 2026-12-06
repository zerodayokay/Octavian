// Why: Executes a single JS program across a baseline and candidate configurations with rerun checks for nondeterminism.
// What: `Report`, `RunError`, `NoConfigs`, and `RunProgram`.
// How: Writes raw and hash-epilogue variants into `work`, runs the baseline (twice when `df1` is set), re-runs differing candidates to separate nondeterminism from repeatable mismatches, and prioritizes mismatches over inconclusive results.

import std.fs
import std.time

/// What a program's run under a set of configurations found.
export plain view struct Report {
    /// The program's outcome.
    export outcome: Outcome
    /// The configuration the outcome names: the one that differs, passed a
    /// limit or gave two results; the baseline for a baseline error. Empty
    /// when every configuration agrees.
    export config: str
    /// The fields in which `other` differs from `base`.
    export diff: Diff
    /// The baseline's first run, or its only one; the named
    /// configuration's first run for its nondeterminism.
    export base: Observation
    /// The named configuration's first run; its second run for its
    /// nondeterminism, or for a baseline whose second run passed a limit.
    export other: Observation
}

/// The errors of RunProgram: the runner's own files, never an engine's run.
export type RunError = ExecError

/// The run set given to RunProgram has no configuration.
export error NoConfigs

/// RunProgram runs `program` under configs, configs[0] being the
/// baseline, inside the directory `work`, which it fills with the program
/// files and the streams of each run. Each run is limited to `budget`;
/// `df1` runs the baseline twice before comparing. Fails only when the
/// runner's own files fail; an empty configs is NoConfigs.
/// O(configs × run time); allocates every run's streams in a.
export RunProgram(a: &Arena, io: Io, configs: []Config, program: []u8, work: str, budget: time.Duration, df1: bool): NoConfigs|RunError!Report from a, configs {
    if configs.Len() == 0 {
        fail NoConfigs
    }
    files := try WriteProgram(a, io, configs, program, work)
    base_cfg := &configs[0]
    b1 := try Exec(a, io, base_cfg, files.For(base_cfg), budget)
    if IsBroken(&b1) {
        return Report(outcome: Outcome.BaselineError, config: base_cfg.name, diff: NoDiff, base: b1, other: b1)
    }
    if IsLimit(&b1) {
        return Report(outcome: Outcome.Inconclusive, config: base_cfg.name, diff: NoDiff, base: b1, other: b1)
    }
    if df1 {
        if r := try Again(a, io, base_cfg, files.For(base_cfg), budget, b1) {
            return r
        }
    }
    var held: ?Report = none
    for i in 1..configs.Len() {
        cfg := &configs[i]
        o1 := try Exec(a, io, cfg, files.For(cfg), budget)
        v := Verdict(cfg.kind, &b1, &o1) else {
            continue
        }
        if v.outcome == Outcome.Mismatch {
            // A mismatch is filed only when the second runs of both sides repeat it;
            // a second run at a limit makes it inconclusive, held below.
            if r := try Again(a, io, cfg, files.For(cfg), budget, o1) {
                if r.outcome != Outcome.Inconclusive {
                    return r
                }
            } else {
                if !df1 {
                    if r := try Again(a, io, base_cfg, files.For(base_cfg), budget, b1) {
                        return r
                    }
                }
                return Report(outcome: Outcome.Mismatch, config: cfg.name, diff: v.diff, base: b1, other: o1)
            }
        }
        // An inconclusive pair is held, with the baseline's run, so a later
        // configuration's mismatch still wins.
        if held.IsNone() {
            held = some(Report(outcome: Outcome.Inconclusive, config: cfg.name, diff: v.diff, base: b1, other: o1))
        }
    }
    return held else {
        Report(outcome: Outcome.Agree, config: "", diff: NoDiff, base: b1, other: b1)
    }
}

// Again runs cfg a second time and judges the pair (Repeat).
Again(a: &Arena, io: Io, cfg: &Config, files: &RunFiles, budget: time.Duration, first: Observation): RunError!?Report from a, cfg, first {
    second := try Exec(a, io, cfg, files, budget)
    return Repeat(cfg.name, first, second)
}

// Repeat judges a configuration's second run against its first: none
// when they give one result; inconclusive when either run is at the time
// budget or a memory limit; else nondeterminism, an engine bug.
Repeat(config: str, first: Observation, second: Observation): ?Report from config, first, second {
    if Same(&first, &second) {
        return none
    }
    outcome := if IsLimit(&first) || IsLimit(&second) { Outcome.Inconclusive } else { Outcome.Nondeterministic }
    return some(Report(outcome: outcome, config: config, diff: Compare(Kind.Octavian, &first, &second), base: first, other: second))
}

// ProgramFiles are the files of one program's runs in a work directory:
// the program as given, the program with the hash epilogue, and the two
// stream files every run reuses.
plain view struct ProgramFiles {
    plain: RunFiles
    hashed: RunFiles
}

// For picks the files of cfg's runs.
ProgramFiles.For(&self, cfg: &Config): &RunFiles from self {
    return if cfg.hash { &self.hashed } else { &self.plain }
}

// WriteProgram writes the program into work, and the hashed variant when
// a configuration asks for it.
WriteProgram(a: &Arena, io: Io, configs: []Config, program: []u8, work: str): ExecError!ProgramFiles from a {
    try fs.MakeDirAll(io, work)
    out := try a.Fmt("{w}/out.txt", (w: work))
    err := try a.Fmt("{w}/err.txt", (w: work))
    plain := RunFiles(program: try a.Fmt("{w}/prog.js", (w: work)), stdout: out, stderr: err)
    hashed := RunFiles(program: try a.Fmt("{w}/prog-hash.js", (w: work)), stdout: out, stderr: err)
    try fs.WriteAll(io, plain.program, program)
    for c in configs {
        if c.hash {
            try WriteHashed(io, hashed.program, program)
            break
        }
    }
    return ProgramFiles(plain: plain, hashed: hashed)
}

// WriteHashed writes program, then a newline and a `;` that end any last
// line comment or statement, then the hash epilogue.
WriteHashed(io: Io, path: str, program: []u8): ExecError!void {
    var f := try fs.Create(io, path)
    onerr f.Abandon()
    try f.WriteAll(io, program)
    try f.WriteAll(io, "\n;\n".AsBytes())
    try f.WriteAll(io, HashEpilogue.AsBytes())
    try f.Close(io)
}
