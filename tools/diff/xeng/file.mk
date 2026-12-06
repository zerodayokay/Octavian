// Why: Validates and files cross-engine `octavian-mismatch` and `peer-split` reproductions with their reduced program and engine outputs.
// What: `FiledEngines`, `NothingToFile`, `MissingProgram`, `MissingOutputs`, `AlreadyKnown`, `FileError`, `CheckReport`, `FileReport`, `RunFileError`, and `RunAndFile`.
// How: Rejects reports without a non-blank program or at least four distinct engine outputs, skips known peer bugs in `known.txt`, and writes `program.js` and `outputs.txt` under `<dir>/<verdict>/<ProgramId>/`.

import diff
import std.fs
import std.time

/// Minimum number of distinct engine outputs required for a filed verdict (Octavian plus three peers).
export const FiledEngines: int = 4

/// The verdict is `agree` or `no-verdict`: there is nothing to file.
export error NothingToFile
/// The report has no reduced program.
export error MissingProgram
/// The report has fewer than FiledEngines outputs, two of one engine, or
/// one of an engine that did not run.
export error MissingOutputs
/// known.txt lists this mismatch as a peer's bug.
export error AlreadyKnown

/// The errors of FileReport.
export type FileError = NothingToFile | MissingProgram | MissingOutputs | AlreadyKnown | fs.Error | OutOfMemory

/// CheckReport verifies a fileable verdict, a non-blank reduced
/// program, and at least FiledEngines outputs of distinct, named engines,
/// each from a run that started. O(program + engines²); allocates nothing.
export CheckReport(vote: Vote, program: []u8, runs: []EngineRun): NothingToFile|MissingProgram|MissingOutputs!void {
    if vote != Vote.OctMismatch && vote != Vote.PeerSplit {
        fail NothingToFile
    }
    if IsBlank(program) {
        fail MissingProgram
    }
    if runs.Len() < FiledEngines {
        fail MissingOutputs
    }
    for i, r in runs {
        if r.engine.Len() == 0 || r.run.exit == diff.Exit.NoStart {
            fail MissingOutputs
        }
        for j in 0..i {
            if runs[j].engine == r.engine {
                fail MissingOutputs
            }
        }
    }
}

// IsBlank: only spaces, tabs and line ends.
IsBlank(bs: []u8): bool {
    for b in bs {
        if b != 0x20 && b != 0x9 && b != 0xA && b != 0xD {
            return false
        }
    }
    return true
}

/// FileReport checks the report (CheckReport), refuses a mismatch known
/// lists, and writes it under dir; it returns the report's directory.
/// O(program + outputs); allocates the paths in a.
export FileReport(a: &Arena, io: Io, dir: str, vote: Vote, program: []u8, runs: []EngineRun, known: []Known): FileError!str from a {
    try CheckReport(vote, program, runs)
    id := try ProgramId(a, program)
    if vote == Vote.OctMismatch && FindKnown(known, id).IsSome() {
        fail AlreadyKnown
    }
    out := try a.Fmt("{d}/{v}/{i}", (d: dir, v: VoteName(vote), i: id))
    try fs.MakeDirAll(io, out)
    try fs.WriteAll(io, try a.Fmt("{o}/program.js", (o: out)), program)
    try WriteOutputs(a, io, try a.Fmt("{o}/outputs.txt", (o: out)), vote, id, runs)
    return out
}

// WriteOutputs writes the verdict, the id, then per engine a header line
// `== <engine> exit=<how> code=<n> error=<name>: <message>` and its
// output's bytes as printed.
WriteOutputs(a: &Arena, io: Io, path: str, vote: Vote, id: str, runs: []EngineRun): fs.Error|OutOfMemory!void {
    var f := try fs.Create(io, path)
    onerr f.Abandon()
    try f.WriteAll(io, (try a.Fmt("verdict {v}\nid {i}\n", (v: VoteName(vote), i: id))).AsBytes())
    for r in runs {
        o := &r.run
        head := try a.Fmt("== {e} exit={x} code={c} error=", (e: r.engine, x: diff.ExitName(o.exit), c: o.code))
        try f.WriteAll(io, head.AsBytes())
        try f.WriteAll(io, o.error_name)
        try f.WriteAll(io, ": ".AsBytes())
        try f.WriteAll(io, o.error_message)
        try f.WriteAll(io, "\n".AsBytes())
        try f.WriteAll(io, o.output)
        if o.output.Len() > 0 && o.output[o.output.Len() - 1] != 0xA {
            try f.WriteAll(io, "\n".AsBytes())
        }
    }
    try f.Close(io)
}

/// The errors of RunAndFile: the runner's own files, or a refused report.
export type RunFileError = FileError | diff.ExecError

/// RunAndFile is the filing tool's whole step: it runs the reduced program
/// in Octavian and each peer (RunBallot), votes (CastVote) and files the report
/// (FileReport), so the outputs filed are the reduced program's own. It
/// returns the verdict and the report's directory. O(engines × run time).
export RunAndFile(a: &Arena, io: Io, octavian: &diff.Config, peers: []diff.Config, reduced: []u8, work: str, budget: time.Duration, known: []Known, dir: str): RunFileError!(vote: Vote, path: str) from a {
    runs := try RunBallot(a, io, octavian, peers, reduced, work, budget)
    vote := CastVote(runs)
    path := try FileReport(a, io, dir, vote, reduced, runs, known)
    return (vote: vote, path: path)
}
