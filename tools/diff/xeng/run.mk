// Why: Executes a cross-engine ballot by running a prelude-wrapped JS program in Octavian and each configured peer shell.
// What: `RunBallot`.
// How: Writes `Prelude + "\n" + program` to `work/xeng.js` once and invokes `diff.Exec` as a child process for `octavian` followed by each peer without appending a global-state hash.

import diff
import std.fs
import std.time

/// RunBallot runs program with the prelude under `octavian` and each of
/// `peers`, inside the directory work, each run limited to budget: the
/// runs in that order, Octavian's first, as CastVote reads them. Fails only
/// when the runner's own files fail. O(engines × run time); allocates every
/// run's streams in a.
export RunBallot(a: &Arena, io: Io, octavian: &diff.Config, peers: []diff.Config, program: []u8, work: str, budget: time.Duration): diff.ExecError![]EngineRun from a {
    files := try WriteWithPrelude(a, io, program, work)
    var runs := List[EngineRun].New(a)
    try runs.Push(EngineRun(engine: try a.Dup(octavian.name), run: try diff.Exec(a, io, octavian, &files, budget)))
    for i in 0..peers.Len() {
        try runs.Push(EngineRun(engine: try a.Dup(peers[i].name), run: try diff.Exec(a, io, &peers[i], &files, budget)))
    }
    return runs.Done()[..]
}

// WriteWithPrelude writes the prelude, a newline and program to
// work/xeng.js, and names the two stream files every run reuses.
WriteWithPrelude(a: &Arena, io: Io, program: []u8, work: str): diff.ExecError!diff.RunFiles from a {
    try fs.MakeDirAll(io, work)
    files := diff.RunFiles(program: try a.Fmt("{w}/xeng.js", (w: work)), stdout: try a.Fmt("{w}/out.txt", (w: work)), stderr: try a.Fmt("{w}/err.txt", (w: work)))
    var f := try fs.Create(io, files.program)
    onerr f.Abandon()
    try f.WriteAll(io, Prelude.AsBytes())
    try f.WriteAll(io, "\n".AsBytes())
    try f.WriteAll(io, program)
    try f.Close(io)
    return files
}
