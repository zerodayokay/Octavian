// Why: Runs differential tests in parallel across contiguous program slices with per-worker arenas and scratch directories.
// What: `Source`, `Source.Count`, `Result`, `RunBatch`, and `ListPrograms`.
// How: Splits either file lists or `jsgen` ranges across `jobs` concurrent tasks, isolating each worker's arena from `Heap` and reusing per-worker subdirectories.

import diff
import jsgen
import std.fs
import std.time

/// Where a batch's programs come from.
export enum Source {
    /// The files at these paths, in order.
    Files(paths: []str)
    /// jsgen's programs 0 to count - 1 of this seed, in grammar gr.
    Generated(seed: u64, count: int, gr: jsgen.Grammar)
}

/// Count is how many programs the source gives.
export Source.Count(&self): int {
    return match self {
        .Files(paths) { paths.Len() }
        .Generated(count) { *count }
    }
}

/// One program's result, without loans, so a worker task can store it.
export struct Result {
    /// The program's outcome.
    export outcome: diff.Outcome
    /// The index of the configuration the outcome names, or -1.
    export config: int
    /// The fields that differ.
    export diff: diff.Diff
    /// How the baseline's first run ended.
    export exit: diff.Exit
    /// Whether the runner's own files failed for this program.
    export failed: bool
}

// The result of a program whose files failed, and of every program until
// a worker fills its slot.
const Failed = Result(outcome: diff.Outcome.Agree, config: -1, diff: diff.NoDiff, exit: diff.Exit.Normal, failed: true)

/// RunBatch runs every program of src under configs with `jobs` worker
/// tasks, each in a directory of its own under work, and returns one
/// Result per program, in order. A program whose files fail is marked
/// failed. O(programs × run time / jobs); allocates the results in a and
/// one arena per worker from h.
export RunBatch(a: &Arena, h: &Heap, io: Io, configs: []diff.Config, src: &Source, jobs: int, work: str, budget: time.Duration): OutOfMemory![]Result from a {
    n := src.Count()
    var results := List[Result].New(a)
    for i in 0..n {
        _ = i
        try results.Push(Failed)
    }
    out := results.Done()
    if n == 0 {
        return out[..]
    }
    workers := if jobs < 1 { 1 } else if jobs > n { n } else { jobs }
    block := (n + workers - 1) / workers
    scope s := io.Scope() {
        var start := 0
        for chunk in out.ChunksMut(block) {
            dir := try a.Fmt("{w}/w{k}", (w: work, k: start / block))
            s.go Worker(h, io, configs, *src, start, chunk, dir, budget)
            start += block
        }
    }
    return out[..]
}

// Worker runs programs first, first + 1, ... of src into results.
Worker(h: &Heap, io: Io, configs: []diff.Config, src: Source, first: int, results: mut []Result, work: str, budget: time.Duration) {
    var arena := Arena.New(h) else {
        return
    }
    defer arena.Free()
    for i, slot in mut results {
        *slot = RunOne(&arena, io, configs, &src, first + i, work, budget)
        arena.Reset()
    }
}

// RunOne runs program i of src.
RunOne(a: &Arena, io: Io, configs: []diff.Config, src: &Source, i: int, work: str, budget: time.Duration): Result {
    program := Program(a, io, src, i) else {
        return Failed
    }
    // DF1's check runs over files, the corpora; a generated program's
    // baseline runs again only when a mismatch needs its second run.
    df1 := match src {
        .Files { true }
        .Generated { false }
    }
    r := diff.RunProgram(a, io, configs, program, work, budget, df1) else {
        return Failed
    }
    var config := -1
    for k, c in configs {
        if c.name == r.config {
            config = k
            break
        }
    }
    return Result(outcome: r.outcome, config: config, diff: r.diff, exit: r.base.exit, failed: false)
}

// Program is the text of program i of src.
Program(a: &Arena, io: Io, src: &Source, i: int): fs.Error|OutOfMemory![]u8 from a {
    return match src {
        .Files(paths) { try fs.ReadBytes(a, io, paths[i]) }
        .Generated(seed, gr) { (try jsgen.GenerateIn(a, *gr, *seed, i)).AsBytes() }
    }
}

/// ListPrograms is the paths of the `.js` files directly in dir, sorted by
/// name: a corpus. Other files, such as its README.md, are not
/// programs. O(entries log entries); allocates the paths in a.
export ListPrograms(a: &Arena, io: Io, dir: str): fs.Error|OutOfMemory![]str from a {
    var d := try fs.Dir.Open(io, dir)
    defer d.Close()
    var paths := List[str].New(a)
    for {
        en := try d.Next(a, io) else {
            break
        }
        name := en.name.Str() else {
            continue
        }
        if !en.is_dir && name.EndsWith(".js") {
            try paths.Push(try a.Fmt("{d}/{n}", (d: dir, n: name)))
        }
    }
    var items := paths.Done()
    items.Sort(fn(x: &str, y: &str): bool { return *x < *y })
    return items[..]
}
