// Why: Verifies baseline determinism across `tests/corpus/diff-tests` and checks that planted nondeterministic programs fail.
// What: Two `test` blocks running `RunBatch` with `df1: true` against the real corpus and a planted changing-result corpus.
// How: Uses the pinned `qjs` shell with the global-state hash epilogue to check repeatability of every corpus file across two baseline runs.

import diff
import std.fs
import std.time

test "DF1 holds over tests/corpus/diff-tests: each program, run twice, gives one result" (sys: &System) {
    a := sys.arena
    root := TestRoot(sys.io).Must()
    work := TestWork(sys, "corpus")
    defer fs.RemoveAll(sys.io, work) else {}
    configs := TestConfigs(sys, "base | octavian | hash | {peer:qjs} --script\n")
    paths := ListPrograms(a, sys.io, a.Fmt("{r}/tests/corpus/diff-tests", (r: root)).Must()).Must()
    Assert(paths.Len() >= 12)
    for p in paths {
        Assert(p.EndsWith(".js"))
    }
    src := Source.Files(paths: paths)
    results := RunBatch(a, sys.heap, sys.io, configs, &src, 4, work, time.Millis(10000)).Must()
    Assert(results.Len() == paths.Len())
    for r in results {
        Assert(!r.failed && r.outcome == diff.Outcome.Agree && r.exit == diff.Exit.Normal)
    }
}

test "DF1's check fails on a planted corpus program whose result changes" (sys: &System) {
    a := sys.arena
    work := TestWork(sys, "corpus_planted")
    defer fs.RemoveAll(sys.io, work) else {}
    dir := a.Fmt("{w}/corpus", (w: work)).Must()
    fs.MakeDirAll(sys.io, dir).Must()
    fs.WriteAll(sys.io, a.Fmt("{d}/a.js", (d: dir)).Must(), b"print(1);\n").Must()
    fs.WriteAll(sys.io, a.Fmt("{d}/b.js", (d: dir)).Must(), b"print(Math.random() < 2, Math.random());\n").Must()
    fs.WriteAll(sys.io, a.Fmt("{d}/README.md", (d: dir)).Must(), b"not a program\n").Must()
    configs := TestConfigs(sys, "base | octavian | hash | {peer:qjs} --script\n")
    paths := ListPrograms(a, sys.io, dir).Must()
    Assert(paths.Len() == 2 && paths[0].EndsWith("/a.js"))
    src := Source.Files(paths: paths)
    results := RunBatch(a, sys.heap, sys.io, configs, &src, 2, a.Fmt("{w}/runs", (w: work)).Must(), time.Millis(10000)).Must()
    Assert(results[0].outcome == diff.Outcome.Agree)
    Assert(results[1].outcome == diff.Outcome.Nondeterministic && results[1].config == 0 && results[1].diff.output)
    Assert(diff.IsFailure(results[1].outcome))
}
