// Why: Verifies that `jsgen` programs parse, run cleanly to completion, stay deterministic under the global-state hash, and produce distinct checksums for differing values.
// What: `Checksum` helper and three `test` blocks running `jsgen` programs in the pinned `qjs` shell.
// How: Executes 1,000 seed-1 programs via `RunBatch`, asserts `Agree` with `df1: true`, and compares checksums for `-0` vs `0`, arrays, and getter-free object traversal.

import diff
import jsgen
import std.fs
import std.time

test "1,000 jsgen programs of seed 1 parse and run to their end in qjs" (sys: &System) {
    a := sys.arena
    work := TestWork(sys, "jsgen")
    defer fs.RemoveAll(sys.io, work) else {}
    configs := TestConfigs(sys, "base | octavian | - | {peer:qjs} --script\n")
    src := Source.Generated(seed: 1, count: 1000, gr: jsgen.Grammar.Main)
    results := RunBatch(a, sys.heap, sys.io, configs, &src, 8, work, time.Millis(10000)).Must()
    Assert(results.Len() == 1000)
    for i, r in results {
        if r.failed || r.outcome != diff.Outcome.Agree || r.exit != diff.Exit.Normal {
            sys.PrintErr("seed 1 program {i}: {o} {e}\n", (i, o: diff.OutcomeName(r.outcome), e: diff.ExitName(r.exit))) else {}
            Assert(false)
        }
    }
}

test "jsgen programs give one result each run, the global-state hash included" (sys: &System) {
    a := sys.arena
    work := TestWork(sys, "jsgen_twice")
    defer fs.RemoveAll(sys.io, work) else {}
    dir := a.Fmt("{w}/programs", (w: work)).Must()
    fs.MakeDirAll(sys.io, dir).Must()
    for i in 0..100 {
        fs.WriteAll(sys.io, a.Fmt("{d}/{i}.js", (d: dir, i)).Must(), jsgen.Generate(a, 2, i).Must().AsBytes()).Must()
    }
    // As files, each program's baseline runs twice (DF1's check).
    configs := TestConfigs(sys, "base | octavian | hash | {peer:qjs} --script\n")
    src := Source.Files(paths: ListPrograms(a, sys.io, dir).Must())
    results := RunBatch(a, sys.heap, sys.io, configs, &src, 8, a.Fmt("{w}/runs", (w: work)).Must(), time.Millis(10000)).Must()
    Assert(results.Len() == 100)
    for i, r in results {
        if r.failed || r.outcome != diff.Outcome.Agree || r.exit != diff.Exit.Normal {
            sys.PrintErr("seed 2 file {i}: {o} {e}\n", (i, o: diff.OutcomeName(r.outcome), e: diff.ExitName(r.exit))) else {}
            Assert(false)
        }
    }
}

// Checksum runs jsgen's prelude, then `body`, then a print of the
// checksum and the side-effect counter, in qjs, and returns what it printed.
Checksum(sys: &System, configs: []diff.Config, work: str, body: str): str from sys {
    a := sys.arena
    program := a.Fmt("{p}{b}\nprint(__ck, __side);\n", (p: jsgen.Prelude, b: body)).Must()
    r := diff.RunProgram(a, sys.io, configs, program.AsBytes(), work, time.Millis(5000), false).Must()
    Assert(r.outcome == diff.Outcome.Agree && r.base.exit == diff.Exit.Normal)
    return a.Dup(str.From(r.base.output).Must()).Must()
}

test "the checksum tells -0 from 0 and sees array elements and object values" (sys: &System) {
    work := TestWork(sys, "checksum")
    defer fs.RemoveAll(sys.io, work) else {}
    configs := TestConfigs(sys, "base | octavian | - | {peer:qjs} --script\n")
    // Each left program must give another checksum than the right one.
    lefts := ["__mix(0);", "__mix([1, 0]);", "__mix({ a: 1, b: 2 });", "__mix({ a: 1, b: 2 });", "__mix(5);", "__mix(NaN);"]
    rights := ["__mix(-0);", "__mix([1, -0]);", "__mix({ a: 1, b: 3 });", "__mix({ b: 2, a: 1 });", "__mix(\"5\");", "__mix(undefined);"]
    for i, x in lefts {
        cx := Checksum(sys, configs, work, x)
        cy := Checksum(sys, configs, work, rights[i])
        if cx == cy {
            sys.PrintErr("`{x}` and `{y}` give one checksum: {c}", (x, y: rights[i], c: cx)) else {}
            Assert(false)
        }
    }
    // Equal values give equal checksums, and mixing reads no getter.
    Assert(Checksum(sys, configs, work, "__mix({ a: [1, -0] });") == Checksum(sys, configs, work, "__mix({ a: [1, -0] });"))
    Assert(Checksum(sys, configs, work, "var g = { get x() { __side++; return 1; } }; __mix(g);").EndsWith(" 0\n"))
}
