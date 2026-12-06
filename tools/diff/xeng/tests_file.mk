// Why: Verifies `known.txt` parsing, filing precondition checks (`CheckReport`/`FileReport`), and real `qjs` prelude execution.
// What: `SomeId`, `FourRuns`, `Refused`, `TestDir`, `QjsConfig`, and four `test` blocks covering `ParseKnown`, filing validation, `RunAndFile`, and vote scripts.
// How: Tests malformed `known.txt` rows, missing-program/output filing refusals, and real `qjs` runs with planted wrapper mismatches.

import diff
import std.fs
import std.simd
import std.time

const SomeId = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
const NoKnown: [0]Known = []
const NoFlags: [0]str = []
const NoConfigs: [0]diff.Config = []

test "known.txt rows parse; a bad id, a missing clause or field is refused with its line" (sys: &System) {
    a := sys.arena
    text := a.Fmt("# comment\n\n{i} | 23.1.3.30 Array.prototype.sort | peer sorts holes first\n", (i: SomeId)).Must()
    known := ParseKnown(a, text).Must()
    Assert(known.Len() == 1 && known[0].clause == "23.1.3.30 Array.prototype.sort" && known[0].note == "peer sorts holes first")
    Assert(FindKnown(known, SomeId).IsSome() && FindKnown(known, "x").IsNone())
    bad := [a.Fmt("{i} | clause\n", (i: SomeId)).Must(), a.Fmt("{i} |  | note\n", (i: SomeId)).Must(), "0123 | c | n\n", "0123456789ABCDEF0123456789abcdef0123456789abcdef0123456789abcdef | c | n\n"]
    for t in bad {
        match ParseKnown(a, t) {
            ok(_) { Assert(false) }
            err(e) {
                match e {
                    BadKnown(line) { Assert(line == 1) }
                    _ { Assert(false) }
                }
            }
        }
    }
    // Standard header comment line parses cleanly.
    Assert(ParseKnown(a, "# Row: id | clause | note\n").Must().Len() == 0)
    id := ProgramId(a, b"abc").Must()
    Assert(id == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
}

// FourRuns is a mismatch's four runs: Octavian's and three peers'.
FourRuns(a: &Arena): []EngineRun from a {
    ok := diff.Observation(exit: diff.Exit.Normal, code: 0, output: b"1\n", error_name: b"", error_message: b"", hash: b"")
    var octavian := ok
    octavian.output = b"2\n"
    var rs := List[EngineRun].New(a)
    rs.Push(EngineRun(engine: "default", run: octavian)).Must()
    for name in ["d8", "jsc", "js"] {
        rs.Push(EngineRun(engine: name, run: ok)).Must()
    }
    return rs.Done()[..]
}

// Refused asserts FileReport fails with the error `want` names and wrote nothing.
Refused(sys: &System, dir: str, vote: Vote, program: []u8, runs: []EngineRun, known: []Known, want: str) {
    match FileReport(sys.arena, sys.io, dir, vote, program, runs, known) {
        ok(_) { Assert(false) }
        err(e) {
            got := match e {
                NothingToFile { "nothing" }
                MissingProgram { "program" }
                MissingOutputs { "outputs" }
                AlreadyKnown { "known" }
                _ { "other" }
            }
            Assert(got == want)
        }
    }
    match fs.Stat(sys.io, dir) {
        ok(_) { Assert(false) }
        err(_) {}
    }
}

// TestDir is a fresh path under the temp directory for one test.
TestDir(sys: &System, name: str): str from sys {
    a := sys.arena
    var tag: [8]u8 = [0; 8]
    sys.io.Random(mut tag[..]).Must()
    var x: u64 = 0
    for b in tag {
        x = (x << 8) | u64(b)
    }
    return a.Fmt("{t}/oct_xeng_test_{n}_{x:016x}", (t: fs.TempDir(a, sys.io).Must(), n: name, x)).Must()
}

test "VT9: the filing tool refuses a report without the reduced program or the four outputs" (sys: &System) {
    a := sys.arena
    dir := TestDir(sys, "vt9")
    defer fs.RemoveAll(sys.io, dir) else {}
    runs := FourRuns(a)
    program := b"print([1].length + 1);\n"
    Refused(sys, dir, Vote.OctMismatch, b"", runs, NoKnown[..], "program")
    Refused(sys, dir, Vote.OctMismatch, b" \n\t\n", runs, NoKnown[..], "program")
    Refused(sys, dir, Vote.OctMismatch, program, runs[..3], NoKnown[..], "outputs")
    Refused(sys, dir, Vote.OctMismatch, program, runs[..1], NoKnown[..], "outputs")
    var unstarted := List[EngineRun].New(a)
    for r in runs {
        unstarted.Push(r).Must()
    }
    unstarted.ItemsMut()[2].run.exit = diff.Exit.NoStart
    Refused(sys, dir, Vote.OctMismatch, program, unstarted.Items(), NoKnown[..], "outputs")
    var twice := List[EngineRun].New(a)
    for r in runs {
        twice.Push(r).Must()
    }
    twice.ItemsMut()[3].engine = "d8"
    Refused(sys, dir, Vote.OctMismatch, program, twice.Items(), NoKnown[..], "outputs")
    Refused(sys, dir, Vote.Agree, program, runs, NoKnown[..], "nothing")
    Refused(sys, dir, Vote.NoVerdict, program, runs, NoKnown[..], "nothing")
    id := ProgramId(a, program).Must()
    known := [Known(id: id, clause: "c", note: "")]
    Refused(sys, dir, Vote.OctMismatch, program, runs, known[..], "known")
    // A complete report is written: the program and the four outputs.
    path := FileReport(a, sys.io, dir, Vote.OctMismatch, program, runs, NoKnown[..]).Must()
    Assert(path == a.Fmt("{d}/octavian-mismatch/{i}", (d: dir, i: id)).Must())
    Assert(simd.Equal(fs.ReadBytes(a, sys.io, a.Fmt("{p}/program.js", (p: path)).Must()).Must(), program))
    outputs := fs.ReadText(a, sys.io, a.Fmt("{p}/outputs.txt", (p: path)).Must()).Must()
    Assert(outputs.StartsWith(a.Fmt("verdict octavian-mismatch\nid {i}\n== default exit=normal code=0 error=: \n2\n== d8 ", (i: id)).Must()))
    Assert(outputs.Has("== js exit=normal code=0 error=: \n1\n"))
    // More peers than three may vote: five outputs are filed too.
    var five := List[EngineRun].New(a)
    for r in runs {
        five.Push(r).Must()
    }
    five.Push(EngineRun(engine: "hermes", run: runs[1].run)).Must()
    _ = FileReport(a, sys.io, dir, Vote.OctMismatch, b"print(5);\n", five.Items(), NoKnown[..]).Must()
    // A peer split is filed for review even when known.txt lists the program.
    split := FileReport(a, sys.io, dir, Vote.PeerSplit, program, runs, known[..]).Must()
    Assert(split.Has("/peer-split/"))
}

// QjsConfig is a configuration named name running the pinned qjs with the
// extra flags given before `--script`.
QjsConfig(sys: &System, name: str, extra: []str): diff.Config from sys {
    a := sys.arena
    qjs := FindPeer(TestPeers(sys), "qjs").Must()
    _ = fs.Stat(sys.io, qjs.path).Must()
    var argv := List[str].New(a)
    argv.Push(qjs.path).Must()
    for f in extra {
        argv.Push(a.Dup(f).Must()).Must()
    }
    argv.Push("--script").Must()
    return diff.Config(name: a.Dup(name).Must(), kind: diff.Kind.Peer, hash: false, argv: argv.Done()[..])
}

test "real qjs runs: the prelude's print and normalize, a planted mismatch filed, then refused as known" (sys: &System) {
    a := sys.arena
    work := TestDir(sys, "work")
    dir := TestDir(sys, "filed")
    defer fs.RemoveAll(sys.io, work) else {}
    defer fs.RemoveAll(sys.io, dir) else {}
    budget := time.Millis(10000)
    octavian := QjsConfig(sys, "octavian-planted", ["--std"][..])
    peers := [QjsConfig(sys, "p1", NoFlags[..]), QjsConfig(sys, "p2", NoFlags[..]), QjsConfig(sys, "p3", NoFlags[..])]
    // The prelude: print joins its arguments with spaces through String;
    // normalize prints a math line and returns each kind's stand-in.
    prog := b"print(1, 'a', null, [2, 3]);\nprint(normalize('math', Math.sin(1)) + 1, normalize('math', -0), normalize('sort', [3, 1, 2]).join(), normalize('date-parse', 5), normalize('intl', 'x') === '');\ntry { normalize('nope', 1); } catch (e) { print(e instanceof TypeError); }\n"
    runs := RunBallot(a, sys.io, &octavian, peers[..], prog, work, budget).Must()
    Assert(runs.Len() == 4 && runs[0].engine == "octavian-planted" && runs[3].engine == "p3")
    want := a.Fmt("1 a null 2,3\n{m}0.8414709848078965\n{m}-0\n1 0 1,2,3 0 true\ntrue\n", (m: NormMarker)).Must()
    for r in runs {
        Assert(r.run.exit == diff.Exit.Normal && simd.Equal(r.run.output, want.AsBytes()))
    }
    Assert(CastVote(runs) == Vote.Agree)
    // Planted: `--std` gives the "Octavian" run a global the peers lack.
    planted := b"print(typeof std);\n"
    filed := RunAndFile(a, sys.io, &octavian, peers[..], planted, work, budget, NoKnown[..], dir).Must()
    Assert(filed.vote == Vote.OctMismatch)
    outputs := fs.ReadText(a, sys.io, a.Fmt("{p}/outputs.txt", (p: filed.path)).Must()).Must()
    Assert(outputs.Has("== octavian-planted exit=normal code=0 error=: \nobject\n") && outputs.Has("== p3 exit=normal code=0 error=: \nundefined\n"))
    known := [Known(id: ProgramId(a, planted).Must(), clause: "c", note: "")]
    match RunAndFile(a, sys.io, &octavian, peers[..], planted, work, budget, known[..], dir) {
        ok(_) { Assert(false) }
        err(e) {
            match e {
                AlreadyKnown {}
                _ { Assert(false) }
            }
        }
    }
    // An uncaught error is compared by constructor name: no verdict to file.
    thrown := b"null.x;\n"
    match RunAndFile(a, sys.io, &octavian, peers[..], thrown, work, budget, NoKnown[..], dir) {
        ok(_) { Assert(false) }
        err(e) {
            match e {
                NothingToFile {}
                _ { Assert(false) }
            }
        }
    }
}

test "SC2's two vote programs run to their end under the pinned qjs" (sys: &System) {
    a := sys.arena
    work := TestDir(sys, "sc2")
    defer fs.RemoveAll(sys.io, work) else {}
    qjs := QjsConfig(sys, "qjs", NoFlags[..])
    for name in ["legacy-regexp", "error-stack-accessor"] {
        path := a.Fmt("{r}/tools/diff/xeng/sc2/{n}.js", (r: TestRoot(a, sys.io), n: name)).Must()
        program := fs.ReadBytes(a, sys.io, path).Must()
        runs := RunBallot(a, sys.io, &qjs, NoConfigs[..], program, work, time.Millis(10000)).Must()
        o := &runs[0].run
        Assert(o.exit == diff.Exit.Normal)
        // The first line names the feature and an answer; which answer is
        // the peer's vote, recorded in the status file, not asserted.
        line := str.From(o.output).Must()
        Assert(line.StartsWith(a.Fmt("{n} exposed\n", (n: name)).Must()) || line.StartsWith(a.Fmt("{n} absent\n", (n: name)).Must()))
    }
}
