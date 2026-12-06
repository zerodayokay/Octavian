// Why: Verifies that `diff.RunProgram` classifies every outcome (`Agree`, `Mismatch`, `Inconclusive`, `BaselineError`, `Nondeterministic`) against real `qjs` subprocesses.
// What: `TestRoot`, `TestPeers`, `TestConfigs`, `TestWork`, `TestRun`, `HashOf`, and eight `test` blocks covering all outcome classes and hash edge cases.
// How: Drives planted wrappers, flags, infinite loops, stack overflows, marker-file flakiness, and exit-101 scripts through `qjs` configurations.

import diff
import std.fs
import std.time
import xeng

// TestRoot finds the workspace root (the directory holding MK_VERSION)
// from the test's working directory.
TestRoot(io: Io): ?str {
    for c in [".", "..", "../.."] {
        pin := if c == "." { "MK_VERSION" } else if c == ".." { "../MK_VERSION" } else { "../../MK_VERSION" }
        match fs.Stat(io, pin) {
            ok(_) { return some(c) }
            err(_) {}
        }
    }
    return none
}

// TestPeers reads the pinned peers and checks that qjs is on disk.
TestPeers(sys: &System): []xeng.Peer from sys {
    a := sys.arena
    root := TestRoot(sys.io).Must()
    text := fs.ReadText(a, sys.io, a.Fmt("{r}/tools/bench/peers.txt", (r: root)).Must()).Must()
    peers := xeng.ParsePeers(a, text).Must()
    qjs := xeng.FindPeer(peers, "qjs").Must()
    _ = fs.Stat(sys.io, qjs.path).Must()
    return peers
}

// TestConfigs parses a configuration table and resolves its peers.
TestConfigs(sys: &System, table: str): []diff.Config from sys {
    a := sys.arena
    peers := TestPeers(sys)
    var rows := diff.ParseTable(a, table).Must()
    xeng.ResolvePeers(a, rows.ItemsMut(), peers).Must()
    return rows.Done()[..]
}

// TestWork is a fresh scratch directory for one test (ScratchDir).
TestWork(sys: &System, name: str): str from sys {
    a := sys.arena
    dir := ScratchDir(a, sys.io, a.Fmt("oct_diff_test_{n}", (n: name)).Must()).Must()
    fs.MakeDirAll(sys.io, dir).Must()
    return dir
}

// TestRun runs program under configs in work with a 5 s budget.
TestRun(sys: &System, configs: []diff.Config, program: str, work: str): diff.Report from sys, configs {
    return diff.RunProgram(sys.arena, sys.io, configs, program.AsBytes(), work, time.Millis(5000), true).Must()
}

test "agree: one program, two qjs configurations, every field equal" (sys: &System) {
    work := TestWork(sys, "agree")
    defer fs.RemoveAll(sys.io, work) else {}
    configs := TestConfigs(sys, "base | octavian | hash | {peer:qjs} --script\nsame | octavian | hash | {peer:qjs} --script\npeer | peer | - | {peer:qjs} --script\n")
    r := TestRun(sys, configs, "var o = {a: 1, b: [1, 2]};\nprint(o.a + o.b.length, JSON.stringify(o));\n", work)
    Assert(r.outcome == diff.Outcome.Agree)
    Assert(r.base.exit == diff.Exit.Normal)
    Assert(str.From(r.base.output).Must() == "3 {\"a\":1,\"b\":[1,2]}\n")
    Assert(r.base.hash.Len() == 8)
}

test "mismatch: a wrong wrapper changes output, a module flag changes this, a prelude changes only global state" (sys: &System) {
    work := TestWork(sys, "mismatch")
    defer fs.RemoveAll(sys.io, work) else {}
    a := sys.arena
    wrong := a.Fmt("{w}/wrong.js", (w: work)).Must()
    fs.WriteAll(sys.io, wrong, b"Array.prototype.push = function (v) { this[this.length] = v + 1; return this.length; };\n").Must()
    extra := a.Fmt("{w}/extra.js", (w: work)).Must()
    fs.WriteAll(sys.io, extra, b"globalThis.planted = 1;\n").Must()
    table := a.Fmt("base | octavian | hash | {{peer:qjs}} --script\nwrong | octavian | hash | {{peer:qjs}} -I {w} --script\nmodule | octavian | - | {{peer:qjs}} --module\nextra | octavian | hash | {{peer:qjs}} -I {e} --script\n", (w: wrong, e: extra)).Must()
    configs := TestConfigs(sys, table)

    // Output: the wrapper's push adds one.
    pushed := "var xs = []; xs.push(41); print(xs[0]);\n"
    r1 := TestRun(sys, configs[0..2], pushed, work)
    Assert(r1.outcome == diff.Outcome.Mismatch && r1.config == "wrong")
    Assert(r1.diff.output && !r1.diff.exit && !r1.diff.error_name)

    // Output: `this` at the top level is undefined in a module.
    module_cfgs := [configs[0], configs[2]]
    r2 := TestRun(sys, module_cfgs[..], "print(typeof this);\n", work)
    Assert(r2.outcome == diff.Outcome.Mismatch && r2.config == "module" && r2.diff.output)

    // The global-state hash alone: same output, one more global property.
    extra_cfgs := [configs[0], configs[3]]
    r3 := TestRun(sys, extra_cfgs[..], "var x = 1; print(x);\n", work)
    Assert(r3.outcome == diff.Outcome.Mismatch && r3.config == "extra")
    Assert(r3.diff.hash && !r3.diff.output && !r3.diff.exit)

    // An uncaught exception's message alone, against a `octavian` row.
    thrown := "var ys = []; ys.push(3); throw new TypeError(ys[0]);\n"
    r4 := TestRun(sys, configs[0..2], thrown, work)
    Assert(r4.outcome == diff.Outcome.Mismatch && r4.diff.error_message && !r4.diff.error_name)
    Assert(str.From(r4.base.error_name).Must() == "TypeError" && str.From(r4.base.error_message).Must() == "3")
}

// HashOf runs program with the hash epilogue in qjs and returns its hash.
HashOf(sys: &System, configs: []diff.Config, program: str, work: str): str from sys {
    r := TestRun(sys, configs, program, work)
    Assert(r.outcome == diff.Outcome.Agree && r.base.hash.Len() == 8)
    return sys.arena.Dup(str.From(r.base.hash).Must()).Must()
}

test "the global-state hash tells a string key from a symbol key of its text, and -0 from 0" (sys: &System) {
    work := TestWork(sys, "hash")
    defer fs.RemoveAll(sys.io, work) else {}
    configs := TestConfigs(sys, "base | octavian | hash | {peer:qjs} --script\n")
    Assert(HashOf(sys, configs, "var o = {}; o[\"Symbol(x)\"] = 1;\n", work) != HashOf(sys, configs, "var o = {}; o[Symbol(\"x\")] = 1;\n", work))
    Assert(HashOf(sys, configs, "var z = 0;\n", work) != HashOf(sys, configs, "var z = -0;\n", work))
    Assert(HashOf(sys, configs, "var o = { a: [1] };\n", work) != HashOf(sys, configs, "var o = { a: [2] };\n", work))
}

test "inconclusive: the time budget, and a stack overflow against a peer" (sys: &System) {
    work := TestWork(sys, "inconclusive")
    defer fs.RemoveAll(sys.io, work) else {}
    configs := TestConfigs(sys, "base | octavian | - | {peer:qjs} --script\noctavian | octavian | - | {peer:qjs} --script\npeer | peer | - | {peer:qjs} --script --stack-size 64\n")
    budget := time.Millis(500)
    loop := diff.RunProgram(sys.arena, sys.io, configs, b"for (;;) {}\n", work, budget, true).Must()
    Assert(loop.outcome == diff.Outcome.Inconclusive && loop.config == "base")
    Assert(loop.base.exit == diff.Exit.Timeout)
    // What a killed run printed is no result, so it is not read.
    printing := diff.RunProgram(sys.arena, sys.io, configs[0..1], b"for (var i = 0; i < 100000; i++) print(i);\nfor (;;) {}\n", work, budget, true).Must()
    Assert(printing.base.exit == diff.Exit.Timeout && printing.base.output.Len() == 0)

    // The same overflow in two internal runs must agree; against a
    // peer with a smaller stack, the printed depth differs and the pair
    // is inconclusive.
    deep := "var d = 0; function f() { d++; f(); } try { f(); } catch (e) { print(d > 0); } f();\n"
    internal := TestRun(sys, configs[0..2], deep, work)
    Assert(internal.outcome == diff.Outcome.Agree)
    Assert(diff.IsStackOverflow(&internal.base))
    peer_cfgs := [configs[0], configs[2]]
    vs_peer := TestRun(sys, peer_cfgs[..], "var d = 0; function f() { d++; f(); } try { f(); } catch (e) { print(d); }\nf();\n", work)
    Assert(vs_peer.outcome == diff.Outcome.Inconclusive && vs_peer.config == "peer")
    // Inconclusive for the overflow, not for a limit: the peer ran to its
    // uncaught RangeError, after printing another depth.
    Assert(diff.IsStackOverflow(&vs_peer.other) && !diff.IsLimit(&vs_peer.other) && vs_peer.diff.output)
}

test "a mismatch outranks a configuration whose second run passes the budget" (sys: &System) {
    work := TestWork(sys, "held")
    defer fs.RemoveAll(sys.io, work) else {}
    a := sys.arena
    // `flaky` prints an extra line on its first run, which leaves a marker
    // file, and loops for ever on its second; `wrong` is a plain mismatch.
    var marker := Text.New(a)
    marker.PushReplaced(a.Fmt("{w}/flaky.marker", (w: work)).Must(), "\\", "/").Must()
    flaky := a.Fmt("{w}/flaky.js", (w: work)).Must()
    flaky_src := a.Fmt("var m = std.open(\"{m}\", \"r\");\nif (m === null) {{ m = std.open(\"{m}\", \"w\"); m.close(); print(\"planted\"); }} else {{ m.close(); for (;;) {{}} }}\n", (m: marker.Str())).Must()
    fs.WriteAll(sys.io, flaky, flaky_src.AsBytes()).Must()
    wrong := a.Fmt("{w}/wrong.js", (w: work)).Must()
    fs.WriteAll(sys.io, wrong, b"Array.prototype.push = function (v) { this[this.length] = v + 1; return this.length; };\n").Must()
    table := a.Fmt("base | octavian | - | {{peer:qjs}} --script\nflaky | octavian | - | {{peer:qjs}} --std -I {f} --script\nwrong | octavian | - | {{peer:qjs}} -I {w} --script\n", (f: flaky, w: wrong)).Must()
    configs := TestConfigs(sys, table)
    r := diff.RunProgram(a, sys.io, configs, b"var xs = []; xs.push(41); print(xs[0]);\n", work, time.Millis(1000), true).Must()
    Assert(r.outcome == diff.Outcome.Mismatch && r.config == "wrong" && r.diff.output)
    // Alone, the flaky configuration is inconclusive, not nondeterministic.
    fs.Remove(sys.io, marker.Str()).Must()
    alone := diff.RunProgram(a, sys.io, configs[0..2], b"print(1);\n", work, time.Millis(1000), true).Must()
    Assert(alone.outcome == diff.Outcome.Inconclusive && alone.config == "flaky")
    // Held with the baseline's run (gen-run's run-to-end check reads it)
    // and flaky's first, differing from the baseline in output.
    Assert(alone.base.exit == diff.Exit.Normal && str.From(alone.base.output).Must() == "1\n")
    Assert(str.From(alone.other.output).Must() == "planted\n1\n" && alone.diff.output && !alone.diff.exit)
}

test "baseline-error: a baseline that crashes, and one that cannot start" (sys: &System) {
    work := TestWork(sys, "baseline")
    defer fs.RemoveAll(sys.io, work) else {}
    a := sys.arena
    crash := a.Fmt("{w}/crash.js", (w: work)).Must()
    fs.WriteAll(sys.io, crash, b"std.exit(101);\n").Must()
    table := a.Fmt("base | octavian | - | {{peer:qjs}} --std --script\nmissing | octavian | - | ./no-such-engine.exe\ncrashing | octavian | - | {{peer:qjs}} --std -I {c} --script\n", (c: crash)).Must()
    configs := TestConfigs(sys, table)
    // Status 101 is an Octavian panic: no result to compare.
    crashed := TestRun(sys, configs[0..1], "print(1); std.exit(101);\n", work)
    Assert(crashed.outcome == diff.Outcome.BaselineError && crashed.config == "base")
    Assert(crashed.base.exit == diff.Exit.Crash && crashed.base.code == 101)

    no_start := [configs[1], configs[0]]
    r := TestRun(sys, no_start[..], "print(1);\n", work)
    Assert(r.outcome == diff.Outcome.BaselineError && r.config == "missing" && r.base.exit == diff.Exit.NoStart)

    // The same crash in a configuration other than the baseline is a mismatch.
    late := [configs[0], configs[2]]
    m := TestRun(sys, late[..], "print(1);\n", work)
    Assert(m.outcome == diff.Outcome.Mismatch && m.config == "crashing" && m.diff.exit && m.other.exit == diff.Exit.Crash)
}

test "nondeterministic: DF1's second run catches a program whose result changes" (sys: &System) {
    work := TestWork(sys, "nondet")
    defer fs.RemoveAll(sys.io, work) else {}
    configs := TestConfigs(sys, "base | octavian | - | {peer:qjs} --script\n")
    r := TestRun(sys, configs, "print(Math.random());\n", work)
    Assert(r.outcome == diff.Outcome.Nondeterministic && r.config == "base" && r.diff.output)
}
