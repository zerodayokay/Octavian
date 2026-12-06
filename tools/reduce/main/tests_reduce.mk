// Why: Tests end-to-end `oct_reduce` delta minimization with both fake and subprocess command oracles.
// What: `FakeOracle`, `QjsOracle`, and six `test` blocks including 500-line reduction and CLI option checks.
// How: Verifies preservation of exit status and output classes, 500-to-under-20-line minimization, refusal of passing originals, and corpus file creation.

import std.fs
import std.proc
import std.simd
import std.time

// FakeOracle judges by text alone: `mismatch output` while the program
// holds every marker of `need`, `mismatch exit,output` when it also
// holds `extra`, `agree` otherwise.
plain view struct FakeOracle {
    need: []str
    extra: str
}

impl Oracle for FakeOracle {
    Verdict(mut self, a: &Arena, io: Io, program: []u8): OracleError![]u8 from a {
        _ = a
        _ = io
        text := str.From(program) else {
            return b"agree"
        }
        for m in self.need {
            if !text.Has(m) {
                return b"agree"
            }
        }
        return if text.Has(self.extra) { b"mismatch exit,output" } else { b"mismatch output" }
    }
}

test "reduction keeps the outcome class and the differing fields, and only those" (sys: &System) {
    a := sys.arena
    need := ["var keep = 1;", "print(keep);"]
    var o := FakeOracle(need: need[..], extra: "throw")
    program := b"var a = 1;\nvar keep = 1;\nif (a) { var b = 2; throw b; }\nfor (var i = 0; i < 2; i++) { a += i; }\nprint(keep);\nprint(a);\n"
    target := o.Verdict(a, sys.io, program[..]).Must()
    Assert(simd.Equal(target, b"mismatch exit,output"))
    r := Reduce(a, sys.heap, sys.io, mut o, program[..], target, 1000).Must()
    Assert(simd.Equal(o.Verdict(a, sys.io, r.program).Must(), target))
    text := str.From(r.program).Must()
    // The throw is kept, since without it the differing fields change.
    Assert(text.Has("var keep = 1;") && text.Has("print(keep);") && text.Has("throw"))
    Assert(!text.Has("print(a)") && !text.Has("for ("))
    Assert(Lines(r.program) <= 4)
    var p := FakeOracle(need: need[..], extra: "never")
    plain := p.Verdict(a, sys.io, program[..]).Must()
    s := Reduce(a, sys.heap, sys.io, mut p, program[..], plain, 1000).Must()
    Assert(str.From(s.program).Must() == "var keep = 1;\nprint(keep);\n")
    // No candidate past max_runs, the last blank-line pass included.
    blank := b"var keep = 1;\n\nprint(keep);\n"
    none_run := Reduce(a, sys.heap, sys.io, mut p, blank[..], plain, 0).Must()
    Assert(none_run.runs == 0 && none_run.program.Len() == blank.Len())
}

// PlantedOracle runs qjs on the candidate plainly and with the wrapper
// `wrong` included first, and names what differs: the exit status, the
// output, both, or nothing.
plain view struct PlantedOracle {
    qjs: str
    wrong: str
    path: str
}

impl Oracle for PlantedOracle {
    Verdict(mut self, a: &Arena, io: Io, program: []u8): OracleError![]u8 from a {
        fs.WriteAll(io, self.path, program) else {
            fail OracleFailed
        }
        plain := [self.qjs, "--script", self.path]
        wrapped := [self.qjs, "-I", self.wrong, "--script", self.path]
        x := try RunQjs(a, io, plain[..])
        y := try RunQjs(a, io, wrapped[..])
        exit := x.code != y.code
        output := !simd.Equal(x.stdout, y.stdout)
        return if exit && output { b"mismatch exit,output" } else if exit { b"mismatch exit" } else if output { b"mismatch output" } else { b"agree" }
    }
}

// RunQjs runs argv within 10 s.
RunQjs(a: &Arena, io: Io, argv: []str): OracleError!proc.Output from a {
    scope s := io.Scope() {
        s.CancelAfter(time.Millis(10000))
        out := proc.Run(a, io, argv, b"", 1 << 20) else {
            fail OracleFailed
        }
        return out
    }
}

// TestDir is a fresh scratch directory for one test (ScratchDir).
TestDir(sys: &System, name: str): str from sys {
    a := sys.arena
    return ScratchDir(a, sys.io, a.Fmt("oct_reduce_test_{n}", (n: name)).Must()).Must()
}

// QjsPath reads the pinned qjs's path from tools/bench/peers.txt.
QjsPath(sys: &System): str from sys {
    a := sys.arena
    for c in [".", "..", "../.."] {
        p := a.Fmt("{c}/tools/bench/peers.txt", (c)).Must()
        text := fs.ReadText(a, sys.io, p) else {
            continue
        }
        for line in text.Lines() {
            var cols := List[str].New(a)
            for col in line.Split("|") {
                cols.Push(col.Trim()).Must()
            }
            if cols.Len() == 8 && cols[1] == "qjs" {
                return cols[6]
            }
        }
    }
    Assert(false)
    return ""
}

// Planted500 is a 500-line program: noise statements, loops and
// functions, and four planted lines whose output differs when
// Array.prototype.push is wrong.
Planted500(a: &Arena): []u8 from a {
    var t := Text.New(a)
    for i in 0..500 {
        line := if i == 100 {
            a.Fmt("var xs = [];", ()).Must()
        } else if i == 200 {
            a.Fmt("function pushIt(v) {{ xs.push(v); return xs.length; }}", ()).Must()
        } else if i == 300 {
            a.Fmt("var count = pushIt(41) + n7;", ()).Must()
        } else if i == 450 {
            a.Fmt("print(\"xs\", xs[0], count);", ()).Must()
        } else if i % 50 == 25 {
            a.Fmt("for (var k{i} = 0; k{i} < 3; k{i}++) {{ if (k{i} % 2) {{ print(\"loop\", k{i}, n{j}); }} else {{ n{j} += k{i}; }} }}", (i, j: i - 1)).Must()
        } else if i % 40 == 13 {
            a.Fmt("function g{i}(a, b) {{ var t = a * {m} + b; if (t > 10) {{ return t - 10; }} return t; }}", (i, m: i % 7)).Must()
        } else {
            a.Fmt("var n{i} = ({i} * 7) % 13; print(\"n{i}\", n{i}, typeof n{i} === \"number\" ? n{i} + 1 : 0);", (i)).Must()
        }
        t.Push(line).Must()
        t.PushChar('\n').Must()
    }
    return t.Done().AsBytes()
}

test "a planted mismatch in a 500-line program reduces under 20 lines and lands in the corpus directory" (sys: &System) {
    a := sys.arena
    work := TestDir(sys, "planted")
    defer fs.RemoveAll(sys.io, work) else {}
    wrong := a.Fmt("{w}/wrong.js", (w: work)).Must()
    fs.WriteAll(sys.io, wrong, b"Array.prototype.push = function (v) { this[this.length] = v + 1; return this.length; };\n").Must()
    var o := PlantedOracle(qjs: QjsPath(sys), wrong: wrong, path: a.Fmt("{w}/candidate.js", (w: work)).Must())
    program := Planted500(a)
    Assert(Lines(program) == 500)
    target := o.Verdict(a, sys.io, program).Must()
    Assert(simd.Equal(target, b"mismatch output"))

    r := Reduce(a, sys.heap, sys.io, mut o, program, target, 2000).Must()
    Assert(simd.Equal(o.Verdict(a, sys.io, r.program).Must(), b"mismatch output"))
    Assert(Lines(r.program) < 20)
    text := str.From(r.program).Must()
    Assert(text.Has("push") && text.Has("print"))

    // It lands in the corpus directory, never over a recorded case.
    corpus := a.Fmt("{w}/diff-tests", (w: work)).Must()
    path := Land(a, sys.io, corpus, "", "some/dir/planted-push.js", r.program).Must()
    Assert(path.EndsWith("/planted-push.js"))
    landed := fs.ReadText(a, sys.io, path).Must()
    Assert(landed.StartsWith("// Reduced by oct_reduce from planted-push.js") && landed.EndsWith(text))
    Assert(Lines(landed.AsBytes()) < 21)
    match Land(a, sys.io, corpus, "", "planted-push.js", r.program) {
        ok(_) { Assert(false) }
        err(_) {}
    }
}

test "the command oracle's verdict is the exit status, then the output without carriage returns" (sys: &System) {
    a := sys.arena
    work := TestDir(sys, "command")
    defer fs.RemoveAll(sys.io, work) else {}
    argv := [QjsPath(sys), "--script"]
    var o := CommandOracle(argv: argv[..], path: a.Fmt("{w}/candidate.js", (w: work)).Must(), budget: time.Millis(10000))
    Assert(simd.Equal(o.Verdict(a, sys.io, b"print('hi', 1 + 1);\n").Must(), b"exit 0\nhi 2\n"))
    Assert(simd.Equal(o.Verdict(a, sys.io, b"print(1); throw 0;\n").Must(), b"exit 1\n1\n"))
    none_argv := ["./no-such-oracle.exe"]
    var missing := CommandOracle(argv: none_argv[..], path: o.path, budget: time.Millis(10000))
    match missing.Verdict(a, sys.io, b"1;\n") {
        ok(_) { Assert(false) }
        err(_) {}
    }
    // A command past its budget gives no verdict, which oct_reduce refuses
    // to reduce: every candidate that kept it would cost the whole budget.
    var slow := CommandOracle(argv: argv[..], path: o.path, budget: time.Millis(300))
    stuck := slow.Verdict(a, sys.io, b"for (;;) {}\n").Must()
    Assert(simd.Equal(stuck, b"timeout") && NoVerdict(stuck))
    Assert(NoVerdict(b"too-large") && !NoVerdict(b"exit 1\n"))
}

test "oct_reduce refuses an original that passes, gets no verdict, or makes the oracle fail itself" {
    Assert(Refusal(b"exit 0\nagree - - p.js\n") == 1)
    Assert(Refusal(b"timeout") == 2 && Refusal(b"too-large") == 2)
    // Status 2 is oct_diff's usage or runner error: no verdict to keep.
    Assert(Refusal(b"exit 2\n") == 2 && Refusal(b"exit 2\nrunner-error - - p.js\n") == 2)
    Assert(Refusal(b"exit 1\nmismatch ray output p.js\n") == 0 && Refusal(b"exit 20\n") == 0 && Refusal(b"exit 101\n") == 0)
}

test "a reduction through the command oracle keeps the exit status and the output" (sys: &System) {
    a := sys.arena
    work := TestDir(sys, "command_reduce")
    defer fs.RemoveAll(sys.io, work) else {}
    argv := [QjsPath(sys), "--script"]
    var o := CommandOracle(argv: argv[..], path: a.Fmt("{w}/candidate.js", (w: work)).Must(), budget: time.Millis(10000))
    program := b"var a = 1;\nvar b = a + 2;\nfunction f(x) { return x * b; }\nif (a) { a = f(2); }\nprint(\"x\");\nnull.g;\nvar c = 4;\n"
    target := o.Verdict(a, sys.io, program[..]).Must()
    Assert(simd.Equal(target, b"exit 1\nx\n"))
    r := Reduce(a, sys.heap, sys.io, mut o, program[..], target, 500).Must()
    Assert(str.From(r.program).Must() == "print(\"x\");\nnull.g;\n")
}

test "the command line: input, options and the oracle after --" {
    args := ["oct_reduce", "--out", "o", "--max-runs", "7", "p.js", "--", "oct_diff", "run"]
    o := ParseArgs(args[..]).Must()
    Assert(o.input == "p.js" && o.out == "o" && o.max_runs == 7 && o.oracle.Len() == 2 && o.oracle[0] == "oct_diff")
    // A reduced program lands in `tests/corpus/diff-tests` unless `--out` specifies another directory.
    Assert(ParseArgs(["oct_reduce", "p.js", "--", "x"][..]).Must().out == "tests/corpus/diff-tests")
    Assert(ParseArgs(["oct_reduce", "p.js"][..]).IsNone())
    Assert(ParseArgs(["oct_reduce", "--", "x"][..]).IsNone())
    Assert(ParseArgs(["oct_reduce", "--max-runs", "0", "p.js", "--", "x"][..]).IsNone())
    Assert(BaseName("a/b\\c.js") == "c.js" && Lines(b"a\nb") == 2 && Lines(b"a\n") == 1)
}
