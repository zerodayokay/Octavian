// Why: Runs an optional Test262 parse-and-skim conformance sweep driven by `scope.txt` and `parse-expectations.txt`, plus frontmatter/mode unit tests.
// What: Test262 frontmatter/scope/runner helpers and 3 unit tests.
// How: Parses each scoped Test262 file under its allowed strict/sloppy/module modes and checks skim parity when `OCT_PRISM_SUITES` is configured; skips suite I/O otherwise.

import std.fs

const T262Suite: str = "F:/LuxJs-ext/test262/test"

// Target language subdirectories; `language/` outside them is still walked for parse-negative tests.
const T262RowDirs: [12]str = [
    "language/comments/",
    "language/white-space/",
    "language/line-terminators/",
    "language/punctuators/",
    "language/keywords/",
    "language/reserved-words/",
    "language/future-reserved-words/",
    "language/identifiers/",
    "language/literals/",
    "language/source-text/",
    "language/statements/",
    "language/expressions/",
]

// One test's frontmatter, as far as a parse needs it.
struct T262Meta {
    negative_parse: bool
    only_strict: bool
    no_strict: bool
    raw: bool
    module: bool
    features: List[str]
}

// scope.txt's rows a parse needs: path prefixes with their milestones, features with milestone and status.
struct T262Scope {
    paths: List[(prefix: str, milestone: str)]
    features: List[(name: str, milestone: str, status: str)]
}

// Whether a test falls in the base Test262 parse scope (matching `oct_test262` without `--proposals`)
// (tools/test262/main/scope.mk): run, skip, or a feature scope.txt does not list (the runner's error).
enum T262Fit {
    Run
    Skip
    UnknownFeature
}

// Field `k` (0-based) of a `|`-separated row, trimmed; "" past the end.
T262Field(line: str, k: int): str from line {
    var i := 0
    for part in line.Split("|") {
        if i == k {
            return part.Trim()
        }
        i += 1
    }
    return ""
}

T262ReadScope(a: &Arena, text: str into a): OutOfMemory!T262Scope from a, text {
    var s := T262Scope(paths: List[(prefix: str, milestone: str)].New(a), features: List[(name: str, milestone: str, status: str)].New(a))
    for line in text.Lines() {
        if line.StartsWith("path |") {
            try s.paths.Push((prefix: T262Field(line, 1), milestone: T262Field(line, 2)))
        } else if line.StartsWith("feature |") {
            try s.features.Push((name: T262Field(line, 1), milestone: T262Field(line, 2), status: T262Field(line, 3)))
        }
    }
    return s
}

// Whether `rel` (relative to `test/`) and its features are in scope: longest matching path prefix in scope, and every
// feature enabled with status 1.0 (flag-gated or unsupported features are excluded).
T262InL1(s: &T262Scope, rel: str, m: &T262Meta): T262Fit {
    var best := -1
    var milestone := ""
    for p in s.paths.Items() {
        if rel.StartsWith(p.prefix) && p.prefix.Len() > best {
            best = p.prefix.Len()
            milestone = p.milestone
        }
    }
    if milestone != "L1" {
        return T262Fit.Skip
    }
    for f in m.features.Items() {
        var found := false
        for g in s.features.Items() {
            if g.name == f {
                if g.milestone != "L1" || g.status != "1.0" {
                    return T262Fit.Skip
                }
                found = true
                break
            }
        }
        if !found {
            return T262Fit.UnknownFeature
        }
    }
    return T262Fit.Run
}

// The words of a YAML flow list `[a, b]` after `key:` on `line`, pushed to `out`.
T262PushList(line: str into out, out: mut List[str]): OutOfMemory!void {
    open := line.Find("[") else { return }
    close := line.Find("]") else { return }
    if close <= open {
        return
    }
    for w in line[open + 1..close].Split(",") {
        t := w.Trim()
        if t.Len() > 0 {
            try out.Push(t)
        }
    }
}

// Reads test262's `/*--- ... ---*/` frontmatter of `text` (INTERPRETING.md): the negative phase, the flags and
// the features, in a block or flow list.
T262ReadMeta(a: &Arena, text: str into a): OutOfMemory!T262Meta from a, text {
    var m := T262Meta(negative_parse: false, only_strict: false, no_strict: false, raw: false, module: false, features: List[str].New(a))
    start := text.Find("/*---") else { return m }
    end := text.Find("---*/") else { return m }
    if end <= start {
        return m
    }
    var in_negative := false
    var in_features := false
    for line in text[start + 5..end].Lines() {
        t := line.Trim()
        indented := line.Len() > 0 && (line.StartsWith(" ") || line.StartsWith("\t"))
        if !indented {
            in_negative = t.StartsWith("negative:")
            in_features = t.StartsWith("features:")
        }
        if in_negative && t.StartsWith("phase:") && t.Has("parse") {
            m.negative_parse = true
        }
        if t.StartsWith("flags:") {
            var flags := List[str].New(a)
            try T262PushList(t, mut flags)
            for f in flags.Items() {
                if f == "onlyStrict" {
                    m.only_strict = true
                } else if f == "noStrict" {
                    m.no_strict = true
                } else if f == "raw" {
                    m.raw = true
                } else if f == "module" {
                    m.module = true
                }
            }
        }
        if t.StartsWith("features:") {
            try T262PushList(t, mut m.features)
        } else if in_features && t.StartsWith("- ") {
            try m.features.Push(t[2..t.Len()].Trim())
        }
    }
    return m
}

// Parses `text` once: true when it parses with no early error.
T262Parses(a: &Arena, text: str, module: bool, strict: bool): bool {
    var opts := ParseOptions.Default()
    opts.strict = strict
    // A parse error is returned; an early error found after parsing (Phase B / scope analysis) is
    // the unit's canonical error, as tests_early.mk's ExpectEarly reads it.
    unit := if module {
        ParseModule(a, "t262.js", text, opts) else { return false }
    } else {
        ParseScript(a, "t262.js", text, opts) else { return false }
    }
    return unit.canonical_error.IsNone()
}

// One mode of a test against its frontmatter, with the skim parity on a parse that is not forced strict: why it
// mismatches, or none.
T262Mismatch(a: &Arena, text: str, m: &T262Meta, strict: bool): ?str from a {
    ok := T262Parses(a, text, m.module, strict)
    if ok && m.negative_parse {
        return some("parses, expected a parse-phase error")
    }
    if !ok && !m.negative_parse {
        return some("parse error, expected to parse")
    }
    if ok && !strict && !SkimParityHolds(a, text, m.module) {
        return some("skim and parse disagree on a body")
    }
    return none
}

// A mismatch row as parse-expectations.txt writes it: `<path> | <mode> | parse | fail | <why>`.
struct T262Row {
    key: str
    why: str
}

// Runs one test file, pushing mismatches to `out`, and reports whether it is in scope and in `T262RowDirs`.
T262RunFile(sys: &System, s: &T262Scope, path: str, rel: str, out: mut List[T262Row]): OutOfMemory!(l1: bool, row_dir: bool) *sys into out {
    var fa := try Arena.New(sys.heap)
    defer fa.Free()
    text := fs.ReadText(&fa, sys.io, path) else {
        try out.Push(T262Row(key: try sys.arena.Fmt("{r} | * | parse", (r: rel)), why: "unreadable"))
        return (l1: false, row_dir: false)
    }
    m := try T262ReadMeta(&fa, text)
    match T262InL1(s, rel, &m) {
        .Run {}
        .Skip { return (l1: false, row_dir: false) }
        .UnknownFeature {
            try out.Push(T262Row(key: try sys.arena.Fmt("{r} | * | parse", (r: rel)), why: "a feature scope.txt does not list"))
            return (l1: false, row_dir: false)
        }
    }
    var row_dir := false
    for d in T262RowDirs {
        if rel.StartsWith(d) {
            row_dir = true
            break
        }
    }
    var modes: [2](name: str, strict: bool) = [(name: "sloppy", strict: false), (name: "strict", strict: true)]
    var lo := 0
    var hi := 2
    if m.module {
        modes[0] = (name: "module", strict: true)
        hi = 1
    } else if m.raw || m.no_strict {
        hi = 1
    } else if m.only_strict {
        lo = 1
    }
    for i in lo..hi {
        if why := T262Mismatch(&fa, text, &m, modes[i].strict) {
            try out.Push(T262Row(key: try sys.arena.Fmt("{r} | {mode} | parse", (r: rel, mode: modes[i].name)), why: try sys.arena.Fmt("{w}", (w: why))))
        }
    }
    return (l1: true, row_dir: row_dir)
}

// The report directory OCT_PRISM_SUITES names, which turns on the suite runs of this file and tests_size.mk; none
// when they are off.
SuitesReportDir(sys: &System): ?str from sys {
    return sys.Env("OCT_PRISM_SUITES")
}

// Writes `text` to `name` in the report directory `dir`; false when the path cannot be formed or the write fails,
// which the calling test asserts against.
SuitesWriteReport(sys: &System, dir: str, name: str, text: str): bool {
    path := sys.arena.Fmt("{d}/{n}", (d: dir, n: name)) else { return false }
    fs.WriteAll(sys.io, path, text.AsBytes()) else { return false }
    return true
}

// The repository root seen from the test's directory.
SuitesRoot(sys: &System): str {
    for c in [".", "..", "../..", "../../.."] {
        probe := sys.arena.Fmt("{c}/tests/test262/scope.txt", (c)) else { return "." }
        match fs.Stat(sys.io, probe) {
            ok(_) { return c }
            err(_) {}
        }
    }
    return "."
}

// The expected mismatch keys of parse-expectations.txt (`<path> | <mode> | parse`).
T262ReadExpected(a: &Arena, text: str): OutOfMemory!List[str] from a, text {
    var keys := List[str].New(a)
    for line in text.Lines() {
        t := line.Trim()
        if t.Len() == 0 || t.StartsWith("#") {
            continue
        }
        try keys.Push(try a.Fmt("{p} | {m} | {c}", (p: T262Field(t, 0), m: T262Field(t, 1), c: T262Field(t, 2))))
    }
    return keys
}

T262Has(keys: []str, k: str): bool {
    for x in keys {
        if x == k {
            return true
        }
    }
    return false
}

test "test262 L1 paths: every test parses or gives its parse-phase error, skim parity holds (L1-114)" (sys: &System) {
    dir := SuitesReportDir(sys) else { return }
    a := sys.arena
    root := SuitesRoot(sys)
    sc := T262ReadScope(a, fs.ReadText(a, sys.io, a.Fmt("{r}/tests/test262/scope.txt", (r: root)).Must()).Must()).Must()
    expected := T262ReadExpected(a, fs.ReadText(a, sys.io, a.Fmt("{r}/tests/test262/parse-expectations.txt", (r: root)).Must()).Must()).Must()
    var rows := List[T262Row].New(a)
    var counted := 0
    var in_row_dirs := 0
    var w := fs.Walk(sys.heap, sys.io, a.Fmt("{s}/language", (s: T262Suite)).Must()).Must()
    var pa := Arena.New(sys.heap).Must()
    for {
        entry := w.Next(&pa, sys.io).Must() else { break }
        p := entry.path.Str() else { continue }
        if entry.kind != fs.Kind.File || !p.EndsWith(".js") || p.EndsWith("_FIXTURE.js") {
            continue
        }
        // test262's relative path, with `/` separators.
        rel := a.Fmt("{r}", (r: p[T262Suite.Len() + 1..p.Len()].Replace(a, "\\", "/").Must())).Must()
        got := T262RunFile(sys, &sc, p, rel, mut rows).Must()
        if got.l1 {
            counted += 1
        }
        if got.row_dir {
            in_row_dirs += 1
        }
        pa.Reset()
    }
    w.Close()
    pa.Free()
    // Unexpected mismatches, then listed rows that now match (VT5's unexpected pass).
    var bad := 0
    var seen := List[str].New(a)
    var report := Text.New(a)
    for r in rows.Items() {
        seen.Push(r.key).Must()
        mark := if T262Has(expected.Items(), r.key) { "" } else { "  # unexpected" }
        if mark.Len() > 0 {
            bad += 1
        }
        report.Push(a.Fmt("{k} | fail | {w}{m}\n", (k: r.key, w: r.why, m: mark)).Must()).Must()
    }
    for k in expected.Items() {
        if !T262Has(seen.Items(), k) {
            report.Push(a.Fmt("# unexpected pass (remove from parse-expectations.txt): {k}\n", (k)).Must()).Must()
            bad += 1
        }
    }
    head := a.Fmt("# test262 parse (L1-114): {n} L1 tests ({d} in the row's directories), {m} mismatches, {b} unexpected\n", (n: counted, d: in_row_dirs, m: rows.Len(), b: bad)).Must()
    Assert(SuitesWriteReport(sys, dir, "test262-parse.txt", a.Fmt("{h}{r}", (h: head, r: report.Done())).Must()))
    Assert(counted > 0)
    Assert(bad == 0)
}

test "test262 frontmatter: negative phase, flags and features in both list forms (L1-114)" (sys: &System) {
    a := sys.arena
    text := "/*---\nnegative:\n  phase: parse\n  type: SyntaxError\nflags: [onlyStrict, module]\nfeatures:\n  - let\n  - arrow-function\n---*/\n$DONOTEVALUATE();\n"
    m := T262ReadMeta(a, text).Must()
    Assert(m.negative_parse && m.only_strict && m.module && !m.raw && !m.no_strict)
    Assert(m.features.Len() == 2 && m.features.Items()[0] == "let" && m.features.Items()[1] == "arrow-function")
    flow := T262ReadMeta(a, "/*---\nnegative:\n  phase: runtime\nfeatures: [class, let]\nflags: [raw]\n---*/\n").Must()
    Assert(!flow.negative_parse && flow.raw && flow.features.Len() == 2)
    sc := T262ReadScope(a, "path | language/statements/class/ | L3 | x\npath | language/ | L1 | y\nfeature | let | L1 | 1.0 |\nfeature | class | L3 | 1.0 |\nfeature | upsert | L1 | flag |\n").Must()
    Assert(T262InL1(&sc, "language/statements/class/a.js", &flow) == T262Fit.Skip)
    var plain := T262ReadMeta(a, "/*---\nfeatures: [let]\n---*/\n").Must()
    Assert(T262InL1(&sc, "language/statements/let/a.js", &plain) == T262Fit.Run)
    Assert(T262InL1(&sc, "language/statements/let/a.js", &flow) == T262Fit.Skip)
    flagged := T262ReadMeta(a, "/*---\nfeatures: [upsert]\n---*/\n").Must()
    Assert(T262InL1(&sc, "language/statements/let/a.js", &flagged) == T262Fit.Skip)
    plain.features.Push("unlisted-feature").Must()
    Assert(T262InL1(&sc, "language/statements/let/a.js", &plain) == T262Fit.UnknownFeature)
}

test "test262 parse modes: a parse negative must fail, a positive must parse and keep skim parity (L1-114)" (sys: &System) {
    a := sys.arena
    neg := T262ReadMeta(a, "/*---\nnegative:\n  phase: parse\n---*/\n").Must()
    pos := T262ReadMeta(a, "/*---\n---*/\n").Must()
    Assert(T262Mismatch(a, "var x = ;", &neg, false).IsNone())
    Assert(T262Mismatch(a, "var x = 1;", &neg, false).IsSome())
    Assert(T262Mismatch(a, "function f() { return 1; }", &pos, false).IsNone())
    Assert(T262Mismatch(a, "var x = ;", &pos, false).IsSome())
    // Binding `eval` is a strict-mode early error (13.3.1.1): sloppy parses, strict does not.
    Assert(T262Mismatch(a, "var eval = 1;", &pos, false).IsNone())
    Assert(T262Mismatch(a, "var eval = 1;", &pos, true).IsSome())
    // Early errors Prism reports on the unit rather than as a returned error count as parse errors.
    Assert(T262Mismatch(a, "{ let a; let a; }", &neg, false).IsNone())
    Assert(T262Mismatch(a, "{ let a; let a; }", &pos, false).IsSome())
    Assert(T262Mismatch(a, "with (o) {}", &neg, true).IsNone())
}
