// Why: Runs TypeScript, JSX, and JS frontend conformance cases through Prism, Lumen compilation, and `lumen/verify`.
// What: `ConfVerifyLimits`, `ConfCase`, `CaseResult`, `SuiteReport`, `ConfSink`, `RunCase`, `RunSuite`, `SourceKindForPath`, and `Main`.
// How: Parses/lowers each case, verifies `LineTable` offset preservation, compiles to Lumen `CodeRecord`s, round-trips trusted-space images, and runs `lumen/verify`.

import oct_front.lumen
import oct_front.lumen.verify
import oct_front.prism
import oct_front.prism.ts
import std.fs
import std.proc

// Generous verification limits for standalone frontend conformance checking.
const ConfVerifyLimits: verify.Limits = verify.Limits(
    intrinsics: 64,
    runtime_fns: 256,
    messages: 64,
    module_vars: 256,
)

/// One conformance case evaluated by `RunCase`.
struct ConfCase {
    name: str
    source: str
    kind: prism.SourceKind
    goal: prism.ParseGoal
    jsx: ts.JsxOptions
    experimental_structs: bool
    compile: bool
    expect_error: bool
    check_lines: bool
}

/// Outcome of executing one `ConfCase`.
struct CaseResult {
    name: str
    passed: bool
    records_verified: int
    detail: str
}

/// Aggregate report returned by `RunSuite`.
struct SuiteReport {
    passed: int
    failed: int
    records_verified: int
    failures: List[CaseResult]
}

// Collects encoded trusted-space images and per-function capture slices for LV12/LV14 verification.
view struct ConfSink {
    a: &Arena
    images: List[[]u8]
    captures: List[[]lumen.CaptureDesc]
}

impl lumen.RecordSink for ConfSink {
    Make(mut self, rec: &lumen.CodeRecord): lumen.LumenError!u32 {
        img := try lumen.WriteImage(self.a, rec)
        try self.images.Push(img)
        src_caps := rec.captures.Items()
        var cap_copy := try self.a.Slice[lumen.CaptureDesc](src_caps.Len())
        for i in 0..src_caps.Len() {
            cap_copy[i] = src_caps[i]
        }
        try self.captures.Push(cap_copy[..])
        return Trunc[u32](self.images.Len())
    }
}

impl verify.ChildCaptures for ConfSink {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        if fn_index == 0 || int(fn_index) > self.captures.Len() {
            return none
        }
        return some(self.captures.Items()[int(fn_index) - 1])
    }
}

// Verifies every record emitted into `sink` via `ReadImage` round-trip and `verify.Verify`.
VerifyAllRecords(a: &Arena, sink: &ConfSink): OutOfMemory!(ok: bool, detail: str) from a {
    var v := verify.Verifier.New(a)
    for idx in 0..sink.images.Len() {
        rec := lumen.ReadImage(a, sink.images.Items()[idx]) else {
            return (ok: false, detail: try a.Fmt("ReadImage failed on record {i}", (i: idx + 1)))
        }
        verify.Verify(mut v, &rec, &ConfVerifyLimits, sink) else err {
            match err {
                verify.Rejected {
                    rej := v.LastRejection()
                    rule_s := verify.RuleId(rej.rule)
                    return (
                        ok: false,
                        detail: try a.Fmt("lumen/verify rejected record {i} ({r} at pc={p})", (i: idx + 1, r: rule_s, p: rej.pc)),
                    )
                }
                OutOfMemory { fail OutOfMemory }
            }
        }
    }
    return (ok: true, detail: "")
}

// Checks TS4 line-table preservation: lexer line starts match canonical `LineTable.FromBytes`.
CheckLineTableMatch(a: &Arena, src_bytes: []u8, got: &prism.LineTable): OutOfMemory!(ok: bool, detail: str) from a {
    want := try prism.LineTable.FromBytes(a, src_bytes)
    if got.entries.Len() != want.entries.Len() {
        return (
            ok: false,
            detail: try a.Fmt("TS4 line count mismatch: got {g}, want {w}", (g: got.entries.Len(), w: want.entries.Len())),
        )
    }
    for i in 0..want.entries.Len() {
        if got.entries[i].start != want.entries[i].start {
            return (
                ok: false,
                detail: try a.Fmt("TS4 line {l} start offset mismatch: got {g}, want {w}", (l: i + 1, g: got.entries[i].start, w: want.entries[i].start)),
            )
        }
    }
    return (ok: true, detail: "")
}

// Runs one conformance case: parse, optional TS4 line-table check, optional Lumen compile + verify.
RunCase(a: &Arena, c: &ConfCase): OutOfMemory!CaseResult from a {
    name_copy := try a.Dup(c.name)
    src := prism.Source.FromStr(a, name_copy, c.source, c.kind, c.goal) else {
        return CaseResult(name: name_copy, passed: false, records_verified: 0, detail: "source construction failed")
    }
    var opts := prism.ParseOptions.Default()
    opts.jsx = c.jsx
    opts.experimental_structs = c.experimental_structs

    unit := prism.ParseSource(a, src, opts) else err {
        if c.expect_error {
            return CaseResult(name: name_copy, passed: true, records_verified: 0, detail: "")
        }
        msg := match err {
            prism.ParseError(kind: k, pos: p, phase: _) {
                try a.Fmt("parse error at {p}: {m}", (p: p, m: k.Message()))
            }
            prism.LexError(kind: _, pos: p) {
                try a.Fmt("lex error at {p}", (p: p))
            }
            OutOfMemory { fail OutOfMemory }
        }
        return CaseResult(name: name_copy, passed: false, records_verified: 0, detail: msg)
    }

    has_err := unit.canonical_error.IsSome() || unit.diagnostics.Len() > 0
    if c.expect_error {
        if has_err {
            return CaseResult(name: name_copy, passed: true, records_verified: 0, detail: "")
        }
        return CaseResult(name: name_copy, passed: false, records_verified: 0, detail: "expected parse/early error, but parse succeeded")
    }
    if has_err {
        d := unit.canonical_error else { unit.diagnostics[0] }
        msg := try a.Fmt("diagnostic at {p}: {m}", (p: d.pos, m: d.Message()))
        return CaseResult(name: name_copy, passed: false, records_verified: 0, detail: msg)
    }

    if c.check_lines {
        lt_chk := try CheckLineTableMatch(a, src.bytes, &unit.line_table)
        if !lt_chk.ok {
            return CaseResult(name: name_copy, passed: false, records_verified: 0, detail: lt_chk.detail)
        }
    }

    if !c.compile || c.goal == prism.ParseGoal.ModuleGoal {
        return CaseResult(name: name_copy, passed: true, records_verified: 0, detail: "")
    }

    var sink := ConfSink(
        a: a,
        images: List[[]u8].New(a),
        captures: List[[]lumen.CaptureDesc].New(a),
    )
    _ = lumen.GenerateScript(a, &unit, mut sink) else err {
        msg := match err {
            lumen.Unsupported(what: w, pos: p) {
                rname := match w {
                    lumen.Refusal.Generator { "Generator" }
                    lumen.Refusal.Async { "Async" }
                    lumen.Refusal.Module { "Module" }
                }
                try a.Fmt("lumen refused ({w}) at {p}", (w: rname, p: p))
            }
            lumen.GenInternal(pos: p) {
                try a.Fmt("lumen internal error at {p}", (p: p))
            }
            OutOfMemory { fail OutOfMemory }
            _ { "lumen bytecode encoding error" }
        }
        return CaseResult(name: name_copy, passed: false, records_verified: 0, detail: msg)
    }

    vr := try VerifyAllRecords(a, &sink)
    if !vr.ok {
        return CaseResult(name: name_copy, passed: false, records_verified: sink.images.Len(), detail: vr.detail)
    }
    return CaseResult(name: name_copy, passed: true, records_verified: sink.images.Len(), detail: "")
}

// Runs a slice of `ConfCase`s and aggregates pass/fail counts and verified record totals.
RunSuite(a: &Arena, cases: []ConfCase): OutOfMemory!SuiteReport from a {
    var passed := 0
    var failed := 0
    var records := 0
    var failures := List[CaseResult].New(a)
    for i in 0..cases.Len() {
        res := try RunCase(a, &cases[i])
        records += res.records_verified
        if res.passed {
            passed += 1
        } else {
            failed += 1
            try failures.Push(res)
        }
    }
    return SuiteReport(passed: passed, failed: failed, records_verified: records, failures: failures)
}

// --- Path classification & directory collection ---

HasSuffix(s: str, suffix: str): bool {
    sb := s.AsBytes()
    eb := suffix.AsBytes()
    if sb.Len() < eb.Len() {
        return false
    }
    off := sb.Len() - eb.Len()
    for i in 0..eb.Len() {
        if sb[off + i] != eb[i] {
            return false
        }
    }
    return true
}

HasPrefix(s: str, prefix: str): bool {
    sb := s.AsBytes()
    pb := prefix.AsBytes()
    if sb.Len() < pb.Len() {
        return false
    }
    for i in 0..pb.Len() {
        if sb[i] != pb[i] {
            return false
        }
    }
    return true
}

// Infers Prism `(SourceKind, ParseGoal)` from a file path extension, or none if unsupported.
SourceKindForPath(path: str): ?(kind: prism.SourceKind, goal: prism.ParseGoal) {
    if HasSuffix(path, ".mtsx") {
        return some((kind: prism.SourceKind.TsxModule, goal: prism.ParseGoal.ModuleGoal))
    }
    if HasSuffix(path, ".tsx") {
        return some((kind: prism.SourceKind.Tsx, goal: prism.ParseGoal.ScriptGoal))
    }
    if HasSuffix(path, ".mts") {
        return some((kind: prism.SourceKind.TypeScriptModule, goal: prism.ParseGoal.ModuleGoal))
    }
    if HasSuffix(path, ".cts") || HasSuffix(path, ".ts") {
        return some((kind: prism.SourceKind.TypeScript, goal: prism.ParseGoal.ScriptGoal))
    }
    if HasSuffix(path, ".mjs") {
        return some((kind: prism.SourceKind.Module, goal: prism.ParseGoal.ModuleGoal))
    }
    if HasSuffix(path, ".js") || HasSuffix(path, ".cjs") {
        return some((kind: prism.SourceKind.Script, goal: prism.ParseGoal.ScriptGoal))
    }
    return none
}

CollectFilesInDir(a: &Arena into out, io: Io, dir_path: str, out: mut List[str]): OutOfMemory!void {
    var d := fs.Dir.Open(io, dir_path) else { return }
    defer d.Close()
    for {
        ent_opt := d.Next(a, io) else { break }
        ent := ent_opt else { break }
        name := ent.name.Str() else { continue }
        if HasPrefix(name, ".") {
            continue
        }
        full := try a.Fmt("{d}/{n}", (d: dir_path, n: name))
        if ent.is_dir {
            try CollectFilesInDir(a, io, full, out)
            continue
        }
        if SourceKindForPath(name).IsSome() {
            try out.Push(full)
        }
    }
}

/// CLI entry point for `oct_tsconf`.
export Main(sys: &System) {
    a := sys.arena
    var run_builtin := false
    var compile := true
    var json_out := false
    var jsx := ts.JsxOptions.Default()
    var files := List[str].New(a)
    var dirs := List[str].New(a)

    args := sys.args
    var i := 1
    for i < args.Len() {
        arg := args[i]
        if arg == "--builtin" {
            run_builtin = true
            i += 1
        } else if arg == "--no-compile" {
            compile = false
            i += 1
        } else if arg == "--json" {
            json_out = true
            i += 1
        } else if arg == "--jsx=classic" {
            jsx.mode = ts.JsxMode.Classic
            i += 1
        } else if arg == "--jsx=automatic" {
            jsx.mode = ts.JsxMode.Automatic
            i += 1
        } else if HasPrefix(arg, "--jsx-factory=") {
            jsx.factory = arg[14..]
            i += 1
        } else if HasPrefix(arg, "--jsx-fragment=") {
            jsx.fragment_factory = arg[15..]
            i += 1
        } else if arg == "--dir" {
            if i + 1 >= args.Len() {
                sys.PrintErr("oct_tsconf: --dir requires a path\n") else {}
                proc.Exit(2)
            }
            dirs.Push(args[i + 1]) else { proc.Exit(1) }
            i += 2
        } else if arg == "-h" || arg == "--help" {
            sys.Print("usage: oct_tsconf [--builtin] [--dir <path>] [--jsx=classic|automatic] [--jsx-factory=<expr>] [--jsx-fragment=<expr>] [--no-compile] [--json] [<file>...]\n") else {}
            return
        } else if HasPrefix(arg, "-") {
            sys.PrintErr("oct_tsconf: unknown flag `{arg}`\n", (arg: arg)) else {}
            proc.Exit(2)
        } else {
            files.Push(arg) else { proc.Exit(1) }
            i += 1
        }
    }

    if files.Len() == 0 && dirs.Len() == 0 {
        run_builtin = true
    }

    var cases := List[ConfCase].New(a)
    if run_builtin {
        AppendBuiltinCorpus(a, mut cases) else {
            sys.PrintErr("oct_tsconf: out of memory\n") else {}
            proc.Exit(1)
        }
    }
    for d in dirs.Items() {
        CollectFilesInDir(a, sys.io, d, mut files) else {
            sys.PrintErr("oct_tsconf: out of memory\n") else {}
            proc.Exit(1)
        }
    }
    for fpath in files.Items() {
        kg := SourceKindForPath(fpath) else {
            sys.PrintErr("oct_tsconf: unsupported extension `{p}`\n", (p: fpath)) else {}
            proc.Exit(2)
        }
        text := fs.ReadText(a, sys.io, fpath) else {
            sys.PrintErr("oct_tsconf: cannot read `{p}`\n", (p: fpath)) else {}
            proc.Exit(1)
        }
        cases.Push(ConfCase(
            name: fpath,
            source: text,
            kind: kg.kind,
            goal: kg.goal,
            jsx: jsx,
            experimental_structs: false,
            compile: compile,
            expect_error: false,
            check_lines: true,
        )) else {
            sys.PrintErr("oct_tsconf: out of memory\n") else {}
            proc.Exit(1)
        }
    }

    rep := RunSuite(a, cases.Items()) else {
        sys.PrintErr("oct_tsconf: out of memory\n") else {}
        proc.Exit(1)
    }

    if json_out {
        sys.Print("{{\"passed\":{p},\"failed\":{f},\"records_verified\":{r}}}\n", (p: rep.passed, f: rep.failed, r: rep.records_verified)) else {}
    } else {
        for fl in rep.failures.Items() {
            sys.PrintErr("FAIL {n}: {d}\n", (n: fl.name, d: fl.detail)) else {}
        }
        sys.Print("oct_tsconf: {p} passed, {f} failed ({r} Lumen records verified)\n", (p: rep.passed, f: rep.failed, r: rep.records_verified)) else {}
    }
    if rep.failed > 0 {
        proc.Exit(1)
    }
}
