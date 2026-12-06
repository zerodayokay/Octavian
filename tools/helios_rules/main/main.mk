// Why: CLI entry point for `oct_helios_rules` to generate, check, or emit SMT-LIB2 queries from `ir.rules`.
// What: `RulePathRules`, `RulePathFuzzOnly`, `RulePathCache`, `RulePathMatcher`, `RulePathTables`, and `Main`.
// How: Reads `ir.rules`, `fuzz-only.txt`, and `tests/proofs/cache.txt`, writes or `--check`s `matcher.mk` and `matcher_tables.mk`, and optionally writes per-rule `.smt2` proof queries via `--emit-smt`.

import std.fs
import std.proc

/// The inputs and outputs, relative to the workspace root.
const RulePathRules: str = "engine/jit/data/helios/ir.rules"
const RulePathFuzzOnly: str = "engine/jit/data/helios/fuzz-only.txt"
const RulePathCache: str = "tests/proofs/cache.txt"
const RulePathMatcher: str = "engine/jit/helios/matcher.mk"
const RulePathTables: str = "engine/jit/helios/matcher_tables.mk"

RulePrintUsage(sys: &System) {
    sys.PrintErr("usage: oct_helios_rules [--check] [--root <dir>] [--emit-smt <dir>]\n") else {}
}

// Reads `root`'s file `rel`, or prints why not.
RuleRead(sys: &System, root: str, rel: str): OutOfMemory!?str from sys.arena {
    path := try sys.arena.Fmt("{r}/{p}", (r: root, p: rel))
    text := fs.ReadText(sys.arena, sys.io, path) else {
        sys.PrintErr("oct_helios_rules: cannot read {p}\n", (p: path)) else {}
        return none
    }
    return some(text)
}

// The file of input `i`, relative to the workspace root.
RuleInputPath(i: RuleInput): str {
    return match i {
        .Rules { RulePathRules }
        .FuzzOnly { RulePathFuzzOnly }
        .Cache { RulePathCache }
    }
}

// Prints refusal `e` of file `rel`.
RuleReport(sys: &System, rel: str, e: RuleFailure) {
    match e {
        RuleError(line, code) {
            sys.PrintErr("oct_helios_rules: {p}:{l}: {w}\n", (p: rel, l: line, w: code.Text())) else {}
        }
        OutOfMemory {
            sys.PrintErr("oct_helios_rules: out of memory\n") else {}
        }
    }
}

// Generates the split matcher and table files and writes them, or with `check` compares both with the committed files;
// false on any refusal or difference.
RuleRun(sys: &System, root: str, check: bool): OutOfMemory!bool {
    a := sys.arena
    src := (try RuleRead(sys, root, RulePathRules)) else { return false }
    fsrc := (try RuleRead(sys, root, RulePathFuzzOnly)) else { return false }
    csrc := (try RuleRead(sys, root, RulePathCache)) else { return false }
    var failed := RuleInput.Rules
    out := RuleGenerateSplitIn(a, src, fsrc, csrc, mut failed) else e {
        RuleReport(sys, RuleInputPath(failed), e)
        return false
    }
    mpath := try a.Fmt("{r}/{p}", (r: root, p: RulePathMatcher))
    tpath := try a.Fmt("{r}/{p}", (r: root, p: RulePathTables))
    if check {
        committed_m := (try RuleRead(sys, root, RulePathMatcher)) else { return false }
        if !RuleUpToDate(committed_m, out.matcher) {
            sys.PrintErr("oct_helios_rules --check: {p} differs from the rules (run `oct_helios_rules --root .` to regenerate)\n", (p: mpath)) else {}
            return false
        }
        committed_t := (try RuleRead(sys, root, RulePathTables)) else { return false }
        if !RuleUpToDate(committed_t, out.tables) {
            sys.PrintErr("oct_helios_rules --check: {p} differs from the rules (run `oct_helios_rules --root .` to regenerate)\n", (p: tpath)) else {}
            return false
        }
        return true
    }
    fs.WriteAll(sys.io, mpath, out.matcher.AsBytes()) else {
        sys.PrintErr("oct_helios_rules: cannot write {p}\n", (p: mpath)) else {}
        return false
    }
    fs.WriteAll(sys.io, tpath, out.tables.AsBytes()) else {
        sys.PrintErr("oct_helios_rules: cannot write {p}\n", (p: tpath)) else {}
        return false
    }
    return true
}

// Emits standalone SMT-LIB2 proof queries for every modelled rule in `ir.rules`, the two FP self-tests, and
// `manifest.tsv` (`name \t rule-hash \t meanings-hash \t filename`) into `smt_dir`.
RuleEmitSmtDir(sys: &System, root: str, smt_dir: str): OutOfMemory!bool {
    a := sys.arena
    src := (try RuleRead(sys, root, RulePathRules)) else { return false }
    f := RuleParse(a, src) else e {
        RuleReport(sys, RulePathRules, e)
        return false
    }
    fs.MakeDirAll(sys.io, smt_dir) else {
        sys.PrintErr("oct_helios_rules: cannot create {d}\n", (d: smt_dir)) else {}
        return false
    }
    var manifest := Text.New(a)
    for r in &f.rules {
        name := f.Name(r.name)
        q := (try RuleEmitSmtQuery(a, &f, r)) else {
            sys.PrintErr("oct_helios_rules: rule {n} uses an unmodelled op\n", (n: name)) else {}
            return false
        }
        rh := try RuleHash(a, &f, r)
        mh := (try RuleMeaningsHash(a, &f, r)) else { return false }
        fname := try a.Fmt("{n}.smt2", (n: name))
        qpath := try a.Fmt("{d}/{f}", (d: smt_dir, f: fname))
        fs.WriteAll(sys.io, qpath, q.AsBytes()) else {
            sys.PrintErr("oct_helios_rules: cannot write {p}\n", (p: qpath)) else {}
            return false
        }
        try manifest.Push(try a.Fmt("{n}\t{rh}\t{mh}\t{f}\n", (n: name, rh, mh, f: fname)))
    }
    st1 := try a.Fmt("{d}/selftest_fadd_zero.smt2", (d: smt_dir))
    st2 := try a.Fmt("{d}/selftest_fmul_zero.smt2", (d: smt_dir))
    mpath := try a.Fmt("{d}/manifest.tsv", (d: smt_dir))
    fs.WriteAll(sys.io, st1, RuleSmtSelfTestFaddZero.AsBytes()) else { return false }
    fs.WriteAll(sys.io, st2, RuleSmtSelfTestFmulZero.AsBytes()) else { return false }
    fs.WriteAll(sys.io, mpath, manifest.Str().AsBytes()) else { return false }
    return true
}

/// Entry point for the `oct_helios_rules` tool.
export Main(sys: &System) {
    var check := false
    var root := "."
    var smt_dir := ""
    var i := 1
    for i < sys.args.Len() {
        arg := sys.args[i]
        if arg == "--check" {
            check = true
        } else if arg == "--root" && i + 1 < sys.args.Len() && sys.args[i + 1].Len() > 0 {
            i += 1
            root = sys.args[i]
        } else if arg == "--emit-smt" && i + 1 < sys.args.Len() && sys.args[i + 1].Len() > 0 {
            i += 1
            smt_dir = sys.args[i]
        } else {
            RulePrintUsage(sys)
            proc.Exit(2)
        }
        i += 1
    }
    ok := if smt_dir.Len() > 0 {
        RuleEmitSmtDir(sys, root, smt_dir) else { false }
    } else {
        RuleRun(sys, root, check) else { false }
    }
    if !ok {
        proc.Exit(1)
    }
}
