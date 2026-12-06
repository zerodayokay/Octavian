// Why: Implements the CLI subcommands for timing benchmarks, comparing count/record files, and publishing results.
// What: `Cli`, `PinnedShells`, and the `run`, `compare`, and `publish` command handlers (`Flags`, `ParseFlags`, `RunStartup`, `RunParse`, `CompareCmd`, `PublishCmd`).
// How: Parses `--name value` flags into `Flags`, drives `octavian.exe` or `mk bench` via `runs.mk`, and formats confidence intervals and verdicts.

import record
import std.fs
import std.proc
import std.time

const CliUsage = "usage: oct_bench run startup [--octavian <exe>] [--script <file>] [--warmup <n>] [--runs <n>] [--out <json>]\n       oct_bench run parse [--suites <file>] [--out <json>] [--mk <cmd>]...\n       oct_bench run warm [--octavian <exe>] [--peer <exe>] [--kernel <call|acorn>] [--batch <calls>] [--runs <pairs>] [--out <json>]\n       oct_bench run json [--octavian <exe>] [--corpus <file>] [--passes <n>] [--runs <n>] [--mk <cmd>]...\n       oct_bench run shared-mem [--octavian <exe>] [--elems <n>] [--warmup <n>] [--runs <n>] [--mode <all|unordered|seqcst>] [--out <json>]\n       oct_bench corpus [--out <file>]   (writes tests/bench/json/keys.json)\n       oct_bench b9 <census file>\n       oct_bench compare --base <json> --head <json>\n       oct_bench counts --base <counts> --head <counts>\n       oct_bench publish [--machine <file>] [--peers <file>] [--out <md>] <json>...\n"

// The defaults, relative to the repository root, where oct_bench runs.
const DefaultOctavian = "./octavian.exe"
const DefaultScript = "tests/bench/empty.js"
const DefaultSuites = "tools/bench/suites.txt"
const DefaultMachine = "tools/bench/machine.txt"
const DefaultPeers = "tools/bench/peers.txt"
const DefaultResults = "tests/bench/RESULTS.md"

// The default mk command: the wrapper that enforces the pinned compiler version.
const DefaultMk = ["powershell.exe", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", "tools/mk.ps1"]

// Start-up's warm-up and measured runs (at least 10 measured runs).
const DefaultWarmup = 5
const DefaultRuns = 30
const MinRuns = 10

/// The parsed options of a harness command: `--name value` pairs, a
/// repeated name keeping every value, and the positional arguments.
struct Flags {
    names: List[str]
    values: List[str]
    rest: List[str]
}

// ParseFlags splits args (after the command words) into flags and
// positionals; none when a flag lacks its value.
ParseFlags(a: &Arena, args: []str): ?Flags from a {
    var f := Flags(names: List[str].New(a), values: List[str].New(a), rest: List[str].New(a))
    var i := 0
    for i < args.Len() {
        if !args[i].StartsWith("--") {
            f.rest.Push(a.Dup(args[i]) else { return none }) else { return none }
            i += 1
            continue
        }
        if i + 1 >= args.Len() {
            return none
        }
        f.names.Push(a.Dup(args[i][2..]) else { return none }) else { return none }
        f.values.Push(a.Dup(args[i + 1]) else { return none }) else { return none }
        i += 2
    }
    return some(f)
}

// Flags.Get is the last value of --name, or dflt.
Flags.Get(&self, name: str, dflt: str): str from self, dflt {
    var v := dflt
    for k, n in &self.names {
        if *n == name {
            v = self.values[k]
        }
    }
    return v
}

// Flags.All is every value of --name, in order.
Flags.All(&self, a: &Arena, name: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    for k, n in &self.names {
        if *n == name {
            try out.Push(try a.Dup(self.values[k]))
        }
    }
    return out
}

// Flags.Only is whether every flag is one of names.
Flags.Only(&self, names: []str): bool {
    for n in &self.names {
        var known := false
        for m in names {
            if *n == m {
                known = true
            }
        }
        if !known {
            return false
        }
    }
    return true
}

// Count parses a run count from 1 to MaxTimes.
Count(s: str): ?int {
    v := s.ParseInt() else {
        return none
    }
    if v < 0 || v > i64(MaxTimes) {
        return none
    }
    return some(int(v))
}

/// Cli runs a harness command and returns its exit status.
export Cli(sys: &System): int {
    args := sys.args
    if args.Len() < 2 {
        sys.PrintErr(CliUsage) else {}
        return 2
    }
    sub := if args[1] == "run" && args.Len() >= 3 { 3 } else { 2 }
    f := ParseFlags(sys.arena, args[sub..]) else {
        sys.PrintErr(CliUsage) else {}
        return 2
    }
    status := match args[1] {
        "run" {
            if args.Len() < 3 { -1 } else if args[2] == "startup" { RunStartup(sys, &f) } else if args[2] == "parse" { RunParse(sys, &f) } else if args[2] == "json" { RunJson(sys, &f) } else if args[2] == "warm" { RunWarm(sys, &f) } else if args[2] == "shared-mem" { RunSharedMem(sys, &f) } else { -1 }
        }
        "compare" { CompareCmd(sys, &f) }
        "counts" { CountsCmd(sys, &f) }
        "publish" { PublishCmd(sys, &f) }
        "b9" { if f.rest.Len() == 1 && f.names.Len() == 0 { RunB9(sys, f.rest[0]) } else { -1 } }
        "corpus" { WriteCorpus(sys, &f) }
        _ { -1 }
    }
    if status < 0 {
        sys.PrintErr(CliUsage) else {}
        return 2
    }
    return status
}

// RunStartup is `oct_bench run startup`.
RunStartup(sys: &System, f: &Flags): int {
    a := sys.arena
    if !f.Only(["octavian", "script", "warmup", "runs", "out"][..]) || f.rest.Len() > 0 {
        return -1
    }
    warmup := CountFlag(f, "warmup", DefaultWarmup) else { return -1 }
    runs := CountFlag(f, "runs", DefaultRuns) else { return -1 }
    if runs < MinRuns {
        sys.PrintErr("oct_bench: at least {n} measured runs (16 section 6)\n", (n: MinRuns)) else {}
        return 2
    }
    octavian := f.Get("octavian", DefaultOctavian)
    argv := [octavian, f.Get("script", DefaultScript)]
    // OCT: load-average floor is not checked on Windows; the quiet declaration in machine.txt stands in for it.
    started := time.Wall(sys.io)
    step := TimeStartup(a, sys.io, argv[..], warmup, runs) else {
        return 1
    }
    times := match step {
        .Times(list) { list }
        .Failed(why) { return Failed(sys, "run startup", why) }
        _ { return 1 }
    }
    row := StartupRow(a, times) else {
        return 1
    }
    return Finish(sys, f, "startup", Build(sys, octavian), started, row)
}

// RunParse is `oct_bench run parse`.
RunParse(sys: &System, f: &Flags): int {
    a := sys.arena
    if !f.Only(["suites", "out", "mk"][..]) || f.rest.Len() > 0 {
        return -1
    }
    suites_path := f.Get("suites", DefaultSuites)
    rows := ParseSuites(a, ReadOr(a, sys.io, suites_path)) else e {
        sys.PrintErr("oct_bench: {p}: {e}\n", (p: suites_path, e)) else {}
        return 1
    }
    bytes := SuiteBytes(rows.Items(), "parse")
    if bytes == 0 {
        sys.PrintErr("oct_bench: {p} pins no parse corpus\n", (p: suites_path)) else {}
        return 1
    }
    // The rate's numerator: every pinned file must be there at its pinned size.
    for r in &rows {
        if r.suite != "parse" {
            continue
        }
        st := fs.Stat(sys.io, r.path) else e {
            return Failed(sys, "run parse", a.Fmt("{p}: {e}", (p: r.path, e)) else { r.path })
        }
        if Cast[i64](st.size) != r.bytes {
            return Failed(sys, "run parse", a.Fmt("{p} is not the pinned file: {n} bytes, pinned {b}", (p: r.path, n: st.size, b: r.bytes)) else { r.path })
        }
    }
    var mk := f.All(a, "mk") else {
        return 1
    }
    if mk.Len() == 0 {
        for s in DefaultMk {
            mk.Push(s) else { return 1 }
        }
    }
    started := time.Wall(sys.io)
    printed := RunMkBench(a, sys.io, mk.Items(), ParseBench, "./engine/front") else {
        return 1
    }
    out := match printed {
        .Printed(text) { text }
        .Failed(why) { return Failed(sys, "run parse", why) }
        _ { return 1 }
    }
    parsed := ParseRow(a, out, bytes) else {
        return 1
    }
    row := match parsed {
        .Got(row) { row }
        .Failed(why) { return Failed(sys, "run parse", why) }
        _ { return 1 }
    }
    return Finish(sys, f, "parse", "tree", started, row)
}

// Failed prints why a command failed and returns status 1.
Failed(sys: &System, what: str, why: str): int {
    sys.PrintErr("oct_bench: {w}: {y}\n", (w: what, y: why)) else {}
    return 1
}

// CountFlag is --name as a run count, dflt when absent; none when it is
// not a count.
CountFlag(f: &Flags, name: str, dflt: int): ?int {
    v := f.Get(name, "")
    if v.Len() == 0 {
        return some(dflt)
    }
    return Count(v)
}

// Build is the first line `octavian --version` prints, or "unknown".
Build(sys: &System, octavian: str): str from sys {
    out := proc.Run(sys.arena, sys.io, [octavian, "--version"][..], b"", 4096) else {
        return "unknown"
    }
    text := str.From(out.stdout) else {
        return "unknown"
    }
    for line in text.Lines() {
        return line.Trim()
    }
    return "unknown"
}

// Finish makes the record of a run with a single row, prints it and writes it to --out.
Finish(sys: &System, f: &Flags, suite: str into sys, build: str into sys, started: time.Time, row: record.Row into sys): int {
    var rows := List[record.Row].New(sys.arena)
    rows.Push(row) else {
        return 1
    }
    return FinishRows(sys, f, suite, build, started, rows)
}

// FinishRows makes the record of a run, prints every row and writes it to --out.
FinishRows(sys: &System, f: &Flags, suite: str into sys, build: str into sys, started: time.Time, rows: List[record.Row] into sys): int {
    return FinishTimedRows(sys, f, suite, build, started, rows, none)
}

FinishTimedRows(sys: &System, f: &Flags, suite: str into sys, build: str into sys, started: time.Time, rows: List[record.Row] into sys, warm: ?&record.WarmDetails): int {
    a := sys.arena
    machine := ReadOr(a, sys.io, DefaultMachine)
    var cmd := Text.New(a)
    for i, s in sys.args {
        if i > 0 {
            cmd.PushChar(' ') else { return 1 }
        }
        cmd.Push(s) else { return 1 }
    }
    rec := record.Record(suite: suite, command: cmd.Done(), machine: MachineField(machine, "name") else { "unnamed" }, mk: MkCommit(a, sys.io), build: build, time: a.Fmt("{t}", (t: started)) else { "" }, mk_timing: (sys.Env("MK_TIMING") else { "" }) == "1", rows: rows)
    for row in &rec.rows {
        PrintRow(sys, &rec, row)
    }
    out := f.Get("out", "")
    if out.Len() > 0 {
        text := if details := warm { WarmRecordJson(a, &rec, details) } else { RecordJson(a, &rec) } else {
            return 1
        }
        fs.WriteAll(sys.io, out, text.AsBytes()) else e {
            sys.PrintErr("oct_bench: cannot write {o}: {e}\n", (o: out, e)) else {}
            return 1
        }
    }
    return 0
}

// MkCommit is MK_VERSION's commit, or "unknown".
MkCommit(a: &Arena, io: Io): str from a {
    return MachineField(ReadOr(a, io, "MK_VERSION"), "commit") else { "unknown" }
}

// PrintRow prints a row's median, interval and rate, with the record's provisional mark when MK_TIMING is unset.
PrintRow(sys: &System, rec: &record.Record, row: &record.Row) {
    a := sys.arena
    mark := if rec.mk_timing { "" } else { " (provisional: MK_TIMING unset)" }
    rate := Rate(row, row.median_ns)
    rate_text := if rate > 0.0 { a.Fmt(", {x} MB/s", (x: Fixed(a, rate, 1) else { "?" })) else { "" } } else { "" }
    interval := if row.ok {
        a.Fmt(", 95% CI [{lo}, {hi}] ms", (lo: Fixed(a, row.lo_ns / 1e6, 3) else { "?" }, hi: Fixed(a, row.hi_ns / 1e6, 3) else { "?" })) else { "" }
    } else { "" }
    sys.Print("{s} {n}: median {m} ms{ci}{r}, {c} runs, {mach}{mark}\n", (s: rec.suite, n: row.name, m: Fixed(a, row.median_ns / 1e6, 3) else { "?" }, ci: interval, r: rate_text, c: row.times_ns.Len(), mach: rec.machine, mark)) else {}
}

// CompareCmd is `oct_bench compare`.
CompareCmd(sys: &System, f: &Flags): int {
    a := sys.arena
    base_path := f.Get("base", "")
    head_path := f.Get("head", "")
    if !f.Only(["base", "head"][..]) || base_path.Len() == 0 || head_path.Len() == 0 || f.rest.Len() > 0 {
        return -1
    }
    base := ReadRecord(a, sys.io, base_path) else e {
        sys.PrintErr("oct_bench: {p}: {e}\n", (p: base_path, e)) else {}
        return 1
    }
    head := ReadRecord(a, sys.io, head_path) else e {
        sys.PrintErr("oct_bench: {p}: {e}\n", (p: head_path, e)) else {}
        return 1
    }
    rows := Compare(a, &base, &head) else {
        return 1
    }
    for c in &rows {
        sys.Print("{n}: head/base {r}, 95% CI [{lo}, {hi}], {v}\n", (n: c.name, r: Fixed(a, c.ratio, 3) else { "?" }, lo: Fixed(a, c.lo, 3) else { "?" }, hi: Fixed(a, c.hi, 3) else { "?" }, v: VerdictName(c.verdict))) else {}
    }
    return 0
}

// PublishCmd is `oct_bench publish`.
PublishCmd(sys: &System, f: &Flags): int {
    a := sys.arena
    if !f.Only(["machine", "peers", "out"][..]) || f.rest.Len() == 0 {
        return -1
    }
    var records := List[record.Record].New(a)
    for p in &f.rest {
        r := ReadRecord(a, sys.io, *p) else e {
            sys.PrintErr("oct_bench: {p}: {e}\n", (p: *p, e)) else {}
            return 1
        }
        records.Push(r) else { return 1 }
    }
    machine := ReadOr(a, sys.io, f.Get("machine", DefaultMachine))
    shells := PinnedShells(a, ReadOr(a, sys.io, f.Get("peers", DefaultPeers))) else {
        return 1
    }
    refused := CheckPublish(a, sys.Env("MK_TIMING") else { "" }, machine, shells.Items(), records.Items()) else {
        return 1
    }
    if why := refused {
        return Failed(sys, "publish refused", why)
    }
    md := ResultsMd(a, machine, records.Items()) else {
        return 1
    }
    out := f.Get("out", DefaultResults)
    fs.WriteAll(sys.io, out, md.AsBytes()) else e {
        sys.PrintErr("oct_bench: cannot write {o}: {e}\n", (o: out, e)) else {}
        return 1
    }
    sys.Print("published {n} records to {o}\n", (n: records.Len(), o: out)) else {}
    return 0
}

/// PinnedShells is the shell column (the second field) of every row of peers.txt.
/// O(text); allocates in a.
export PinnedShells(a: &Arena, text: str into a): OutOfMemory!List[str] from a, text {
    var out := List[str].New(a)
    for line in text.Lines() {
        l := line.Trim()
        if l.Len() == 0 || l.StartsWith("#") {
            continue
        }
        var k := 0
        for part in l.Split("|") {
            if k == 1 {
                try out.Push(part.Trim())
            }
            k += 1
        }
    }
    return out
}
