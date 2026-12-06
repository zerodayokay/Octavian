// Why: Measures steady-state warmed throughput and plateau onset for Octavian against a peer engine in independent paired processes.
// What: `WarmSource`, `WarmChild`, `WarmProcess`, `WarmRecordJson`, `WarmBatchCount`, and `RunWarm`.
// How: Alternates Octavian and peer processes across calibrated batches, verifies pinned fixtures, and records first-call latency, final-window throughput, and plateau onset.

import record
import std.encoding
import std.fs
import std.hash
import std.json
import std.proc
import std.time

const WarmBatches = 16
const WarmTail = 5

WarmSource(sys: &System, kernel: str): ?str from sys {
    a := sys.arena
    var text := Text.New(a)
    if kernel == "acorn" {
        suites := ParseSuites(a, ReadOr(a, sys.io, DefaultSuites)) else { return none }
        var found := false
        for row in &suites {
            if row.suite == "parse" && row.name == "acorn" {
                src := fs.ReadText(a, sys.io, row.path) else { return none }
                digest := hash.Sha256(src.AsBytes())
                if i64(src.Len()) != row.bytes || (encoding.HexEncode(a, digest[..]) else { return none }) != row.sha256 {
                    return none
                }
                text.Push("var warmAcorn = {};\n(function(exports, module) {\n") else { return none }
                text.Push(src) else { return none }
                text.Push("\n})(warmAcorn, {exports: warmAcorn});\n") else { return none }
                found = true
                break
            }
        }
        if !found { return none }
    }
    path := a.Fmt("tests/bench/warm/{k}.js", (k: kernel)) else { return none }
    text.Push(fs.ReadText(a, sys.io, path) else { return none }) else { return none }
    text.Push("\n") else { return none }
    text.Push(fs.ReadText(a, sys.io, "tests/bench/warm/measure.js") else { return none }) else { return none }
    return some(text.Done())
}

WarmChild(sys: &System, exe: str, source: str, repeats: int): ?str from sys {
    a := sys.arena
    head := a.Fmt("var warmBatchSize = {n};\n", (n: repeats)) else { return none }
    (file: file, path: path) := fs.CreateTemp(a, sys.io, "", "oct-warm-") else { return none }
    defer { fs.Remove(sys.io, path) else {} }
    var out := file
    var wrote := true
    out.WriteAll(sys.io, head.AsBytes()) else { wrote = false }
    if wrote { out.WriteAll(sys.io, source.AsBytes()) else { wrote = false } }
    out.Close(sys.io) else {
        out.Abandon()
        return none
    }
    if !wrote { return none }
    run := proc.Run(a, sys.io, [exe, path][..], b"", 65536) else { return none }
    if run.code != 0 {
        sys.PrintErr("{e}: {s}\n", (e: exe, s: str.From(run.stderr) else { "" })) else {}
        return none
    }
    return some((str.From(run.stdout) else { return none }).Trim())
}

WarmProcess(a: &Arena, engine: str into a, pair: int, repeats: int, output: str into a): ?record.WarmProcess from a, engine {
    v := json.Parse(a, output) else { return none }
    xs := match v {
        .Array(items) { items }
        _ { return none }
    }
    if xs.Len() != WarmBatches + 1 || repeats <= 0 { return none }
    first := xs[0].Float() else { return none }
    if first < 0.0 || first > 2_147_483_647.0 { return none }
    var times := List[f64].New(a)
    var tail := List[f64].New(a)
    for i in 1..xs.Len() {
        ms := xs[i].Float() else { return none }
        if ms <= 0.0 || ms > 2_147_483_647.0 { return none }
        times.Push(ms) else { return none }
        if i > WarmBatches - WarmTail { tail.Push(ms) else { return none } }
    }
    final := (MedianCI(a, tail.Items()) else { return none }).median
    var since_ms := first
    var elapsed := first
    var start := 0
    for i, ms in &times {
        elapsed += *ms
        if *ms < final * 0.95 || *ms > final * 1.05 {
            start = i + 1
            since_ms = elapsed
        }
    }
    stable := start <= WarmBatches - WarmTail
    return some(record.WarmProcess(engine: engine, pair: pair, first_ms: first, batches_ms: times,
        final_window_ns_per_call: final * 1e6 / Cast[f64](repeats),
        plateau_after_calls: if stable { some(1 + start * repeats) } else { none },
        plateau_after_ms: if stable { some(since_ms) } else { none }))
}

WarmRecordJson(a: &Arena, summary: &record.Record, details: &record.WarmDetails): OutOfMemory!str from a {
    base := (try RecordJson(a, summary)).Trim()
    var text := Text.New(a)
    try text.Push(base[..base.Len() - 1])
    try text.Push(",\"warm\":")
    var writer := text.Writer()
    details.FormatJson(mut writer) else { fail OutOfMemory }
    writer.Flush() else { fail OutOfMemory }
    try text.Push("}\n")
    return text.Done()
}

WarmBatchCount(text: str): ?int {
    n := text.ParseInt() else { return none }
    if n < 1 || n > 1_048_576 || (n & (n - 1)) != 0 { return none }
    return some(int(n))
}

RunWarm(sys: &System, f: &Flags): int {
    if !f.Only(["octavian", "peer", "kernel", "runs", "batch", "out"][..]) || f.rest.Len() != 0 { return -1 }
    a := sys.arena
    pairs := CountFlag(f, "runs", MinRuns) else { return -1 }
    kernel := f.Get("kernel", "call")
    if pairs < 1 || (kernel != "call" && kernel != "acorn") { return -1 }
    source := WarmSource(sys, kernel) else { return Failed(sys, "run warm", "cannot read fixture or verify pinned Acorn source") }
    engines := [f.Get("octavian", DefaultOctavian), f.Get("peer", "node")]
    names := ["octavian", "node-v8"]
    started := time.Wall(sys.io)
    var repeats := 1
    batch := f.Get("batch", "auto")
    if batch == "auto" {
        for exe in engines {
            raw := WarmChild(sys, exe, source, 0) else { return Failed(sys, "calibration failed", exe) }
            n := WarmBatchCount(raw) else { return Failed(sys, "invalid calibration", exe) }
            if n > repeats { repeats = n }
        }
    } else {
        repeats = WarmBatchCount(batch) else { return -1 }
    }
    var processes := List[record.WarmProcess].New(a)
    for pair in 0..pairs {
        for turn in 0..2 {
            i := (pair + turn) % 2
            raw := WarmChild(sys, engines[i], source, repeats) else { return Failed(sys, "measurement failed", engines[i]) }
            p := WarmProcess(a, names[i], pair, repeats, raw) else { return Failed(sys, "invalid timing series", engines[i]) }
            processes.Push(p) else { return 1 }
        }
    }
    var rows := List[record.Row].New(a)
    for i, name in names {
        var times := List[f64].New(a)
        for p in &processes {
            if p.engine == name { times.Push(p.final_window_ns_per_call) else { return 1 } }
        }
        s := MedianCI(a, times.Items()) else { return 1 }
        rows.Push(record.Row(name: a.Fmt("{k}/{n}/final-window", (k: kernel, n: name)) else { return 1 },
            median_ns: s.median, lo_ns: s.lo, hi_ns: s.hi, ok: s.ok, bytes: 0, times_ns: times,
            peer: if i == 1 { some(name) } else { none })) else { return 1 }
    }
    details := record.WarmDetails(iterations_per_batch: repeats, peer_build: Build(sys, engines[1]), processes: processes)
    return FinishTimedRows(sys, f, "warm", Build(sys, engines[0]), started, rows, some(&details))
}
