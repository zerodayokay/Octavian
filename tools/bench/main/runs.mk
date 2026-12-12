// Why: Implements process-startup timing (`TimeStartup`) and `mk bench --json` parse-corpus record extraction (`ParseRow`, `BenchRow`, `RunMkBench`).
// What: `ParseBench`, `Step`, `TimeStartup`, `StartupRow`, `ParseRow`, `BenchRow`, and `RunMkBench`.
// How: Spawns fresh child processes with null stdio for warm-up and measured runs, computes median confidence intervals via `MedianCI`, and parses the trailing JSON line from `mk bench --json`.

import record
import std.json
import std.proc
import std.time

/// The name of the parse benchmark's test block in oct_front.lumen.
export const ParseBench = "parse corpus"

/// What a step of a run gave: its result, or why it gave none.
export enum Step {
    /// Measured times, in nanoseconds.
    Times(list: List[f64])
    /// A row.
    Got(row: record.Row)
    /// What a child printed.
    Printed(text: str)
    /// Why the step failed.
    Failed(why: str)
}

/// TimeStartup runs `argv` warmup times, then `runs` times, each a fresh
/// process with its three streams on the null device, and returns the
/// measured runs' wall times in nanoseconds, from just before the spawn to
/// the reaped exit. A run that does not start or exits other than 0 fails
/// the whole measurement. O(runs × process time); allocates in a.
export TimeStartup(a: &Arena, io: Io, argv: []str, warmup: int, runs: int): OutOfMemory!Step from a {
    var times := List[f64].New(a)
    var c := proc.DefaultCommand
    c.args = argv
    c.stdin = proc.Stdio.Null
    c.stdout = proc.Stdio.Null
    c.stderr = proc.Stdio.Null
    for i in 0..warmup + runs {
        start := time.Now(io)
        (child, stdin, stdout, stderr) := proc.Spawn(a, io, &c) else e {
            return Step.Failed(why: try a.Fmt("cannot start {p}: {e}", (p: argv[0], e)))
        }
        // No stream is a pipe, so Spawn returned no end; these only consume
        // the optionals.
        if w := stdin {
            w.Close()
        }
        if r := stdout {
            r.Close()
        }
        if r := stderr {
            r.Close()
        }
        st := child.Wait(io) else {
            // The child is still ours after a failed wait: kill and reap it.
            child.Kill() else {}
            _ = child.Wait(io.NoCancel()) else {
                child.Detach()
                return Step.Failed(why: "cannot reap a child after a failed wait")
            }
            return Step.Failed(why: try a.Fmt("cannot wait for {p}", (p: argv[0])))
        }
        took := time.Now(io).Since(start)
        code := st.code else {
            return Step.Failed(why: "the child ended by a signal")
        }
        if code != 0 {
            return Step.Failed(why: try a.Fmt("{p} exited with {c}", (p: argv[0], c: code)))
        }
        if i >= warmup {
            try times.Push(Cast[f64](took.Nanos()))
        }
    }
    return Step.Times(list: times)
}

/// StartupRow is the `startup` row of measured times.
export StartupRow(a: &Arena, times: List[f64]): OutOfMemory!record.Row from a, times {
    s := try MedianCI(a, times.Items())
    return record.Row(name: "startup", median_ns: s.median, lo_ns: s.lo, hi_ns: s.hi, ok: s.ok, times_ns: times, bytes: 0, peer: none)
}

/// ParseRow reads `mk bench --json`'s record (its last non-blank line of
/// output) and returns the parse benchmark's row, with the corpus's bytes.
/// The interval is mk bench's own. O(output); allocates in a.
export ParseRow(a: &Arena, out: str into a, bytes: i64): OutOfMemory!Step from a, out {
    return try BenchRow(a, out, ParseBench, "parse", bytes)
}

/// BenchRow reads `mk bench --json`'s record and returns benchmark `bench`'s
/// row, named `row_name`, with the bytes one call processes (0 for a time
/// row). O(output); allocates in a.
export BenchRow(a: &Arena, out: str into a, bench: str, row_name: str into a, bytes: i64): OutOfMemory!Step from a, out {
    var last := ""
    for line in out.Lines() {
        if line.Trim().Len() > 0 {
            last = line.Trim()
        }
    }
    v := json.ParseDom(a, last) else {
        return Step.Failed(why: "mk bench printed no JSON record")
    }
    results := v.Get("results") else {
        return Step.Failed(why: "mk bench's record has no results")
    }
    items := match results {
        .Array(items) { items }
        _ { return Step.Failed(why: try a.Fmt("mk bench ran no benchmark named `{n}`", (n: bench))) }
    }
    for r in &items {
        name := r.Get("name") else { continue }
        if (name.Str() else { "" }) != bench {
            continue
        }
        var times := List[f64].New(a)
        if ts := r.Get("times_ns") {
            match ts {
                .Array(items: xs) {
                    for x in &xs {
                        fx := x.Float() else { 0.0 }
                        try times.Push(fx)
                    }
                }
                _ {}
            }
        }
        med := Num(r, "median_ns")
        if med <= 0.0 {
            return Step.Failed(why: "mk bench's parse row has no median")
        }
        var stable := false
        if sv := r.Get("stable") {
            match sv {
                .Bool(b) { stable = *b }
                _ {}
            }
        }
        return Step.Got(row: record.Row(name: row_name, median_ns: med, lo_ns: Num(r, "lo_ns"), hi_ns: Num(r, "hi_ns"), ok: stable, times_ns: times, bytes: bytes, peer: none))
    }
    return Step.Failed(why: try a.Fmt("mk bench ran no benchmark named `{n}`", (n: bench)))
}

// Num is a number member of v, or 0.
Num(v: &json.DomValue, key: str): f64 {
    x := v.Get(key) else {
        return 0.0
    }
    return x.Float() else { 0.0 }
}

/// RunMkBench runs `mk bench --json <bench> <pkg>` (the parse benchmark:
/// ParseBench in ./engine/front) through mk, the command that starts the
/// pinned mk (tools/mk.ps1), and returns what it printed. O(the
/// benchmark's run); allocates in a.
export RunMkBench(a: &Arena, io: Io, mk: []str, bench: str into a, pkg: str into a): OutOfMemory!Step from a *mk into a {
    var argv := List[str].New(a)
    for s in mk {
        try argv.Push(s)
    }
    for s in ["bench", "--json", bench, pkg] {
        try argv.Push(s)
    }
    out := proc.Run(a, io, argv.Items(), b"", 64 << 20) else e {
        return Step.Failed(why: try a.Fmt("cannot run mk bench: {e}", (e)))
    }
    if out.code != 0 {
        return Step.Failed(why: try a.Fmt("mk bench exited with {c}: {s}", (c: out.code, s: str.From(out.stderr) else { "" })))
    }
    text := str.From(out.stdout) else {
        return Step.Failed(why: "mk bench printed text that is not UTF-8")
    }
    return Step.Printed(text: text)
}
