// Why: Compares benchmark JSON records using median confidence intervals and gates publication of `tests/bench/RESULTS.md`.
// What: `Verdict`, `Compared`, `Compare`, `VerdictName`, `CheckPublish`, `ResultsMd`, and `Fixed`.
// How: Computes ratio bounds `[head.lo / base.hi, head.hi / base.lo]` against `1.0` for `compare`, and enforces `MK_TIMING=1`, a quiet-machine declaration, matching machine names, and pinned peer names before rendering markdown tables.

//
// compare: row by row, head's median over base's, and the interval of that
// ratio from the two medians' intervals; a row is over when the interval
// lies above 1, under when below, within when it holds 1.
// publish: writes tests/bench/RESULTS.md, the only place a performance
// number lives, and is refused unless MK_TIMING=1 is set, machine.txt
// carries the owner's quiet-machine word, every record was made with
// MK_TIMING=1 on that machine, and every peer row's shell is pinned in
// peers.txt (PF4).

import record

/// How a head row stands against its base row.
export enum Verdict {
    /// Slower: the ratio's interval lies above 1.
    Over
    /// Faster: the interval lies below 1.
    Under
    /// The interval holds 1.
    Within
}

/// One compared row.
export struct Compared {
    /// The row's name.
    export name: str
    /// Head's median over base's.
    export ratio: f64
    /// The ratio's interval: head.lo / base.hi.
    export lo: f64
    /// Its upper end: head.hi / base.lo.
    export hi: f64
    /// Where the interval lies against 1.
    export verdict: Verdict
}

/// Compare pairs the rows of head with base's rows of the same name; a row
/// either lacks is left out. The ratio's interval is [head.lo / base.hi,
/// head.hi / base.lo]. O(rows²), a handful of rows; allocates in a.
export Compare(a: &Arena, base: &record.Record, head: &record.Record): OutOfMemory!List[Compared] from a, head *head into a {
    var out := List[Compared].New(a)
    for h in &head.rows {
        for b in &base.rows {
            if b.name != h.name || b.median_ns <= 0.0 || b.lo_ns <= 0.0 {
                continue
            }
            lo := h.lo_ns / b.hi_ns
            hi := h.hi_ns / b.lo_ns
            v := if lo > 1.0 { Verdict.Over } else if hi < 1.0 { Verdict.Under } else { Verdict.Within }
            try out.Push(Compared(name: h.name, ratio: h.median_ns / b.median_ns, lo: lo, hi: hi, verdict: v))
        }
    }
    return out
}

/// VerdictName is the verdict's word.
export VerdictName(v: Verdict): str {
    return match v {
        .Over { "over" }
        .Under { "under" }
        .Within { "within" }
    }
}

/// CheckPublish is why 16 section 6 refuses this publication, or none:
/// timing is MK_TIMING's value, machine is machine.txt's text, peers the
/// shells peers.txt pins. O(rows × peers); allocates only a refusal's text.
export CheckPublish(a: &Arena, timing: str, machine: str, peers: []str, records: []record.Record): OutOfMemory!?str from a {
    if timing != "1" {
        return some("MK_TIMING=1 is not set (see doc/benchmarks.md)")
    }
    quiet := MachineField(machine, "quiet") else { "" }
    if !quiet.StartsWith("yes") {
        return some("tools/bench/machine.txt has no `quiet: yes ...` line: the owner has not declared the machine quiet")
    }
    name := MachineField(machine, "name") else { "" }
    for r in &records {
        if !r.mk_timing {
            return some(try a.Fmt("the {s} record was made without MK_TIMING=1", (s: r.suite)))
        }
        if r.machine != name {
            return some(try a.Fmt("the {s} record was made on `{m}`, not the quiet machine `{q}`", (s: r.suite, m: r.machine, q: name)))
        }
        for row in &r.rows {
            if p := row.peer {
                if !Pinned(peers, p) {
                    return some(try a.Fmt("row {n}'s peer `{p}` has no entry in tools/bench/peers.txt (PF4)", (n: row.name, p)))
                }
            }
        }
    }
    return none
}

// Pinned is whether shell is one of peers.
Pinned(peers: []str, shell: str): bool {
    for p in peers {
        if p == shell {
            return true
        }
    }
    return false
}

/// ResultsMd is tests/bench/RESULTS.md for records. O(rows); allocates in a.
export ResultsMd(a: &Arena, machine: str, records: []record.Record): OutOfMemory!str from a {
    var t := Text.New(a)
    try t.Push("# Octavian benchmark results\n\nWritten by `oct_bench publish` (see doc/benchmarks.md).\n\n")
    try t.Push(try a.Fmt("Machine: {m}\n\n", (m: MachineField(machine, "name") else { "" })))
    try t.Push("| Suite | Item | Median | 95% interval | Rate | Runs | Build | Mk | When | Command |\n|---|---|---|---|---|---|---|---|---|---|\n")
    for r in &records {
        for row in &r.rows {
            rate := Rate(row, row.median_ns)
            rate_text := if rate > 0.0 { try a.Fmt("{x} MB/s", (x: try Fixed(a, rate, 1))) } else { "-" }
            try t.Push(try a.Fmt("| {s} | {n} | {m} ms | [{lo}, {hi}] ms | {rt} | {c} | {b} | {mk} | {w} | `{cmd}` |\n", (s: r.suite, n: row.name, m: try Fixed(a, row.median_ns / 1e6, 3), lo: try Fixed(a, row.lo_ns / 1e6, 3), hi: try Fixed(a, row.hi_ns / 1e6, 3), rt: rate_text, c: row.times_ns.Len(), b: r.build, mk: r.mk, w: r.time, cmd: r.command)))
        }
    }
    return t.Done()
}

/// Fixed is x, 0 to 10^12, with `places` decimals (1 or 3), rounded.
/// Allocates the text in a.
export Fixed(a: &Arena, x: f64, places: int): OutOfMemory!str from a {
    scale: i64 = if places == 1 { 10 } else { 1000 }
    // Out of range (or NaN) prints 0 rather than reaching Cast's limits.
    v: i64 = if x >= 0.0 && x < 1e12 { Cast[i64](x * Cast[f64](scale) + 0.5) } else { 0 }
    if places == 1 {
        return try a.Fmt("{i}.{f}", (i: v / scale, f: v % scale))
    }
    return try a.Fmt("{i}.{f:03}", (i: v / scale, f: v % scale))
}
