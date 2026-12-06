// Why: Benchmarks `SharedArrayBuffer` / `Int32Array` unordered and `Atomics.add` read-modify-write loops net of setup overhead.
// What: `DefaultSharedMemElems`, `SharedMemRatioLimit`, `SharedMemSetupScript`, `SharedMemUnorderedScript`, `SharedMemSeqCstScript`, `NetRow`, `SharedMemMark`, `SharedMemVerdict`, and `RunSharedMem`.
// How: Generates temporary setup, unordered, and seq-cst JS scripts, times them via `TimeStartup`, subtracts setup medians/intervals in `NetRow`, and formats a JSON record and ratio verdict.

import record
import std.time

/// Default element count (`10^7` `Int32Array` elements = 40,000,000 bytes).
export const DefaultSharedMemElems: int = 10_000_000

/// Ratio threshold (`1.5x`) comparing the unordered/seq-cst RMW runtime against the baseline.
export const SharedMemRatioLimit: f64 = 1.5

/// Setup-only JS script: reserves and commits `4 * elems` bytes in a `SharedArrayBuffer` and creates an
/// `Int32Array` view with 0 loop iterations, isolating process startup + buffer allocation from the RMW loop.
export SharedMemSetupScript(a: &Arena, elems: int): OutOfMemory!str from a {
    bytes := Cast[i64](elems) * 4
    return try a.Fmt(
        "var sab = new SharedArrayBuffer({b});\nvar ta = new Int32Array(sab);\nvar n = ta.length;\nfor (var i = 0; i < 0; i++) {{ ta[i] = (ta[i] + 1) | 0; }}\nif (ta[0] !== 0 || ta[n - 1] !== 0) throw new Error(\"bad setup\");\n",
        (b: bytes),
    )
}

/// Unordered RMW JS script (`ta[i] = (ta[i] + 1) | 0`, calling `shared_mem.Load32` + `Store32` per element).
export SharedMemUnorderedScript(a: &Arena, elems: int): OutOfMemory!str from a {
    bytes := Cast[i64](elems) * 4
    return try a.Fmt(
        "var sab = new SharedArrayBuffer({b});\nvar ta = new Int32Array(sab);\nvar n = ta.length;\nfor (var i = 0; i < n; i++) {{ ta[i] = (ta[i] + 1) | 0; }}\nif (ta[0] !== 1 || ta[n - 1] !== 1) throw new Error(\"bad unordered\");\n",
        (b: bytes),
    )
}

/// Seq-cst RMW JS script (`Atomics.add(ta, i, 1)`, calling `shared_mem.Add32` per element).
export SharedMemSeqCstScript(a: &Arena, elems: int): OutOfMemory!str from a {
    bytes := Cast[i64](elems) * 4
    return try a.Fmt(
        "var sab = new SharedArrayBuffer({b});\nvar ta = new Int32Array(sab);\nvar n = ta.length;\nfor (var i = 0; i < n; i++) {{ Atomics.add(ta, i, 1); }}\nif (ta[0] !== 1 || ta[n - 1] !== 1) throw new Error(\"bad seqcst\");\n",
        (b: bytes),
    )
}

/// NetRow subtracts `setup` from `full` so the resulting row reflects loop time without process startup and
/// 40 MB buffer reservation/commit overhead; intervals combine conservatively (`[full.lo - setup.hi, full.hi - setup.lo]`).
export NetRow(a: &Arena, name: str into a, full: &record.Row, setup: &record.Row, bytes: i64): record.Row from a, name {
    med := if full.median_ns > setup.median_ns { full.median_ns - setup.median_ns } else { 0.0 }
    lo := if full.lo_ns > setup.hi_ns { full.lo_ns - setup.hi_ns } else { 0.0 }
    hi := if full.hi_ns > setup.lo_ns { full.hi_ns - setup.lo_ns } else { 0.0 }
    return record.Row(
        name: name,
        median_ns: med,
        lo_ns: lo,
        hi_ns: hi,
        ok: full.ok && setup.ok,
        times_ns: List[f64].New(a),
        bytes: bytes,
        peer: none,
    )
}

/// Provisional label for `shared-mem` summary lines: `MK_TIMING` must be `1` and `machine.txt`
/// must carry the owner's `quiet: yes ...` declaration.
export SharedMemMark(mk_timing: bool, machine: str): str {
    if !mk_timing {
        return " (provisional: MK_TIMING unset)"
    }
    quiet := MachineField(machine, "quiet") else { "" }
    if !quiet.StartsWith("yes") {
        return " (provisional: machine.txt not quiet)"
    }
    return ""
}

/// Verdict comparing stub median `stub_ns` over `Atomic[T]` baseline median `base_ns`.
export SharedMemVerdict(a: &Arena, label: str, stub_ns: f64, base_ns: f64): OutOfMemory!str from a {
    if !(base_ns > 0.0) || !(stub_ns >= 0.0) {
        return try a.Fmt("{l}: baseline median is 0; ratio owed", (l: label))
    }
    ratio := stub_ns / base_ns
    r_txt := Fixed(a, ratio, 3) else { "?" }
    if ratio > SharedMemRatioLimit {
        return try a.Fmt("{l}: stub/baseline = {r}x (> 1.5x): MKH-140 becomes major (L-119, L-202)", (l: label, r: r_txt))
    }
    return try a.Fmt("{l}: stub/baseline = {r}x (<= 1.5x): L-119 stub route passes budget (L-202)", (l: label, r: r_txt))
}

// Parses a positive element count up to 100_000_000.
ElemsFlag(f: &Flags, name: str, dflt: int): ?int {
    v := f.Get(name, "")
    if v.Len() == 0 {
        return some(dflt)
    }
    n := v.ParseInt() else {
        return none
    }
    if n < 1 || n > 100_000_000 {
        return none
    }
    return some(int(n))
}

// Times one JS script via `TimeStartup` and returns its `record.Row`.
TimeSharedMemScript(
    sys: &System,
    octavian: str,
    file_name: str,
    row_name: str,
    src: str,
    warmup: int,
    runs: int,
    bytes: i64,
): OutOfMemory!Step from sys.arena {
    a := sys.arena
    name_copy := try a.Dup(row_name)
    path := TempScript(sys, file_name, src) else {
        return Step.Failed(why: "cannot write temporary shared-mem benchmark script")
    }
    times := match try TimeStartup(a, sys.io, [octavian, path][..], warmup, runs) {
        .Times(list) { list }
        .Failed(why) { return Step.Failed(why: why) }
        _ { return Step.Failed(why: "no times") }
    }
    s := try MedianCI(a, times.Items())
    return Step.Got(row: record.Row(
        name: name_copy,
        median_ns: s.median,
        lo_ns: s.lo,
        hi_ns: s.hi,
        ok: s.ok,
        times_ns: times,
        bytes: bytes,
        peer: none,
    ))
}

// `oct_bench run shared-mem`: runs the `10^7`-element `Int32Array` RMW benchmark in `octavian`.
RunSharedMem(sys: &System, f: &Flags): int {
    a := sys.arena
    if !f.Only(["octavian", "elems", "warmup", "runs", "out", "mode"][..]) || f.rest.Len() > 0 {
        return -1
    }
    elems := ElemsFlag(f, "elems", DefaultSharedMemElems) else { return -1 }
    warmup := CountFlag(f, "warmup", 1) else { return -1 }
    runs := CountFlag(f, "runs", MinRuns) else { return -1 }
    if runs < MinRuns {
        sys.PrintErr("oct_bench: at least {n} measured runs (16 section 6)\n", (n: MinRuns)) else {}
        return 2
    }
    mode := f.Get("mode", "all")
    if mode != "all" && mode != "unordered" && mode != "seqcst" {
        return -1
    }
    octavian := f.Get("octavian", DefaultOctavian)
    bytes := Cast[i64](elems) * 4
    started := time.Wall(sys.io)

    var rows := List[record.Row].New(a)

    setup_src := SharedMemSetupScript(a, elems) else { return 1 }
    setup_step := TimeSharedMemScript(sys, octavian, "oct_bench_sm_setup.js", "shared-mem-setup", setup_src, warmup, runs, bytes) else { return 1 }
    setup_row := match setup_step {
        .Got(row) { row }
        .Failed(why) { return Failed(sys, "run shared-mem (setup)", why) }
        _ { return 1 }
    }
    setup_summary := record.Row(
        name: "shared-mem-setup",
        median_ns: setup_row.median_ns,
        lo_ns: setup_row.lo_ns,
        hi_ns: setup_row.hi_ns,
        ok: setup_row.ok,
        times_ns: List[f64].New(a),
        bytes: bytes,
        peer: none,
    )
    rows.Push(setup_row) else { return 1 }

    if mode == "all" || mode == "unordered" {
        u_src := SharedMemUnorderedScript(a, elems) else { return 1 }
        u_step := TimeSharedMemScript(sys, octavian, "oct_bench_sm_unordered.js", "shared-mem-unordered", u_src, warmup, runs, bytes) else { return 1 }
        u_row := match u_step {
            .Got(row) { row }
            .Failed(why) { return Failed(sys, "run shared-mem (unordered)", why) }
            _ { return 1 }
        }
        u_net := NetRow(a, "shared-mem-unordered-net", &u_row, &setup_summary, bytes)
        rows.Push(u_row) else { return 1 }
        rows.Push(u_net) else { return 1 }
    }

    if mode == "all" || mode == "seqcst" {
        s_src := SharedMemSeqCstScript(a, elems) else { return 1 }
        s_step := TimeSharedMemScript(sys, octavian, "oct_bench_sm_seqcst.js", "shared-mem-seqcst", s_src, warmup, runs, bytes) else { return 1 }
        s_row := match s_step {
            .Got(row) { row }
            .Failed(why) { return Failed(sys, "run shared-mem (seqcst)", why) }
            _ { return 1 }
        }
        s_net := NetRow(a, "shared-mem-seqcst-net", &s_row, &setup_summary, bytes)
        rows.Push(s_row) else { return 1 }
        rows.Push(s_net) else { return 1 }
    }

    mark := SharedMemMark((sys.Env("MK_TIMING") else { "" }) == "1", ReadOr(a, sys.io, DefaultMachine))
    for r in &rows {
        if r.name != "shared-mem-setup" {
            ns_elem := r.median_ns / Cast[f64](elems)
            sys.Print("  {n}: {e} ns/elem ({c} elements){m}\n", (n: r.name, e: Fixed(a, ns_elem, 3) else { "?" }, c: elems, m: mark)) else {}
        }
    }
    return FinishRows(sys, f, "shared-mem", Build(sys, octavian), started, rows)
}
