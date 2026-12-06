// Why: Verifies `oct_bench` statistics, suite-manifest parsing, JSON record round-tripping, startup/parse runners, record comparison, and publish gating.
// What: Helper functions (`Root`, `Qjs`, `OneRow`) and six `test` blocks covering `MedianCI`, `ParseSuites`, `RecordJson`/`ReadRecord`, `TimeStartup`, `ParseRow`, `Compare`, and `CheckPublish`/`ResultsMd`.
// How: Uses the pinned `qjs` shell for startup timing tests and tests every refusal condition of `CheckPublish`.

import record
import std.fs
import std.json

// Root is the repository root as seen from the test's directory.
Root(sys: &System): str {
    for c in [".", "..", "../.."] {
        match fs.Stat(sys.io, sys.arena.Fmt("{c}/tools/bench/suites.txt", (c)).Must()) {
            ok(_) { return c }
            err(_) {}
        }
    }
    Assert(false)
    return "."
}

// Qjs is the pinned qjs's path (tools/bench/peers.txt's path column).
Qjs(sys: &System, root: str): str from sys {
    a := sys.arena
    text := fs.ReadText(a, sys.io, a.Fmt("{r}/tools/bench/peers.txt", (r: root)).Must()).Must()
    for line in text.Lines() {
        if line.StartsWith("QuickJS-ng |") {
            var k := 0
            for part in line.Split("|") {
                if k == 6 {
                    return part.Trim()
                }
                k += 1
            }
        }
    }
    Assert(false)
    return ""
}

test "MedianCI: the median and the binomial interval, as mk bench gives them" (sys: &System) {
    a := sys.arena
    // 10 times: P(X <= 1) = 11/1024 <= 2.5% < P(X <= 2), so k = 2.
    s := MedianCI(a, [9.0, 1.0, 8.0, 2.0, 7.0, 3.0, 6.0, 4.0, 5.0, 10.0][..]).Must()
    Assert(s.ok && s.median == 5.5 && s.lo == 2.0 && s.hi == 9.0)
    // 5 times: P(X = 0) = 1/32 > 2.5%, so no 95% interval exists.
    t := MedianCI(a, [3.0, 1.0, 2.0, 5.0, 4.0][..]).Must()
    Assert(!t.ok && t.median == 3.0 && t.lo == 1.0 && t.hi == 5.0)
    none_: [0]f64 = []
    Assert(!MedianCI(a, none_[..]).Must().ok)
    // MaxTimes equal times: the interval collapses on them, no underflow.
    var many := List[f64].New(a)
    for i in 0..MaxTimes {
        _ = i
        many.Push(7.0).Must()
    }
    u := MedianCI(a, many.Items()).Must()
    Assert(u.ok && u.lo == 7.0 && u.hi == 7.0)
}

test "suites.txt: the parse corpus and L1's suite are pinned, sizes and files agree" (sys: &System) {
    a := sys.arena
    root := Root(sys)
    rows := ParseSuites(a, fs.ReadText(a, sys.io, a.Fmt("{r}/tools/bench/suites.txt", (r: root)).Must()).Must()).Must()
    var parse := 0
    var l1 := 0
    for r in &rows {
        if r.suite == "parse" {
            parse += 1
        } else if r.suite == "l1" {
            l1 += 1
            // Deterministic count suite files live in this repository: sizes must match the pin.
            st := fs.Stat(sys.io, a.Fmt("{r}/{p}", (r: root, p: r.path)).Must()).Must()
            Assert(Cast[i64](st.size) == r.bytes)
        }
    }
    Assert(parse >= 6 && l1 >= 10)
    Assert(SuiteBytes(rows.Items(), "parse") > 10_000_000)
    // A size of 0 and a short hash are refused, with the row's line.
    _ = ParseSuites(a, "# c\nparse | x | 1 | src | p.js | 0 | ab\n") else e {
        match e {
            BadSuites(line) { Assert(line == 2) }
            _ { Assert(false) }
        }
        return
    }
    Assert(false)
}

test "a record survives JSON: every field and raw time" (sys: &System) {
    a := sys.arena
    var times := List[f64].New(a)
    for x in [1500000.0, 1400000.0, 1600000.0] {
        times.Push(x).Must()
    }
    var rows := List[record.Row].New(a)
    rows.Push(StartupRow(a, times).Must()).Must()
    rec := record.Record(suite: "startup", command: "oct_bench run startup", machine: "m", mk: "634b9d2d", build: "octavian 0.1", time: "2026-11-25T00:00:00Z", mk_timing: false, rows: rows)
    text := RecordJson(a, &rec).Must()
    v := json.Parse(a, text).Must()
    back := record.Record.FromJson(a, &v).Must()
    Assert(back.suite == "startup" && back.mk == "634b9d2d" && !back.mk_timing && back.rows.Len() == 1)
    Assert(back.rows[0].times_ns.Len() == 3 && back.rows[0].times_ns[2] == 1600000.0 && back.rows[0].median_ns == 1500000.0)
    Assert(back.rows[0].peer.IsNone())
}

test "run startup: fresh processes timed, warm-up dropped; a failing child fails the run" (sys: &System) {
    a := sys.arena
    root := Root(sys)
    qjs := Qjs(sys, root)
    empty := a.Fmt("{r}/tests/bench/empty.js", (r: root)).Must()
    step := TimeStartup(a, sys.io, [qjs, "--script", empty][..], 2, 10).Must()
    match step {
        .Times(list) {
            Assert(list.Len() == 10)
            for t in &list {
                Assert(*t > 0.0)
            }
            row := StartupRow(a, list).Must()
            Assert(row.ok && row.lo_ns <= row.median_ns && row.median_ns <= row.hi_ns)
        }
        _ { Assert(false) }
    }
    // A script that throws exits 1: the measurement is refused.
    bad := a.Fmt("{r}/tests/bench/throws.js", (r: root)).Must()
    match TimeStartup(a, sys.io, [qjs, "--script", bad][..], 0, 10).Must() {
        .Failed(why) { Assert(why.Has("exited with 1")) }
        _ { Assert(false) }
    }
    match TimeStartup(a, sys.io, ["./no-such-octavian.exe", empty][..], 0, 10).Must() {
        .Failed(why) { Assert(why.Has("cannot start")) }
        _ { Assert(false) }
    }
}

// A record as `mk bench --json` prints it, with the parse benchmark and another.
const MkBenchJson = "building...\n{\"machine\":\"m\",\"command\":\"mk bench --json parse corpus ./engine/front\",\"time\":\"2026-11-25T00:00:00Z\",\"mk_timing\":false,\"results\":[{\"module\":\"lumen\",\"name\":\"other\",\"n\":1,\"reps\":6,\"median_ns\":5,\"lo_ns\":4,\"hi_ns\":6,\"stable\":true,\"times_ns\":[5]},{\"module\":\"lumen\",\"name\":\"parse corpus\",\"n\":1,\"reps\":12,\"median_ns\":250000000,\"lo_ns\":240000000,\"hi_ns\":260000000,\"stable\":true,\"times_ns\":[250000000,240000000,260000000]}]}\n"

test "run parse: mk bench's record read, and the rate is the corpus's bytes over the median" (sys: &System) {
    a := sys.arena
    match ParseRow(a, MkBenchJson, 12_500_000).Must() {
        .Got(row) {
            Assert(row.name == "parse" && row.median_ns == 250000000.0 && row.lo_ns == 240000000.0 && row.ok)
            Assert(row.times_ns.Len() == 3)
            // 12.5 MB in 0.25 s: 50 MB/s.
            Assert(Rate(&row, row.median_ns) == 50.0)
        }
        _ { Assert(false) }
    }
    match ParseRow(a, "{\"results\":[]}", 1).Must() {
        .Failed(why) { Assert(why.Has("no benchmark named `parse corpus`")) }
        _ { Assert(false) }
    }
    match ParseRow(a, "error: no package\n", 1).Must() {
        .Failed(why) { Assert(why.Has("no JSON record")) }
        _ { Assert(false) }
    }
}

// OneRow is a record with one row of the given median and interval.
OneRow(a: &Arena, suite: str, med: f64, lo: f64, hi: f64, timing: bool, peer: ?str into a): record.Record from a, suite, peer {
    var rows := List[record.Row].New(a)
    rows.Push(record.Row(name: "startup", median_ns: med, lo_ns: lo, hi_ns: hi, ok: true, times_ns: List[f64].New(a), bytes: 0, peer: peer)).Must()
    return record.Record(suite: suite, command: "c", machine: "quiet box", mk: "x", build: "b", time: "t", mk_timing: timing, rows: rows)
}

test "compare: over, under and within by whether the ratio's interval excludes 1" (sys: &System) {
    a := sys.arena
    base := OneRow(a, "startup", 10.0, 9.0, 11.0, true, none)
    over_rec := OneRow(a, "startup", 13.0, 12.0, 14.0, true, none)
    over := Compare(a, &base, &over_rec).Must()
    Assert(over.Len() == 1 && over[0].verdict == Verdict.Over && over[0].ratio == 1.3)
    under_rec := OneRow(a, "startup", 7.0, 6.0, 8.0, true, none)
    under := Compare(a, &base, &under_rec).Must()
    Assert(under[0].verdict == Verdict.Under)
    within_rec := OneRow(a, "startup", 10.5, 9.5, 11.5, true, none)
    within := Compare(a, &base, &within_rec).Must()
    Assert(within[0].verdict == Verdict.Within)
}

test "publish: refused without MK_TIMING, the quiet word, a timed record on that machine, or a pinned peer" (sys: &System) {
    a := sys.arena
    quiet := "name: quiet box\nquiet: yes 2026-12-01 owner\n"
    good := [OneRow(a, "startup", 10.0, 9.0, 11.0, true, none)]
    Assert(CheckPublish(a, "", quiet, ["qjs"][..], good[..]).Must().Must().Has("MK_TIMING"))
    Assert(CheckPublish(a, "1", "name: quiet box\nquiet: no\n", ["qjs"][..], good[..]).Must().Must().Has("quiet"))
    untimed := [OneRow(a, "startup", 10.0, 9.0, 11.0, false, none)]
    Assert(CheckPublish(a, "1", quiet, ["qjs"][..], untimed[..]).Must().Must().Has("without MK_TIMING"))
    elsewhere := "name: another box\nquiet: yes 2026-12-01 owner\n"
    Assert(CheckPublish(a, "1", elsewhere, ["qjs"][..], good[..]).Must().Must().Has("not the quiet machine"))
    peer := [OneRow(a, "startup", 10.0, 9.0, 11.0, true, some("d8"))]
    Assert(CheckPublish(a, "1", quiet, ["qjs"][..], peer[..]).Must().Must().Has("PF4"))
    // Everything in order: no refusal, and RESULTS.md carries the row.
    Assert(CheckPublish(a, "1", quiet, ["qjs"][..], good[..]).Must().IsNone())
    md := ResultsMd(a, quiet, good[..]).Must()
    Assert(md.Has("Machine: quiet box") && md.Has("| startup | startup | 0.000 ms |"))
}

test "the pinned machine.txt is not declared quiet, so nothing publishes yet" (sys: &System) {
    a := sys.arena
    root := Root(sys)
    machine := fs.ReadText(a, sys.io, a.Fmt("{r}/tools/bench/machine.txt", (r: root)).Must()).Must()
    Assert(MachineField(machine, "name").Must().Len() > 0)
    Assert(!(MachineField(machine, "quiet").Must().StartsWith("yes")))
    peers := PinnedShells(a, fs.ReadText(a, sys.io, a.Fmt("{r}/tools/bench/peers.txt", (r: root)).Must()).Must()).Must()
    Assert(peers.Len() == 1 && peers[0] == "qjs")
}

test "warm batches report a sustained plateau or an absent onset" (sys: &System) {
    a := sys.arena
    Assert(WarmBatchCount("64").Must() == 64 && WarmBatchCount("0").IsNone() && WarmBatchCount("3").IsNone())
    stable := WarmProcess(a, "octavian", 0, 4, "[2,20,15,10,10,10,10,10,10,10,10,10,10,10,10,10,10]").Must()
    Assert(stable.plateau_after_calls.Must() == 9 && stable.plateau_after_ms.Must() == 37.0)
    Assert(stable.final_window_ns_per_call == 2500000.0 && stable.batches_ms.Len() == 16)
    unstable := WarmProcess(a, "node-v8", 1, 4, "[0,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,20]").Must()
    Assert(unstable.plateau_after_calls.IsNone() && unstable.plateau_after_ms.IsNone())
    Assert(WarmProcess(a, "octavian", 0, 4, "[1,2,3]").IsNone())
    Assert(WarmProcess(a, "octavian", 0, 4, "[0,0,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10]").IsNone())
    summary := OneRow(a, "warm", 10.0, 9.0, 11.0, true, none)
    var processes := List[record.WarmProcess].New(a)
    processes.Push(stable).Must()
    details := record.WarmDetails(iterations_per_batch: 4, peer_build: "peer", processes: processes)
    encoded := json.Parse(a, WarmRecordJson(a, &summary, &details).Must()).Must()
    Assert(record.Record.FromJson(a, &encoded).Must().suite == "warm")
}
