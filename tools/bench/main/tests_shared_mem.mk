// Why: Verifies shared-memory benchmark JS script generation, setup-overhead subtraction in `NetRow`, and the `1.5x` verdict threshold in `SharedMemVerdict`.
// What: Two `test` blocks covering `SharedMemSetupScript`, `SharedMemUnorderedScript`, `SharedMemSeqCstScript`, `NetRow`, and `SharedMemVerdict`.
// How: Checks generated script buffer sizes and loop bounds, then asserts conservative interval subtraction and ratio verdicts above and below `1.5x`.

import record

test "L6-26 shared-mem scripts generate valid JS loops for 10^7 elements" (sys: &System) {
    a := sys.arena
    setup := SharedMemSetupScript(a, DefaultSharedMemElems).Must()
    unord := SharedMemUnorderedScript(a, DefaultSharedMemElems).Must()
    seq := SharedMemSeqCstScript(a, DefaultSharedMemElems).Must()
    Assert(setup.Has("new SharedArrayBuffer(40000000)") && setup.Has("i < 0"))
    Assert(unord.Has("new SharedArrayBuffer(40000000)") && unord.Has("ta[i] = (ta[i] + 1) | 0"))
    Assert(seq.Has("new SharedArrayBuffer(40000000)") && seq.Has("Atomics.add(ta, i, 1)"))
}

test "L6-26 NetRow subtracts setup and SharedMemVerdict enforces 1.5x threshold" (sys: &System) {
    a := sys.arena
    setup := record.Row(name: "shared-mem-setup", median_ns: 20_000_000.0, lo_ns: 19_000_000.0, hi_ns: 21_000_000.0, ok: true, times_ns: List[f64].New(a), bytes: 40_000_000, peer: none)
    full := record.Row(name: "shared-mem-unordered", median_ns: 1_020_000_000.0, lo_ns: 1_010_000_000.0, hi_ns: 1_030_000_000.0, ok: true, times_ns: List[f64].New(a), bytes: 40_000_000, peer: none)
    net := NetRow(a, "shared-mem-unordered-net", &full, &setup, 40_000_000)
    Assert(net.ok && net.median_ns == 1_000_000_000.0 && net.lo_ns == 989_000_000.0 && net.hi_ns == 1_011_000_000.0)
    Assert(SharedMemVerdict(a, "unordered", 150.0, 100.0).Must().Has("passes budget"))
    Assert(SharedMemVerdict(a, "unordered", 151.0, 100.0).Must().Has("MKH-140 becomes major"))
    Assert(SharedMemVerdict(a, "unordered", 10.0, 0.0).Must().Has("owed"))
    nan := 0.0 / 0.0
    Assert(SharedMemVerdict(a, "unordered", nan, 100.0).Must().Has("owed"))
    Assert(SharedMemVerdict(a, "unordered", 10.0, nan).Must().Has("owed"))
    Assert(SharedMemMark(false, "name: box\nquiet: no\n").Has("provisional: MK_TIMING unset"))
    Assert(SharedMemMark(true, "name: box\nquiet: no\n").Has("provisional: machine.txt not quiet"))
    Assert(SharedMemMark(true, "name: box\nquiet: yes 2026-12-01 owner\n").Len() == 0)
}
