// Why: Provides a reproducible microbenchmark for virtual-object loop construction, partial escape analysis, and dead-store elimination.
// What: `PeaHi2Bench` and 1 benchmark `test` block.
// How: Parses `PeaTLoopVirtual` into a stack-backed 256 KiB `mem.Fixed` arena per iteration and runs `PeaRun` and `DseRun`.

import std.mem
import std.testing

PeaHi2Bench(n: int) {
    var buf: [256 * 1024]u8 = [0; 256 * 1024]
    fake := PeaTFake(unused: 0)
    for _ in 0..n {
        fixed := mem.Fixed.New(mut buf[..])
        // INVARIANT HI2-BENCH: only a benchmark calls this and its fixed graph fits the buffer.
        var a := Arena.NewIn(fixed.Alloc()) else { Panic("benchmark arena does not fit") }
        defer a.Free()
        // INVARIANT HI2-BENCH: the fixed graph and its passes fit the arena.
        var g := PeaTParse(&a, PeaTLoopVirtual) else { Panic("escape benchmark graph failed") }
        // INVARIANT HI2-BENCH: the fixed graph and its passes fit the arena.
        _ = PeaRun(&a, mut g, &fake, 1000) else { Panic("escape benchmark failed") }
        // INVARIANT HI2-BENCH: the fixed graph and its passes fit the arena.
        DseRun(&a, mut g, 1000) else { Panic("dead-store benchmark failed") }
    }
}

test "L3 HI2 bench HX06: build and optimize a virtual-object loop" {
    testing.Bench(PeaHi2Bench)
}
