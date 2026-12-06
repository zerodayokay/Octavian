// Why: Provides a reproducible microbenchmark for graph construction and the linear O1 optimization sequence (`Fold`, `Branch`, `Copy`, `ElimExtended`).
// What: `LinHi2Bench` and 1 benchmark `test` block.
// How: Uses a stack-allocated 256 KiB `mem.Fixed` buffer per iteration to parse `LinTFoldGraph` and execute the four linear passes without requiring a `System`.

import std.mem
import std.testing

LinHi2Bench(n: int) {
    var buf: [256 * 1024]u8 = [0; 256 * 1024]
    for _ in 0..n {
        fixed := mem.Fixed.New(mut buf[..])
        // INVARIANT HI2-BENCH: only a benchmark calls this and its fixed graph fits the buffer.
        var a := Arena.NewIn(fixed.Alloc()) else { Panic("benchmark arena does not fit") }
        defer a.Free()
        var g := LinTParse(&a, LinTFoldGraph)
        for p in [LinTPass.Fold, LinTPass.Branch, LinTPass.Copy, LinTPass.ElimExtended] {
            // INVARIANT HI2-BENCH: the fixed graph is well formed and fits the arena.
            _ = LinTRun(&a, mut g, p, 1000) else { Panic("linear benchmark failed") }
        }
    }
}

test "L3 HI2 bench HX03: build and optimize the constant-folding graph" {
    testing.Bench(LinHi2Bench)
}
