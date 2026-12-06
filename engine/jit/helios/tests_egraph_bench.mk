// Why: E-graph node creation, hash-consing, and rewriting are on O2's hot path and need an isolated microbenchmark.
// What: E-graph creation benchmark (EgBenchLen, EgBenchBuffer, EgBenchBuild, EgBenchCreate).
// How: Builds a chain of 512 (v + c_i) * 1 steps in a fixed stack buffer arena per repetition to measure insertion, rule rewriting, table doubling, and duplicate lookup throughput.

import helios_ir
import std.mem
import std.testing

// Benchmarks receive no `System` to allocate from the heap, so the arena wraps a
// `mem.Fixed` allocator on a stack buffer sized for one repetition.
const EgBenchLen: int = 512
const EgBenchBuffer: int = 512 * 1024

// Builds one chain in `a`; the number of ids made.
EgBenchBuild(a: &Arena): int {
    ri := helios_ir.Rep.Int32
    var eg := Egraph.WithLimit(a, EgBenchLen, 8 * EgBenchLen, EgTestMatch) else { return 0 }
    one := eg.Make(helios_ir.Op.ConstInt32, ri, 1, EgraphNoArgs) else { return 0 }
    var v := eg.MakeLeaf(0, helios_ir.Op.Param, ri) else { return 0 }
    for i in 0..EgBenchLen {
        c := eg.Make(helios_ir.Op.ConstInt32, ri, u64(Cast[u32](i + 2)), EgraphNoArgs) else { return 0 }
        s := eg.Make(helios_ir.Op.Int32Add, ri, 0, [v, c][..]) else { return 0 }
        _ = eg.Make(helios_ir.Op.Int32Add, ri, 0, [c, v][..]) else { return 0 }
        v = eg.Make(helios_ir.Op.Int32Mul, ri, 0, [s, one][..]) else { return 0 }
    }
    return eg.Count()
}

EgBenchCreate(n: int) {
    // Zeroed once: the repetitions reuse it, so the timing is the e-graph's, not the fill's.
    var buf: [EgBenchBuffer]u8 = [0; EgBenchBuffer]
    for _ in 0..n {
        f := mem.Fixed.New(mut buf[..])
        var a := Arena.NewIn(f.Alloc()) else { return }
        made := EgBenchBuild(&a)
        // INVARIANT EGB1: per step a constant, an add, a multiply and its union; plus `one` and the param.
        Assert(made == 4 * EgBenchLen + 2)
        a.Free()
    }
}

test "L7-03 bench: e-graph creation, 2,050 ids (512 steps of a constant, an add, a rewritten multiply)" {
    testing.Bench(EgBenchCreate)
}
