// Why: tracks allocation and append throughput of the Helios IR graph arena, which is
// on the hot path of every JIT compilation.
// What: benchmark test building a 16-block, 1,023-node SSA graph per repetition.
// How: uses a stack-backed mem.Fixed allocator (since testing.Bench passes no System)
// and asserts exact node count so every repetition performs the full graph build.

import std.mem
import std.testing

const IrBenchBlocks: int = 16
const IrBenchNodesPerBlock: int = 62
const IrBenchBuffer: int = 512 * 1024

// Builds one benchmark graph in `a`; the number of nodes made (phis and terminators included).
IrBenchBuild(a: &Arena): int {
    var g := Graph.New(a)
    var made := 0
    var prev := NoBlock
    for _ in 0..IrBenchBlocks {
        b := g.AddBlock() else { return made }
        if prev != NoBlock {
            _ = g.SetJump(prev, b) else { return made }
            made += 1
        }
        phi := g.AddPhi(b, Rep.Int32) else { return made }
        made += 1
        var x := phi
        for _ in 0..IrBenchNodesPerBlock {
            x = g.Add(b, Op.Int32Add, Rep.Int32, [x, phi][..]) else { return made }
            made += 1
        }
        prev = b
    }
    return made
}

IrBenchAppend(n: int) {
    // Zeroed once: the repetitions reuse it, so the timing is the graph's, not the fill's.
    var buf: [IrBenchBuffer]u8 = [0; IrBenchBuffer]
    for _ in 0..n {
        f := mem.Fixed.New(mut buf[..])
        var a := Arena.NewIn(f.Alloc()) else { return }
        made := IrBenchBuild(&a)
        // INVARIANT IRB1: the buffer holds one repetition's graph; a short graph would time less than it claims.
        Assert(made == IrBenchBlocks * (IrBenchNodesPerBlock + 2) - 1)
        a.Free()
    }
}

test "L5-03 bench: append 1,023 nodes (16 blocks of 62 adds, a phi and a jump each)" {
    testing.Bench(IrBenchAppend)
}
