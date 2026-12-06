// Why: E-graph table entries must stay cache-dense (32 bytes, aligned immediates) and keep open-addressing probe lengths short under real O2 graph patterns.
// What: Two unit tests verifying 32-byte entry size/alignment and linear-probing statistics (EgTestProbes, EgTestProbeStats, EgTestChainGraph).
// How: Measures probe distances at 1/4 and 1/2 table load across sequential-id and immediate-heavy node chains and asserts bounded average and max probe lengths.

import helios_ir
import layout
import std.mem

test "L7-03 e-graph layout: an entry is 32 bytes, two to a cache line, its immediate aligned" {
    Assert(SizeOf[EgNode]() == 32 && mem.OffsetOf[EgNode]("imm") == 16 && SizeOf[EgFrame]() == 16)
}

// Probe statistics of a table: entries, the sum and the largest of their distances from their home slots.
struct EgTestProbes {
    entries: int
    total: int
    longest: int
}

// The distance of every entry from the slot its hash names.
EgTestProbeStats(eg: &Egraph): EgTestProbes {
    var s := EgTestProbes(entries: 0, total: 0, longest: 0)
    for i, e in eg.table {
        if e == 0 {
            continue
        }
        home := int(Trunc[u32](e >> 32)) & eg.mask
        d := (i - home) & eg.mask
        s.entries += 1
        s.total += d
        if d > s.longest {
            s.longest = d
        }
    }
    return s
}

// True when the mean distance is under one slot and the longest under 64. Linear probing with a good hash at a load
// of one half gives a mean of about one half (measured: 0.53, longest 27, for 8,189 entries in 16,384 slots); a hash
// that drops operand or immediate bits gives clusters hundreds of slots long.
EgTestProbesShort(s: EgTestProbes): bool {
    return s.entries > 0 && s.total < s.entries && s.longest < 64
}

// A chain of `n` steps like the bench's: a constant, an add, a multiply by one that rewrites to the add.
EgTestChainGraph(eg: mut Egraph, n: int): layout.CompileError!void {
    ri := helios_ir.Rep.Int32
    one := try eg.Make(helios_ir.Op.ConstInt32, ri, 1, EgraphNoArgs)
    var v := try eg.MakeLeaf(0, helios_ir.Op.Param, ri)
    for i in 0..n {
        c := try eg.Make(helios_ir.Op.ConstInt32, ri, u64(Cast[u32](i + 2)), EgraphNoArgs)
        s := try eg.Make(helios_ir.Op.Int32Add, ri, 0, [v, c][..])
        v = try eg.Make(helios_ir.Op.Int32Mul, ri, 0, [s, one][..])
    }
}

test "L7-03 e-graph table: probe lengths stay short at a quarter and at half load" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // Sequential ids and immediates, three e-nodes a step plus `one` (the parameter is a leaf, in no table slot), in a
    // table of 16,384 slots (an IR of 4,096 nodes): 1,365 steps fill it to a quarter, 2,729 to just under half, the
    // most it holds before it doubles.
    for steps in [1365, 2729] {
        var eg := try Egraph.WithLimit(&arena, 4096, 1 << 20, EgTestMatch)
        try EgTestChainGraph(mut eg, steps)
        s := EgTestProbeStats(&eg)
        Assert(eg.table.Len() == 16384 && s.entries == 3 * steps + 1 && EgTestProbesShort(s))
    }
    // Sequential constants alone: the immediate is the only part of the key that changes.
    var consts := try Egraph.WithLimit(&arena, 4096, 1 << 20, EgTestNoRules)
    for k in 0..8192 {
        _ = try consts.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(Cast[u32](k)), EgraphNoArgs)
    }
    Assert(EgTestProbesShort(EgTestProbeStats(&consts)))
    // Random graphs under the test rules and a growth rule.
    var rng := EgTestRng(s: 0x2545_F491_4F6C_DD1D)
    var rand := try Egraph.WithLimit(&arena, 2048, 1 << 20, EgTestRulesAndGrowOnce)
    _ = try EgTestRandomGraph(mut rand, mut rng, 100)
    Assert(EgTestProbesShort(EgTestProbeStats(&rand)))
}
