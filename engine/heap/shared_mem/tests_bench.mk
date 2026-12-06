// Why: measures raw throughput of `oct_heap.shared_mem` unordered and seq-cst 32-bit RMW loops over a shared data-cage window.
// What: tests/benchmarks `shared-mem unordered rmw` and `shared-mem seqcst rmw` over 10^7 `u32` elements.
// How: reserves a Compact cage with a 40 MiB committed data window and loops `Load32`/`Store32` and `Add32`.

import cage
import oct_platform.vm
import std.testing

const BenchElems: u64 = 10_000_000
const BenchWindowBytes: u64 = 40 * 1024 * 1024

// Allocates a Compact cage and commits a 40 MiB data window (>= 10^7 * 4 bytes) for the direct loop.
ReserveBenchCage(tbl: mut vm.ReservationTable): cage.Cage {
    c := cage.Cage.Reserve(tbl, 1, vm.ClusterPreset.Compact, 0) else {
        // INVARIANT BENCH-SM-RESERVE: benchmark reservation fits the host; panic only on VM/OOM limit.
        Panic("reserve")
    }
    c.CommitDataRange(&*tbl, 0, BenchWindowBytes) else {
        // INVARIANT BENCH-SM-COMMIT: committing 40 MiB fits the host; panic only on VM/OOM limit.
        Panic("commit")
    }
    return c
}

// Unordered RMW loop (`ta[i] = ta[i] + 1`): Load32 + 1 + Store32 over 10^7 u32 elements.
BenchSharedMemUnordered(sys: &System, n: int) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := ReserveBenchCage(mut tbl)
    defer c.Release(mut tbl)
    for _ in 0..n {
        var i: u64 = 0
        for i < BenchElems {
            off := i *% 4
            v := Load32(&c, off)
            Store32(&c, off, v +% 1)
            i += 1
        }
    }
    // INVARIANT BENCH-SM-UNORDERED: loop wrote 1 increment per repetition to every element in [0, BenchElems).
    Assert(Load32(&c, 0) == Trunc[u32](n) && Load32(&c, (BenchElems - 1) * 4) == Trunc[u32](n))
}

// Seq-cst RMW loop (`Atomics.add(ta, i, 1)`): Add32 over 10^7 u32 elements.
BenchSharedMemSeqCst(sys: &System, n: int) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := ReserveBenchCage(mut tbl)
    defer c.Release(mut tbl)
    for _ in 0..n {
        var i: u64 = 0
        for i < BenchElems {
            _ = Add32(&c, i *% 4, 1)
            i += 1
        }
    }
    // INVARIANT BENCH-SM-SEQCST: loop added 1 per repetition to every element in [0, BenchElems).
    Assert(Load32(&c, 0) == Trunc[u32](n) && Load32(&c, (BenchElems - 1) * 4) == Trunc[u32](n))
}

test "L6-26 shared-mem unordered rmw" (sys: &System) {
    testing.BenchSys(sys, BenchSharedMemUnordered)
}

test "L6-26 shared-mem seqcst rmw" (sys: &System) {
    testing.BenchSys(sys, BenchSharedMemSeqCst)
}
