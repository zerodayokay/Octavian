// Why: Benchmarks full code-object assembly and `Finish` throughput (labels, fixups, relaxation, and constant pool) using a fixed stack heap.
// What: `AssembleObject`, `BenchObject`, and the 1000-block code-object benchmark test.
// How: Builds 1000 Glint-shaped blocks with forward/backward branches and `Const64` loads in a `FixedHeap`-backed arena and runs `Enc.Finish` end-to-end.

import std.mem
import std.testing

// The blocks of one code object, and the bytes each takes.
const ObjectBlocks: int = 1000
const ObjectBlockBytes: int = 49

// Room for one code object with every growth's abandoned buffer and its records (about 0.3 MiB).
const ObjectHeapBytes: int = 2 << 20

// AssembleObject emits ObjectBlocks blocks into e, then finishes the code object.
AssembleObject(e: mut Enc) {
    for i in 0..ObjectBlocks {
        top := e.NewLabel()
        miss := e.NewLabel()
        c := e.Const64(Cast[u64](i % 8))
        e.Bind(top)
        e.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbx, BenchDisp))
        e.MovRR(Width.W64, Gpr.Rcx, Gpr.Rax)
        e.ShiftRI(ShiftOp.Shr, Width.W64, Gpr.Rcx, 47)
        e.AluRI(AluOp.Cmp, Width.W32, Gpr.Rcx, 0x1_FFF3)
        e.Jcc(Cond.Ne, miss)
        e.AluRR(AluOp.Add, Width.W32, Gpr.Rax, Gpr.Rdx)
        e.Jcc(Cond.O, miss)
        e.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, BenchDisp), Gpr.Rax)
        e.Lea(Width.W64, Gpr.Rdx, Mem.Indexed(Gpr.R14, Gpr.Rcx, Scale.S8, BenchDisp))
        e.MovRM(Width.W64, Gpr.Rdx, Mem.Rip(c))
        e.Bind(miss)
        e.Jcc(Cond.Ne, top)
    }
    e.Finish() else {}
}

BenchObject(n: int) {
    var buf: [ObjectHeapBytes]u8 = [0; ObjectHeapBytes]
    for _ in 0..n {
        fh := mem.FixedHeap.New(mut buf[0..ObjectHeapBytes])
        // INVARIANT TEST-BENCH-HEAP: ObjectHeapBytes holds an arena's first block (the bench's test run makes one).
        var a := Arena.NewIn(fh.Alloc()).Must()
        var e := Enc.New(&a)
        AssembleObject(mut e)
        // INVARIANT TEST-BENCH-FORMS: every label is bound and every field fits, so Finish succeeds (the test run checks).
        Assert(e.Failure() == Fault.Finished && e.CodeLen() == ObjectBlocks * ObjectBlockBytes)
        a.Free()
    }
}

test "masm_x64 bench: a code object of 1000 blocks with labels, fixups and pool loads, finished" {
    testing.Bench(BenchObject)
}
