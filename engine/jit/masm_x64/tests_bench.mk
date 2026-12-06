// Why: Benchmarks one-pass integer instruction encoding throughput using a fixed stack heap.
// What: `BenchMix`, `BenchBytes`, `BenchEncode`, and the 2048-form encoding benchmark test.
// How: Uses `std.mem.FixedHeap` over a stack buffer because benchmark callbacks receive no `System`, emitting repeated cell-load, tag-test, arithmetic, and cage-store sequences.

import std.mem
import std.testing

const BenchRounds: int = 256

// Room for the code of BenchRounds rounds (about 9.5 KiB) with every growth's abandoned buffer.
const BenchHeapBytes: int = 65536

// The cell displacement the bench forms use.
const BenchDisp: i32 = 24

// A NaN-boxing tag word (0xFFF9_0000_0000_0000), which takes `mov r64, imm64`.
const BenchTag: i64 = -0x7_0000_0000_0000

// BenchMix emits one round: a cell load, a tag extraction and test, an int32 add, a box and a cage store.
BenchMix(e: mut Enc) {
    e.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbx, BenchDisp))
    e.MovRR(Width.W64, Gpr.Rcx, Gpr.Rax)
    e.ShiftRI(ShiftOp.Shr, Width.W64, Gpr.Rcx, 47)
    e.AluRI(AluOp.Cmp, Width.W32, Gpr.Rcx, 0x1_FFF2)
    e.AluRR(AluOp.Add, Width.W32, Gpr.Rax, Gpr.Rdx)
    e.MovImm64(Gpr.R11, BenchTag)
    e.AluRR(AluOp.Or, Width.W64, Gpr.Rax, Gpr.R11)
    e.MovMR(Width.W64, Mem.Indexed(Gpr.R14, Gpr.R13, Scale.S8, BenchDisp), Gpr.Rax)
}

// BenchBytes encodes BenchRounds rounds into a fresh encoder on a: the bytes emitted, or -1 on a fault.
BenchBytes(a: &Arena): int {
    var e := Enc.New(a)
    for _ in 0..BenchRounds {
        BenchMix(mut e)
    }
    return if e.Failure() == Fault.None { e.Offset() } else { -1 }
}

BenchEncode(n: int) {
    var buf: [BenchHeapBytes]u8 = [0; BenchHeapBytes]
    for _ in 0..n {
        fh := mem.FixedHeap.New(mut buf[0..BenchHeapBytes])
        // INVARIANT TEST-BENCH-HEAP: BenchHeapBytes holds an arena's first block (the bench's test run makes one).
        var a := Arena.NewIn(fh.Alloc()).Must()
        // INVARIANT TEST-BENCH-FORMS: BenchMix's forms all encode, and BenchHeapBytes holds them (the test run checks).
        Assert(BenchBytes(&a) > 0)
        a.Free()
    }
}

test "masm_x64 bench: 2048 integer forms into a fresh encoder" {
    testing.Bench(BenchEncode)
}
