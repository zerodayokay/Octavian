// Why: microbenchmarks verify the latency difference between array-indexed intrinsics and trusted RealmRecord intrinsic lookups.
// What: BenchArrayIntrinsics, BenchRecordIntrinsics, and benchmark tests over 10^6 dependent reads.
// How: chains pointer-chasing index reads through a 1,000-element cycle so the compiler cannot hoist or fold the loads.

import oct_heap.word
import oct_platform.vm
import std.testing

// Benchmark of `Realm.GetIntrinsic` against a direct arena array lookup: `TrustedTable.Get` performs
// an acquire load of the committed length, a mask, and a relaxed load of the word. Because benchmark
// callbacks receive no `System` to construct a `Realm`, each times the two reads over an equivalent
// holder. Each read's index comes from the previous read, preventing loop hoisting or closed-form
// folding, so the measured time reflects the dependent load latency (`BenchReads` per call).

// Reads per call of f(1).
const BenchReads: int = 1_000_000

// The number slot i holds, and so the next one read: a walk over every intrinsic number (37 is prime to 103).
NextNumber(i: u32): u32 {
    return (i *% 37 +% 11) % IntrinsicCount
}

// Baseline layout: an inline intrinsic array in an arena-allocated struct, read by index.
struct ArrayIntrinsics {
    slots: [IntrinsicCount]word.Value
}

ArrayIntrinsics.Get(&self, id: u32): word.Value {
    return self.slots[Cast[int](id)]
}

// Walks BenchReads reads from number 0; the number it ends on.
WalkArray(h: &ArrayIntrinsics): u32 {
    var i: u32 = 0
    for _ in 0..BenchReads {
        i = Trunc[u32](h.Get(i))
    }
    return i
}

// The same walk through the record's intrinsic words, read as GetIntrinsic reads them.
WalkRecord(rec: &vm.TrustedTable[u64]): u32 {
    var i: u32 = 0
    for _ in 0..BenchReads {
        i = Trunc[u32](rec.Get(IntrinsicWord(i)))
    }
    return i
}

// Where the walk ends, computed without either table.
WalkEnd(): u32 {
    var i: u32 = 0
    for _ in 0..BenchReads {
        i = NextNumber(i)
    }
    return i
}

BenchArrayIntrinsics(n: int) {
    var h := ArrayIntrinsics(slots: [word.Undefined; IntrinsicCount])
    for i in 0..IntrinsicCount {
        h.slots[Cast[int](i)] = u64(NextNumber(i))
    }
    want := WalkEnd()
    for _ in 0..n {
        // INVARIANT bench-walk: slot i holds NextNumber(i), so the walk ends where WalkEnd's does.
        Assert(WalkArray(&h) == want)
    }
}

BenchRecordIntrinsics(n: int) {
    // A record the OS refuses leaves nothing to time; the record tests cover NewRecord.
    rec := NewRecord(1, 0, 0, 1) else {
        return
    }
    defer rec.Release()
    for i in 0..IntrinsicCount {
        _ = rec.Set(IntrinsicWord(i), u64(NextNumber(i)))
    }
    want := WalkEnd()
    for _ in 0..n {
        // INVARIANT bench-walk: as above, over the record's intrinsic words.
        Assert(WalkRecord(&rec) == want)
    }
}

test "RL1 bench: dependent intrinsic reads from the arena array (before RL1), 10^6 per call" {
    testing.Bench(BenchArrayIntrinsics)
}

test "RL1 bench: dependent intrinsic reads from the trusted record (GetIntrinsic), 10^6 per call" {
    testing.Bench(BenchRecordIntrinsics)
}
