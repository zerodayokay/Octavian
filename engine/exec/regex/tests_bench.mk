// Why: Benchmarks backtracker step throughput on a runaway pattern stopped at fixed poll intervals.
// What: `test "backtracker steps per second on a runaway pattern (provisional)"`.
// How: Runs `(a+)+$` against a non-matching 40-char input inside a stack-allocated fixed heap, stopping each run after `BenchPolls` (`409,600` steps).

import oct_object.string
import std.mem
import std.testing

/// Polls per run: 409,600 steps.
const BenchPolls: u64 = 100

/// `n` runs of `(a+)+$` on 40 a's and a `!` through the backtracker, each stopped by its host after `BenchPolls`.
BenchRunaway(n: int) {
    var scratch: [FuzzHeapBytes]u8 = [0; FuzzHeapBytes]
    fh := mem.FixedHeap.New(mut scratch[0..FuzzHeapBytes])
    var a := Arena.NewIn(fh.Alloc()) else {
        return
    }
    defer a.Free()
    BenchBody(&a, n) else {}
}

BenchBody(a: &Arena, n: int): TestError!void {
    parsed := try ParseText(a, "(a+)+$", "")
    p := try CompileBacktrack(a, &parsed)
    b := try Run(a, "a", 40, "!")
    var r := try Runner.New(a, &p)
    for _ in 0..n {
        var h := CapHost(b: b, polls: 0, max: BenchPolls)
        _ = r.Exec(&p, mut h, string.Pos(byte: 0, odd: false), 0, false, 0) else {
            false
        }
        // INVARIANT TEST-REGEX-BENCH: the host stops each run at exactly BenchPolls polls.
        Assert(r.StepCount() == BenchPolls * PollSteps)
    }
}

test "backtracker steps per second on a runaway pattern (provisional)" {
    testing.Bench(BenchRunaway)
}
