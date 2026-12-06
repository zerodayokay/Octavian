// Why: counter slot ranges, text formatting, and live RayCounting execution must stay aligned and deterministic.
// What: tests for CountOpBase/CountSlots layout, CountLines, CaseLines, and RunCountingScript.
// How: verifies non-overlapping slot ranges against runtime.CovEnd and runs live JS loops through RayCounting.

import oct_exec.runtime
import oct_front.spectrum.ops

// The slot of `op`'s bytecode count.
OpSlot(op: ops.Op): int {
    return Cast[int](CountOpBase) + Cast[int](ops.OpCode(op))
}

test "the table's ranges do not meet: cases, then the runtime's slow paths, then one slot per opcode" {
    Assert(SlowNames.Len() == Cast[int](runtime.CovEnd - runtime.CovRuntimeBase))
    Assert(CountOpBase == runtime.CovEnd && CountSlots == Cast[int](runtime.CovEnd) + ops.OpCount)
}

test "--count's lines: bytecodes is the opcodes' sum, every opcode and slow path is printed, in a fixed order" (sys: &System) {
    a := sys.arena
    var table: [CountSlots]u64 = [0; CountSlots]
    table[OpSlot(ops.Op.Add)] = 3
    table[OpSlot(ops.Op.Mov)] = 2
    table[Cast[int](runtime.CovCall)] = 1
    text := CountLines(a, table[..]).Must()
    Assert(text.StartsWith("count | bytecodes | 5\n"))
    Assert(text.Has("count | op Add | 3\n") && text.Has("count | op Mov | 2\n") && text.Has("count | op Return | 0\n"))
    Assert(text.Has("count | slow Call | 1\n") && text.Has("count | slow GetNamed | 0\n"))
    var lines := 0
    for _ in text.Lines() {
        lines += 1
    }
    Assert(lines == 1 + ops.OpCount + SlowNames.Len())
    // The same table prints the same text.
    Assert(CountLines(a, table[..]).Must() == text)
    // A short table prints nothing.
    Assert(CountLines(a, table[0..3]).Must().Len() == 0)
}

test "--dump=cases lists the cases taken, by op and case index, and no case not taken" (sys: &System) {
    a := sys.arena
    // Two case ids per op.
    var bases: [ops.OpCount]u32 = [0; ops.OpCount]
    for k in 0..ops.OpCount {
        bases[k] = Trunc[u32](2 * k)
    }
    add := Cast[int](ops.OpCode(ops.Op.Add))
    var table: [CountSlots]u64 = [0; CountSlots]
    table[2 * add + 1] = 4
    table[0] = 1
    text := CaseLines(a, table[..], bases[..], Trunc[u32](2 * ops.OpCount)).Must()
    first := ops.OpName(ops.AllOps[0])
    Assert(text == a.Fmt("case | {f} 0 | 1\ncase | Add 1 | 4\n", (f: first)).Must())
    // An id table of the wrong length prints nothing.
    Assert(CaseLines(a, table[..], bases[0..3], 6).Must().Len() == 0)
}

test "RayCounting executes live JS loops, functions, properties, switch, and try/catch with deterministic non-zero histograms (O15B)" (sys: &System) {
    src := "function add(a, b) { return a + b; }\nvar obj = { x: 1 };\nvar s = 0;\nfor (var i = 0; i < 12; i++) {\n  s = add(s, obj.x + i);\n  switch (i & 3) { case 0: s += 1; break; default: s += 2; }\n}\ntry { if (s > 0) throw new Error('ok'); } catch (e) { s += 7; }\nif (s !== 106) throw new Error('wrong sum: ' + s);\n"
    opts := CountingRunOptions(
        count: true,
        dump_cases: true,
        script_name: "count-e2e.js",
        script_src: src,
        seed: some(17),
        timeout_ms: 0,
        nursery_blocks: 0,
        stress: 0,
        lockdown: false,
        proposals: "",
    )
    r1 := RunCountingCapture(sys, &opts, 0, 0).Must()
    Assert(r1.code == 0)
    Assert(r1.count_text.StartsWith("count | bytecodes | "))
    Assert(!r1.count_text.StartsWith("count | bytecodes | 0\n"))
    Assert(r1.count_text.Has("count | op Add | ") && !r1.count_text.Has("count | op Add | 0\n"))
    Assert(r1.count_text.Has("count | op Return | ") && !r1.count_text.Has("count | op Return | 0\n"))
    Assert(r1.count_text.Has("count | op Loop | ") && !r1.count_text.Has("count | op Loop | 0\n"))
    Assert(r1.case_text.Has("case | Add "))

    // Deterministic across two runs of the same program.
    r2 := RunCountingCapture(sys, &opts, 0, 0).Must()
    Assert(r2.code == 0 && r2.count_text == r1.count_text && r2.case_text == r1.case_text)
}
