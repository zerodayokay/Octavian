// Why: Tests the 4,096-step poll cadence, `regex_step_limit` errors, host interrupts, and 65,536-byte prefilter windows.
// What: Three `test` blocks covering backtracker poll intervals, `Runner.Exec` interrupt/step-limit termination, and SIMD prefilter step accounting across moved copies.
// How: Alternates subject buffers on each poll to confirm offset-only state and checks exact step counts.

import oct_object.string

/// `n` copies of `unit`, then `tail`.
Run(a: &Arena, unit: str, n: int, tail: str): OutOfMemory![]u8 from a {
    var t := Text.New(a)
    for _ in 0..n {
        try t.Push(unit)
    }
    try t.Push(tail)
    return t.Done().AsBytes()
}

/// Runs backtracker program `p` over `b` (from the start), alternating with a moved copy at each poll; asserts the
/// steps are exactly `polls * 4096` at every poll; stops after `max` polls. Returns the polls and the last status.
Drive(a: &Arena, p: &Program, b: []u8, max: u64): OutOfMemory!(polls: u64, s: Status) {
    copy := try a.Slice[u8](b.Len())
    copy.CopyFrom(b)
    var m := try Backtracker.New(a, p)
    m.Begin(p, b, string.Pos(byte: 0, odd: false), 0, false)
    var polls: u64 = 0
    for {
        s := try m.Run(p, if polls % 2 == 0 { b } else { copy[..] })
        if s != Status.Poll {
            return (polls: polls, s: s)
        }
        polls += 1
        // INVARIANT TEST-REGEX-POLL: exactly 4,096 steps between two polls; else the test fails.
        Assert(m.StepCount() == polls * PollSteps)
        if polls == max {
            return (polls: polls, s: s)
        }
    }
}

test "a planted runaway pattern polls the backtracker every 4,096 steps (13 9.5, BI3)" (sys: &System) {
    a := sys.arena
    parsed := try ParseText(a, "(a+)+$", "")
    p := try CompileBacktrack(a, &parsed)
    // 2^30 ways to split the a's before the `!` fails each: it would run for minutes; the poll ends it.
    r := try Drive(a, &p, try Run(a, "a", 30, "!"), 200)
    Assert(r.polls == 200 && r.s == Status.Poll)
    // A greedy repetition polls inside itself and goes on with its count: `a*!` over 20,000 a's matches all.
    q := try CompileBacktrack(a, &try ParseText(a, "a*!", ""))
    r2 := try Drive(a, &q, try Run(a, "a", 20000, "!"), 1000)
    Assert(r2.s == Status.Match && r2.polls >= 4)
    // A long unwinding polls too: each popped frame is a step.
    z := try CompileBacktrack(a, &try ParseText(a, "^(?:a|b)*[cd][ef]", ""))
    r3 := try Drive(a, &z, try Run(a, "a", 30000, "dx"), 1000)
    Assert(r3.s == Status.NoMatch && r3.polls >= 14)
}

/// A host whose poll reports an interrupt after `after` polls.
view struct StopHost {
    b: []u8
    polls: u64
    after: u64
}

impl Host for StopHost {
    Subject(&self): []u8 {
        return self.b
    }

    Poll(mut self): Interrupted!void {
        self.polls += 1
        if self.polls >= self.after {
            fail Interrupted
        }
    }
}

test "the caller loop ends a match on the host's interrupt and on regex_step_limit (13 9.5, 07 1.2)" (sys: &System) {
    a := sys.arena
    b := try Run(a, "a", 30, "!")
    for bt in [false, true] {
        // The automaton is linear on this pattern, so its search ends on its own; the backtracker's needs the poll.
        p := try CompileParsed(a, &try ParseText(a, "(a+)+$", ""), bt)
        var r := try Runner.New(a, &p)
        var h := StopHost(b: b, polls: 0, after: 3)
        var stopped := false
        _ = r.Exec(&p, mut h, string.Pos(byte: 0, odd: false), 0, false, 0) else e {
            match e {
                Interrupted {
                    stopped = true
                }
                _ {}
            }
            false
        }
        Assert(stopped == bt)
        // Exceeding the budget stops before the next host poll.
        var limited: u64 = 0
        var h2 := StopHost(b: b, polls: 0, after: 1000000)
        _ = r.Exec(&p, mut h2, string.Pos(byte: 0, odd: false), 0, false, 10000) else e {
            match e {
                StepLimit(limit: n) {
                    limited = n
                }
                _ {}
            }
            false
        }
        Assert(limited == 10000 || !bt)
        Assert(r.StepCount() == 10001 || !bt)
        Assert(!bt || h2.polls == 2)
        // Stop on the first over-budget step, even below the poll interval; off (0), the same match succeeds.
        q := try CompileParsed(a, &try ParseText(a, "a+!", ""), bt)
        var rq := try Runner.New(a, &q)
        var h3 := StopHost(b: b, polls: 0, after: 1000000)
        var short_limited := false
        _ = rq.Exec(&q, mut h3, string.Pos(byte: 0, odd: false), 0, false, 5) else e {
            match e {
                StepLimit(limit: n) {
                    short_limited = n == 5
                }
                _ {}
            }
            false
        }
        Assert(short_limited)
        Assert(rq.StepCount() == 6 && h3.polls == 0)
        Assert(try rq.Exec(&q, mut h3, string.Pos(byte: 0, odd: false), 0, false, 0))
    }
    // The RangeError's message names the limit.
    msg := try StepLimitMessage(a, 10000)
    Assert(msg.Has("regex_step_limit") && msg.Has("10000"))
}

test "the prefilters scan in windows of 65,536 bytes, one step each, counting units across splits (L-385 Q4)" (sys: &System) {
    a := sys.arena
    // Two- and four-byte sequences, so window edges split them; 299,999 bytes before the needle.
    b := try Run(a, "\u{e9}\u{1F600}x", 42857, "hello7")
    needle := "hello".AsBytes()
    var s := PrefixScan(Cursor(byte: 0, unit: 0, odd: false))
    var windows := 0
    for {
        st := s.PrefixWindow(b, needle)
        windows += 1
        if st != ScanStep.More {
            Assert(st == ScanStep.Found)
            break
        }
    }
    Assert(windows == 42857 * 7 / ScanWindow + 1)
    Assert(s.at == 42857 * 7 && s.units == 42857 * 4)
    var r := ScanState(at: 0, units: 0)
    var byte_windows := 0
    for r.ByteWindow(b, 0x37) == ScanStep.More {
        byte_windows += 1
    }
    Assert(byte_windows == (42857 * 7 + 5) / ScanWindow)
    // Both engines find the match past the windows, its index in units, and count the window steps.
    for bt in [false, true] {
        p := try CompileParsed(a, &try ParseText(a, "hello\\d", ""), bt)
        var h := try HostOf(a, b)
        var run := try Runner.New(a, &p)
        Assert(try run.Exec(&p, mut h, string.Pos(byte: 0, odd: false), 0, false, 0))
        Assert(run.Captures()[0] == 42857 * 4 && run.Captures()[1] == 42857 * 4 + 6)
        Assert(run.StepCount() >= Cast[u64](windows))
    }
}

test "anchored trial matches preserve offsets, priority and interrupts" (sys: &System) {
    a := sys.arena
    p := try CompileParsed(a, &try ParseText(a, "^(a|ab)b$", ""), false)
    var caps: [4]u32 = [0; 4]
    var h := StopHost(b: "ab".AsBytes(), polls: 0, after: 1)
    hit := try TryPriority(&p, mut h, mut caps[..])
    Assert((hit else { false }) && caps[0] == 0 && caps[1] == 2 && caps[2] == 0 && caps[3] == 1)
    var alt := StopHost(b: "abb".AsBytes(), polls: 0, after: 1)
    retry := try TryPriority(&p, mut alt, mut caps[..])
    Assert(!retry.IsSome())
    q := try CompileParsed(a, &try ParseText(a, "^x[^!]*$", "u"), false)
    input := try Run(a, "😀é", 10000, "")
    var long := StopHost(b: input, polls: 0, after: 1)
    miss := try TryPriority(&q, mut long, mut caps[..2])
    Assert(!(miss else { true }))
    r := try CompileParsed(a, &try ParseText(a, "^[^!]+$", "u"), false)
    var stopped := false
    _ = TryPriority(&r, mut long, mut caps[..2]) else {
        stopped = true
        none
    }
    Assert(stopped && long.polls == 1)
    var all := StopHost(b: input, polls: 0, after: 100)
    matched := try TryPriority(&r, mut all, mut caps[..2])
    Assert((matched else { false }) && caps[1] == 30000 && all.polls > 1)
}
