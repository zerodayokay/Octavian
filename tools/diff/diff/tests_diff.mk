// Why: Verifies differential configuration table parsing, run observation, field-level comparison, and outcome classification.
// What: `Obs` helper and five `test` blocks covering `ParseTable`, `Observe`, `Compare`, `Verdict`, and `Repeat`.
// How: Feeds synthetic `Ended` statuses, CRLF/binary streams, stack-overflow messages, and limit outcomes into the pure diff functions.

Obs(exit: Exit, code: int, output: str, name: str, message: str, hash: str): Observation from output, name, message, hash {
    return Observation(exit: exit, code: code, output: output.AsBytes(), error_name: name.AsBytes(), error_message: message.AsBytes(), hash: hash.AsBytes())
}

test "the configuration table: rows, comments, kinds, epilogues and refusals" (sys: &System) {
    a := sys.arena
    rows := ParseTable(a, "# comment\n\nray-fallback | octavian | hash | ./octavian_check.exe --tiers=ray --fallback-only\nqjs | peer | - | {peer:qjs}  --script\n").Must()
    Assert(rows.Len() == 2)
    Assert(rows[0].name == "ray-fallback" && rows[0].kind == Kind.Octavian && rows[0].hash)
    Assert(rows[0].argv.Len() == 3 && rows[0].argv[2] == "--fallback-only")
    Assert(rows[1].kind == Kind.Peer && !rows[1].hash && rows[1].argv.Len() == 2)
    Assert(Find(rows.Items(), "qjs").IsSome() && Find(rows.Items(), "ray").IsNone())
    bad := [
        "x | octavian | hash\n",
        "x | jit | - | a\n",
        "x | octavian | yes | a\n",
        "x | octavian | - |   \n",
        " | octavian | - | a\n",
        "x | octavian | - | a\nx | peer | - | b\n",
    ]
    for t in bad {
        match ParseTable(a, t) {
            ok(_) { Assert(false) }
            err(e) {
                match e {
                    BadTable {}
                    _ { Assert(false) }
                }
            }
        }
    }
    match ParseTable(a, "x | octavian | - | a\n\n# c\ny | octavian | | b\n") {
        ok(_) { Assert(false) }
        err(e) {
            match e {
                BadTable(line) { Assert(line == 4) }
                _ { Assert(false) }
            }
        }
    }
}

test "observing a run: exit statuses by kind, CRLF, the hash line, the error line" (sys: &System) {
    a := sys.arena
    out := "a\r\nb\r\n\u{1}global-hash 0badf00d\r\n".AsBytes()
    o := Observe(a, Kind.Octavian, Ended.Code(code: 0), out, b"").Must()
    Assert(o.exit == Exit.Normal && str.From(o.output).Must() == "a\nb\n" && str.From(o.hash).Must() == "0badf00d")

    // A `\r` that ends no line is output.
    lone := Observe(a, Kind.Octavian, Ended.Code(code: 0), "a\rb\r\n".AsBytes(), b"").Must()
    Assert(str.From(lone.output).Must() == "a\rb\n")

    // Only the last line is the epilogue's.
    mid := Observe(a, Kind.Octavian, Ended.Code(code: 0), "\u{1}global-hash 1\nz\n".AsBytes(), b"").Must()
    Assert(mid.hash.Len() == 0 && mid.output.Len() == 17)

    e := Observe(a, Kind.Octavian, Ended.Code(code: 1), b"x\n", b"TypeError: cannot read property 'x' of null\r\n    at <eval>\r\n").Must()
    Assert(e.exit == Exit.Uncaught && str.From(e.error_name).Must() == "TypeError")
    Assert(str.From(e.error_message).Must() == "cannot read property 'x' of null")
    thrown := Observe(a, Kind.Peer, Ended.Code(code: 1), b"", b"[object Object]\n").Must()
    Assert(thrown.error_name.Len() == 0 && str.From(thrown.error_message).Must() == "[object Object]")
    colon := Observe(a, Kind.Peer, Ended.Code(code: 1), b"", b"a b: c\n").Must()
    Assert(colon.error_name.Len() == 0)

    // Octavian exit codes (3=syntax, 4=timeout, 5=memory, 101=panic, etc.); a peer knows 0 and 1 only.
    Assert(Observe(a, Kind.Octavian, Ended.Code(code: 3), b"", b"SyntaxError: x\n").Must().exit == Exit.Uncaught)
    Assert(Observe(a, Kind.Octavian, Ended.Code(code: 4), b"", b"").Must().exit == Exit.Timeout)
    Assert(Observe(a, Kind.Octavian, Ended.Code(code: 5), b"", b"").Must().exit == Exit.Memory)
    Assert(Observe(a, Kind.Octavian, Ended.Code(code: 101), b"", b"panic\n").Must().exit == Exit.Crash)
    Assert(Observe(a, Kind.Octavian, Ended.Code(code: 70), b"", b"").Must().exit == Exit.Crash)
    Assert(Observe(a, Kind.Octavian, Ended.Code(code: 2), b"", b"").Must().exit == Exit.Crash)
    Assert(Observe(a, Kind.Peer, Ended.Code(code: 3), b"", b"").Must().exit == Exit.Crash)
    Assert(Observe(a, Kind.Peer, Ended.Killed, b"", b"").Must().exit == Exit.Timeout)
    no := Observe(a, Kind.Peer, Ended.Failed(why: "cannot start x"), b"", b"").Must()
    Assert(no.exit == Exit.NoStart && str.From(no.error_message).Must() == "cannot start x")

    // Output that is not UTF-8 is kept as bytes.
    raw: [2]u8 = [0xFF, 0xA]
    bin := Observe(a, Kind.Octavian, Ended.Code(code: 0), raw[..], b"").Must()
    Assert(bin.output.Len() == 2 && bin.output[0] == 0xFF)
}

test "comparing runs: every field for octavian, constructor names only for peers" {
    base := Obs(Exit.Uncaught, 1, "1\n", "TypeError", "x is undefined", "00000001")
    Assert(!Compare(Kind.Octavian, &base, &base).Any())
    other_msg := Obs(Exit.Uncaught, 1, "1\n", "TypeError", "cannot read x", "00000002")
    d := Compare(Kind.Octavian, &base, &other_msg)
    Assert(d.error_message && d.hash && !d.output && !d.error_name && !d.exit)
    Assert(!Compare(Kind.Peer, &base, &other_msg).Any())
    other_name := Obs(Exit.Uncaught, 1, "1\n", "RangeError", "x is undefined", "00000001")
    Assert(Compare(Kind.Peer, &base, &other_name).error_name)
    crash_a := Obs(Exit.Crash, 101, "", "", "", "")
    crash_b := Obs(Exit.Crash, 70, "", "", "", "")
    Assert(Compare(Kind.Octavian, &crash_a, &crash_b).exit && !Compare(Kind.Peer, &crash_a, &crash_b).exit)
    Assert(Same(&base, &base) && !Same(&base, &other_msg))
}

test "verdicts: mismatch, inconclusive at a limit, stack depth against a peer only" {
    ok := Obs(Exit.Normal, 0, "1\n", "", "", "")
    Assert(Verdict(Kind.Octavian, &ok, &ok).IsNone())
    wrong := Obs(Exit.Normal, 0, "2\n", "", "", "")
    Assert(Verdict(Kind.Octavian, &ok, &wrong).Must().outcome == Outcome.Mismatch)
    slow := Obs(Exit.Timeout, -1, "", "", "", "")
    Assert(Verdict(Kind.Octavian, &ok, &slow).Must().outcome == Outcome.Inconclusive)
    full := Obs(Exit.Memory, 5, "", "", "", "")
    Assert(Verdict(Kind.Octavian, &ok, &full).Must().outcome == Outcome.Inconclusive)
    deep := Obs(Exit.Uncaught, 1, "", "RangeError", "Maximum call stack size exceeded", "")
    Assert(IsStackOverflow(&deep))
    Assert(Verdict(Kind.Peer, &ok, &deep).Must().outcome == Outcome.Inconclusive)
    Assert(Verdict(Kind.Peer, &deep, &ok).Must().outcome == Outcome.Inconclusive)
    // Internal runs share the depth limit and must agree.
    Assert(Verdict(Kind.Octavian, &ok, &deep).Must().outcome == Outcome.Mismatch)
    other_range := Obs(Exit.Uncaught, 1, "", "RangeError", "invalid array length", "")
    Assert(!IsStackOverflow(&other_range))
    Assert(Verdict(Kind.Peer, &ok, &other_range).Must().outcome == Outcome.Mismatch)
    Assert(IsBroken(&Obs(Exit.Crash, 101, "", "", "", "")) && IsBroken(&Obs(Exit.NoStart, -1, "", "", "", "")))
    Assert(!IsBroken(&deep) && IsLimit(&slow) && !IsLimit(&deep))
    Assert(OutcomeName(Outcome.BaselineError) == "baseline-error")
}

test "a second run: one result agrees, a limit is inconclusive, another result is nondeterminism" {
    ok := Obs(Exit.Normal, 0, "1\n", "", "", "00000001")
    Assert(Repeat("c", ok, ok).IsNone())
    // A run at the time budget or a memory limit gives no result,
    // so it never files an engine bug.
    slow := Obs(Exit.Timeout, -1, "", "", "", "")
    Assert(Repeat("c", ok, slow).Must().outcome == Outcome.Inconclusive)
    full := Obs(Exit.Memory, 5, "", "", "", "")
    Assert(Repeat("c", ok, full).Must().outcome == Outcome.Inconclusive)
    other := Obs(Exit.Normal, 0, "1\n", "", "", "00000002")
    r := Repeat("c", ok, other).Must()
    Assert(r.outcome == Outcome.Nondeterministic && r.config == "c" && r.diff.hash && !r.diff.output)
}
