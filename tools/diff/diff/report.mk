// Why: Formats differential verdict lines and classifies failure outcomes for `oct_diff` and `oct_reduce`.
// What: `FieldsText`, `VerdictText`, and `IsFailure`.
// How: Renders `<outcome> <config or -> <fields>` before the program path so test-case reducers can compare outcomes independent of file path, and flags `Mismatch`, `BaselineError`, and `Nondeterministic` as failures.

/// FieldsText names the differing fields, comma-separated, or `-` when
/// none differs. O(1); allocates the text in a.
export FieldsText(a: &Arena, d: Diff): OutOfMemory!str from a {
    var t := Text.New(a)
    names := ["exit", "output", "error-name", "error-message", "hash"]
    set := [d.exit, d.output, d.error_name, d.error_message, d.hash]
    for i, on in set {
        if on {
            if t.Len() > 0 {
                try t.PushChar(',')
            }
            try t.Push(names[i])
        }
    }
    if t.Len() == 0 {
        try t.PushChar('-')
    }
    return t.Done()
}

/// VerdictText is a program's verdict as oct_diff prints it before the
/// path: `<outcome> <configuration or -> <fields>`. O(1); allocates in a.
export VerdictText(a: &Arena, outcome: Outcome, config: str, d: Diff): OutOfMemory!str from a {
    name := if config.Len() > 0 { config } else { "-" }
    return try a.Fmt("{o} {c} {f}", (o: OutcomeName(outcome), c: name, f: try FieldsText(a, d)))
}

/// IsFailure reports whether an outcome fails a run: a mismatch, a
/// baseline error or nondeterminism. An inconclusive program is reported
/// and does not fail the run.
export IsFailure(o: Outcome): bool {
    return o == Outcome.Mismatch || o == Outcome.BaselineError || o == Outcome.Nondeterministic
}
