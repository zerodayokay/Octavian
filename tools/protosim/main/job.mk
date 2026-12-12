// Why: Parses `tools/models/models.txt`, checks due protocol coverage, and interprets TLC / GenMC checker outputs.
// What: `Checker`, `ModelRow`, `Due`, `DueProtocols`, `BadRow`, `Outcome`, `ParseMilestone`, `ParseModels`, `Missing`, `TlcOutcome`, `GenmcOutcome`, `JobStatus`, and `VersionField`.
// How: Maintains the due-protocol table independently of `models.txt` so missing model rows fail verification.

/// External model checker used to verify a protocol model.
export enum Checker {
    /// TLA+ with TLC, for the handshake protocols.
    Tlc
    /// GenMC under RC11, for the atomic sequences.
    Genmc
}

/// One row of models.txt.
export struct ModelRow {
    /// The protocol, as the due table names it.
    export protocol: str
    /// The checker that runs it.
    export checker: Checker
    /// Its file, under tools/models/.
    export file: str
    /// Milestone number by which the model is due (e.g. `3` for `L3`).
    export due: u32
}

/// A required protocol name and the milestone number its model is due by.
export struct Due {
    /// The protocol, as models.txt names it.
    export protocol: str
    /// Milestone number (e.g. `3` for `L3`).
    export milestone: u32
}

/// Required protocols tracked independently of `models.txt` so missing rows fail verification
/// (covering collector phase/drain, public GC, weak-clearing, and agent synchronization protocols).
export const DueProtocols: [12]Due = [
    Due(protocol: "OS2 phases", milestone: 3),
    Due(protocol: "NU5 claim", milestone: 3),
    Due(protocol: "BR1 BR3 buffers", milestone: 3),
    Due(protocol: "O5 hash CAS", milestone: 3),
    Due(protocol: "T13 S17 order", milestone: 3),
    Due(protocol: "PC1 to PC4", milestone: 6),
    Due(protocol: "WK7 public weak", milestone: 6),
    Due(protocol: "A14 A14b mutex", milestone: 6),
    Due(protocol: "A24 users", milestone: 6),
    Due(protocol: "A25 claims", milestone: 6),
    Due(protocol: "A39 waiter", milestone: 6),
    Due(protocol: "CT11.7 poke", milestone: 6),
]

/// A malformed models.txt row, by its 1-based line.
export error BadRow(line: int)

/// How one model's run ended.
export enum Outcome {
    /// The checker found no error.
    Pass
    /// The checker found a violation.
    Fail
    /// The checker did not run or its output says neither: the job fails as for a violation.
    Error
}

/// The outcome's word in the report.
export Outcome.Word(&self): str {
    return match *self {
        .Pass { "pass" }
        .Fail { "fail" }
        .Error { "error" }
    }
}

/// Parses a milestone token `L<n>`.
export ParseMilestone(s: str): ?u32 {
    if !s.StartsWith("L") || s.Len() < 2 {
        return none
    }
    n := s[1..s.Len()].ParseInt() else {
        return none
    }
    if n < 0 || n > 99 {
        return none
    }
    return some(Trunc[u32](Cast[u64](n)))
}

/// Parses models.txt: `<protocol> | <checker> | <file> | L<n>` rows, `#` comments and blank lines.
export ParseModels(a: &Arena, text: str into a): BadRow|OutOfMemory!List[ModelRow] from a {
    var rows := List[ModelRow].New(a)
    var line_no := 0
    for raw in text.Lines() {
        line_no += 1
        line := raw.Trim()
        if line.Len() == 0 || line.StartsWith("#") {
            continue
        }
        var cols: [4]str = ["", "", "", ""]
        var k := 0
        for col in line.Split("|") {
            if k == 4 {
                fail BadRow(line: line_no)
            }
            cols[k] = col.Trim()
            k += 1
        }
        if k != 4 || cols[0].Len() == 0 || cols[2].Len() == 0 {
            fail BadRow(line: line_no)
        }
        checker := if cols[1] == "tlc" {
            Checker.Tlc
        } else if cols[1] == "genmc" {
            Checker.Genmc
        } else {
            fail BadRow(line: line_no)
        }
        due := ParseMilestone(cols[3]) else {
            fail BadRow(line: line_no)
        }
        try rows.Push(ModelRow(protocol: cols[0], checker: checker, file: cols[2], due: due))
    }
    return rows
}

/// Returns the indexes in `due` of protocols due by `milestone` that lack a row in `rows`.
export Missing(a: &Arena, rows: []ModelRow, due: []Due, milestone: u32): OutOfMemory!List[int] from a {
    var out := List[int].New(a)
    for at in 0..due.Len() {
        d := due[at]
        if d.milestone > milestone {
            continue
        }
        var found := false
        for r in rows {
            if r.protocol == d.protocol {
                found = true
                break
            }
        }
        if !found {
            try out.Push(at)
        }
    }
    return out
}

/// TLC's outcome from its exit code and output: 0 with "No error has been found" passes; 10 to 13 (assumption,
/// deadlock, safety and liveness violations) fail; anything else did not check.
export TlcOutcome(code: int, out: str): Outcome {
    if code == 0 && out.Has("No error has been found") {
        return Outcome.Pass
    }
    if code >= 10 && code <= 13 {
        return Outcome.Fail
    }
    return Outcome.Error
}

/// GenMC prints a success summary after completing verification. A failed assertion
/// or other reported violation fails the model. Compiler and setup errors stay distinct.
export GenmcOutcome(code: int, out: str): Outcome {
    if out.Has("Error: Safety violation!") || out.Has("Assertion violation:") || (code == 42 && out.Has("Error: ")) {
        return Outcome.Fail
    }
    if code == 0 && out.Has("No errors were detected.") && out.Has("Number of complete executions explored:") {
        return Outcome.Pass
    }
    return Outcome.Error
}

/// The job's exit status: 0 when every model passed and none is missing, else 1.
export JobStatus(outcomes: []Outcome, missing: int): int {
    if missing > 0 {
        return 1
    }
    for o in outcomes {
        if o != Outcome.Pass {
            return 1
        }
    }
    return 0
}

/// A `key: value` field of a tools/*.version file, or none.
export VersionField(text: str, key: str): ?str from text {
    for raw in text.Lines() {
        line := raw.Trim()
        if line.StartsWith("#") {
            continue
        }
        kv := line.SplitOnce(":") else {
            continue
        }
        if kv.before.Trim() == key {
            return some(kv.after.Trim())
        }
    }
    return none
}
