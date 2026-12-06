// Why: Compares two `Observation` records and classifies differential outcomes purely without I/O or allocation.
// What: `Diff`, `NoDiff`, `Compare`, `Same`, `Outcome`, `OutcomeName`, `IsLimit`, `IsBroken`, `IsStackOverflow`, and `Verdict`.
// How: Compares all fields (`exit`, `code`, `output`, `error_name`, `error_message`, `hash`) for `Octavian` configs and restricts `Peer` comparisons to `exit`, `output`, and `error_name`, treating limits and peer stack overflows as `Inconclusive`.

import std.simd

/// Which fields of two observations differ.
export struct Diff {
    /// How the run ended; for an `octavian` configuration, its exit code too.
    export exit: bool
    /// The printed output.
    export output: bool
    /// The uncaught exception's constructor name.
    export error_name: bool
    /// The uncaught exception's message (`octavian` configurations only).
    export error_message: bool
    /// The global-state hash (`octavian` configurations only).
    export hash: bool
}

/// No field differs.
export const NoDiff = Diff(exit: false, output: false, error_name: false, error_message: false, hash: false)

/// Any reports whether some field differs.
export Diff.Any(&self): bool {
    return self.exit || self.output || self.error_name || self.error_message || self.hash
}

/// Compare finds the fields in which `other`, a run of a configuration of
/// `kind`, differs from `base`. A `peer` is compared on how the run ended,
/// its output and its error's constructor name only; an `octavian`
/// configuration on every field. O(output); allocates nothing.
export Compare(kind: Kind, base: &Observation, other: &Observation): Diff {
    full := kind == Kind.Octavian
    return Diff(
        exit: base.exit != other.exit || (full && base.code != other.code),
        output: !simd.Equal(base.output, other.output),
        error_name: !simd.Equal(base.error_name, other.error_name),
        error_message: full && !simd.Equal(base.error_message, other.error_message),
        hash: full && !simd.Equal(base.hash, other.hash),
    )
}

/// Same reports whether two runs of one configuration gave the same
/// result on every field.
export Same(a: &Observation, b: &Observation): bool {
    return !Compare(Kind.Octavian, a, b).Any()
}

/// A program's outcome over a set of configurations.
export enum Outcome {
    /// Every configuration gave the baseline's result.
    Agree
    /// A configuration differs from the baseline, and did so again on a second run.
    Mismatch
    /// The baseline or a configuration passed the time budget or a memory
    /// limit, or, against a peer, overflowed its stack.
    Inconclusive
    /// The baseline gave no result to compare against: it crashed or could not start.
    BaselineError
    /// A configuration gave two results for one program.
    Nondeterministic
}

/// OutcomeName is the outcome's name as reports print it.
export OutcomeName(o: Outcome): str {
    return match o {
        .Agree { "agree" }
        .Mismatch { "mismatch" }
        .Inconclusive { "inconclusive" }
        .BaselineError { "baseline-error" }
        .Nondeterministic { "nondeterministic" }
    }
}

/// IsLimit reports whether a run ended at a limit the comparison cannot
/// see past: the time budget or a memory limit.
export IsLimit(o: &Observation): bool {
    return o.exit == Exit.Timeout || o.exit == Exit.Memory
}

/// IsBroken reports whether a baseline run gave no result: a crash or no start.
export IsBroken(o: &Observation): bool {
    return o.exit == Exit.Crash || o.exit == Exit.NoStart
}

// The messages a stack-depth RangeError carries in the peers' shells and
// in Octavian: V8's, JavaScriptCore's and QuickJS-ng's own text, and
// SpiderMonkey's. OCTAVIAN: matched as substrings, since the message is the
// only thing that tells a depth RangeError from any other.
const StackMessages: [2]str = ["call stack", "too much recursion"]

/// IsStackOverflow reports whether a run ended in a stack-depth RangeError.
export IsStackOverflow(o: &Observation): bool {
    if o.exit != Exit.Uncaught || !simd.Equal(o.error_name, b"RangeError") {
        return false
    }
    msg := str.From(o.error_message) else {
        return false
    }
    for m in StackMessages {
        if msg.Has(m) {
            return true
        }
    }
    return false
}

/// Verdict compares one configuration's run with the baseline's: none
/// when they agree, else the outcome the pair gives on its own and the
/// fields that differ. Against a peer, a stack-depth RangeError on either
/// side is inconclusive; internal runs share the same depth limit and must
/// agree. O(output); allocates nothing.
export Verdict(kind: Kind, base: &Observation, other: &Observation): ?(outcome: Outcome, diff: Diff) {
    d := Compare(kind, base, other)
    if !d.Any() {
        return none
    }
    if IsLimit(other) {
        return some((outcome: Outcome.Inconclusive, diff: d))
    }
    if kind == Kind.Peer && (IsStackOverflow(base) || IsStackOverflow(other)) {
        return some((outcome: Outcome.Inconclusive, diff: d))
    }
    return some((outcome: Outcome.Mismatch, diff: d))
}
