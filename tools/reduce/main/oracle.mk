// Why: Defines the `Oracle` interface and subprocess `CommandOracle` used by `oct_reduce` to judge candidate programs.
// What: `OracleFailed`, `OracleError`, `Oracle`, and `CommandOracle`.
// How: Writes each candidate to a fixed path, executes the oracle command with a timeout and output cap, and returns `<exit>\n<stdout>` as the verdict.

import std.fs
import std.proc
import std.simd
import std.time

/// The oracle could not judge a candidate: it could not write the
/// candidate or start the command. Reduction stops; it never guesses.
export error OracleFailed

/// The errors of an oracle.
export type OracleError = OracleFailed | OutOfMemory

/// Something that judges a candidate program: equal verdicts mean the
/// same failure.
interface Oracle {
    /// The verdict on program, in a; bytes, since a command's output need
    /// not be UTF-8.
    Verdict(mut self, a: &Arena, io: Io, program: []u8): OracleError![]u8 from a
}

/// An oracle that runs a command on the candidate written to `path`.
plain view struct CommandOracle {
    /// The command and its arguments; the candidate's path is appended.
    argv: []str
    /// Where each candidate is written.
    path: str
    /// How long one verdict may take.
    budget: time.Duration
}

// The most output a verdict keeps: oct_diff writes two lines per program.
const VerdictLimit = 1 << 20

// What CommandOracle says when the command gave no verdict: it passed
// the budget, or wrote more than VerdictLimit.
const TimedOut = "timeout"
const TooLarge = "too-large"

/// NoVerdict reports whether v says the command gave no verdict at all.
NoVerdict(v: []u8): bool {
    return simd.Equal(v, TimedOut.AsBytes()) || simd.Equal(v, TooLarge.AsBytes())
}

impl Oracle for CommandOracle {
    // Verdict writes the candidate, runs the command and returns
    // `exit <code>`, then its standard output without `\r`; or TimedOut
    // or TooLarge.
    Verdict(mut self, a: &Arena, io: Io, program: []u8): OracleError![]u8 from a {
        fs.WriteAll(io, self.path, program) else {
            fail OracleFailed
        }
        var argv := List[str].New(a)
        for s in self.argv {
            try argv.Push(try a.Dup(s))
        }
        try argv.Push(try a.Dup(self.path))
        scope s := io.Scope() {
            s.CancelAfter(self.budget)
            out := proc.Run(a, io, argv.Items(), b"", VerdictLimit) else e {
                if s.Expired() {
                    return TimedOut.AsBytes()
                }
                match e {
                    proc.TooLarge { return TooLarge.AsBytes() }
                    _ { fail OracleFailed }
                }
            }
            var v := List[u8].New(a)
            for b in (try a.Fmt("exit {c}\n", (c: out.code))).AsBytes() {
                try v.Push(b)
            }
            for b in out.stdout {
                if b != 0xD {
                    try v.Push(b)
                }
            }
            return v.Done()[..]
        }
    }
}
