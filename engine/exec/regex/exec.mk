// Why: Provides the unified `Runner` execution loop driving both regex engines with step limits and GC-safe interrupt polling.
// What: `Host`, `Interrupted`, `StepLimit`, `ExecError`, `StepLimitMessage`, `Runner`, and `Runner.{New,Exec,Captures,StepCount}`.
// How: Polls the static generic `Host` every 4,096 steps, enforces `regex_step_limit`, and re-reads subject bytes from `Host.Subject()` after each poll in case GC moved the string.

import oct_object.string

/// What a match's caller gives the loop.
export interface Host {
    /// The subject's bytes as they are now: read again after every poll, which a moving collection may have moved.
    Subject(&self): []u8
    /// Polls the interrupt word; an error ends the match.
    Poll(mut self): Interrupted!void
}

/// The host's poll ended the match (a pending interrupt or termination).
export error Interrupted

/// The match took more steps than the host's `regex_step_limit` allows: the caller throws a RangeError
/// with `StepLimitMessage`.
export error StepLimit(limit: u64)

/// What a match can fail with.
export type ExecError = OutOfMemory | Interrupted | StepLimit

/// The RangeError's message for an exceeded `regex_step_limit`: it names the limit.
export StepLimitMessage(a: &Arena, limit: u64): OutOfMemory!str from a {
    return try a.Fmt("regex_step_limit exceeded: the match took more than {limit} steps", (limit))
}

/// One program's engine state, kept across its matches: the automaton's or the backtracker's, as the program says.
export view struct Runner {
    bt: bool
    pike: Matcher
    back: Backtracker
}

/// The engine state for program `p`, in `a`.
export Runner.New(a: &Arena, p: &Program): OutOfMemory!Runner from a {
    return Runner(bt: p.engine == Engine.Backtrack, pike: try Matcher.New(a, p), back: try Backtracker.New(a, p))
}

/// Searches the host's subject from UTF-16 index `unit` at position `from` (with `sticky`, only there): true on a
/// match, whose captures `Captures` gives. `limit` is the host's `regex_step_limit`, 0 when off (the default).
export Runner.Exec[H: Host](mut self, p: &Program, h: mut H, from: string.Pos, unit: u64, sticky: bool, limit: u64): ExecError!bool {
    if self.bt {
        self.back.Begin(p, h.Subject(), from, unit, sticky)
    } else {
        self.pike.Begin(p, h.Subject(), from, unit, sticky)
    }
    for {
        s := if self.bt { try self.back.Run(p, h.Subject()) } else { self.pike.Run(p, h.Subject()) }
        // A match that exceeds the limit throws, whether it ended or polled past it.
        if limit != 0 && self.StepCount() > limit {
            fail StepLimit(limit: limit)
        }
        if s == Status.Match {
            return true
        }
        if s == Status.NoMatch {
            return false
        }
        try h.Poll()
    }
}

/// The capture slots of the last match: UTF-16 indices, `NoPos` for a group that did not take part.
export Runner.Captures(&self): []u32 from self {
    return if self.bt { self.back.Captures() } else { self.pike.Captures() }
}

/// Steps the last match took.
export Runner.StepCount(&self): u64 {
    return if self.bt { self.back.StepCount() } else { self.pike.StepCount() }
}
