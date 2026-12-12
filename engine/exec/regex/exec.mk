// Why: Provides the unified `Runner` execution loop driving both regex engines with step limits and GC-safe interrupt polling.
// What: `Host`, `Interrupted`, `StepLimit`, `ExecError`, `StepLimitMessage`, `Runner`, and `Runner.{New,Exec,Captures,StepCount}`.
// How: Polls the static generic `Host` every 4,096 steps, enforces `regex_step_limit`, and re-reads subject bytes from `Host.Subject()` after each poll in case GC moved the string.

// The one caller loop of both engines. An engine returns `Status.Poll` at the first over-budget step or every 4,096
// steps with its state as offsets only; this loop then applies the host's `regex_step_limit` and has its caller poll
// the interrupt word, and resumes the engine over the subject's bytes read again. `oct_exec.regex` sits below
// `oct_exec.runtime`, so the caller supplies the poll and the bytes as a `Host`, bound
// statically: no indirect call per poll.

import oct_object.string

/// What a match's caller gives the loop.
export interface Host {
    /// The subject's bytes as they are now: read again after every poll, which a moving collection may have moved.
    Subject(&self): []u8
    /// Polls the interrupt word (BI3); an error ends the match.
    Poll(mut self): Interrupted!void
}

/// The host's poll ended the match (a pending interrupt or termination).
export error Interrupted

/// The match took more steps than the host's `regex_step_limit` allows (13 9.5): the caller throws a RangeError
/// with `StepLimitMessage`.
export error StepLimit(limit: u64)

/// What a match can fail with.
export type ExecError = OutOfMemory | Interrupted | StepLimit

/// The RangeError's message for an exceeded `regex_step_limit`: it names the limit (13 9.5, 07 1.2).
export StepLimitMessage(a: &Arena, limit: u64): OutOfMemory!str from a {
    return try a.Fmt("regex_step_limit exceeded: the match took more than {limit} steps", (limit))
}

/// One program's engine state, kept across its matches: the automaton's or the backtracker's, as the program says.
export view struct Runner {
    bt: bool
    pike: Matcher
    back: Backtracker
}

/// The engine state for program `p`, in `a`, allocating only the engine `p.engine` selects.
export Runner.New(a: &Arena, p: &Program): OutOfMemory!Runner from a {
    if p.engine == Engine.Backtrack {
        return Runner(bt: true, pike: try Matcher.Empty(a), back: try Backtracker.New(a, p))
    }
    return Runner(bt: false, pike: try Matcher.New(a, p), back: try Backtracker.Empty(a))
}

// Stop at the first over-budget step or at the next interrupt poll. A match ending
// exactly at the limit is valid. Zero and the maximum u64 cannot trigger a budget stop.
NextStop(steps: u64, limit: u64): u64 {
    poll := steps +% PollSteps
    return if limit != 0 && limit < poll { limit +% 1 } else { poll }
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
        stop := NextStop(self.StepCount(), limit)
        s := if self.bt { try self.back.RunUntil(p, h.Subject(), stop) } else { self.pike.RunUntil(p, h.Subject(), stop) }
        // 13 9.5: a match that exceeds the limit throws, whether it ended or polled past it.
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

/// Steps the last match took (13 9.5).
export Runner.StepCount(&self): u64 {
    return if self.bt { self.back.StepCount() } else { self.pike.StepCount() }
}
