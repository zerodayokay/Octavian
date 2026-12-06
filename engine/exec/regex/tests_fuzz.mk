// Why: Implements the `regex` fuzz target and differential automaton-vs-backtracker equivalence tests.
// What: `test "regex"` and one equivalence `test` checking that the automaton and backtracker agree from every start position.
// How: Runs fuzzed patterns, flags, and subjects inside a bounded 256 KiB fixed heap with a poll cap, checking panic-freedom, step-budget compliance, and two-engine agreement.

import oct_front.prism.regexp
import oct_object.string
import std.mem
import std.testing

/// The fixed heap one fuzz input runs in; an input that needs more ends early, which is not a finding.
const FuzzHeapBytes: int = 262_144

/// Polls one engine may take on one input before the search counts as runaway and its answer as unknown.
const FuzzPolls: u64 = 32

/// A host that answers polls until `max`, then interrupts.
view struct CapHost {
    b: []u8
    polls: u64
    max: u64
}

impl Host for CapHost {
    Subject(&self): []u8 {
        return self.b
    }

    Poll(mut self): Interrupted!void {
        self.polls += 1
        if self.polls >= self.max {
            fail Interrupted
        }
    }
}

/// One engine's answer: matched, and the captures (UTF-16 indices).
view struct Outcome {
    matched: bool
    caps: []u32
}

/// Searches `b` with program `p` from unit `from`; none when it ran out of polls. Asserts the budget: a poll for
/// every 4,096 steps taken.
Search(a: &Arena, p: &Program, b: []u8, from: u64, sticky: bool): OutOfMemory!?Outcome from a {
    var r := try Runner.New(a, p)
    var h := CapHost(b: b, polls: 0, max: FuzzPolls)
    pos := string.Advance(b, string.Pos(byte: 0, odd: false), from)
    matched := r.Exec(p, mut h, pos, from, sticky, 0) else e {
        match e {
            OutOfMemory {
                fail OutOfMemory
            }
            _ {
                return none
            }
        }
    }
    full := r.StepCount() / PollSteps
    // INVARIANT REGEX-POLL: one poll for every 4,096 steps (the last may end the search instead of polling).
    Assert(h.polls <= full && full <= h.polls + 1)
    caps := try a.Slice[u32](r.Captures().Len())
    caps.CopyFrom(r.Captures())
    return some(Outcome(matched: matched, caps: caps[..]))
}

/// Engine equivalence on one search: the backtracker always runs (and keeps its budget); where analysis picks the automaton, both
/// answers, when both finished, are the same. True when the two were compared.
Agree(a: &Arena, parsed: &regexp.ParsedPattern, b: []u8, from: u64): CompileError!bool {
    bt := try CompileBacktrack(a, parsed)
    x := try Search(a, &bt, b, from, parsed.flags.sticky)
    auto := try Compile(a, parsed)
    if auto.engine != Engine.Automaton {
        return false
    }
    y := try Search(a, &auto, b, from, parsed.flags.sticky)
    xo := x else {
        return false
    }
    yo := y else {
        return false
    }
    // INVARIANT REGEX-EQUIV: the automaton and the backtracker agree on a pattern both take.
    Assert(xo.matched == yo.matched)
    if xo.matched {
        // INVARIANT REGEX-EQUIV: the same captures.
        Assert(xo.caps.Len() == yo.caps.Len())
        for i in 0..xo.caps.Len() {
            // INVARIANT REGEX-EQUIV: the same captures.
            Assert(xo.caps[i] == yo.caps[i])
        }
    }
    return true
}

/// The flags of a fuzz input's first byte: bits for `i`, `m`, `s`, `u`, `v` (dropped beside `u`) and `y`.
FuzzFlags(f: u8): regexp.RegexFlags {
    var flags := regexp.RegexFlags.Empty()
    flags.ignore_case = f & 1 != 0
    flags.multiline = f & 2 != 0
    flags.dot_all = f & 4 != 0
    flags.unicode = f & 8 != 0
    flags.unicode_sets = f & 16 != 0 && f & 8 == 0
    flags.sticky = f & 32 != 0
    return flags
}

/// The fuzz target's body over arena `a`: the input is a flags byte, the pattern's bytes, a 0 byte, the subject's
/// bytes (the start unit from the flags byte's top bits). A pattern Prism refuses, or a subject that is not canonical
/// WTF-8, ends the input after compiling.
FuzzBody(a: &Arena, data: []u8): CompileError!void {
    flags := FuzzFlags(data[0])
    var cut := 1
    for cut < data.Len() && data[cut] != 0 {
        cut += 1
    }
    parsed := regexp.ParseBytesWithFlags(a, data[1..cut], flags) else e {
        match e {
            OutOfMemory {
                fail OutOfMemory
            }
            _ {
                return
            }
        }
    }
    _ = try CompileBacktrack(a, &parsed)
    _ = try Compile(a, &parsed)
    subject := if cut < data.Len() { data[cut + 1..] } else { data[0..0] }
    if !string.Valid(subject) {
        return
    }
    units := Cast[u64](string.Summarize(subject).units)
    from := Cast[u64](data[0] >> 6)
    _ = try Agree(a, &parsed, subject, if from <= units { from } else { 0 })
}

/// The `regex` fuzz target: one input on a fixed heap; running out of it is not a finding.
FuzzRegex(data: []u8) {
    if data.Len() == 0 {
        return
    }
    var scratch: [FuzzHeapBytes]u8 = [0; FuzzHeapBytes]
    fh := mem.FixedHeap.New(mut scratch[0..FuzzHeapBytes])
    var a := Arena.NewIn(fh.Alloc()) else {
        return
    }
    defer a.Free()
    FuzzBody(&a, data) else {}
}

test "regex" {
    testing.Fuzz(FuzzRegex)
}

/// Patterns both engines take, with the flags of each, for engine equivalence over many subjects and start positions.
const AgreePatterns: [26]str = [
    "a|ab", "(a|ab)(c|bcd)(d*)", "((a)|(ab))((c)|(bc))", "(a*)*b", "(a*)+b", "(?:a|())*?b", "(a|)*b",
    "(z)((a+)?(b+)?(c))*", "x(a{0,2})y", "a{2,3}?", "(?:ab){2,}", "[^a-c]+", "\\bfoo\\b|\\Bo+", "^a|b$",
    "(\\d+)-(\\d+)?", ".+?x", "(?i:AB)c", "[\\w-]+", "(a+)+b", "(?:(a)|b)*", "a.c", "(?:(x)|y){2}", "\\s*\\S+",
    "(\u{e9}|e)+", "[\u{e0}-\u{ff}\u{1F600}]+|.", "(?:a?){3}a{3}",
]

const AgreeFlags: [4]str = ["", "i", "u", "imsu"]

const AgreeSubjects: [8]str = [
    "", "ab", "abcd", "zaacbbbcac", "xaay foo foo bo", "12-34-x ab", "AbC aB\u{e9}e\u{1F600}x", "aaaaaaab",
]

test "BI10: the automaton and the backtracker agree on every pattern both take, from every start (13 9)" (sys: &System) {
    a := sys.arena
    var compared := 0
    var total := 0
    for pattern in AgreePatterns {
        for flags in AgreeFlags {
            var f := try a.Sub()
            defer f.Free()
            parsed := try ParseText(&f, pattern, flags)
            for s in AgreeSubjects {
                b := s.AsBytes()
                units := Cast[u64](string.Summarize(b).units)
                for from in 0..units + 1 {
                    total += 1
                    if try Agree(&f, &parsed, b, from) {
                        compared += 1
                    }
                }
            }
        }
    }
    // Every pattern is the automaton's under each flags string, so every search was compared.
    Assert(total > 5000 && compared == total)
}
