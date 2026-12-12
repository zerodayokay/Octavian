// Why: Implements the linear-time Pike VM automaton with sparse thread priority sets and capture-slot undo trails.
// What: `Status`, `PollSteps`, `NoPos`, `Matcher`, and `Matcher.{New,Begin,Run,Captures,StepCount}`.
// How: Follows epsilon closures depth-first with an explicit frame stack to preserve ECMAScript backtracking priority, keeps offset-only state, and returns `Status.Poll` every 4,096 steps.

// The automaton: a Pike VM with thread priorities (13 9.2; Cox 2009 and Go's regexp exec.go, as std.regex's
// pike.mk, over Octavian's own program). Threads sit in sparse sets (Briggs and Torczon 1993) in priority order; a
// thread's epsilon closure is followed depth first with an explicit stack that restores capture slots on the way
// back (Rust regex's PikeVM), so the first thread to reach a pc at a position is the one the backtracking order
// prefers, and a match cuts every thread of lower priority: captures and greedy or lazy choices come out as 22.2.2
// gives them. A search starts one thread per position, after the older ones, until a match is found.

// Time is linear in the input times the program (BI11): one step per input unit per live thread (13 9.5), and one
// per position so that a stretch with no live thread polls too; every 4,096 steps a return with `Status.Poll`. The matcher keeps offsets only, never the subject's address, so a
// collection during the caller's poll may move the string: `Run` takes its bytes again.

import oct_object.string

/// What a run returned.
export enum Status {
    /// A match: `Matcher.Captures`.
    Match
    /// No match from the start position.
    NoMatch
    /// 4,096 steps since the last return: poll the interrupt word (BI3), then call `Run` again.
    Poll
}

/// Steps between two polls (13 9.5).
export const PollSteps: u64 = 4096

/// An unset capture slot (ECMA-262's undefined capture).
export const NoPos: u32 = 0xFFFF_FFFF

/// `Frame.pc` of a frame that restores a slot.
const Restore: u32 = 0xFFFF_FFFF

/// One frame of the closure's stack: explore `pc`, or (`pc == Restore`) put `v` back in slot `slot`.
struct Frame {
    pc: u32
    slot: u32
    v: u32
}

/// A thread list: pcs in priority order in `dense[0 .. n]`, `sparse` mapping a pc to its index, and the capture
/// slots of each thread at `slots[pc * nslots ..]`.
struct Threads {
    dense: mut []u32
    sparse: mut []u32
    slots: mut []u32
    n: u32
}

Threads.New(a: &Arena, insts: int, nslots: int): OutOfMemory!Threads from a {
    return Threads(dense: try a.Slice[u32](insts), sparse: try a.Slice[u32](insts), slots: try a.Slice[u32](insts * nslots), n: 0)
}

Threads.Has(&self, pc: u32): bool {
    i := self.sparse[Cast[int](pc)]
    return i < self.n && self.dense[Cast[int](i)] == pc
}

Threads.Insert(mut self, pc: u32) {
    self.sparse[Cast[int](pc)] = self.n
    self.dense[Cast[int](self.n)] = pc
    self.n += 1
}

/// The automaton's state for one program: the two thread lists, the closure's stack and the search's position.
export view struct Matcher {
    lists: [2]Threads
    /// Which list holds the threads at `at`; the other receives those at `after`.
    cur: int
    /// The closure's stack, sized by the program (`StackBound`), so a closure never allocates.
    stack: mut []Frame
    sp: int
    /// The slots of the thread being extended.
    scratch: mut []u32
    /// The slots of the best match so far.
    best: mut []u32
    nslots: int
    unicode: bool
    sticky: bool
    /// The unit before `at` (`NoUnit` at the start), the unit at `at`, and the one after it.
    prev: u32
    unit: u32
    at: Cursor
    after: Cursor
    next_unit: u32
    next_after: Cursor
    start: u64
    /// Index of the next thread to step at this position; `stepping` once the position's start thread is added.
    idx: u32
    stepping: bool
    matched: bool
    finished: bool
    steps: u64
    /// A prefilter scan in progress (`Phase*`), and its state.
    phase: u8
    scan: ScanState
    /// The position is where the prefix scan stopped: seed it without scanning again.
    at_prefix: bool
}

/// `Matcher.phase` and `Backtracker.phase`: no scan, the required byte's, the prefix's.
const PhaseNone: u8 = 0
const PhaseRequired: u8 = 1
const PhasePrefix: u8 = 2

/// An empty zero-allocation matcher placeholder used when `Runner` selects the backtracker.
Matcher.Empty(a: &Arena): OutOfMemory!Matcher from a {
    t0 := Threads(dense: try a.Slice[u32](0), sparse: try a.Slice[u32](0), slots: try a.Slice[u32](0), n: 0)
    t1 := Threads(dense: try a.Slice[u32](0), sparse: try a.Slice[u32](0), slots: try a.Slice[u32](0), n: 0)
    return Matcher(
        lists: [t0, t1],
        cur: 0,
        stack: try a.Slice[Frame](0),
        sp: 0,
        scratch: try a.Slice[u32](0),
        best: try a.Slice[u32](0),
        nslots: 0,
        unicode: false,
        sticky: false,
        prev: NoUnit,
        unit: NoUnit,
        at: Cursor(byte: 0, unit: 0, odd: false),
        after: Cursor(byte: 0, unit: 0, odd: false),
        next_unit: NoUnit,
        next_after: Cursor(byte: 0, unit: 0, odd: false),
        start: 0,
        idx: 0,
        stepping: false,
        matched: false,
        finished: true,
        steps: 0,
        phase: PhaseNone,
        scan: ScanState(at: 0, units: 0),
        at_prefix: false,
    )
}

/// A matcher for automaton program `p`, its lists sized by `p`, in `a`.
export Matcher.New(a: &Arena, p: &Program): OutOfMemory!Matcher from a {
    m := p.insts.Len()
    ns := Cast[int](p.slots)
    return Matcher(
        lists: [try Threads.New(a, m, ns), try Threads.New(a, m, ns)],
        cur: 0,
        stack: try a.Slice[Frame](StackBound(p)),
        sp: 0,
        scratch: try a.Slice[u32](ns),
        best: try a.Slice[u32](ns),
        nslots: ns,
        unicode: p.flags.IsUnicode(),
        sticky: false,
        prev: NoUnit,
        unit: NoUnit,
        at: Cursor(byte: 0, unit: 0, odd: false),
        after: Cursor(byte: 0, unit: 0, odd: false),
        next_unit: NoUnit,
        next_after: Cursor(byte: 0, unit: 0, odd: false),
        start: 0,
        idx: 0,
        stepping: false,
        matched: false,
        finished: true,
        steps: 0,
        phase: PhaseNone,
        scan: ScanState(at: 0, units: 0),
        at_prefix: false,
    )
}

/// Starts a search of subject `b` from UTF-16 index `unit` at position `from` (its byte and odd bit, as
/// `string.StrHeap` locates it); with `sticky` (the `y` flag) a match must start there.
export Matcher.Begin(mut self, p: &Program, b: []u8, from: string.Pos, unit: u64, sticky: bool) {
    self.lists[0].n = 0
    self.lists[1].n = 0
    self.cur = 0
    self.sticky = sticky
    c := StartCursor(from, unit, self.unicode)
    self.start = c.unit
    self.idx = 0
    self.stepping = false
    self.matched = false
    self.finished = false
    self.steps = 0
    self.at_prefix = false
    self.MoveTo(b, c)
    // A required byte absent from the rest of the subject decides the search: it is searched for first.
    self.phase = if p.analysis.required.IsSome() { PhaseRequired } else { PhaseNone }
    self.scan = ScanState(at: Cast[int](from.byte), units: 0)
    if p.analysis.anchored_start && c.unit > 0 {
        self.finished = true
    }
}

/// Steps the search on until it ends or polls. `b` is the subject's bytes, read again after every poll.
export Matcher.Run(mut self, p: &Program, b: []u8): Status {
    return self.RunUntil(p, b, self.steps +% PollSteps)
}

// The stop value is computed once per batch, including on resume after a moving collection.
Matcher.RunUntil(mut self, p: &Program, b: []u8, stop: u64): Status {
    for !self.finished {
        if self.phase != PhaseNone {
            if self.ScanStep(p, b, stop) {
                return Status.Poll
            }
            continue
        }
        if !self.stepping && !self.Seed(p, b) {
            break
        }
        if self.phase != PhaseNone {
            // Seed started a prefix scan.
            continue
        }
        if self.Step(p, stop) {
            return Status.Poll
        }
        if self.unit == NoUnit {
            break
        }
        // Each position also takes a step, so a search whose threads all died still polls (BI3).
        self.Advance(b)
        self.steps += 1
        if self.steps == stop {
            return Status.Poll
        }
    }
    self.finished = true
    return if self.matched { Status.Match } else { Status.NoMatch }
}

/// The capture slots of the match (`Status.Match`): UTF-16 indices, `NoPos` for a group that did not take part;
/// slots 0 and 1 are the match's start and end.
export Matcher.Captures(&self): []u32 from self {
    return self.best[..]
}

/// Steps taken since `Begin` (13 9.5).
export Matcher.StepCount(&self): u64 {
    return self.steps
}

/// Prepares the position at `at`: with no live thread, skips to the next place a match can start, then adds the
/// search's thread for this position at the lowest priority. False when the search is over.
Matcher.Seed(mut self, p: &Program, b: []u8): bool {
    seedable := !self.matched && (!self.sticky || self.at.unit == self.start) && (!p.analysis.anchored_start || self.at.unit == 0)
    if self.lists[self.cur].n == 0 {
        if !seedable {
            return false
        }
        // A sticky or anchored search starts at one place only, which skipping would leave.
        skip := p.analysis.prefix.Len() > 0 && !self.sticky && !p.analysis.anchored_start
        if skip && !self.at_prefix {
            self.scan = PrefixScan(self.at)
            self.phase = PhasePrefix
            return true
        }
    }
    if seedable {
        (mut self.scratch[..]).Fill(NoPos)
        self.Add(p, self.cur, p.start, self.at.unit, self.prev, self.unit)
    }
    self.idx = 0
    self.stepping = true
    return true
}

/// Steps the threads at this position from `idx`, in priority order; true when 4,096 steps call for a poll. The list
/// also holds the epsilon instructions its closures passed (the sparse set's membership), which are not threads and
/// take no step.
Matcher.Step(mut self, p: &Program, stop: u64): bool {
    c := self.cur
    for self.idx < self.lists[c].n {
        pc := self.lists[c].dense[Cast[int](self.idx)]
        self.idx += 1
        ins := p.insts[Cast[int](pc)]
        base := Cast[int](pc) * self.nslots
        if ins.op == OpMatch {
            // The best match so far: every thread after this one has a lower priority and is cut.
            (mut self.best[..]).CopyFrom(self.lists[c].slots[base..base + self.nslots])
            self.matched = true
            self.idx = self.lists[c].n
        } else if ins.op == OpChar || ins.op == OpSet {
            if self.Takes(p, ins) {
                (mut self.scratch[..]).CopyFrom(self.lists[c].slots[base..base + self.nslots])
                self.Add(p, 1 - c, ins.y, self.after.unit, self.unit, self.next_unit)
            }
        } else {
            continue
        }
        self.steps += 1
        if self.steps == stop {
            return true
        }
    }
    return false
}

/// True when thread `ins` (OpChar or OpSet) takes the unit at this position.
Matcher.Takes(&self, p: &Program, ins: Inst): bool {
    if self.unit == NoUnit {
        return false
    }
    if ins.op == OpChar {
        return self.unit == ins.x
    }
    return p.InSet(ins.x, self.unit)
}

/// Moves to the next position: the next list becomes the current one.
Matcher.Advance(mut self, b: []u8) {
    self.lists[self.cur].n = 0
    self.cur = 1 - self.cur
    self.prev = self.unit
    self.at = self.after
    self.unit = self.next_unit
    self.after = self.next_after
    r := UnitAt(b, self.after, self.unicode)
    self.next_unit = r.u
    self.next_after = r.next
    self.stepping = false
    self.at_prefix = false
}

/// Sets the position to `c`, decoding the units around it.
Matcher.MoveTo(mut self, b: []u8, c: Cursor) {
    self.at = c
    self.prev = UnitBefore(b, c, self.unicode)
    r := UnitAt(b, c, self.unicode)
    self.unit = r.u
    self.after = r.next
    r2 := UnitAt(b, r.next, self.unicode)
    self.next_unit = r2.u
    self.next_after = r2.next
}

/// One prefilter window (search.mk): the required byte before the search starts, or the prefix where no thread lives.
/// True when the step calls for a poll.
Matcher.ScanStep(mut self, p: &Program, b: []u8, stop: u64): bool {
    self.steps += 1
    if self.phase == PhaseRequired {
        r := p.analysis.required else {
            self.phase = PhaseNone
            return false
        }
        match self.scan.ByteWindow(b, r) {
            .Found {
                self.phase = PhaseNone
            }
            .Gone {
                self.finished = true
            }
            .More {}
        }
    } else {
        match self.scan.PrefixWindow(b, p.analysis.prefix) {
            .Found {
                // The prefix is whole code points, so it never starts at a pair's low half.
                self.MoveTo(b, Cursor(byte: Cast[u64](self.scan.at), unit: self.at.unit + self.scan.units, odd: false))
                self.at_prefix = true
                self.phase = PhaseNone
            }
            .Gone {
                self.finished = true
            }
            .More {}
        }
    }
    return !self.finished && self.steps == stop
}
/// Adds the thread at `pc0` and its epsilon closure to list `w` at UTF-16 index `pos`, between units `prev` and
/// `cur`, in priority order: splits take their first branch first, saves and resets change the scratch slots for
/// what they reach and are undone on the way back, and a thread that consumes or matches is stored with its slots.
Matcher.Add(mut self, p: &Program, w: int, pc0: u32, pos: u64, prev: u32, cur: u32) {
    self.sp = 0
    self.Push(Frame(pc: pc0, slot: 0, v: 0))
    pos32 := Trunc[u32](pos)
    for self.sp > 0 {
        self.sp -= 1
        f := self.stack[self.sp]
        if f.pc == Restore {
            self.scratch[Cast[int](f.slot)] = f.v
            continue
        }
        var pc := f.pc
        for !self.lists[w].Has(pc) {
            self.lists[w].Insert(pc)
            ins := p.insts[Cast[int](pc)]
            op := ins.op
            if op == OpSplit {
                self.Push(Frame(pc: ins.y, slot: 0, v: 0))
                pc = ins.x
            } else if op == OpJmp {
                pc = ins.x
            } else if op == OpSave {
                self.Push(Frame(pc: Restore, slot: ins.x, v: self.scratch[Cast[int](ins.x)]))
                self.scratch[Cast[int](ins.x)] = pos32
                pc = ins.y
            } else if op == OpReset {
                for s in ins.x..ins.z {
                    self.Push(Frame(pc: Restore, slot: s, v: self.scratch[Cast[int](s)]))
                    self.scratch[Cast[int](s)] = NoPos
                }
                pc = ins.y
            } else if op == OpAssert {
                if !Holds(ins.x, pos == 0, prev, cur) {
                    break
                }
                pc = ins.y
            } else {
                if op != OpFail {
                    // OpChar, OpSet, OpMatch: a thread.
                    base := Cast[int](pc) * self.nslots
                    (mut self.lists[w].slots[base..base + self.nslots]).CopyFrom(self.scratch[..])
                }
                break
            }
        }
    }
}

Matcher.Push(mut self, f: Frame) {
    self.stack[self.sp] = f
    self.sp += 1
}

/// The most frames one closure pushes: each pc enters a closure once, so each split defers one branch and each save
/// or reset restores its slots once, after the first frame.
StackBound(p: &Program): int {
    var n := 1
    for ins in p.insts {
        if ins.op == OpSplit || ins.op == OpSave {
            n += 1
        } else if ins.op == OpReset {
            n += Cast[int](ins.z - ins.x)
        }
    }
    return n
}

/// Assertion `kind` at a position (`at_start` at the input's start) between units `prev` and `cur` (22.2.2.6).
// ECMA-262 22.2.2.6 CompileAssertion (sec-compileassertion)
Holds(kind: u32, at_start: bool, prev: u32, cur: u32): bool {
    // `^`: e = 0 (step 1.a); with multiline, or Input[e - 1] a LineTerminator (steps 1.b to 1.d).
    if kind == AssertBegin {
        return at_start
    }
    if kind == AssertBeginLine {
        return at_start || IsLineTerminator(prev)
    }
    // `$`: e = InputLength (step 2.a); with multiline, or Input[e] a LineTerminator (steps 2.b to 2.d).
    if kind == AssertEnd {
        return cur == NoUnit
    }
    if kind == AssertEndLine {
        return cur == NoUnit || IsLineTerminator(cur)
    }
    // `\b` and `\B`: IsWordChar(e - 1) and IsWordChar(e) differ, or are equal (steps 3 and 4), over
    // WordCharacters(rer), which `i` beside `u` or `v` widens (22.2.2.9.4).
    if kind == AssertWord || kind == AssertNotWord {
        return (IsWordUnit(prev) != IsWordUnit(cur)) == (kind == AssertWord)
    }
    return (IsWordFold(prev) != IsWordFold(cur)) == (kind == AssertWordFold)
}
