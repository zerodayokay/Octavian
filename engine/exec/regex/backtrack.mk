// Why: Implements the explicit-stack bytecode backtracking engine for full ECMA-262 RegExp semantics.
// What: `Backtracker`, `Backtracker.New`, `Backtracker.Begin`, `Backtracker.Captures`, `Backtracker.StepCount`, and `Backtracker.Run`.
// How: Uses a heap/arena-grown explicit choice and undo-trail stack (zero Mk recursion) with offset-only positions (`input.mk`) so execution polls every 4,096 steps and survives moving GC.

// The backtracker (13 9.2): a bytecode interpreter over an explicit backtrack stack, never Mk recursion on the
// pattern or the subject (G1), with 22.2.2's semantics for every pattern: backreferences, lookaround in both
// directions, modifiers, and Annex B's grammar (compiled in by `compile.mk`).

// The stack holds choice points and an undo trail: a write to a capture slot or a register pushes the old value,
// and failing pops frames, undoing writes, until a choice point resumes. So captures are copied only when a match
// succeeds, and when the stack empties every slot is back to undefined for the next start position. Failing is
// itself the instruction at pc 0, one step per frame popped, so a long unwinding polls too.

// Steps (13 9.5): one per instruction executed, per frame popped, per unit a repetition takes and per prefilter
// window; every 4,096 a return with `Status.Poll`. The state is offsets only (positions are a byte offset and the
// odd bit, `input.mk`'s Loc), so `Run` takes the subject's bytes again after a poll, which a collection may have
// moved. The stack grows by doubling in the arena the caller gives (the agent's), and nothing is allocated per step.

import oct_base.unicode
import oct_object.string
import std.simd

/// Stack entry kinds, the low 3 bits of `Entry.op` (a pc in the rest).
/// Resume at the pc, at `loc`.
const FrameChoice: u32 = 0
/// Undo: value `vals[idx]` was `loc`.
const FrameRestore: u32 = 1
/// A lookaround's start: its record at `pool[idx]`, its position `loc` (`OpLook`).
const FrameLook: u32 = 2
/// An `OpStar` that may give back `idx` more units: resume at the pc, at `loc` less one unit.
const FrameGive: u32 = 3

/// One frame of the backtrack stack (16 bytes).
struct Entry {
    op: u32
    idx: u32
    loc: u64
}

/// A defined capture slot and its position, sorted by position when a match converts its captures.
struct SlotAt {
    loc: u64
    slot: u32
}

SlotLess(x: &SlotAt, y: &SlotAt): bool {
    return x.loc < y.loc
}

/// The backtracker's state for one program.
export view struct Backtracker {
    stack: List[Entry]
    /// The capture slots (positions, `NoLoc` undefined), then the registers.
    vals: mut []u64
    /// The match's captures as UTF-16 indices, and the conversion's scratch.
    best: mut []u32
    order: mut []SlotAt
    nslots: int
    unicode: bool
    sticky: bool
    /// Where this attempt started (its UTF-16 index kept).
    start: Cursor
    pc: u32
    loc: u64
    /// An `OpStar` interrupted by a poll: the units it took so far.
    star_live: bool
    star_n: u64
    phase: u8
    scan: ScanState
    matched: bool
    finished: bool
    steps: u64
}

/// An empty zero-allocation backtracker placeholder used when `Runner` selects the automaton.
Backtracker.Empty(a: &Arena): OutOfMemory!Backtracker from a {
    return Backtracker(
        stack: List[Entry].New(a),
        vals: try a.Slice[u64](0),
        best: try a.Slice[u32](0),
        order: try a.Slice[SlotAt](0),
        nslots: 0,
        unicode: false,
        sticky: false,
        start: Cursor(byte: 0, unit: 0, odd: false),
        pc: FailPc,
        loc: 0,
        star_live: false,
        star_n: 0,
        phase: PhaseNone,
        scan: ScanState(at: 0, units: 0),
        matched: false,
        finished: true,
        steps: 0,
    )
}

/// A backtracker for program `p` (either engine's program runs; the automaton's has none of the backtracker's own
/// opcodes), its stack in `a`.
export Backtracker.New(a: &Arena, p: &Program): OutOfMemory!Backtracker from a {
    ns := Cast[int](p.slots)
    return Backtracker(
        stack: List[Entry].New(a),
        vals: try a.Slice[u64](ns + Cast[int](p.regs)),
        best: try a.Slice[u32](ns),
        order: try a.Slice[SlotAt](ns),
        nslots: ns,
        unicode: p.flags.IsUnicode(),
        sticky: false,
        start: Cursor(byte: 0, unit: 0, odd: false),
        pc: FailPc,
        loc: 0,
        star_live: false,
        star_n: 0,
        phase: PhaseNone,
        scan: ScanState(at: 0, units: 0),
        matched: false,
        finished: true,
        steps: 0,
    )
}

/// Starts a search of subject `b` from UTF-16 index `unit` at position `from`; with `sticky` a match must start
/// there.
export Backtracker.Begin(mut self, p: &Program, b: []u8, from: string.Pos, unit: u64, sticky: bool) {
    _ = b
    self.stack.Clear()
    for i in 0..self.vals.Len() {
        self.vals[i] = if i < self.nslots { NoLoc } else { 0 }
    }
    self.sticky = sticky
    self.start = StartCursor(from, unit, self.unicode)
    self.star_live = false
    self.matched = false
    self.finished = p.analysis.anchored_start && self.start.unit > 0
    self.steps = 0
    self.scan = ScanState(at: Cast[int](from.byte), units: 0)
    if p.analysis.required.IsSome() {
        self.phase = PhaseRequired
    } else {
        self.Enter(p)
    }
}

/// The capture slots of the match (`Status.Match`): UTF-16 indices, `NoPos` for a group that did not take part.
export Backtracker.Captures(&self): []u32 from self {
    return self.best[..]
}

/// Steps taken since `Begin` (13 9.5).
export Backtracker.StepCount(&self): u64 {
    return self.steps
}

/// Starts the attempt at `start`: through the prefix scan when the pattern has a prefix and may start anywhere.
Backtracker.Enter(mut self, p: &Program) {
    if p.analysis.prefix.Len() > 0 && !self.sticky && !p.analysis.anchored_start {
        self.scan = PrefixScan(self.start)
        self.phase = PhasePrefix
        return
    }
    self.phase = PhaseNone
    self.pc = p.start
    self.loc = LocOf(self.start)
}

/// Steps the search on until it ends or polls. `b` is the subject's bytes, read again after every poll.
export Backtracker.Run(mut self, p: &Program, b: []u8): OutOfMemory!Status {
    return try self.RunUntil(p, b, self.steps +% PollSteps)
}

// The stop value is computed once per batch, including on resume after a moving collection.
Backtracker.RunUntil(mut self, p: &Program, b: []u8, stop: u64): OutOfMemory!Status {
    for !self.finished {
        if self.phase != PhaseNone {
            self.ScanStep(p, b)
        } else {
            try self.Step(p, b, stop)
        }
        self.steps += 1
        if !self.finished && self.steps == stop {
            return Status.Poll
        }
    }
    return if self.matched { Status.Match } else { Status.NoMatch }
}

/// One prefilter window (search.mk).
Backtracker.ScanStep(mut self, p: &Program, b: []u8) {
    if self.phase == PhaseRequired {
        r := p.analysis.required else {
            self.Enter(p)
            return
        }
        match self.scan.ByteWindow(b, r) {
            .Found {
                self.Enter(p)
            }
            .Gone {
                self.finished = true
            }
            .More {}
        }
        return
    }
    match self.scan.PrefixWindow(b, p.analysis.prefix) {
        .Found {
            self.start = Cursor(byte: Cast[u64](self.scan.at), unit: self.start.unit + self.scan.units, odd: false)
            self.phase = PhaseNone
            self.pc = p.start
            self.loc = LocOf(self.start)
        }
        .Gone {
            self.finished = true
        }
        .More {}
    }
}

/// Executes the instruction at `pc` (one step): a flat dispatch on its opcode.
Backtracker.Step(mut self, p: &Program, b: []u8, stop: u64): OutOfMemory!void {
    ins := p.insts[Cast[int](self.pc)]
    op := ins.op
    if op == OpChar || op == OpSet {
        r := self.UnitHere(b)
        if Takes(p, op == OpChar, ins.x, r.u) {
            self.loc = r.next
            self.pc = ins.y
        } else {
            self.pc = FailPc
        }
    } else if op == OpSplit {
        try self.Push(FrameChoice | (ins.y << 3), 0, self.loc)
        self.pc = ins.x
    } else if op == OpJmp {
        self.pc = ins.x
    } else if op == OpFail {
        try self.Fail(p, b)
    } else if op == OpString {
        self.pc = if self.StringHere(p, b, ins) { ins.y } else { FailPc }
    } else if op == OpStar {
        self.Star(p, b, ins, stop)
        info := Cast[int](ins.x)
        if !self.star_live && self.pc != FailPc && self.star_n > Cast[u64](p.pool[info + StarMin]) {
            possessive := p.pool[info + StarOp] != u32(OpChar) && p.IsPossessiveStarSet(p.pool[info + StarVal], ins.y)
            if !possessive {
                // The units past min may be given back, newest first.
                give := Trunc[u32](self.star_n - Cast[u64](p.pool[info + StarMin]))
                try self.Push(FrameGive | (ins.y << 3), give, self.loc)
            }
        }
    } else if op == OpSave {
        if self.pc == p.start && ins.x == 0 {
            self.vals[0] = self.loc
        } else {
            try self.Set(Cast[int](ins.x), self.loc)
        }
        self.pc = ins.y
    } else if op == OpReset {
        for s in ins.x..ins.z {
            try self.Set(Cast[int](s), NoLoc)
        }
        self.pc = ins.y
    } else if op == OpAssert {
        c := CursorOf(self.loc)
        cur := UnitAt(b, c, self.unicode).u
        prev := UnitBack(b, self.loc, self.unicode).u
        self.pc = if Holds(ins.x, self.loc == 0, prev, cur) { ins.y } else { FailPc }
    } else if op == OpCharBack || op == OpSetBack {
        r := UnitBack(b, self.loc, self.unicode)
        if Takes(p, op == OpCharBack, ins.x, r.u) {
            self.loc = r.prev
            self.pc = ins.y
        } else {
            self.pc = FailPc
        }
    } else if op == OpBackref {
        self.pc = if self.BackrefHere(p, b, ins) { ins.y } else { FailPc }
    } else if op == OpCntInit {
        try self.Set(self.nslots + Cast[int](ins.x), 0)
        self.pc = ins.y
    } else if op == OpLoop {
        try self.LoopHead(p, ins)
    } else if op == OpLoopEnd {
        try self.LoopEnd(p, ins)
    } else if op == OpMark {
        try self.Set(self.nslots + Cast[int](ins.x), self.loc)
        self.pc = ins.y
    } else if op == OpLook {
        info := Cast[int](ins.x)
        self.vals[self.nslots + Cast[int](p.pool[info])] = Cast[u64](self.stack.Len())
        try self.Push(FrameLook, ins.x, self.loc)
        self.pc = ins.y
    } else if op == OpLookEnd {
        self.LookEnd(p, ins)
    } else {
        // OpMatch: the first match in backtracking order is the match.
        self.Found(b)
    }
}

/// True when unit `u` is unit `v` (`is_char`) or in set `v`; never for `NoUnit`.
Takes(p: &Program, is_char: bool, v: u32, u: u32): bool {
    if u == NoUnit {
        return false
    }
    return if is_char { u == v } else { p.InSet(v, u) }
}

/// The unit at the position and the position after it, with an ASCII fast path.
Backtracker.UnitHere(&self, b: []u8): (u: u32, next: u64) {
    byte := Cast[int](self.loc >> 1)
    if self.loc & 1 == 0 && byte < b.Len() && b[byte] < 0x80 {
        return (u: u32(b[byte]), next: self.loc + 2)
    }
    r := UnitAt(b, CursorOf(self.loc), self.unicode)
    return (u: r.u, next: LocOf(r.next))
}

Backtracker.Push(mut self, op: u32, idx: u32, loc: u64): OutOfMemory!void {
    try self.stack.Push(Entry(op: op, idx: idx, loc: loc))
}

/// Writes `v` to value `i`, keeping the old value on the trail.
Backtracker.Set(mut self, i: int, v: u64): OutOfMemory!void {
    old := self.vals[i]
    if old == v {
        return
    }
    try self.Push(FrameRestore, Trunc[u32](i), old)
    self.vals[i] = v
}

/// Fails: pops one frame (one step). A choice resumes; an undo restores its value; a negative lookaround's start
/// means its body failed, so the lookaround succeeds; a repetition gives back a unit; an empty stack moves the search
/// to its next start.
Backtracker.Fail(mut self, p: &Program, b: []u8): OutOfMemory!void {
    f := self.stack.Pop() else {
        self.Restart(p, b)
        return
    }
    kind := f.op & 7
    if kind == FrameChoice {
        self.pc = f.op >> 3
        self.loc = f.loc
    } else if kind == FrameRestore {
        self.vals[Cast[int](f.idx)] = f.loc
    } else if kind == FrameLook {
        info := Cast[int](f.idx)
        if p.pool[info + 2] != 0 {
            self.pc = p.pool[info + 1]
            self.loc = f.loc
        }
    } else if f.idx > 0 {
        // FrameGive: one unit back, the rest still to give.
        back := UnitBack(b, f.loc, self.unicode).prev
        try self.Push(f.op, f.idx - 1, back)
        self.pc = f.op >> 3
        self.loc = back
    }
}

/// The attempt at `start` failed: the next start position, or the end of the search.
Backtracker.Restart(mut self, p: &Program, b: []u8) {
    if self.sticky || p.analysis.anchored_start {
        self.finished = true
        return
    }
    r := UnitAt(b, self.start, self.unicode)
    if r.u == NoUnit {
        self.finished = true
        return
    }
    self.start = r.next
    self.Enter(p)
}

/// The match: its captures as UTF-16 indices (`best`), counted once over the span they cover.
Backtracker.Found(mut self, b: []u8) {
    self.matched = true
    self.finished = true
    var n := 0
    var low := self.start.byte
    for i in 0..self.nslots {
        v := self.vals[i]
        if v == NoLoc {
            self.best[i] = NoPos
            continue
        }
        self.order[n] = SlotAt(loc: v, slot: Trunc[u32](i))
        n += 1
        if v >> 1 < low {
            low = v >> 1
        }
    }
    (mut self.order[0..n]).Sort(SlotLess)
    // The unit index of byte `low`: the start's, less the units between them (lookbehind captures sit before it).
    var odd: u64 = 0
    if self.start.odd {
        odd = 1
    }
    var at := Cast[int](low)
    var units := self.start.unit - odd - Cast[u64](simd.Utf16LenBytes(b[at..Cast[int](self.start.byte)]))
    for k in 0..n {
        i := Cast[int](self.order[k].slot)
        v := self.order[k].loc
        to := Cast[int](v >> 1)
        units += Cast[u64](simd.Utf16LenBytes(b[at..to]))
        at = to
        self.best[i] = Trunc[u32](units + (v & 1))
    }
}

/// True when the literal run of OpString `ins` is next; moves past it.
Backtracker.StringHere(mut self, p: &Program, b: []u8, ins: Inst): bool {
    if self.loc & 1 != 0 {
        // A run starts with a whole code point, never with a pair's low half.
        return false
    }
    at := Cast[int](self.loc >> 1)
    n := Cast[int](ins.z)
    if at + n > b.Len() {
        return false
    }
    x := Cast[int](ins.x)
    if !simd.Equal(b[at..at + n], p.bytes[x..x + n]) {
        return false
    }
    self.loc += Cast[u64](n) << 1
    return true
}

/// An `OpStar` (greedy, forward): takes units while they match and max allows, one step each; a poll keeps the count
/// (`star_live`) and the instruction runs on when `Run` is called again. Leaves `pc` at the next instruction, or at
/// `FailPc` when fewer than min matched.
Backtracker.Star(mut self, p: &Program, b: []u8, ins: Inst, stop: u64) {
    info := Cast[int](ins.x)
    is_char := u32(OpChar) == p.pool[info + StarOp]
    val := p.pool[info + StarVal]
    min := Cast[u64](p.pool[info + StarMin])
    max := Cast[u64](p.pool[info + StarMax])
    unbounded := p.pool[info + StarUnbounded] != 0
    if !self.star_live {
        self.star_n = 0
    }
    self.star_live = false
    for unbounded || self.star_n < max {
        r := self.UnitHere(b)
        if !Takes(p, is_char, val, r.u) {
            break
        }
        self.loc = r.next
        self.star_n += 1
        self.steps += 1
        if self.steps == stop {
            // Poll inside the repetition: `Run` returns, and this instruction resumes with the count kept.
            self.star_live = true
            self.steps -= 1
            return
        }
    }
    self.pc = if self.star_n < min { FailPc } else { ins.y }
}

/// A counted loop's head (22.2.2.3.1 RepeatMatcher steps 1 to 10): another iteration while min is not reached, the
/// continuation once max is, else both, ordered by greed.
Backtracker.LoopHead(mut self, p: &Program, ins: Inst): OutOfMemory!void {
    info := Cast[int](ins.x)
    count := self.vals[self.nslots + Cast[int](p.pool[info + LoopCount])]
    flags := p.pool[info + LoopFlags]
    exit := p.pool[info + LoopExit]
    if count < Cast[u64](p.pool[info + LoopMin]) {
        self.pc = ins.y
        return
    }
    if flags & LoopUnbounded == 0 && count >= Cast[u64](p.pool[info + LoopMax]) {
        self.pc = exit
        return
    }
    if flags & LoopGreedy != 0 {
        try self.Push(FrameChoice | (exit << 3), 0, self.loc)
        self.pc = ins.y
    } else {
        try self.Push(FrameChoice | (ins.y << 3), 0, self.loc)
        self.pc = exit
    }
}

/// A counted loop's body end: an optional iteration that matched the empty string fails (step 2.b); else the count
/// grows (it stops at min when the loop is unbounded) and the head decides again.
Backtracker.LoopEnd(mut self, p: &Program, ins: Inst): OutOfMemory!void {
    info := Cast[int](ins.x)
    ci := self.nslots + Cast[int](p.pool[info + LoopCount])
    count := self.vals[ci]
    min := Cast[u64](p.pool[info + LoopMin])
    flags := p.pool[info + LoopFlags]
    if flags & LoopNullable != 0 && count >= min && self.loc == self.vals[self.nslots + Cast[int](p.pool[info + LoopMark])] {
        self.pc = FailPc
        return
    }
    if flags & LoopUnbounded == 0 || count < min {
        try self.Set(ci, count + 1)
    }
    self.pc = ins.y
}

/// A lookaround's body matched (22.2.2.4: its matcher returned a state, and its choices are gone). A positive one goes
/// on from where it started with the body's captures, keeping only the trail above its start; a negative one fails
/// with every write of its body undone.
Backtracker.LookEnd(mut self, p: &Program, ins: Inst) {
    info := Cast[int](ins.x)
    h := Cast[int](self.vals[self.nslots + Cast[int](p.pool[info])])
    if h >= self.stack.Len() {
        // INVARIANT REGEX-LOOK: OpLook pushed its frame at index h and nothing below it is popped before OpLookEnd
        // runs (a pop to h would have resumed the lookaround's own frame); a broken stack fails the match safely.
        self.pc = FailPc
        return
    }
    start := self.stack[h].loc
    if p.pool[info + 2] == 0 {
        var w := h
        for i in h + 1..self.stack.Len() {
            f := self.stack[i]
            if f.op & 7 == FrameRestore {
                self.stack[w] = f
                w += 1
            }
        }
        self.stack.Truncate(w)
        self.loc = start
        self.pc = p.pool[info + 1]
        return
    }
    for self.stack.Len() > h {
        f := self.stack.Pop() else {
            break
        }
        if f.op & 7 == FrameRestore {
            self.vals[Cast[int](f.idx)] = f.loc
        }
    }
    self.pc = FailPc
}

/// A backreference (22.2.2.7.2 BackreferenceMatcher): the text of the group of `pool[x ..]` that took part is next
/// (forward) or just before (backward), compared unit by unit, canonicalized with `i`; a group that took no part
/// matches the empty string. Moves past it.
// ECMA-262 22.2.2.7.2 BackreferenceMatcher (sec-backreference-matcher)
Backtracker.BackrefHere(mut self, p: &Program, b: []u8, ins: Inst): bool {
    // 2.a to 2.c: the one group of ns that is defined, else success with the state unchanged.
    var s := NoLoc
    var e := NoLoc
    for k in 0..Cast[int](ins.z >> 2) {
        g := Cast[int](p.pool[Cast[int](ins.x) + k])
        if self.vals[2 * g] != NoLoc && self.vals[2 * g + 1] != NoLoc {
            s = self.vals[2 * g]
            e = self.vals[2 * g + 1]
            break
        }
    }
    if s == NoLoc {
        return true
    }
    icase := ins.z & 2 != 0
    if ins.z & 1 != 0 {
        return self.BackrefBack(b, s, e, icase)
    }
    // A byte comparison where both sides are whole sequences: equal bytes are equal units; and with `u`, unequal
    // bytes are unequal code points.
    if !icase && (s | e | self.loc) & 1 == 0 && (self.unicode || !EndsLoneHigh(b, e)) {
        at := Cast[int](self.loc >> 1)
        n := Cast[int]((e >> 1) - (s >> 1))
        if at + n <= b.Len() && simd.Equal(b[at..at + n], b[Cast[int](s >> 1)..Cast[int](e >> 1)]) {
            self.loc += Cast[u64](n) << 1
            return true
        }
        // Canonical WTF-8 joins every pair, so subject units equal to the capture's would be its bytes (T5).
        return false
    }
    // 2.e to 2.i: the units of the capture against those at the position.
    var x := s
    var y := self.loc
    for x != e {
        rx := UnitAt(b, CursorOf(x), self.unicode)
        ry := UnitAt(b, CursorOf(y), self.unicode)
        if rx.u == NoUnit || ry.u == NoUnit || !SameUnit(rx.u, ry.u, icase, self.unicode) {
            return false
        }
        x = LocOf(rx.next)
        y = LocOf(ry.next)
    }
    self.loc = y
    return true
}

/// The backward backreference: the capture's units from its end against those before the position.
Backtracker.BackrefBack(mut self, b: []u8, s: u64, e: u64, icase: bool): bool {
    var x := e
    var y := self.loc
    for x != s {
        rx := UnitBack(b, x, self.unicode)
        ry := UnitBack(b, y, self.unicode)
        if rx.u == NoUnit || ry.u == NoUnit || !SameUnit(rx.u, ry.u, icase, self.unicode) {
            return false
        }
        x = rx.prev
        y = ry.prev
    }
    self.loc = y
    return true
}

/// True when the capture ending at `e` ends with a lone high surrogate, which may match a pair's high half.
EndsLoneHigh(b: []u8, e: u64): bool {
    at := Cast[int](e >> 1)
    return at >= 3 && b[at - 3] == 0xED && b[at - 2] >= 0xA0 && b[at - 2] <= 0xAF
}

/// Units `x` and `y` are the same, or with `icase` canonicalize alike (22.2.2.7.3).
SameUnit(x: u32, y: u32, icase: bool, scf: bool): bool {
    if x == y {
        return true
    }
    if !icase {
        return false
    }
    if scf {
        return unicode.CanonicalizeUnicode(x) == unicode.CanonicalizeUnicode(y)
    }
    return unicode.CanonicalizeLegacy(x) == unicode.CanonicalizeLegacy(y)
}
