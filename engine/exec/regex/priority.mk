// For patterns tied to the start of the subject, follow the highest priority
// viable thread. A successful path wins by construction. If we skipped another
// possible path and this one fails, restart the ordinary Pike search once.
// That bounds the work by two linear passes even for nested repetitions.

struct PriorityPath {
    pc: u32
    at: Cursor
    prev: u32
    pending: bool
    epsilon: int
}

// A false answer proves the branch dead here. Do not chase an arbitrary chain
// of empty transitions or speculate across a split.
CanStart(p: &Program, pc: u32, cur: u32, prev: u32, start: bool): bool {
    var next := pc
    for _ in 0..4 {
        i := p.insts[Cast[int](next)]
        if i.op == OpChar {
            return cur == i.x
        }
        if i.op == OpSet {
            return cur != NoUnit && p.InSet(i.x, cur)
        }
        if i.op == OpAssert {
            return Holds(i.x, start, prev, cur)
        }
        if i.op == OpJmp {
            next = i.x
        } else if i.op == OpSave || i.op == OpReset {
            next = i.y
        } else {
            return i.op != OpFail
        }
    }
    return true
}

// A greedy loop over a single set immediately before an absolute end
// assertion has no useful intermediate exit. Consume a window in place.
// For sets covering every non-ASCII unit, the lead byte alone gives both
// the encoded width and the UTF-16 length, including lone surrogates.
PriorityPath.Tail(mut self, p: &Program, split: Inst, b: []u8, left: int): int {
    exit := p.insts[Cast[int](split.y)]
    if exit.op != OpAssert || exit.x != AssertEnd || self.at.odd {
        return 0
    }
    body := p.insts[Cast[int](split.x)]
    if body.op != OpSet {
        return 0
    }
    j := p.insts[Cast[int](body.y)]
    if j.op != OpJmp || j.x != self.pc {
        return 0
    }
    set := p.sets[Cast[int](body.x)]
    unicode := p.flags.IsUnicode()
    max := if unicode { MaxCodePoint } else { MaxUnit }
    wide := set.len == 1 && p.ranges[Cast[int](set.start)].lo == 128 && p.ranges[Cast[int](set.start)].hi == max
    var pos := Cast[int](self.at.byte)
    var units := self.at.unit
    var count := 0
    for count < left && pos < b.Len() {
        lead := b[pos]
        if lead < 128 {
            bits := if lead < 64 { set.ascii_lo } else { set.ascii_hi }
            if ((bits >> u64(lead & 63)) & 1) == 0 {
                break
            }
            pos += 1
        } else if wide {
            if lead < 0xE0 {
                pos += 2
            } else if lead < 0xF0 {
                pos += 3
            } else {
                pos += 4
                units += 1
            }
        } else {
            break
        }
        units += 1
        count += 1
    }
    if count > 0 {
        self.at = Cursor(byte: Cast[u64](pos), unit: units, odd: false)
        self.prev = UnitBefore(b, self.at, unicode)
        self.epsilon = 0
    }
    return count
}

enum PathResult {
    Match
    Miss
    Retry
    Poll
}

PriorityPath.Window(mut self, p: &Program, b: []u8, caps: mut []u32): PathResult {
    unicode := p.flags.IsUnicode()
    var left := Cast[int](PollSteps)
    var item := UnitAt(b, self.at, unicode)
    for left > 0 {
        if self.epsilon >= p.insts.Len() {
            return PathResult.Retry
        }
        self.epsilon += 1
        ins := p.insts[Cast[int](self.pc)]
        left -= 1
        if ins.op == OpChar || ins.op == OpSet {
            if item.u == NoUnit || (ins.op == OpChar && item.u != ins.x) || (ins.op == OpSet && !p.InSet(ins.x, item.u)) {
                return PathResult.Miss
            }
            self.prev = item.u
            self.at = item.next
            item = UnitAt(b, self.at, unicode)
            self.epsilon = 0
        } else if ins.op == OpSplit {
            taken := self.Tail(p, ins, b, left)
            if taken != 0 {
                left -= taken
                item = UnitAt(b, self.at, unicode)
                continue
            }
            if CanStart(p, ins.x, item.u, self.prev, self.at.unit == 0) {
                self.pending = self.pending || CanStart(p, ins.y, item.u, self.prev, self.at.unit == 0)
                self.pc = ins.x
                continue
            }
        } else if ins.op == OpJmp {
            self.pc = ins.x
            continue
        } else if ins.op == OpSave {
            caps[Cast[int](ins.x)] = Cast[u32](self.at.unit)
        } else if ins.op == OpReset {
            for s in ins.x..ins.z {
                caps[Cast[int](s)] = NoPos
            }
        } else if ins.op == OpAssert {
            if !Holds(ins.x, self.at.unit == 0, self.prev, item.u) {
                return PathResult.Miss
            }
        } else if ins.op == OpMatch {
            return PathResult.Match
        } else {
            return PathResult.Retry
        }
        self.pc = ins.y
    }
    return PathResult.Poll
}

/// Try a single anchored path at unit zero. Returns none when the caller
/// needs the full matcher. A configured step budget always uses that matcher.
export TryPriority[H: Host](p: &Program, h: mut H, caps: mut []u32): Interrupted!?bool {
    if p.engine != Engine.Automaton || !p.analysis.anchored_start || p.slots != Cast[u32](caps.Len()) {
        return none
    }
    caps.Fill(NoPos)
    var path := PriorityPath(pc: p.start, at: Cursor(byte: 0, unit: 0, odd: false), prev: NoUnit, pending: false, epsilon: 0)
    for {
        match path.Window(p, h.Subject(), caps) {
            PathResult.Poll { try h.Poll() }
            PathResult.Match { return some(true) }
            PathResult.Miss { return if path.pending { none } else { some(false) } }
            PathResult.Retry { return none }
        }
    }
}
