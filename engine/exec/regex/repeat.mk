// Why: Compiles ECMA-262 `RepeatMatcher` quantifiers for the Pike VM automaton.
// What: Internal `Comp.Repeat`, `Comp.Iteration`, `Comp.Optional`, `Comp.Fresh`, and `Moved`.
// How: Unrolls required and bounded optional iterations, inserts `OpReset` to clear inner captures per iteration, and emits "fresh" non-empty-check body copies so empty optional iterations fail.

import oct_front.prism.regexp

/// A quantified atom (22.2.2.3 Term :: Atom Quantifier; `RegNode` Quantifier: child `val`, `aux_a` min, `aux_b`
/// max, `flags` bit 0 unbounded and bit 1 greedy).
// ECMA-262 22.2.2.3.1 RepeatMatcher (sec-runtime-semantics-repeatmatcher-abstract-operation), unrolled: the min
// required iterations, then the optional ones, each a choice ordered by greed.
Comp.Repeat(mut self, n: regexp.RegNode, m: Mods): OutOfMemory!void {
    child := n.val
    greedy := n.flags & 2 != 0
    slots := self.t.SlotsIn(child)
    // Step 1 (max = 0 succeeds at once) and steps 3 to 4 with min > 0: each required iteration clears its captures
    // and runs the atom; min - 1 is RepeatMatcher's recursion. An empty body adds nothing past its first copy.
    for _ in 0..n.aux_a {
        before := self.Pc()
        try self.Iteration(child, slots, m)
        if self.refused || self.Pc() == before {
            break
        }
    }
    nullable := self.t.Nullable(child)
    if n.flags & 1 != 0 {
        // max = +inf: one optional iteration that loops back to its own choice.
        _ = try self.Optional(child, slots, m, greedy, nullable, true)
        return
    }
    // A finite max: max - min optional iterations, each reachable only through the one before; declining any one
    // ends the quantifier, so every skip branch goes to the end.
    base := self.pend.Len()
    var k := n.aux_a
    for k < n.aux_b && !self.refused {
        split := try self.Optional(child, slots, m, greedy, nullable, false) else {
            break
        }
        try self.pend.Push(split)
        k += 1
    }
    end := self.Pc()
    for j in base..self.pend.Len() {
        pc := Cast[int](self.pend[j])
        if greedy {
            self.insts[pc].y = end
        } else {
            self.insts[pc].x = end
        }
    }
    self.pend.Truncate(base)
}

/// One iteration: step 4 clears the captures inside the atom (`slots`), then the atom runs (steps 5 to 8's m).
Comp.Iteration(mut self, child: u32, slots: Slots, m: Mods): OutOfMemory!void {
    if slots.hi > slots.lo {
        try self.Next(OpReset, slots.lo, slots.hi)
    }
    try self.Node(child, m)
}

/// An optional iteration (min = 0): a split ordered by greed (steps 9 and 10) between the iteration and its skip.
/// With `again` the iteration's end returns to the split; otherwise it goes on to what follows. Returns the split's
/// pc, whose skip branch the caller patches, or none when the atom compiles to nothing (an iteration that matches
/// only the empty string always fails step 2.b, so only the skip remains).
Comp.Optional(mut self, child: u32, slots: Slots, m: Mods, greedy: bool, nullable: bool, again: bool): OutOfMemory!?u32 {
    split := try self.Emit(OpSplit, 0, 0, 0)
    body := self.Pc()
    try self.Iteration(child, slots, m)
    end := self.Pc()
    if self.refused {
        // Copying an oversized body again would only grow it: the pattern goes to the backtracker.
        return none
    }
    if end == body {
        self.insts.Truncate(Cast[int](split))
        return none
    }
    var entry := body
    var after: u32 = 0
    if nullable {
        // Step 2.b: the iteration is entered through its fresh copy, whose end fails.
        jmp := try self.Emit(OpJmp, 0, 0, 0)
        entry = self.Pc()
        try self.Fresh(body, end, entry)
        after = self.Pc()
        self.insts[Cast[int](jmp)].x = if again { split } else { after }
    } else {
        if again {
            _ = try self.Emit(OpJmp, split, 0, 0)
        }
        after = self.Pc()
    }
    s := Cast[int](split)
    self.insts[s].x = if greedy { entry } else { after }
    self.insts[s].y = if greedy { after } else { entry }
    return some(split)
}

/// Appends at `to` the fresh copy of the body at `from .. end`: its epsilon moves stay in the copy, its consuming
/// instructions lead into the original (which then has consumed), and reaching `end` without consuming fails.
Comp.Fresh(mut self, from: u32, end: u32, to: u32): OutOfMemory!void {
    for pc in from..end {
        if self.refused {
            return
        }
        ins := self.insts[Cast[int](pc)]
        var c := ins
        if ins.op == OpSplit {
            c.x = Moved(ins.x, from, end, to)
            c.y = Moved(ins.y, from, end, to)
        } else if ins.op == OpJmp {
            c.x = Moved(ins.x, from, end, to)
        } else if ins.op == OpSave || ins.op == OpReset || ins.op == OpAssert {
            c.y = Moved(ins.y, from, end, to)
        }
        _ = try self.Emit(c.op, c.x, c.y, c.z)
    }
}

/// Where target `t` of the body at `from .. end` lands in its fresh copy at `to`.
Moved(t: u32, from: u32, end: u32, to: u32): u32 {
    if t >= from && t < end {
        return t - from + to
    }
    if t == end {
        return FailPc
    }
    return t
}
