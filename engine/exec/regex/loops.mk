// Quantifiers in the backtracker's program (22.2.2.3.1 RepeatMatcher): a loop over a counter register, never
// unrolled, so `a{1000}` costs one body; a greedy repetition of one unit moving forward is one `OpStar`, which takes as
// many units as it can and gives them back one at a time.

import oct_front.prism.regexp

/// `LoopInfo` at `Program.pool[x ..]` of OpCntInit's loop (`OpLoop`, `OpLoopEnd`): the count register, the mark
/// register, min, max, the `Loop*` flags and the exit pc.
const LoopCount: int = 0
const LoopMark: int = 1
const LoopMin: int = 2
const LoopMax: int = 3
const LoopFlags: int = 4
const LoopExit: int = 5
/// LoopInfo flags.
const LoopGreedy: u32 = 1
const LoopNullable: u32 = 2
const LoopUnbounded: u32 = 4

/// `OpStar`'s record at `Program.pool[x ..]`: the unit's opcode (OpChar or OpSet), its value, min, max, unbounded.
const StarOp: int = 0
const StarVal: int = 1
const StarMin: int = 2
const StarMax: int = 3
const StarUnbounded: int = 4

/// A quantified atom (22.2.2.3 Term :: Atom Quantifier; `RegNode` Quantifier: child `val`, `aux_a` min, `aux_b`
/// max, `flags` bit 0 unbounded and bit 1 greedy).
// ECMA-262 22.2.2.3.1 RepeatMatcher (sec-runtime-semantics-repeatmatcher-abstract-operation)
Comp.Loop(mut self, n: regexp.RegNode, m: Mods): OutOfMemory!void {
    child := n.val
    unbounded := n.flags & 1 != 0
    greedy := n.flags & 2 != 0
    // 1. If max = 0, return c(x).
    if !unbounded && n.aux_b == 0 {
        return
    }
    if !unbounded && n.aux_a == 1 && n.aux_b == 1 {
        // Exactly one iteration: the atom, whose captures are undefined already.
        try self.Node(child, m)
        return
    }
    if greedy && !m.back && try self.Star(n, m) {
        return
    }
    nullable := self.t.Nullable(child, self.flags.unicode_sets)
    // Optional non-nullable atom (`{0,1}` / `?` / `??`, e.g. `(?::(\d+))?`, `(\/[^\s]*)?`):
    // RepeatMatcher (22.2.2.3.1 step 2.a) only fails an empty match when the body can match zero units;
    // when `!nullable && !unicode_sets` (excluding `/v` `\q{}` empty class strings), the body is guaranteed
    // to consume >= 1 unit and cannot loop, so a single `OpSplit` preserves exact greedy/lazy & capture semantics
    // with zero counter/mark registers and zero `OpCntInit`/`OpLoop`/`OpLoopEnd` stack frames.
    if !unbounded && n.aux_a == 0 && n.aux_b == 1 && !nullable && !self.flags.unicode_sets {
        split := try self.Emit(OpSplit, 0, 0, 0)
        body_pc := self.Pc()
        try self.Node(child, m)
        after_pc := self.Pc()
        if greedy {
            self.insts[Cast[int](split)].x = body_pc
            self.insts[Cast[int](split)].y = after_pc
        } else {
            self.insts[Cast[int](split)].x = after_pc
            self.insts[Cast[int](split)].y = body_pc
        }
        return
    }
    slots := self.t.SlotsIn(child)
    cnt := self.Reg()
    mark := if nullable { self.Reg() } else { 0 }
    try self.Next(OpCntInit, cnt, 0)
    info := Trunc[u32](self.pool.Len())
    var flags: u32 = 0
    if greedy {
        flags = flags | LoopGreedy
    }
    if nullable {
        flags = flags | LoopNullable
    }
    if unbounded {
        flags = flags | LoopUnbounded
    }
    try self.pool.Push(cnt)
    try self.pool.Push(mark)
    try self.pool.Push(n.aux_a)
    try self.pool.Push(n.aux_b)
    try self.pool.Push(flags)
    try self.pool.Push(0)
    // 2 to 10: the head decides between another iteration and the continuation, ordered by greed.
    head := try self.Emit(OpLoop, info, 0, 0)
    self.insts[Cast[int](head)].y = self.Pc()
    if nullable {
        // Step 2.b's empty check needs where the iteration started.
        try self.Next(OpMark, mark, 0)
    }
    if slots.hi > slots.lo {
        // 4. Clear the captures inside the atom.
        try self.Next(OpReset, slots.lo, slots.hi)
    }
    try self.Node(child, m)
    _ = try self.Emit(OpLoopEnd, info, head, 0)
    self.pool[Cast[int](info) + LoopExit] = self.Pc()
}

/// A greedy repetition of an atom that compiles to one unit instruction (a literal, `.`, an escape, a class or a
/// property without strings) as one `OpStar`; false, with nothing emitted, for any other atom.
Comp.Star(mut self, n: regexp.RegNode, m: Mods): OutOfMemory!bool {
    k := self.t.nodes[Cast[int](n.val)].kind
    match k {
        .Literal | .Dot | .BuiltinClass | .CharClass | .UnicodeProp {}
        _ {
            return false
        }
    }
    start := self.Pc()
    try self.Node(n.val, m)
    one := self.Pc() == start + 1
    ins := if one { self.insts[Cast[int](start)] } else { Inst(op: OpFail, x: 0, y: 0, z: 0) }
    self.insts.Truncate(Cast[int](start))
    if ins.op != OpChar && ins.op != OpSet {
        // A class with strings: the general loop compiles it again.
        return false
    }
    info := Trunc[u32](self.pool.Len())
    try self.pool.Push(u32(ins.op))
    try self.pool.Push(ins.x)
    try self.pool.Push(n.aux_a)
    try self.pool.Push(n.aux_b)
    try self.pool.Push(if n.flags & 1 != 0 { 1 } else { 0 })
    try self.Next(OpStar, info, 0)
    return true
}
