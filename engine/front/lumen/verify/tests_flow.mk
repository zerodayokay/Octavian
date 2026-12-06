// Why: verify CFG, exception-table nesting (LV10), dominator back-edge rules (LV13), and TDZ hole
// dataflow (LV14).
//
// What: flow-rule fixture helpers and unit tests covering handler nesting, loop dominance, TDZ
// joins/moves/exceptions, and fixpoint bounds.
//
// How: constructs targeted invalid and valid control-flow records and asserts expected Rule rejections
// and fixpoint convergence.

import lumen
import spectrum.ops
import spectrum.sem

// Emits Loop to `header` with a fresh Loop slot.
EmitLoopTo(cb: mut lumen.CodeBuilder, header: lumen.LabelId): lumen.LumenError!void {
    s := try cb.AllocSlot(sem.SlotKind.Loop)
    _ = try cb.EmitLoop(header, s)
}

// CheckTdz `reg` naming the atom `x`.
EmitCheck(cb: mut lumen.CodeBuilder, reg: u32): lumen.LumenError!void {
    k := try cb.consts.AddAtom(1, "x")
    try E2(cb, ops.Op.CheckTdz, R(reg), lumen.OpConst(k))
}

// Whether LV14's states for the record just verified are its fixpoint: one more round over every
// reachable block, every edge included, finds no read that may see the hole and grows no
// in-state. True when LV14 did not run on that record.
AtFixpoint(v: mut Verifier): bool {
    if v.flow.rounds == 0 {
        return true
    }
    words := WordsFor(v.tdz.count)
    for b in 0..v.cfg.BlockCount() {
        if v.cfg.Reachable(b) && !BlockSettled(v, b, words) {
            return false
        }
    }
    return true
}

// Whether block `b` reads no hole and adds nothing to the in-state of any block it reaches.
BlockSettled(v: mut Verifier, b: int, words: int): bool {
    if v.FlowBlock(b, words) >= 0 {
        return false
    }
    starts := v.cfg.succ_start.Items()
    for j in int(starts[b])..int(starts[b + 1]) {
        if v.MergeInto(int(v.cfg.succs.Items()[j]), words, false) {
            return false
        }
    }
    h := v.cfg.exc_target.Items()[b]
    if h != NoBlock && v.MergeInto(int(h), words, true) {
        return false
    }
    lp := v.cfg.loop_target.Items()[b]
    return lp == NoBlock || !v.MergeInto(int(lp), words, false)
}

// Whether `rec` passes and LV14 stopped at its fixpoint.
Passes[C: ChildCaptures](v: mut Verifier, rec: &lumen.CodeRecord, kids: &C): bool {
    return RuleOf(v, rec, kids).IsNone() && AtFixpoint(v)
}

// Two nested catch entries over one handler. Bytes: 0 LdInt, 3 LdInt, 6 LdInt, 9 Jmp, 11
// GetPending (the handler), 14 Return. Entries, innermost first: [3, 9) then [0, 9).
EmitNestedTry(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    s0 := try cb.NewLabel()
    m := try cb.NewLabel()
    e := try cb.NewLabel()
    h := try cb.NewLabel()
    done := try cb.NewLabel()
    try cb.BindLabel(s0)
    try E2(cb, ops.Op.LdInt, R(2), lumen.OpImm(1))
    try cb.BindLabel(m)
    try E2(cb, ops.Op.LdInt, R(3), lumen.OpImm(2))
    try E2(cb, ops.Op.LdInt, R(4), lumen.OpImm(3))
    try cb.BindLabel(e)
    _ = try cb.EmitJump(done)
    try cb.BindLabel(h)
    try E2(cb, ops.Op.GetPending, R(3), R(4))
    try cb.BindLabel(done)
    try E1(cb, ops.Op.Return, R(2))
    try cb.AddHandler(m, e, h, lumen.HandlerKind.Catch)
    try cb.AddHandler(s0, e, h, lumen.HandlerKind.Finally)
}

test "LV10 rejects bad ranges, crossing or misordered entries and handlers without GetPending" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    EmitNestedTry(mut cb).Must()
    var rec := cb.Build().Must()
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    inner := rec.handlers.Items()[0]
    outer := rec.handlers.Items()[1]
    Assert(inner.start_pc == 3 && inner.end_pc == 9 && inner.handler_pc == 11 && outer.start_pc == 0)

    // The outer entry listed first.
    rec.handlers.ItemsMut()[0] = outer
    rec.handlers.ItemsMut()[1] = inner
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.ExceptionTable))
    rec.handlers.ItemsMut()[0] = inner
    rec.handlers.ItemsMut()[1] = outer
    // Crossing ranges: [3, 11) against [0, 9).
    rec.handlers.ItemsMut()[0].end_pc = 11
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.ExceptionTable))
    rec.handlers.ItemsMut()[0].end_pc = 9
    // An empty range, and a range off instruction starts.
    rec.handlers.ItemsMut()[0].start_pc = 9
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.ExceptionTable))
    rec.handlers.ItemsMut()[0].start_pc = 4
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.ExceptionTable))
    rec.handlers.ItemsMut()[0].start_pc = 3
    // A handler that does not start with GetPending, and one off an instruction start.
    rec.handlers.ItemsMut()[0].handler_pc = 14
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.ExceptionTable))
    rec.handlers.ItemsMut()[0].handler_pc = 12
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.JumpTargets))
    // LV13: a handler before its range's end.
    rec.handlers.ItemsMut()[0].handler_pc = 3
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.BackEdges))
    rec.handlers.ItemsMut()[0].handler_pc = 11
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
}

test "LV13 rejects backward jumps other than Loop and a forward Loop" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var back := Strict(sys.arena)
    top := back.NewLabel().Must()
    back.BindLabel(top).Must()
    E2(mut back, ops.Op.LdInt, R(2), lumen.OpImm(1)).Must()
    _ = back.EmitCondJump(ops.Op.JmpTrue, 2, top).Must()
    E1(mut back, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &back.Build().Must(), &Alone), Rule.BackEdges))

    // Bytes: 0 Nop, 1 LdInt (h), 4 JmpTrue, 7 Loop (offset byte 8), 10 Return (x).
    var cb := Strict(sys.arena)
    h := cb.NewLabel().Must()
    x := cb.NewLabel().Must()
    E0(mut cb, ops.Op.Nop).Must()
    cb.BindLabel(h).Must()
    E2(mut cb, ops.Op.LdInt, R(2), lumen.OpImm(1)).Must()
    _ = cb.EmitCondJump(ops.Op.JmpTrue, 2, x).Must()
    EmitLoopTo(mut cb, h).Must()
    cb.BindLabel(x).Must()
    E1(mut cb, ops.Op.Return, R(2)).Must()
    var rec := cb.Build().Must()
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    Assert(rec.code.Items()[8] == 0xFA)
    rec.code.ItemsMut()[8] = 3
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.BackEdges))
}

test "LV13 rejects a Loop whose target does not dominate it, and a backward switch target" (sys: &System) {
    var v := Verifier.New(sys.arena)
    // Bytes: 0 JmpTrue r1 -> b, 3 LdInt (a), 6 LdInt (b), 9 JmpTrue r3 -> x, 12 Loop (offset
    // byte 13), 15 Return (x). Block b is reachable without a, so a does not dominate the Loop.
    var cb := Strict(sys.arena)
    b := cb.NewLabel().Must()
    x := cb.NewLabel().Must()
    _ = cb.EmitCondJump(ops.Op.JmpTrue, 1, b).Must()
    E2(mut cb, ops.Op.LdInt, R(2), lumen.OpImm(1)).Must()
    cb.BindLabel(b).Must()
    E2(mut cb, ops.Op.LdInt, R(3), lumen.OpImm(2)).Must()
    _ = cb.EmitCondJump(ops.Op.JmpTrue, 3, x).Must()
    EmitLoopTo(mut cb, b).Must()
    cb.BindLabel(x).Must()
    E1(mut cb, ops.Op.Return, R(2)).Must()
    var rec := cb.Build().Must()
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    Assert(rec.code.Items()[13] == 0xFA)
    rec.code.ItemsMut()[13] = 0xF7
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.BackEdges))

    var sw := Strict(sys.arena)
    top := sw.NewLabel().Must()
    out := sw.NewLabel().Must()
    sw.BindLabel(top).Must()
    E2(mut sw, ops.Op.LdInt, R(2), lumen.OpImm(0)).Must()
    cases := [lumen.PendingSwitchCase(is_str: false, int_key: 1, str_atom: 0, target_label: out)]
    k := sw.EmitSwitchTable(top, cases[..]).Must()
    E2(mut sw, ops.Op.SwitchInt, R(2), lumen.OpConst(k)).Must()
    sw.BindLabel(out).Must()
    E1(mut sw, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &sw.Build().Must(), &Alone), Rule.BackEdges))

    var fwd := Strict(sys.arena)
    end := fwd.NewLabel().Must()
    E2(mut fwd, ops.Op.LdInt, R(2), lumen.OpImm(0)).Must()
    fcases := [lumen.PendingSwitchCase(is_str: false, int_key: 1, str_atom: 0, target_label: end)]
    fk := fwd.EmitSwitchTable(end, fcases[..]).Must()
    E2(mut fwd, ops.Op.SwitchInt, R(2), lumen.OpConst(fk)).Must()
    fwd.BindLabel(end).Must()
    E1(mut fwd, ops.Op.Return, R(2)).Must()
    Assert(RuleOf(mut v, &fwd.Build().Must(), &Alone).IsNone())
}

test "LV14 rejects a hole written outside the TDZ set and an unchecked read of a hole" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var outside := Strict(sys.arena)
    outside.MarkTdzReg(0).Must()
    E1(mut outside, ops.Op.LdHole, R(3)).Must()
    E1(mut outside, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &outside.Build().Must(), &Alone), Rule.Tdz))

    var unchecked := Strict(sys.arena)
    unchecked.MarkTdzReg(0).Must()
    E1(mut unchecked, ops.Op.LdHole, R(2)).Must()
    EmitAdd(mut unchecked).Must()
    E1(mut unchecked, ops.Op.Return, R(3)).Must()
    Assert(Is(RuleOf(mut v, &unchecked.Build().Must(), &Alone), Rule.Tdz))

    var checked := Strict(sys.arena)
    checked.MarkTdzReg(0).Must()
    E1(mut checked, ops.Op.LdHole, R(2)).Must()
    EmitCheck(mut checked, 2).Must()
    EmitAdd(mut checked).Must()
    E1(mut checked, ops.Op.Return, R(3)).Must()
    Assert(Passes(mut v, &checked.Build().Must(), &Alone))
}

test "LV14 joins paths: a hole on one branch reaches the merge" (sys: &System) {
    var v := Verifier.New(sys.arena)
    for checked in [false, true] {
        var cb := Strict(sys.arena)
        cb.MarkTdzReg(0).Must()
        l := cb.NewLabel().Must()
        E1(mut cb, ops.Op.LdHole, R(2)).Must()
        _ = cb.EmitCondJump(ops.Op.JmpTrue, 1, l).Must()
        E2(mut cb, ops.Op.LdInt, R(2), lumen.OpImm(1)).Must()
        cb.BindLabel(l).Must()
        if checked {
            EmitCheck(mut cb, 2).Must()
        }
        E1(mut cb, ops.Op.Return, R(2)).Must()
        got := RuleOf(mut v, &cb.Build().Must(), &Alone)
        Assert(if checked { got.IsNone() && AtFixpoint(mut v) } else { Is(got, Rule.Tdz) })
    }
    // Without a Loop one round in block order reaches the fixpoint.
    Assert(v.flow.rounds == 1)
}

test "LV14 tracks moves: a hole moved out of the set is an error, a move inside it is followed" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var out := Strict(sys.arena)
    out.MarkTdzReg(0).Must()
    E1(mut out, ops.Op.LdHole, R(2)).Must()
    E2(mut out, ops.Op.Mov, R(4), R(2)).Must()
    E1(mut out, ops.Op.Return, R(4)).Must()
    Assert(Is(RuleOf(mut v, &out.Build().Must(), &Alone), Rule.Tdz))

    for checked in [false, true] {
        var cb := Strict(sys.arena)
        cb.MarkTdzReg(0).Must()
        cb.MarkTdzReg(1).Must()
        E1(mut cb, ops.Op.LdHole, R(2)).Must()
        E2(mut cb, ops.Op.Mov, R(3), R(2)).Must()
        if checked {
            EmitCheck(mut cb, 3).Must()
        }
        E1(mut cb, ops.Op.Return, R(3)).Must()
        got := RuleOf(mut v, &cb.Build().Must(), &Alone)
        Assert(if checked { got.IsNone() && AtFixpoint(mut v) } else { Is(got, Rule.Tdz) })
    }
}

test "LV14 rejects a hole captured by value, but not one captured in a cell" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    cb.MarkTdzReg(0).Must()
    f := cb.consts.AddFunction(3).Must()
    s := cb.AllocSlot(sem.SlotKind.Alloc).Must()
    // The hole in r2, and r4 a cell made from it, as the generator keeps a captured binding.
    E1(mut cb, ops.Op.LdHole, R(2)).Must()
    E2(mut cb, ops.Op.NewCell, R(4), R(2)).Must()
    E3(mut cb, ops.Op.CreateClosure, R(3), lumen.OpConst(f), lumen.OpSlot(s)).Must()
    E1(mut cb, ops.Op.Return, R(3)).Must()
    // `names` types r4 as a cell register, which a ParentCell capture must name (CellMap).
    cb.AddName(1, lumen.NamePlace.Cell, 4).Must()
    rec := cb.Build().Must()
    by_value := [lumen.CaptureDesc(kind: lumen.CaptureKind.Value, src_kind: lumen.CaptureSrc.ParentReg, index: 2)]
    Assert(Is(RuleOf(mut v, &rec, &Kids(caps: by_value[..])), Rule.Tdz))
    in_cell := [lumen.CaptureDesc(kind: lumen.CaptureKind.Cell, src_kind: lumen.CaptureSrc.ParentCell, index: 4)]
    Assert(Passes(mut v, &rec, &Kids(caps: in_cell[..])))
    other := [lumen.CaptureDesc(kind: lumen.CaptureKind.Value, src_kind: lumen.CaptureSrc.ParentReg, index: 1)]
    Assert(Passes(mut v, &rec, &Kids(caps: other[..])))
}

test "LV14 follows exception edges with the state before CheckTdz" (sys: &System) {
    var v := Verifier.New(sys.arena)
    for checked in [false, true] {
        var cb := Strict(sys.arena)
        cb.MarkTdzReg(0).Must()
        s := cb.NewLabel().Must()
        e := cb.NewLabel().Must()
        h := cb.NewLabel().Must()
        E1(mut cb, ops.Op.LdHole, R(2)).Must()
        cb.BindLabel(s).Must()
        EmitCheck(mut cb, 2).Must()
        cb.BindLabel(e).Must()
        E1(mut cb, ops.Op.Return, R(2)).Must()
        cb.BindLabel(h).Must()
        E2(mut cb, ops.Op.GetPending, R(3), R(4)).Must()
        if checked {
            EmitCheck(mut cb, 2).Must()
        }
        E1(mut cb, ops.Op.Return, R(2)).Must()
        cb.AddHandler(s, e, h, lumen.HandlerKind.Catch).Must()
        got := RuleOf(mut v, &cb.Build().Must(), &Alone)
        Assert(if checked { got.IsNone() && AtFixpoint(mut v) } else { Is(got, Rule.Tdz) })
    }
}

test "LV14's exception edge carries a hole that one block sets and clears again" (sys: &System) {
    var v := Verifier.New(sys.arena)
    // The try block LdInt r2; LdHole r2; LdInt r2 is one block whose in- and out-states hold no
    // hole, so only the state before its last instruction carries the hole to the handler.
    for checked in [false, true] {
        var cb := Strict(sys.arena)
        cb.MarkTdzReg(0).Must()
        s := cb.NewLabel().Must()
        e := cb.NewLabel().Must()
        h := cb.NewLabel().Must()
        cb.BindLabel(s).Must()
        E2(mut cb, ops.Op.LdInt, R(2), lumen.OpImm(0)).Must()
        E1(mut cb, ops.Op.LdHole, R(2)).Must()
        E2(mut cb, ops.Op.LdInt, R(2), lumen.OpImm(1)).Must()
        cb.BindLabel(e).Must()
        E1(mut cb, ops.Op.Return, R(2)).Must()
        cb.BindLabel(h).Must()
        E2(mut cb, ops.Op.GetPending, R(3), R(4)).Must()
        if checked {
            EmitCheck(mut cb, 2).Must()
        }
        E1(mut cb, ops.Op.Return, R(2)).Must()
        cb.AddHandler(s, e, h, lumen.HandlerKind.Catch).Must()
        got := RuleOf(mut v, &cb.Build().Must(), &Alone)
        Assert(if checked { got.IsNone() && AtFixpoint(mut v) } else { Is(got, Rule.Tdz) })
    }
}

test "LV14 reads an iteration record's run whole, and GetIterator writes it whole" (sys: &System) {
    var v := Verifier.New(sys.arena)
    // TDZ bit 3 is register 5, the last of the run r3..r5 that `rec` r3 names.
    for opened in [false, true] {
        var cb := Strict(sys.arena)
        cb.MarkTdzReg(3).Must()
        it := cb.AllocSlot(sem.SlotKind.Iter).Must()
        nx := cb.AllocSlot(sem.SlotKind.Iter).Must()
        E1(mut cb, ops.Op.LdHole, R(5)).Must()
        if opened {
            E3(mut cb, ops.Op.GetIterator, R(3), R(1), lumen.OpSlot(it)).Must()
        }
        E3(mut cb, ops.Op.IterNext, R(2), R(3), lumen.OpSlot(nx)).Must()
        E1(mut cb, ops.Op.Return, R(2)).Must()
        got := RuleOf(mut v, &cb.Build().Must(), &Alone)
        Assert(if opened { got.IsNone() && AtFixpoint(mut v) } else { Is(got, Rule.Tdz) })
    }
}

test "LV14 carries a hole around a Loop back to its header" (sys: &System) {
    var v := Verifier.New(sys.arena)
    for hole in [false, true] {
        var cb := Strict(sys.arena)
        cb.MarkTdzReg(0).Must()
        h := cb.NewLabel().Must()
        E2(mut cb, ops.Op.LdInt, R(2), lumen.OpImm(0)).Must()
        cb.BindLabel(h).Must()
        EmitAdd(mut cb).Must()
        if hole {
            E1(mut cb, ops.Op.LdHole, R(2)).Must()
        } else {
            E2(mut cb, ops.Op.LdInt, R(2), lumen.OpImm(1)).Must()
        }
        EmitLoopTo(mut cb, h).Must()
        got := RuleOf(mut v, &cb.Build().Must(), &Alone)
        Assert(if hole { Is(got, Rule.Tdz) } else { got.IsNone() && AtFixpoint(mut v) })
    }
}

// Three nested loops, each left from its header, whose innermost body checks and then re-holes
// register 2: h1 { h2 { h3 { CheckTdz r2; LdHole r2 } } }. A loop's exit sits before its body,
// so the hole leaves each loop only in the round after it crosses that loop's back edge: one
// round per back edge, inner to outer, and one more that carries it out of the outermost loop
// and grows no header.
EmitNestedLoops(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    try cb.MarkTdzReg(0)
    h1 := try cb.NewLabel()
    h2 := try cb.NewLabel()
    h3 := try cb.NewLabel()
    x1 := try cb.NewLabel()
    x2 := try cb.NewLabel()
    x3 := try cb.NewLabel()
    try E2(cb, ops.Op.LdInt, R(2), lumen.OpImm(0))
    try cb.BindLabel(h1)
    _ = try cb.EmitCondJump(ops.Op.JmpTrue, 1, x1)
    try cb.BindLabel(h2)
    _ = try cb.EmitCondJump(ops.Op.JmpTrue, 1, x2)
    try cb.BindLabel(h3)
    _ = try cb.EmitCondJump(ops.Op.JmpTrue, 1, x3)
    try EmitCheck(cb, 2)
    try E1(cb, ops.Op.LdHole, R(2))
    try EmitLoopTo(cb, h3)
    try cb.BindLabel(x3)
    try EmitLoopTo(cb, h2)
    try cb.BindLabel(x2)
    try EmitLoopTo(cb, h1)
    try cb.BindLabel(x1)
    try E1(cb, ops.Op.Return, R(1))
}

test "LV14 converges within the dominator tree's bound, and a record over its bound is rejected" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    EmitNestedLoops(mut cb).Must()
    rec := cb.Build().Must()
    Assert(Passes(mut v, &rec, &Alone))
    // Three nested loop headers: the bound is 3 + 2, and the hole needs a round per back edge
    // plus the one that leaves the outermost loop, d + 1, the most a record needs without moves
    // between TDZ registers.
    Assert(v.flow.bound == 5 && v.flow.rounds == 4)
    // The same graph held to fewer rounds than it needs is rejected under LV14.
    v.RunTdz(3) else {
        Assert(v.LastRejection().rule == Rule.Tdz)
        return
    }
    Assert(false)
}

// Fills `cfg` with a random forward graph of `n` blocks from `seed`: up to three forward
// successors per block and, now and then, an exception edge.
RandomForwardGraph(cfg: mut Cfg, n: int, seed: u64): OutOfMemory!void {
    try cfg.Reset(n)
    var x := seed
    for b in 0..n {
        try cfg.last_pc.Push(Trunc[u32](b))
        try cfg.succ_start.Push(Trunc[u32](cfg.succs.Len()))
        if b + 1 >= n {
            continue
        }
        x = x *% 6364136223846793005 +% 1442695040888963407
        degree := Trunc[int]((x >> 33) % 4)
        for _ in 0..degree {
            x = x *% 6364136223846793005 +% 1442695040888963407
            to := b + 1 + Trunc[int]((x >> 33) % Cast[u64](n - b - 1))
            try cfg.succs.Push(Trunc[u32](to))
        }
        if (x >> 20) % 7 == 0 {
            cfg.exc_target.ItemsMut()[b] = Trunc[u32](n - 1)
        }
    }
    try cfg.succ_start.Push(Trunc[u32](cfg.succs.Len()))
}

// Whether `b` is reachable from block 0 without passing through `skip` (none when skip is -1),
// by brute force over the forward graph.
ReachableAvoiding(cfg: &Cfg, b: int, skip: int, seen: mut List[bool]): OutOfMemory!bool {
    seen.Clear()
    for _ in 0..cfg.BlockCount() {
        try seen.Push(false)
    }
    if skip == 0 {
        return false
    }
    seen.ItemsMut()[0] = true
    // Blocks are in topological order: one sweep settles reachability.
    for u in 0..cfg.BlockCount() {
        if !seen.Items()[u] || u == skip {
            continue
        }
        for s in cfg.Successors(u) {
            if int(s) != skip {
                seen.ItemsMut()[int(s)] = true
            }
        }
        e := cfg.exc_target.Items()[u]
        if e != NoBlock && int(e) != skip {
            seen.ItemsMut()[int(e)] = true
        }
    }
    return seen.Items()[b]
}

test "the dominator tree and the reachable set agree with brute force on random forward graphs" (sys: &System) {
    var cfg := Cfg.New(sys.arena)
    var dom := DomTree.New(sys.arena)
    var seen := List[bool].New(sys.arena)
    for seed in 1..25 {
        n := 2 + Trunc[int](Cast[u64](seed) * 7 % 40)
        RandomForwardGraph(mut cfg, n, Cast[u64](seed)).Must()
        dom.Compute(&cfg).Must()
        cfg.MarkReachable().Must()
        for b in 0..n {
            reach := ReachableAvoiding(&cfg, b, -1, mut seen).Must()
            Assert(dom.Reachable(b) == reach && cfg.Reachable(b) == reach)
            if !reach {
                continue
            }
            for h in 0..n {
                want := h == b || !ReachableAvoiding(&cfg, b, h, mut seen).Must()
                Assert(dom.Dominates(h, b) == want)
            }
        }
    }
}

// One record with every structure the flow rules walk: a TDZ register, a try range holding a
// Loop and a switch, a closure site capturing the TDZ register by value, and a position table.
EmitRich(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    try cb.MarkTdzReg(0)
    ts := try cb.NewLabel()
    te := try cb.NewLabel()
    th := try cb.NewLabel()
    h := try cb.NewLabel()
    x := try cb.NewLabel()
    a := try cb.NewLabel()
    b := try cb.NewLabel()
    after := try cb.NewLabel()
    f := try cb.consts.AddFunction(9)
    alloc := try cb.AllocSlot(sem.SlotKind.Alloc)
    try cb.MarkSource(1, true)
    try E2(cb, ops.Op.LdInt, R(2), lumen.OpImm(0))
    try cb.BindLabel(ts)
    try E2(cb, ops.Op.LdInt, R(3), lumen.OpImm(1))
    try cb.BindLabel(h)
    try cb.MarkSource(2, true)
    try E3(cb, ops.Op.CreateClosure, R(4), lumen.OpConst(f), lumen.OpSlot(alloc))
    try EmitCheck(cb, 2)
    _ = try cb.EmitCondJump(ops.Op.JmpTrue, 1, x)
    try EmitLoopTo(cb, h)
    try cb.BindLabel(x)
    cases := [lumen.PendingSwitchCase(is_str: false, int_key: 1, str_atom: 0, target_label: a)]
    k := try cb.EmitSwitchTable(b, cases[..])
    try E2(cb, ops.Op.SwitchInt, R(3), lumen.OpConst(k))
    try cb.BindLabel(a)
    try E1(cb, ops.Op.LdHole, R(2))
    try cb.BindLabel(b)
    try cb.BindLabel(te)
    _ = try cb.EmitJump(after)
    try cb.BindLabel(th)
    try E2(cb, ops.Op.GetPending, R(3), R(4))
    try cb.BindLabel(after)
    try cb.MarkSource(3, true)
    try EmitCheck(cb, 2)
    try E1(cb, ops.Op.Return, R(2))
    try cb.AddHandler(ts, te, th, lumen.HandlerKind.Catch)
}

// Values a mutated table field takes: the edges of the code and of u32.
const FieldProbes: [7]u32 = [0, 1, 2, 7, 40, 0x7FFF_FFFF, 0xFFFF_FFFF]

test "G1: mutations of a record that reaches every flow rule are decided without a panic" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    EmitRich(mut cb).Must()
    var rec := cb.Build().Must()
    caps := [lumen.CaptureDesc(kind: lumen.CaptureKind.Value, src_kind: lumen.CaptureSrc.ParentReg, index: 2)]
    kids := Kids(caps: caps[..])
    Assert(Passes(mut v, &rec, &kids))
    Assert(v.flow.rounds >= 1)
    var rejected := 0
    probes := [u8(0), 1, 2, 0x7F, 0x80, 0xBF, 0xFA, 0xFD, lumen.PrefixWide, lumen.PrefixExtraWide]
    for i in 0..rec.code.Len() {
        orig := rec.code.Items()[i]
        for p in probes {
            rec.code.ItemsMut()[i] = p
            if RuleOf(mut v, &rec, &kids).IsSome() {
                rejected += 1
            } else {
                Assert(AtFixpoint(mut v))
            }
        }
        rec.code.ItemsMut()[i] = orig
    }
    h := rec.handlers.Items()[0]
    sw := rec.consts.entries.Items()[2]
    p0 := rec.positions.Items()[1]
    Assert(sw.tag == lumen.ConstTag.SwitchTable && rec.positions.Len() == 3)
    for fp in FieldProbes {
        rec.handlers.ItemsMut()[0].start_pc = fp
        _ = RuleOf(mut v, &rec, &kids)
        rec.handlers.ItemsMut()[0] = h
        rec.handlers.ItemsMut()[0].end_pc = fp
        _ = RuleOf(mut v, &rec, &kids)
        rec.handlers.ItemsMut()[0] = h
        rec.handlers.ItemsMut()[0].handler_pc = fp
        _ = RuleOf(mut v, &rec, &kids)
        rec.handlers.ItemsMut()[0] = h
        rec.consts.entries.ItemsMut()[2].u32_a = fp
        _ = RuleOf(mut v, &rec, &kids)
        rec.consts.entries.ItemsMut()[2] = sw
        rec.consts.entries.ItemsMut()[2].u32_b = fp
        _ = RuleOf(mut v, &rec, &kids)
        rec.consts.entries.ItemsMut()[2] = sw
        rec.positions.ItemsMut()[1].pc = fp
        _ = RuleOf(mut v, &rec, &kids)
        rec.positions.ItemsMut()[1] = p0
        rec.tdz_bitmap.ItemsMut()[0] = Trunc[u8](fp)
        _ = RuleOf(mut v, &rec, &kids)
        rec.tdz_bitmap.ItemsMut()[0] = 1
    }
    Assert(rejected > 0)
    Assert(Passes(mut v, &rec, &kids))
}
