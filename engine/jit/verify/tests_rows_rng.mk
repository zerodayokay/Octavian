// Why: BCE proof verification and IR mask checking must detect tampered proofs, missing masks, and bad graphs.
//
// What: 7 unit tests for CheckJ34 and CheckJ35 (plus INVARIANT RNG2 parse helpers).
//
// How: checks valid BCE proofs across all proof kinds, tampers intervals/variables/kinds/live checks,
// strips CageMask/IndexClamp/Word64ToInt32 nodes, tests wrong-proof bounds safety, and fuzzes bad proofs.

import helios
import helios_ir
import layout

// One loop with three checks, each removed by another proof: `a[i]` (induction: i < n = a.length), `b[x & 3]` on a
// length of 8 (intervals), `a[i - 1]` with i from 1 (ABCD). The loop's `Poll` gives the entry frame state hoisting
// needs. BOUND is the exit test's bound: v3 (the length) or v15 (argument 1, which makes `a[i]` hoisted instead).
const RngRowsText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = LoadField:U32 v1 #0x10 {0x200000000000000}
      v3 = Uint32ToInt32:I32 v2
      v14 = Param:T #0x5
      v15 = UnboxInt32:I32 v14
      v4 = ConstInt32:I32 #0x1
      v16 = ConstInt32:I32 #0x3
      v17 = ConstUint32:U32 #0x8
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v8 = Int32Lt:B v7, BOUND
      Branch v8 -> b2, b3
    b2 <- b1:
      v20 = Poll:- {0x0} @fs1
      v9 = CheckBounds:- v7, v2 !Bounds @fs0
      v18 = Int32And:I32 v15, v16
      v19 = CheckBounds:- v18, v17 !Bounds @fs0
      v13 = Int32Sub:I32 v7, v4
      v21 = CheckBounds:- v13, v2 !Bounds @fs0
      v10 = Int32Add:I32 v7, v4
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0]
    fs1 = 0 2 - - [v0, v0, v0, v0, v7]
    """

// A typed-array load behind the Cage's mask and clamp, its check on argument 0 against a length of 4 (no proof
// removes it: the index is any int32).
const RngMaskRowText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = ConstUint32:U32 #0x4
      v3 = ConstWord64:W #0x1000
      v4 = CageMask:W v3 #0xfffffffff
      v5 = Int32ToWord64:W v1
      v6 = Uint32ToWord64:W v2
      v7 = IndexClamp:W v5, v6
      v8 = CheckBounds:- v1, v2 !Bounds @fs0
      v9 = LoadTypedArray:W v4, v7 #0xc {0x100000000000}
      v10 = Word64ToInt32:I32 v9
      v11 = BoxInt32:T v10
      Return v11
    fs0 = 0 4 - - [v0, v0, v0, v0]
    """

// Elements accesses and a data-cage address: masked, and not.
const RngElementsText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = UnboxInt32:I32 v0
      v3 = Int32ToWord64:W v2
      v4 = ConstWord64:W #0x10
      v5 = IndexClamp:W v3, v4
      v6 = Word64ToInt32:I32 v5
      v7 = LoadElement:T v1, v6 #0x0 {0x100000000}
      v8 = CageMask:W v3 #0xfffffffff
      v9 = DataAddr:A v8
      v10 = LoadRaw:W v9
      Return v7
    """

// Parses `text` with BOUND replaced by `bound`.
RngParseRows(a: &Arena, text: str, bound: str): layout.CompileError!helios_ir.Graph from a {
    t := text.Replace(a, "BOUND", bound) else { fail layout.CompileError.Internal() }
    // INVARIANT RNG2: a test helper over fixed test graphs, which parse and satisfy the test preconditions; a failure is a test failure.
    return helios.ParseGraph(a, t) else { Panic("a test graph does not parse") }
}

// Parses `text`, which must parse.
RngParseText(a: &Arena, text: str): helios_ir.Graph from a {
    // INVARIANT RNG2: a test helper over fixed test graphs, which parse and satisfy the test preconditions; a failure is a test failure.
    return helios.ParseGraph(a, text) else { Panic("a test graph does not parse") }
}

// The proofs of `proofs` copied into a slice the test may tamper with.
RngCopy(a: &Arena, proofs: []helios.BceProof): layout.CompileError!mut []helios.BceProof from a {
    var out := a.Slice[helios.BceProof](proofs.Len()) else { fail layout.CompileError.Internal() }
    for i, p in proofs {
        out[i] = p
    }
    return out
}

// The position of the proof of kind `kind` in `proofs`.
RngProofOf(proofs: []helios.BceProof, kind: helios.BceProofKind): int {
    for i, p in proofs {
        if p.kind == kind {
            return i
        }
    }
    // INVARIANT RNG2: a test helper over fixed test graphs, which parse and satisfy the test preconditions; a failure is a test failure.
    Panic("no proof of that kind")
}

// True when J34's row finds the proof at `at`.
RngFinds(g: &helios_ir.Graph, proofs: []helios.BceProof, a: &Arena, at: int): layout.CompileError!bool {
    f := try CheckJ34(g, proofs, a) else { return false }
    return f.at == at
}

test "L7-10 J34: the recorded proofs of all three kinds and of a hoisted check re-check" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := try RngParseRows(a, RngRowsText, "v3")
    proofs := try helios.BceRun(a, mut g, helios.DefaultStepBudget)
    Assert(proofs.Len() == 3)
    _ = RngProofOf(proofs, helios.BceProofKind.Induction)
    _ = RngProofOf(proofs, helios.BceProofKind.Interval)
    _ = RngProofOf(proofs, helios.BceProofKind.Abcd)
    Assert((try CheckJ34(&g, proofs, a)).IsNone())
    try VerifyJ34(&g, proofs, a)
    var h := try RngParseRows(a, RngRowsText, "v15")
    hp := try helios.BceRun(a, mut h, helios.DefaultStepBudget)
    Assert(hp.Len() == 2)
    _ = RngProofOf(hp, helios.BceProofKind.Hoist)
    Assert((try CheckJ34(&h, hp, a)).IsNone())
}

test "L7-10 J34 catches a tampered proof: a narrowed interval, another variable, a relabelled kind, a live check" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := try RngParseRows(a, RngRowsText, "v3")
    proofs := try helios.BceRun(a, mut g, helios.DefaultStepBudget)
    iv := RngProofOf(proofs, helios.BceProofKind.Induction)
    itv := RngProofOf(proofs, helios.BceProofKind.Interval)
    ab := RngProofOf(proofs, helios.BceProofKind.Abcd)
    // An interval narrower than the index's real one.
    var t1 := try RngCopy(a, proofs)
    t1[itv].index = helios.Interval.Of(0, 1)
    Assert(try RngFinds(&g, t1[..], a, itv))
    // Intervals that do not prove the check.
    var t2 := try RngCopy(a, proofs)
    t2[itv].length = helios.Interval.Of(0, 8)
    Assert(try RngFinds(&g, t2[..], a, itv))
    // Proof 2 over a variable that is not the index's.
    var t3 := try RngCopy(a, proofs)
    t3[iv].iv = helios_ir.NoNode
    Assert(try RngFinds(&g, t3[..], a, iv))
    // ABCD's removal relabelled as proof 2: `i - 1` is no induction variable.
    var t4 := try RngCopy(a, proofs)
    t4[ab].kind = helios.BceProofKind.Induction
    Assert(try RngFinds(&g, t4[..], a, ab))
    // A record naming a check that was not removed.
    var h := try RngParseRows(a, RngRowsText, "v15")
    hp := try helios.BceRun(a, mut h, helios.DefaultStepBudget)
    var t5 := try RngCopy(a, hp)
    for i in 0..h.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&h, n) && h.Op(n) == helios_ir.Op.CheckBounds {
            t5[0].check = n
        }
    }
    Assert(try RngFinds(&h, t5[..], a, 0))
}

test "L7-10 J34 catches a removal no proof justifies and a graph changed under a proof" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // The hoisted variant keeps `a[i - 1]`: remove it by hand and record each kind of proof for it.
    var h := try RngParseRows(a, RngRowsText, "v15")
    hp := try helios.BceRun(a, mut h, helios.DefaultStepBudget)
    var kept := helios_ir.NoNode
    for i in 0..h.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&h, n) && h.Op(n) == helios_ir.Op.CheckBounds {
            kept = n
        }
    }
    Assert(kept != helios_ir.NoNode)
    block := h.NodeAt(kept).block
    try h.Remove(kept)
    for kind in [helios.BceProofKind.Interval, helios.BceProofKind.Induction, helios.BceProofKind.Abcd, helios.BceProofKind.Hoist] {
        var forged := a.Slice[helios.BceProof](hp.Len() + 1) else { Panic("no room") }
        for i, p in hp {
            forged[i] = p
        }
        forged[hp.Len()] = helios.BceProof(check: kept, block: block, kind: kind, index: helios.Interval.Const(0), length: helios.Interval.Const(1), iv: h.FirstPhi(1), hoisted: hp[0].hoisted)
        Assert(try RngFinds(&h, forged[..], a, hp.Len()))
    }
    // The hoisted guard made a plain Bounds check, or testing something else.
    hoist := RngProofOf(hp, helios.BceProofKind.Hoist)
    var h2 := try RngParseRows(a, RngRowsText, "v15")
    hp2 := try helios.BceRun(a, mut h2, helios.DefaultStepBudget)
    try h2.SetCheckKind(hp2[hoist].hoisted, helios_ir.CheckKind.Bounds)
    Assert(try RngFinds(&h2, hp2, a, hoist))
    var h3 := try RngParseRows(a, RngRowsText, "v15")
    hp3 := try helios.BceRun(a, mut h3, helios.DefaultStepBudget)
    try h3.SetInput(hp3[hoist].hoisted, 0, h3.Input(h3.Terminator(1), 0))
    Assert(try RngFinds(&h3, hp3, a, hoist))
    // After the pass, the loop's bound is no longer the length (proof 2's n <= len breaks, and the body's refinement
    // no longer matches its edge), or the masked operand is wider (proof 1's interval breaks).
    var g := try RngParseRows(a, RngRowsText, "v3")
    proofs := try helios.BceRun(a, mut g, helios.DefaultStepBudget)
    cond := g.Input(g.Terminator(1), 0)
    try g.SetInput(cond, 1, RngFirst(&g, helios_ir.Op.UnboxInt32))
    Assert(try RngFinds(&g, proofs, a, RngProofOf(proofs, helios.BceProofKind.Induction)))
    var g2 := try RngParseRows(a, RngRowsText, "v3")
    p2 := try helios.BceRun(a, mut g2, helios.DefaultStepBudget)
    try g2.SetImm(g2.Input(RngFirst(&g2, helios_ir.Op.Int32And), 1), 100)
    Assert(try RngFinds(&g2, p2, a, RngProofOf(p2, helios.BceProofKind.Interval)))
}

// The first live node of `g` whose op is `op`.
RngFirst(g: &helios_ir.Graph, op: helios_ir.Op): helios_ir.NodeId {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == op {
            return n
        }
    }
    // INVARIANT RNG2: a test helper over fixed test graphs, which parse and satisfy the test preconditions; a failure is a test failure.
    Panic("no such node in the test graph")
}

// The J35 finding of `g`'s kind, or none.
RngMaskKind(g: &helios_ir.Graph): ?J35Kind {
    f := CheckJ35(g) else { return none }
    return some(f.kind)
}

test "L7-10 J35: a masked access passes; an unclamped index, an unmasked offset, address or elements index is caught" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g := RngParseText(a, RngMaskRowText)
    Assert(CheckJ35(&g).IsNone())
    try VerifyJ35(&g)
    // The typed-array index without its clamp, then the offset without its mask.
    var noclamp := RngParseText(a, RngMaskRowText)
    load := RngFirst(&noclamp, helios_ir.Op.LoadTypedArray)
    try noclamp.SetInput(load, 1, RngFirst(&noclamp, helios_ir.Op.Int32ToWord64))
    Assert((RngMaskKind(&noclamp) else { J35Kind.Offset }) == J35Kind.Index && CheckJ35(&noclamp).IsSome())
    var nomask := RngParseText(a, RngMaskRowText)
    try nomask.SetInput(RngFirst(&nomask, helios_ir.Op.LoadTypedArray), 0, RngFirst(&nomask, helios_ir.Op.ConstWord64))
    Assert((RngMaskKind(&nomask) else { J35Kind.Index }) == J35Kind.Offset)
    // Elements and a data-cage address.
    e := RngParseText(a, RngElementsText)
    Assert(CheckJ35(&e).IsNone())
    var el := RngParseText(a, RngElementsText)
    try el.SetInput(RngFirst(&el, helios_ir.Op.LoadElement), 1, RngFirst(&el, helios_ir.Op.UnboxInt32))
    Assert((RngMaskKind(&el) else { J35Kind.Offset }) == J35Kind.Index)
    var da := RngParseText(a, RngElementsText)
    try da.SetInput(RngFirst(&da, helios_ir.Op.DataAddr), 0, RngFirst(&da, helios_ir.Op.Int32ToWord64))
    Assert((RngMaskKind(&da) else { J35Kind.Index }) == J35Kind.Offset)
    try VerifyJ35(&e)
}

// Runs the mask graph on index `idx` (argument 0's low 32 bits) over four typed elements 100 to 103 at offset 0x1000.
RngRunMask(a: &Arena, g: &helios_ir.Graph, idx: u64): layout.CompileError!helios.Outcome from a {
    var m := try helios.Model.New(a, 3, 1000)
    for k in 0..4 {
        try m.Write(helios.ModelClass.Typed, 0x1000, u64(Trunc[u32](k)), helios_ir.LocSet.Elements(12), 100 + u64(Trunc[u32](k)))
    }
    inputs := [u64(0), 0, 2, 0, idx, 0]
    return try helios.Run(a, g, inputs[..], mut m)
}

test "L7-10 J35's wrong-proof test: a check removed on a wrong proof leaves the access in its region" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    before := RngParseText(a, RngMaskRowText)
    var g := RngParseText(a, RngMaskRowText)
    // The check guards the access: index 100 exits before it.
    Assert((try RngRunMask(a, &before, 100)).check == helios_ir.CheckKind.Bounds)
    // A deliberately wrong removal: the index is any int32, the record claims [0, 3].
    check := RngFirst(&g, helios_ir.Op.CheckBounds)
    block := g.NodeAt(check).block
    try g.Remove(check)
    forged := [helios.BceProof(check: check, block: block, kind: helios.BceProofKind.Interval, index: helios.Interval.Of(0, 3), length: helios.Interval.Const(4), iv: helios_ir.NoNode, hoisted: helios_ir.NoNode)]
    Assert(try RngFinds(&g, forged[..], a, 0))
    Assert(CheckJ35(&g).IsNone())
    // Out-of-range indexes (100, 4, -1, 2^31) read element 0 through the clamp, never past the four elements; an
    // in-range one reads its own.
    zero := try RngRunMask(a, &g, 0)
    two := try RngRunMask(a, &g, 2)
    Assert(zero.kind == helios.OutcomeKind.Returned && two.kind == helios.OutcomeKind.Returned && !zero.Same(&two))
    for idx in [u64(100), 4, 0xFFFF_FFFF, 0x8000_0000] {
        o := try RngRunMask(a, &g, idx)
        Assert(o.kind == helios.OutcomeKind.Returned && o.Same(&zero))
    }
}

test "L7-10 J34 rejects malformed proofs without panicking (bad block, dead operand, reordered preheader, loop frame state)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := try RngParseRows(a, RngRowsText, "v3")
    proofs := try helios.BceRun(a, mut g, helios.DefaultStepBudget)
    iv := RngProofOf(proofs, helios.BceProofKind.Induction)
    itv := RngProofOf(proofs, helios.BceProofKind.Interval)
    // Out-of-range block id must yield a J34Finding, never an index panic.
    var bad_blk := try RngCopy(a, proofs)
    bad_blk[iv].block = 9999
    Assert(try RngFinds(&g, bad_blk[..], a, iv))
    // Deleting the check's length operand must be caught cleanly.
    var dead_len := try RngParseRows(a, RngRowsText, "v3")
    dp := try helios.BceRun(a, mut dead_len, helios.DefaultStepBudget)
    try dead_len.Remove(RngFirst(&dead_len, helios_ir.Op.ConstUint32))
    Assert(try RngFinds(&dead_len, dp, a, itv))
    // Hoisted guard followed by a preheader StoreField (side-effect reordering) must be rejected.
    var reord := try RngParseRows(a, RngRowsText, "v15")
    rp := try helios.BceRun(a, mut reord, helios.DefaultStepBudget)
    hi := RngProofOf(rp, helios.BceProofKind.Hoist)
    t0 := reord.Terminator(0)
    store := try reord.InsertBefore(t0, helios_ir.Op.StoreField, helios_ir.Rep.None, [RngFirst(&reord, helios_ir.Op.UnboxIndex), RngFirst(&reord, helios_ir.Op.ConstInt32)][..])
    try reord.SetImm(store, 0x10)
    Assert(try RngFinds(&reord, rp, a, hi))
    // Hoisted guard whose frame state holds a loop-body phi or a pending register must be rejected.
    var bad_fs := try RngParseRows(a, RngRowsText, "v15")
    bp := try helios.BceRun(a, mut bad_fs, helios.DefaultStepBudget)
    bhi := RngProofOf(bp, helios.BceProofKind.Hoist)
    hguard := bp[bhi].hoisted
    loop_phi := bad_fs.FirstPhi(1)
    p0 := RngFirst(&bad_fs, helios_ir.Op.Param)
    fs_loop := try bad_fs.InternFrameState(0, 2, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, loop_phi][..])
    try bad_fs.SetFrameState(hguard, fs_loop)
    Assert(try RngFinds(&bad_fs, bp, a, bhi))
    fs_pend := try bad_fs.InternFrameState(0, 2, helios_ir.NoFrameState, 0, [p0, p0, p0, p0, RngFirst(&bad_fs, helios_ir.Op.ConstInt32)][..])
    try bad_fs.SetFrameState(hguard, fs_pend)
    Assert(try RngFinds(&bad_fs, bp, a, bhi))
}

test "L7-10 J35 rejects removed, intermediate-dead, malformed, and cyclic mask/clamp nodes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // Removing CageMask or IndexClamp via Graph.Remove (DeadBlock) must still fail J35.
    var dead_mask := RngParseText(a, RngMaskRowText)
    try dead_mask.Remove(RngFirst(&dead_mask, helios_ir.Op.CageMask))
    Assert((RngMaskKind(&dead_mask) else { J35Kind.Index }) == J35Kind.Offset)
    var dead_clamp := RngParseText(a, RngMaskRowText)
    try dead_clamp.Remove(RngFirst(&dead_clamp, helios_ir.Op.IndexClamp))
    Assert((RngMaskKind(&dead_clamp) else { J35Kind.Offset }) == J35Kind.Index)
    // Removing intermediate Word64ToInt32 on LoadElement must fail J35.
    var dead_via := RngParseText(a, RngElementsText)
    try dead_via.Remove(RngFirst(&dead_via, helios_ir.Op.Word64ToInt32))
    Assert((RngMaskKind(&dead_via) else { J35Kind.Offset }) == J35Kind.Index)
    // Malformed 0-input Word64ToInt32 or cyclic Copy must fail cleanly without panicking or hanging.
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    base := try g.Add(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, helios_ir.NoInputs)
    w0 := try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, helios_ir.NoInputs)
    _ = try g.Add(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Tagged, [base, w0][..])
    _ = try g.SetReturn(b0, base)
    Assert((RngMaskKind(&g) else { J35Kind.Offset }) == J35Kind.Index)
    var cyc := helios_ir.Graph.New(a)
    cb := try cyc.AddBlock()
    c0 := try cyc.Add(cb, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, helios_ir.NoInputs)
    cp := try cyc.Add(cb, helios_ir.Op.Copy, helios_ir.Rep.Word64, [c0][..])
    try cyc.SetInput(cp, 0, cp)
    idx := try cyc.Add(cb, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [c0, c0][..])
    _ = try cyc.Add(cb, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Word64, [cp, idx][..])
    _ = try cyc.SetReturn(cb, c0)
    Assert((RngMaskKind(&cyc) else { J35Kind.Index }) == J35Kind.Offset)
    // Removing an intermediate Copy before a valid CageMask also fails J35.
    var dcopy := helios_ir.Graph.New(a)
    db := try dcopy.AddBlock()
    dc0 := try dcopy.Add(db, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, helios_ir.NoInputs)
    dmask := try dcopy.Add(db, helios_ir.Op.CageMask, helios_ir.Rep.Word64, [dc0][..])
    dcp := try dcopy.Add(db, helios_ir.Op.Copy, helios_ir.Rep.Word64, [dmask][..])
    _ = try dcopy.Add(db, helios_ir.Op.DataAddr, helios_ir.Rep.Addr, [dcp][..])
    _ = try dcopy.SetReturn(db, dc0)
    try dcopy.Remove(dcp)
    Assert((RngMaskKind(&dcopy) else { J35Kind.Index }) == J35Kind.Offset)
}
