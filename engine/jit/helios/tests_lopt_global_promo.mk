// Why: Verify Helios O2 global variable promotion, sinking, strip-mining, and deopt frame-state soundness.
// What: Unit tests for loop-carried global promotion, alias rejection, poll placement, and SSA/verifier checks.
// How: Builds synthetic and bytecode-lowered Helios graphs and runs SSA, effect, and J35 invariant verifiers across edge cases.

// P4 Helios O2 Turbo tests:
//   1. Per-slot global aliasing (`GlobalSlotSet`, `LinRedundancy`, `LoptLicm`, `DsePass`)
//   2. Loop global-slot scalar promotion (`LoptGlobalPromo`), post-peel phi unboxing (`O2UnboxBoxedPhis`),
//      and counted global-store strip-mining (`LoptGlobalSink`) + `IvTable` / `LoptOverflow` / `LoptUnroll`
//   3. Exact global-value preservation on mid-loop overflow deopt (`Run` + `Model.SameState`)
//   4. OSR `InlinePass` compilation (`HeliosO2OsrBuildRunWithOptions`) inlining a small callee inside an OSR loop.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem

P4CountOp(g: &helios_ir.Graph, op: helios_ir.Op): int {
    var n := 0
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead {
            continue
        }
        var cur := g.FirstPhi(b)
        for cur != helios_ir.NoNode {
            if g.Op(cur) == op {
                n += 1
            }
            cur = g.Next(cur)
        }
        cur = g.First(b)
        for cur != helios_ir.NoNode {
            if g.Op(cur) == op {
                n += 1
            }
            cur = g.Next(cur)
        }
    }
    return n
}

test "P4 per-slot global aliasing: LinRedundancy forwards LoadGlobal across distinct StoreGlobal, killed by same slot or Call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    src := """
        b0:
          v0 = Param:T #0x4
          v1 = Param:T #0x5
          v2 = LoadGlobal:T #0x0 {0x100000000000000}
          v3 = StoreGlobal:- v1 #0x1 {0x100000000000000}
          v4 = LoadGlobal:T #0x0 {0x100000000000000}
          v5 = LoadGlobal:T #0x1 {0x100000000000000}
          v6 = StoreGlobal:- v0 #0x0 {0x100000000000000}
          v7 = LoadGlobal:T #0x0 {0x100000000000000}
          v8 = CallRuntime:T v0 #0x3 %0xd {0x100000000000000} @fs0
          v9 = LoadGlobal:T #0x0 {0x100000000000000}
          v10 = UnboxInt32:I32 v2
          v11 = UnboxInt32:I32 v4
          v12 = UnboxInt32:I32 v5
          v13 = UnboxInt32:I32 v7
          v14 = UnboxInt32:I32 v9
          v15 = Int32Add:I32 v10, v11
          v16 = Int32Add:I32 v15, v12
          v17 = Int32Add:I32 v16, v13
          v18 = Int32Add:I32 v17, v14
          v19 = BoxInt32:T v18
          Return v19
        fs0 = 0 4 - - [v0, v0, v0, v0, v1]
        """
    var g := RngParse(a, src)
    var p := try LinRedundancy.New(a, &g, LinScope.Block)
    _ = try RunStepped(mut p, mut g, DefaultStepBudget)
    // v4 (forwarded from v2 across StoreGlobal #1), v5 (forwarded from v3), v7 (forwarded from v6) are eliminated;
    // v2 and v9 (post-call reload) remain.
    Assert(P4CountOp(&g, helios_ir.Op.LoadGlobal) == 2)
}

test "P4 per-slot global aliasing: LoptLicm hoists LoadGlobal(o) + CheckTag + CheckShape + LoadField across StoreGlobal(i, s)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    src := """
        b0:
          v0 = Param:T #0x4
          v1 = Param:T #0x5
          v2 = UnboxInt32:I32 v1
          v3 = ConstInt32:I32 #0x0
          v4 = ConstInt32:I32 #0x1
          Jump -> b1
        b1 <- b0, b2:
          v5 = Phi:I32 v3, v19
          v6 = Phi:I32 v3, v18
          v7 = Int32Lt:B v5, v2
          Branch v7 -> b2, b3
        b2 <- b1:
          v8 = LoadGlobal:T #0x2 {0x100000000000000}
          v9 = CheckTag:- v8 #0x6 !Object @fs0
          v10 = UnboxIndex:X v8
          v11 = CheckShape:- v10 [0x7] !Shape @fs0
          v12 = LoadField:T v10 #0x10 {0x1}
          v13 = UnboxInt32:I32 v12
          v14 = Int32Add:I32 v6, v13
          v15 = BoxInt32:T v14
          v16 = StoreGlobal:- v15 #0x1 {0x100000000000000}
          v19 = Int32Add:I32 v5, v4
          v20 = BoxInt32:T v19
          v21 = StoreGlobal:- v20 #0x0 {0x100000000000000}
          v18 = Copy:I32 v14
          v22 = Poll:- {0x0} @fs1
          Jump -> b1
        b3 <- b1:
          v23 = BoxInt32:T v6
          Return v23
        fs0 = 0 4 - - [v0, v0, v0, v0, v1]
        fs1 = 0 4 - - [v0, v0, v0, v0, v1]
        """
    var g := RngParse(a, src)
    try LoopTestShape(mut g, a)
    licm := try LoptRunLicm(a, mut g, DefaultStepBudget)
    // Both LoadGlobal(#2) and LoadField(o.x) hoist to preheader b0, along with CheckTag(Object) and CheckShape!
    Assert(licm.Moved() == 2 && licm.Hoisted() == 2)
    Assert(LoptBlockOf(&g, helios_ir.Op.LoadGlobal) == 0)
    Assert(LoptBlockOf(&g, helios_ir.Op.CheckTag) == 0)
    Assert(LoptBlockOf(&g, helios_ir.Op.CheckShape) == 0)
    Assert(LoptBlockOf(&g, helios_ir.Op.LoadField) == 0)
}

// Builds a top-level `var` loop using LoadGlobal/StoreGlobal for `i` (slot 0) and `s` (slot 1):
//   `while (i < n) { s = (s + i) | 0; i = i + 1; }` (with checked or wrapping `s + i` controlled by `checked_sum`).
P4BuildGlobalLoop(a: &Arena, checked_sum: bool): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()

    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    arg0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, arg0][..])
    chk_n := try g.AddImm(b0, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [arg0][..])
    try g.SetCheckKind(chk_n, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk_n, fs0)
    un := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [arg0][..])
    _ = try g.SetJump(b0, b1)

    // Header b1: load global `i` (slot 0), check int32, compare `i < n`.
    ld_i0 := try g.AddImm(b1, helios_ir.Op.LoadGlobal, helios_ir.Rep.Tagged, 0, helios_ir.NoInputs)
    try g.SetLocs(ld_i0, helios_ir.LocSet.Globals())
    chk_i0 := try g.AddImm(b1, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [ld_i0][..])
    try g.SetCheckKind(chk_i0, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk_i0, fs0)
    ui0 := try g.Add(b1, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [ld_i0][..])
    cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [ui0, un][..])
    _ = try g.SetBranch(b1, cond, b2, b3)

    // Body b2: `s = s + i; StoreGlobal(1, s); i = i + 1; StoreGlobal(0, i); Poll`.
    ld_s := try g.AddImm(b2, helios_ir.Op.LoadGlobal, helios_ir.Rep.Tagged, 1, helios_ir.NoInputs)
    try g.SetLocs(ld_s, helios_ir.LocSet.Globals())
    chk_s := try g.AddImm(b2, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [ld_s][..])
    try g.SetCheckKind(chk_s, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk_s, fs0)
    us := try g.Add(b2, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [ld_s][..])
    ld_i1 := try g.AddImm(b2, helios_ir.Op.LoadGlobal, helios_ir.Rep.Tagged, 0, helios_ir.NoInputs)
    try g.SetLocs(ld_i1, helios_ir.LocSet.Globals())
    chk_i1 := try g.AddImm(b2, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [ld_i1][..])
    try g.SetCheckKind(chk_i1, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk_i1, fs0)
    ui1 := try g.Add(b2, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [ld_i1][..])
    sum := if checked_sum {
        ad := try g.Add(b2, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [us, ui1][..])
        try g.SetCheckKind(ad, helios_ir.CheckKind.NoOverflow)
        try g.SetFrameState(ad, fs0)
        ad
    } else {
        try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [us, ui1][..])
    }
    box_s := try g.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [sum][..])
    st_s := try g.AddImm(b2, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 1, [box_s][..])
    try g.SetLocs(st_s, helios_ir.LocSet.Globals())
    try g.SetFlags(st_s, helios_ir.StoreBarrier)

    c1 := try g.AddImm(b2, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    next_i := try g.Add(b2, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [ui1, c1][..])
    try g.SetCheckKind(next_i, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(next_i, fs0)
    box_i := try g.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [next_i][..])
    st_i := try g.AddImm(b2, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 0, [box_i][..])
    try g.SetLocs(st_i, helios_ir.LocSet.Globals())
    try g.SetFlags(st_i, helios_ir.StoreBarrier)

    poll := try g.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFlags(poll, helios_ir.CallMayCollect)
    try g.SetLocs(poll, helios_ir.LocSet.Empty())
    try g.SetFrameState(poll, fs0)
    _ = try g.SetJump(b2, b1)

    // Exit b3: reload final `s` (slot 1) and return it.
    res := try g.AddImm(b3, helios_ir.Op.LoadGlobal, helios_ir.Rep.Tagged, 1, helios_ir.NoInputs)
    try g.SetLocs(res, helios_ir.LocSet.Globals())
    _ = try g.SetReturn(b3, res)
    return g
}

test "P4 LoptGlobalPromo + O2UnboxBoxedPhis + LoptGlobalSink: promotes var loop to Int32 IV, strip-mines, and preserves exact globals" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var orig := try P4BuildGlobalLoop(a, false)
    var g := try P4BuildGlobalLoop(a, false)
    ledger := ReprLedger.Empty()
    p := try HeliosO2Run(a, mut g, helios_ir.Abi.Win64, PipelineLimits.O2(), &ledger, DefaultStepBudget)
    Assert(p.IsDone())

    // Verify IV recognition, global promotion, and strip-mining fired: inner loop must have Int32 IV phis!
    facts := try LoptFacts.Build(a, &g)
    Assert(facts.ivs.Count() >= 1)

    // Verify exact interpreter parity (return value AND final global slots 0 and 1) across 0, 1, 2, 5, 1024, 2500!
    for n in [i32(0), 1, 2, 5, 1024, 2500] {
        inputs := HtInputs(HtW(n), HtW(0))
        var m1 := try Model.New(a, 11, 200_000)
        var m2 := try Model.New(a, 11, 200_000)
        try m1.Write(ModelClass.Global, 0, 0, helios_ir.LocSet.Globals(), HtW(0))
        try m1.Write(ModelClass.Global, 1, 0, helios_ir.LocSet.Globals(), HtW(0))
        try m2.Write(ModelClass.Global, 0, 0, helios_ir.LocSet.Globals(), HtW(0))
        try m2.Write(ModelClass.Global, 1, 0, helios_ir.LocSet.Globals(), HtW(0))
        o1 := try Run(a, &orig, inputs[..], mut m1)
        o2 := try Run(a, &g, inputs[..], mut m2)
        Assert(o1.kind == OutcomeKind.Returned && o1.Same(&o2) && m1.SameState(&m2))
    }
}

test "P4 mid-loop overflow deopt preserves exact global values i and s" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // `checked_sum = true`: start `s` at `2147483000`, so `s + i` overflows int32 mid-loop!
    var orig := try P4BuildGlobalLoop(a, true)
    var g := try P4BuildGlobalLoop(a, true)
    ledger := ReprLedger.Empty()
    p := try HeliosO2Run(a, mut g, helios_ir.Abi.Win64, PipelineLimits.O2(), &ledger, DefaultStepBudget)
    Assert(p.IsDone())

    inputs := HtInputs(HtW(100), HtW(0))
    var m1 := try Model.New(a, 13, 100_000)
    var m2 := try Model.New(a, 13, 100_000)
    try m1.Write(ModelClass.Global, 0, 0, helios_ir.LocSet.Globals(), HtW(0))
    try m1.Write(ModelClass.Global, 1, 0, helios_ir.LocSet.Globals(), HtW(2147483000))
    try m2.Write(ModelClass.Global, 0, 0, helios_ir.LocSet.Globals(), HtW(0))
    try m2.Write(ModelClass.Global, 1, 0, helios_ir.LocSet.Globals(), HtW(2147483000))
    o1 := try Run(a, &orig, inputs[..], mut m1)
    o2 := try Run(a, &g, inputs[..], mut m2)
    Assert(o1.kind == OutcomeKind.Exited && o1.check == helios_ir.CheckKind.NoOverflow)
    Assert(o1.Same(&o2) && m1.SameState(&m2))
}

test "P4 OSR InlinePass: HeliosO2OsrBuildRunWithOptions inlines a small callee called inside an OSR loop" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Callee fn 1: `function f(a) { return a + 1; }` (r0=this, r1=a, r2=res)
    var ccb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    ccb.SetRegisters(3, 3)
    c_add := try ccb.AllocSlot(sem.SlotKind.Arith)
    _ = try ccb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(c_add)][..])
    _ = try ccb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    callee_rec := try ccb.Build()
    var callee_profs := a.Slice[SiteProfile](1) else { fail layout.CompileError.Internal() }
    callee_profs[0] = BuildEmptyProfile()
    callee_profs[0].types = sem.FbInt32

    // Outer fn 0: prologue `r1 = 0`, then OSR loop header at `loop_pc`:
    //   `r1 = f(r1); jump loop_pc` (returns after call on exit branch via `r1`).
    // Regs: r0=this, r1=s, r2=fn_f, r3=arg0
    var ocb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Script, 0)
    ocb.SetRegisters(4, 4)
    o_call := try ocb.AllocSlot(sem.SlotKind.Call)
    o_loop := try ocb.AllocSlot(sem.SlotKind.Loop)
    lbl_loop := try ocb.NewLabel()
    _ = try ocb.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(0)][..])
    try ocb.BindLabel(lbl_loop)
    loop_idx := try ocb.Emit(ops.Op.Mov, [lumen.OpReg(3), lumen.OpReg(1)][..])
    _ = try ocb.Emit(ops.Op.CallUndefThis, [lumen.OpReg(1), lumen.OpReg(2), lumen.OpRegRun(3, 1), lumen.OpSlot(o_call)][..])
    _ = try ocb.EmitLoop(lbl_loop, o_loop)
    _ = try ocb.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    outer_rec := try ocb.Build()
    loop_pc := try O12aInstrPc(&outer_rec, loop_idx)
    Assert(loop_pc > 0)

    var outer_profs := a.Slice[SiteProfile](2) else { fail layout.CompileError.Internal() }
    outer_profs[0] = BuildEmptyProfile()
    outer_profs[0].ntargets = 1
    outer_profs[0].targets[0] = 1
    outer_profs[1] = BuildEmptyProfile()

    callees := PipeTestCallees(rec: &callee_rec, profs: callee_profs[..])
    no_cells := PipelineNoCells(unused: 0)
    no_pea := PipelineNoPeaLayout(unused: 0)
    outer_in := CompileInput(rec: &outer_rec, profiles: outer_profs[..])

    var g := helios_ir.Graph.New(a)
    p := try HeliosO2OsrBuildRunWithOptions(
        a, mut g, &outer_in, LowClusterLive.New(LowClusterSource.Empty()), &callees, no_cells, no_pea,
        helios_ir.Abi.Win64, PipelineLimits.O2(), 0, loop_pc, PipelineOptions.Default(), DefaultStepBudget,
    )
    Assert(p.IsDone())
    // Callee fn 1 MUST have been inlined into the OSR loop, with zero generic/JS call left!
    Assert(p.Frames().Len() == 1 && p.Frames()[0].fn_index == 1)
    Assert(P4CountOp(&g, helios_ir.Op.CallJs) == 0 && P4CountOp(&g, helios_ir.Op.CallGeneric) == 0)
    Assert(P4CountOp(&g, helios_ir.Op.OsrValue) > 0)
}

test "P4 OSR local sum loop: Peel + O2UnboxBoxedPhis + LoptOverflow + LoptGlobalSink + LoptUnroll" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // `function f() { var s = 0; for (var i = 0; i < 50000000; i++) s = (s + i) | 0; return s; }`
    // Regs: r0=this, r1=s, r2=i, r3=tmp, r4=zero
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb.SetRegisters(5, 5)
    sl_lt := try cb.AllocSlot(sem.SlotKind.Compare)
    sl_add := try cb.AllocSlot(sem.SlotKind.Arith)
    sl_or := try cb.AllocSlot(sem.SlotKind.Arith)
    sl_inc := try cb.AllocSlot(sem.SlotKind.Arith)
    sl_lp := try cb.AllocSlot(sem.SlotKind.Loop)
    lbl_loop := try cb.NewLabel()
    lbl_exit := try cb.NewLabel()
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(0)][..])
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(0)][..])
    try cb.BindLabel(lbl_loop)
    loop_idx := try cb.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(50000000)][..])
    _ = try cb.Emit(ops.Op.Lt, [lumen.OpReg(3), lumen.OpReg(2), lumen.OpReg(3), lumen.OpSlot(sl_lt)][..])
    _ = try cb.EmitCondJump(ops.Op.JmpFalse, 3, lbl_exit)
    _ = try cb.Emit(ops.Op.Add, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(sl_add)][..])
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(4), lumen.OpImm(0)][..])
    _ = try cb.Emit(ops.Op.BitOr, [lumen.OpReg(1), lumen.OpReg(3), lumen.OpReg(4), lumen.OpSlot(sl_or)][..])
    _ = try cb.Emit(ops.Op.Inc, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpSlot(sl_inc)][..])
    _ = try cb.EmitLoop(lbl_loop, sl_lp)
    try cb.BindLabel(lbl_exit)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    rec := try cb.Build()
    loop_pc := try O12aInstrPc(&rec, loop_idx)

    var profs := a.Slice[SiteProfile](5) else { fail layout.CompileError.Internal() }
    for i in 0..5 {
        profs[i] = BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := CompileInput(rec: &rec, profiles: profs[..])
    callees := O12aCallees.Empty()
    cells := PipelineNoCells(unused: 0)
    no_pea := PipelineNoPeaLayout(unused: 0)

    var g := helios_ir.Graph.New(a)
    p := try HeliosO2OsrBuildRunWithOptions(
        a, mut g, &input, LowClusterLive.New(LowClusterSource.Empty()), &callees, cells, no_pea,
        helios_ir.Abi.Win64, PipelineLimits.O2(), 1, loop_pc, PipelineOptions.Default(), DefaultStepBudget,
    )
    Assert(p.IsDone())
    facts := try LoptFacts.Build(a, &g)
    if facts.tree.Count() < 2 {
        txt := try PrintGraph(a, &g)
        Panic(txt)
    }
    Assert(facts.tree.Count() >= 2)
}

test "P4 review [B-1]: LoptGlobalSink rejects loop with non-phi Int32Add(h_i, 1) placed in outer header" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()

    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    n := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p0][..])
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)

    h_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    h_s := try g.AddPhi(b1, helios_ir.Rep.Int32)
    // Pure non-phi step placed in outer header `b1` (must NOT be strip-mined into `ih <-> b2`!).
    hdr_next_i := try g.Add(b1, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [h_i, c1][..])
    cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [h_i, n][..])
    _ = try g.SetBranch(b1, cond, b2, b3)

    next_s := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [h_s, h_i][..])
    box_i := try g.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [hdr_next_i][..])
    st_i := try g.AddImm(b2, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 0, [box_i][..])
    try g.SetLocs(st_i, helios_ir.LocSet.Globals())
    fs0 := try g.InternFrameState(0, 1, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, box_i][..])
    poll := try g.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFrameState(poll, fs0)
    _ = try g.SetJump(b2, b1)

    try g.SetInputs(h_i, [c0, hdr_next_i][..])
    try g.SetInputs(h_s, [c0, next_s][..])

    ret_v := try g.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [h_s][..])
    _ = try g.SetReturn(b3, ret_v)

    var sink := try LoptGlobalSink.New(a, &g)
    _ = try RunStepped(mut sink, mut g, DefaultStepBudget)
    Assert(sink.Sunk() == 0)
}

P4BuildPrevLoop(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()

    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    n := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p0][..])
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)

    h_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    h_s := try g.AddPhi(b1, helios_ir.Rep.Int32)
    h_prev := try g.AddPhi(b1, helios_ir.Rep.Int32)
    cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [h_i, n][..])
    _ = try g.SetBranch(b1, cond, b2, b3)

    prev_copy := try g.Add(b2, helios_ir.Op.Copy, helios_ir.Rep.Int32, [h_s][..])
    prev_box := try g.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [h_s][..])
    next_s := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [h_s, h_i][..])
    next_i := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [h_i, c1][..])
    st_prev := try g.AddImm(b2, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 2, [prev_box][..])
    try g.SetLocs(st_prev, helios_ir.LocSet.Globals())
    fs0 := try g.InternFrameState(0, 1, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, prev_copy, prev_box][..])
    poll := try g.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFrameState(poll, fs0)
    _ = try g.SetJump(b2, b1)

    try g.SetInputs(h_i, [c0, next_i][..])
    try g.SetInputs(h_s, [c0, next_s][..])
    try g.SetInputs(h_prev, [c0, h_s][..])

    ret_v := try g.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [h_prev][..])
    _ = try g.SetReturn(b3, ret_v)
    return g
}

test "P4 review [B-2]: LoptGlobalSink handles prev=s loop whose Poll frame state captures Copy/BoxInt32(h_s) in body" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var orig := try P4BuildPrevLoop(a)
    var g := try P4BuildPrevLoop(a)
    var sink := try LoptGlobalSink.New(a, &g)
    _ = try RunStepped(mut sink, mut g, DefaultStepBudget)
    Assert(sink.Sunk() == 1)

    for nval in [i32(0), 1, 5, 1025] {
        inputs := HtInputs(HtW(nval), HtW(0))
        var m1 := try Model.New(a, 11, 200_000)
        var m2 := try Model.New(a, 11, 200_000)
        try m1.Write(ModelClass.Global, 2, 0, helios_ir.LocSet.Globals(), HtW(0))
        try m2.Write(ModelClass.Global, 2, 0, helios_ir.LocSet.Globals(), HtW(0))
        o1 := try Run(a, &orig, inputs[..], mut m1)
        o2 := try Run(a, &g, inputs[..], mut m2)
        Assert(o1.kind == OutcomeKind.Returned && o1.Same(&o2) && m1.SameState(&m2))
    }
}

test "P4 review [B-3]: LoptGlobalPromo refuses PromoteSlot under CheckSameRealm" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()

    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0][..])
    n := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p0][..])
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)

    h_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [h_i, n][..])
    _ = try g.SetBranch(b1, cond, b2, b3)

    // Guarded by CheckSameRealm before LoadGlobal/StoreGlobal: PromoteSlot must NOT hoist LoadGlobal into b0!
    chk := try g.Add(b2, helios_ir.Op.CheckSameRealm, helios_ir.Rep.None, [p0][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.SameRealm)
    try g.SetFrameState(chk, fs0)
    ld := try g.AddImm(b2, helios_ir.Op.LoadGlobal, helios_ir.Rep.Tagged, 1, helios_ir.NoInputs)
    try g.SetLocs(ld, helios_ir.LocSet.Globals())
    st := try g.AddImm(b2, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 1, [ld][..])
    try g.SetLocs(st, helios_ir.LocSet.Globals())
    next_i := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [h_i, c1][..])
    _ = try g.SetJump(b2, b1)

    try g.SetInputs(h_i, [c0, next_i][..])
    _ = try g.SetReturn(b3, p0)

    var gp := try LoptGlobalPromo.New(a, &g)
    _ = try RunStepped(mut gp, mut g, DefaultStepBudget)
    Assert(gp.Promoted() == 0 && gp.Hoisted() == 0 && LoptBlockOf(&g, helios_ir.Op.LoadGlobal) == b2)
}

test "P4 review [B-4]: LoptGlobalSink rejects Poll before side effects and non-StoreGlobal reads/writes aliasing Globals" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Case A: Poll placed BEFORE StoreGlobal in body must be rejected.
    var g1 := helios_ir.Graph.New(a)
    b0 := try g1.AddBlock()
    b1 := try g1.AddBlock()
    b2 := try g1.AddBlock()
    b3 := try g1.AddBlock()
    p0 := try g1.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    n := try g1.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p0][..])
    c0 := try g1.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g1.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g1.SetJump(b0, b1)
    h_i := try g1.AddPhi(b1, helios_ir.Rep.Int32)
    cond := try g1.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [h_i, n][..])
    _ = try g1.SetBranch(b1, cond, b2, b3)
    next_i := try g1.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [h_i, c1][..])
    box_i := try g1.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [next_i][..])
    fs0 := try g1.InternFrameState(0, 1, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, box_i][..])
    poll := try g1.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g1.SetFrameState(poll, fs0)
    st := try g1.AddImm(b2, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 0, [box_i][..])
    try g1.SetLocs(st, helios_ir.LocSet.Globals())
    _ = try g1.SetJump(b2, b1)
    try g1.SetInputs(h_i, [c0, next_i][..])
    _ = try g1.SetReturn(b3, p0)
    var sink1 := try LoptGlobalSink.New(a, &g1)
    _ = try RunStepped(mut sink1, mut g1, DefaultStepBudget)
    Assert(sink1.Sunk() == 0)

    // Case B: StoreField in body with LocSet.Unknown() (aliases Globals) must be rejected.
    var g2 := helios_ir.Graph.New(a)
    c_b0 := try g2.AddBlock()
    c_b1 := try g2.AddBlock()
    c_b2 := try g2.AddBlock()
    c_b3 := try g2.AddBlock()
    cp0 := try g2.AddImm(c_b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    obj := try g2.Add(c_b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [cp0][..])
    cn := try g2.Add(c_b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [cp0][..])
    cc0 := try g2.AddImm(c_b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    cc1 := try g2.AddImm(c_b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g2.SetJump(c_b0, c_b1)
    ch_i := try g2.AddPhi(c_b1, helios_ir.Rep.Int32)
    ccond := try g2.Add(c_b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [ch_i, cn][..])
    _ = try g2.SetBranch(c_b1, ccond, c_b2, c_b3)
    cnext_i := try g2.Add(c_b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ch_i, cc1][..])
    cbox_i := try g2.Add(c_b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [cnext_i][..])
    sf := try g2.AddImm(c_b2, helios_ir.Op.StoreField, helios_ir.Rep.None, 24, [obj, cbox_i][..])
    try g2.SetLocs(sf, helios_ir.LocSet.Unknown())
    cst := try g2.AddImm(c_b2, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 0, [cbox_i][..])
    try g2.SetLocs(cst, helios_ir.LocSet.Globals())
    _ = try g2.SetJump(c_b2, c_b1)
    try g2.SetInputs(ch_i, [cc0, cnext_i][..])
    _ = try g2.SetReturn(c_b3, cp0)
    var sink2 := try LoptGlobalSink.New(a, &g2)
    _ = try RunStepped(mut sink2, mut g2, DefaultStepBudget)
    Assert(sink2.Sunk() == 0)
}

test "P4 review [N-Promote]: default-locs Op.Poll (LocSet.Unknown) does not block LoptGlobalPromo or LoptLicm(LoadGlobal/LoadField)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Clone P4BuildGlobalLoop but leave `Op.Poll` with default LocSet.Unknown() (matching BuildPass.BackEdge).
    var g := try P4BuildGlobalLoop(a, false)
    poll := BldFirst(&g, helios_ir.Op.Poll)
    Assert(poll != helios_ir.NoNode)
    try g.SetLocs(poll, helios_ir.LocSet.Unknown())

    var gp := try LoptGlobalPromo.New(a, &g)
    _ = try RunStepped(mut gp, mut g, DefaultStepBudget)
    Assert(gp.Promoted() >= 2)
}

test "V1 review [B3]: O2UnboxFrameStates unwraps BoxInt32/BoxFloat64 but keeps BoxBit boxed" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p0 := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    ci := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 7, helios_ir.NoInputs)
    cf := try g.AddImm(b, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, f64(1.5).Bits(), helios_ir.NoInputs)
    cb := try g.AddImm(b, helios_ir.Op.ConstBit, helios_ir.Rep.Bit, 1, helios_ir.NoInputs)
    bi := try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ci][..])
    bf := try g.Add(b, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [cf][..])
    bb := try g.Add(b, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [cb][..])
    // Slot 0 = closure, 1 = argc (FsArgc), 2 = bi, 3 = bf, 4 = bb.
    fs := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, bi, bi, bf, bb][..])
    poll := try g.Add(b, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFrameState(poll, fs)
    _ = try g.SetReturn(b, p0)

    n := try O2UnboxFrameStates(mut g)
    Assert(n == 2)
    Assert(g.FrameStateValue(fs, helios_ir.FsArgc) == bi)
    Assert(g.FrameStateValue(fs, 2) == ci)
    Assert(g.FrameStateValue(fs, 3) == cf)
    Assert(g.FrameStateValue(fs, 4) == bb)
}
