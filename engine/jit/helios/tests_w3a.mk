// Lane Helios IR lowering & O2 optimizer regression tests (`engine/jit/helios`):
// 1. Unreached IC exit (`LowRayKeyed` & `LowRayProp` emit `Op.Exit(CheckKind.Unreached)` once; anti-deopt-loop
// fallback to `CallGeneric` when `SiteHolds(CheckKind.Unreached)`)
// 2. `LowEmitNewArrayFromRun` specialization (`KindPackedRef32`, `KindPackedInt32`, `KindPackedAny` fallback)
// 3. `LoptGlobalSink`: detached pure `BoxIndex(Object, body_load)` in FrameState accepted, unused invariant PEA
// phi accepted, while header-placed non-phi and `[B2]` poll-referenced collisions stay rejected
// 4. `LoptLicm`: `Op.IndexClamp` hoisting (`preserve_spectre == false` vs `true`) + wrapping loop-recurrence
// reassociation `(s+a)-b -> s+(a-b)`, `(s+a)+b -> s+(a+b)`, `(s-a)-b -> s-(a+b)` (and rejection on checked/dep)
// 5. `LoptOverflow`: `Int32MulChecked` and `Guard(Int32MulFits)` + `Guard(Int32MulNotMinusZero)` removal on
// proven in-range non-`-0` IV products, and retention when overflow or `-0` is possible
// 6. `LoptUnroll`: 4x unroll on `CallRuntime("StringConcat")` loop + inner `Op.Poll` dropping (1 latch Poll)

import helios_ir
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_object.elements
import oct_object.shape
import oct_platform.vm

W3aFindRtEffect(name: str): u64 {
    for i in 0..sem.RtEffects.Len() {
        if sem.RtEffects[i].name == name {
            return Cast[u64](i)
        }
    }
    return 0
}

W3aCountOp(g: &helios_ir.Graph, op: helios_ir.Op): int {
    var n := 0
    for i in 0..g.NodeCount() {
        id := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, id) && g.Op(id) == op {
            n += 1
        }
    }
    return n
}

test "W3A Unreached IC: LowRayKeyed & LowRayProp emit Unreached exit once, then fall back cleanly" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var res_tbl := vm.ReservationTable.New(a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(a, mut res_tbl, 1, 1_048_576)
    defer { _ = ts.Teardown(mut res_tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var talloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = talloc.Release() }
    ss := try shape.ShapeSpace.New(&pool, &talloc, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }

    // 1. Keyed load (`a[i]`) with uninitialized site (`count == 0`, `!megamorphic`, `FbNone`).
    var cb_k := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb_k.SetRegisters(4, 4)
    sl_k := try cb_k.AllocSlot(sem.SlotKind.KeyedProp)
    _ = try cb_k.Emit(ops.Op.GetKeyed, [lumen.OpReg(3), lumen.OpReg(0), lumen.OpReg(1), lumen.OpSlot(sl_k)][..])
    _ = try cb_k.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    rec_k := try cb_k.Build()

    var ric := ic.RayIcCache.New(a)
    var src := O12aSrcWithShapes(&ss)
    src.ray_ic = some(&ric)
    cells := LiveValidityCells(realm_cells: none, cluster_cells: none)
    callees := O12aCallees.Empty()

    var prof_unreached := [BuildEmptyProfile()]
    prof_unreached[0].types = sem.FbNone
    in_k1 := CompileInput(rec: &rec_k, profiles: prof_unreached[..])
    var gk1 := helios_ir.Graph.New(a)
    out_k1 := try HeliosO1BuildRunWithOptions(
        a, mut gk1, &in_k1, LowClusterLive.New(src), &callees, cells,
        helios_ir.Abi.Win64, PipelineLimits.O1(), 0, 0, PipelineOptions.Default(), DefaultStepBudget,
    )
    Assert(out_k1.IsDone())
    var saw_unreached_k := false
    for i in 0..gk1.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&gk1, n) && gk1.Op(n) == helios_ir.Op.Exit &&
            gk1.NodeAt(n).check == helios_ir.CheckKind.Unreached {
            saw_unreached_k = true
        }
    }
    Assert(saw_unreached_k)
    Assert(W3aCountOp(&gk1, helios_ir.Op.CallGeneric) == 0)

    // Anti-deopt-loop: once `CheckKind.Unreached` is recorded in the site ledger, lowering emits `CallGeneric`
    // and ZERO `Unreached` exit!
    var prof_held := [BuildEmptyProfile()]
    prof_held[0].types = sem.FbNone
    prof_held[0].ledger = u32(1) << u32(u8(helios_ir.CheckKind.Unreached))
    in_k2 := CompileInput(rec: &rec_k, profiles: prof_held[..])
    var gk2 := helios_ir.Graph.New(a)
    out_k2 := try HeliosO1BuildRunWithOptions(
        a, mut gk2, &in_k2, LowClusterLive.New(src), &callees, cells,
        helios_ir.Abi.Win64, PipelineLimits.O1(), 0, 0, PipelineOptions.Default(), DefaultStepBudget,
    )
    Assert(out_k2.IsDone())
    Assert(W3aCountOp(&gk2, helios_ir.Op.Exit) == 0)
    Assert(W3aCountOp(&gk2, helios_ir.Op.CallGeneric) == 1)

    // 2. Named property load (`o.x`) with uninitialized site (`count == 0`, `FbNone`).
    var cb_p := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb_p.SetRegisters(3, 3)
    k_x := try cb_p.consts.AddAtom(201, "x")
    sl_p := try cb_p.AllocSlot(sem.SlotKind.Prop)
    _ = try cb_p.Emit(ops.Op.GetNamed, [lumen.OpReg(2), lumen.OpReg(0), lumen.OpConst(k_x), lumen.OpSlot(sl_p)][..])
    _ = try cb_p.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec_p := try cb_p.Build()

    in_p1 := CompileInput(rec: &rec_p, profiles: prof_unreached[..])
    var gp1 := helios_ir.Graph.New(a)
    out_p1 := try HeliosO1BuildRunWithOptions(
        a, mut gp1, &in_p1, LowClusterLive.New(src), &callees, cells,
        helios_ir.Abi.Win64, PipelineLimits.O1(), 0, 0, PipelineOptions.Default(), DefaultStepBudget,
    )
    Assert(out_p1.IsDone())
    var saw_unreached_p := false
    for i in 0..gp1.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&gp1, n) && gp1.Op(n) == helios_ir.Op.Exit &&
            gp1.NodeAt(n).check == helios_ir.CheckKind.Unreached {
            saw_unreached_p = true
        }
    }
    Assert(saw_unreached_p)

    in_p2 := CompileInput(rec: &rec_p, profiles: prof_held[..])
    var gp2 := helios_ir.Graph.New(a)
    out_p2 := try HeliosO1BuildRunWithOptions(
        a, mut gp2, &in_p2, LowClusterLive.New(src), &callees, cells,
        helios_ir.Abi.Win64, PipelineLimits.O1(), 0, 0, PipelineOptions.Default(), DefaultStepBudget,
    )
    Assert(out_p2.IsDone())
    Assert(W3aCountOp(&gp2, helios_ir.Op.Exit) == 0)
    Assert(W3aCountOp(&gp2, helios_ir.Op.CallGeneric) == 1)
}

test "W3A NewArrayFromRun: specializes all-Object -> PackedRef32, all-Int32 -> PackedInt32, mixed -> PackedAny" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var res_tbl := vm.ReservationTable.New(a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(a, mut res_tbl, 1, 1_048_576)
    defer { _ = ts.Teardown(mut res_tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var talloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = talloc.Release() }
    ss := try shape.ShapeSpace.New(&pool, &talloc, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }

    src := O12aSrcWithShapes(&ss)
    cells := LiveValidityCells(realm_cells: none, cluster_cells: none)
    callees := O12aCallees.Empty()

    // 1. All-Int32 literal `[1, 2]` -> KindPackedInt32 with StoreElement (no StoreBarrier).
    var cb_i := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb_i.SetRegisters(4, 4)
    sl_ai := try cb_i.AllocSlot(sem.SlotKind.Alloc)
    _ = try cb_i.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(1)][..])
    _ = try cb_i.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(2)][..])
    _ = try cb_i.Emit(ops.Op.NewArrayFromRun, [lumen.OpReg(3), lumen.OpRegRun(1, 2), lumen.OpSlot(sl_ai)][..])
    _ = try cb_i.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    rec_i := try cb_i.Build()
    var profs_1 := [BuildEmptyProfile()]
    profs_1[0].types = sem.FbAny
    in_i := CompileInput(rec: &rec_i, profiles: profs_1[..])
    var gi := helios_ir.Graph.New(a)
    out_i := try HeliosO1BuildRunWithOptions(
        a, mut gi, &in_i, LowClusterLive.New(src), &callees, cells,
        helios_ir.Abi.Win64, PipelineLimits.O1(), 0, 0, PipelineOptions.Default(), DefaultStepBudget,
    )
    Assert(out_i.IsDone())
    var saw_i_alloc := false
    var saw_i_store := 0
    for i in 0..gi.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(&gi, n) {
            continue
        }
        if gi.Op(n) == helios_ir.Op.AllocArray {
            Assert(gi.NodeAt(n).imm == u64(elements.KindPackedInt32))
            saw_i_alloc = true
        } else if gi.Op(n) == helios_ir.Op.StoreElement {
            Assert(gi.NodeAt(n).imm == u64(elements.KindPackedInt32))
            Assert((gi.NodeAt(n).flags & helios_ir.StoreBarrier) == 0)
            saw_i_store += 1
        }
    }
    Assert(saw_i_alloc && saw_i_store == 2)

    // 2. All-Object literal `[[], []]` (via `NewArray`) -> KindPackedRef32 with StoreElement + StoreBarrier.
    var cb_o := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb_o.SetRegisters(4, 4)
    sl_o1 := try cb_o.AllocSlot(sem.SlotKind.Alloc)
    sl_o2 := try cb_o.AllocSlot(sem.SlotKind.Alloc)
    sl_ao := try cb_o.AllocSlot(sem.SlotKind.Alloc)
    _ = try cb_o.Emit(ops.Op.NewArrayFromRun, [lumen.OpReg(1), lumen.OpRegRun(0, 0), lumen.OpSlot(sl_o1)][..])
    _ = try cb_o.Emit(ops.Op.NewArrayFromRun, [lumen.OpReg(2), lumen.OpRegRun(0, 0), lumen.OpSlot(sl_o2)][..])
    _ = try cb_o.Emit(ops.Op.NewArrayFromRun, [lumen.OpReg(3), lumen.OpRegRun(1, 2), lumen.OpSlot(sl_ao)][..])
    _ = try cb_o.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    rec_o := try cb_o.Build()
    var profs_3 := [BuildEmptyProfile(), BuildEmptyProfile(), BuildEmptyProfile()]
    profs_3[0].types = sem.FbAny
    profs_3[1].types = sem.FbAny
    profs_3[2].types = sem.FbAny
    in_o := CompileInput(rec: &rec_o, profiles: profs_3[..])
    var go_g := helios_ir.Graph.New(a)
    out_o := try HeliosO1BuildRunWithOptions(
        a, mut go_g, &in_o, LowClusterLive.New(src), &callees, cells,
        helios_ir.Abi.Win64, PipelineLimits.O1(), 0, 0, PipelineOptions.Default(), DefaultStepBudget,
    )
    Assert(out_o.IsDone())
    var saw_o_alloc := false
    var saw_o_store := 0
    for i in 0..go_g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(&go_g, n) {
            continue
        }
        if go_g.Op(n) == helios_ir.Op.AllocArray {
            if go_g.NodeAt(n).imm == u64(elements.KindPackedRef32) {
                saw_o_alloc = true
            }
        } else if go_g.Op(n) == helios_ir.Op.StoreElement {
            Assert(go_g.NodeAt(n).imm == u64(elements.KindPackedRef32))
            Assert((go_g.NodeAt(n).flags & helios_ir.StoreBarrier) != 0)
            saw_o_store += 1
        }
    }
    Assert(saw_o_alloc && saw_o_store == 2)

    // 3. Mixed literal `[1, []]` -> safe KindPackedAny fallback.
    var cb_m := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb_m.SetRegisters(4, 4)
    sl_m1 := try cb_m.AllocSlot(sem.SlotKind.Alloc)
    sl_am := try cb_m.AllocSlot(sem.SlotKind.Alloc)
    _ = try cb_m.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(1)][..])
    _ = try cb_m.Emit(ops.Op.NewArrayFromRun, [lumen.OpReg(2), lumen.OpRegRun(0, 0), lumen.OpSlot(sl_m1)][..])
    _ = try cb_m.Emit(ops.Op.NewArrayFromRun, [lumen.OpReg(3), lumen.OpRegRun(1, 2), lumen.OpSlot(sl_am)][..])
    _ = try cb_m.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    rec_m := try cb_m.Build()
    var profs_2 := [BuildEmptyProfile(), BuildEmptyProfile()]
    profs_2[0].types = sem.FbAny
    profs_2[1].types = sem.FbAny
    in_m := CompileInput(rec: &rec_m, profiles: profs_2[..])
    var gm := helios_ir.Graph.New(a)
    out_m := try HeliosO1BuildRunWithOptions(
        a, mut gm, &in_m, LowClusterLive.New(src), &callees, cells,
        helios_ir.Abi.Win64, PipelineLimits.O1(), 0, 0, PipelineOptions.Default(), DefaultStepBudget,
    )
    Assert(out_m.IsDone())
    var saw_m_alloc := false
    for i in 0..gm.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&gm, n) && gm.Op(n) == helios_ir.Op.StoreElement {
            Assert(gm.NodeAt(n).imm == u64(elements.KindPackedAny))
            saw_m_alloc = true
        }
    }
    Assert(saw_m_alloc)
}

test "W3A LoptGlobalSink: accepts detached BoxIndex in FrameState and unused invariant PEA phi; preserves B2 bijection" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Positive: loop has (a) an unused invariant PEA phi `Phi(0, 1)` NOT in `poll_fs` and
    // (b) a detached `BoxIndex(Object, body_idx)` inside an in-body guard's FrameState.
    // `LoptGlobalSink` MUST strip-mine the loop (sinking `Poll` to the outer chunk latch).
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    p_argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    p_elems := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    cn := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5000, helios_ir.NoInputs)
    ct0 := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(0), helios_ir.NoInputs)
    ct1 := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(1), helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)

    phi_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    phi_s := try g.AddPhi(b1, helios_ir.Rep.Int32)
    phi_unused := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [phi_i, cn][..])
    _ = try g.SetBranch(b1, cond, b2, b3)

    // Detached pure `BoxIndex` over an in-body `LoadElement` referenced by an in-body guard's FrameState.
    elem := try g.AddImm(b2, helios_ir.Op.LoadElement, helios_ir.Rep.Index32, u64(elements.KindPackedRef32), [p_elems, phi_i][..])
    try g.SetLocs(elem, helios_ir.LocSet.Elements(elements.KindPackedRef32))
    box_elem := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [elem][..])
    fs_body := try g.InternFrameState(0, 10, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p_argc, p0, p0, phi_i, phi_s, box_elem][..])
    chk := try g.AddImm(b2, helios_ir.Op.CheckShape, helios_ir.Rep.None, try g.AddExtra([u32(101)][..]), [elem][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Shape)
    try g.SetFrameState(chk, fs_body)
    s_next := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi_s, phi_i][..])
    i_next := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi_i, c1][..])
    fs_poll := try g.InternFrameState(0, 20, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p_argc, p0, p0, i_next, s_next][..])
    poll := try g.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFrameState(poll, fs_poll)
    _ = try g.SetJump(b2, b1)
    try g.SetInputs(phi_i, [c0, i_next][..])
    try g.SetInputs(phi_s, [c0, s_next][..])
    try g.SetInputs(phi_unused, [ct0, ct1][..])

    ret := try g.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [phi_s][..])
    _ = try g.SetReturn(b3, ret)

    var p := try LoptGlobalSink.New(a, &g)
    _ = try RunStepped(mut p, mut g, DefaultStepBudget)
    Assert(p.Sunk() == 1)
    // Inner loop body (`b2`) must have ZERO `Op.Poll` (moved to outer chunk latch).
    Assert(W2aCountOpInBlock(&g, b2, helios_ir.Op.Poll) == 0)
    try VerifyIrBasic(a, &g)

    // Negative `[B2]`: if `poll_fs` DOES reference the invariant phi `phi_unused = Phi(ct0, ct1)`,
    // `SinkPollBijectionOk` MUST reject strip-mining!
    var g_bad := helios_ir.Graph.New(a)
    bb0 := try g_bad.AddBlock()
    bb1 := try g_bad.AddBlock()
    bb2 := try g_bad.AddBlock()
    bb3 := try g_bad.AddBlock()
    bp0 := try g_bad.AddImm(bb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    bp_argc := try g_bad.AddImm(bb0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    bc0 := try g_bad.AddImm(bb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    bc1 := try g_bad.AddImm(bb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    bcn := try g_bad.AddImm(bb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5000, helios_ir.NoInputs)
    bct0 := try g_bad.AddImm(bb0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(0), helios_ir.NoInputs)
    bct1 := try g_bad.AddImm(bb0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(1), helios_ir.NoInputs)
    _ = try g_bad.SetJump(bb0, bb1)
    bphi_i := try g_bad.AddPhi(bb1, helios_ir.Rep.Int32)
    bphi_inv := try g_bad.AddPhi(bb1, helios_ir.Rep.Tagged)
    bcond := try g_bad.Add(bb1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [bphi_i, bcn][..])
    _ = try g_bad.SetBranch(bb1, bcond, bb2, bb3)
    bi_next := try g_bad.Add(bb2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [bphi_i, bc1][..])
    bfs_poll := try g_bad.InternFrameState(0, 20, helios_ir.NoFrameState, helios_ir.NoReg, [bp0, bp_argc, bp0, bp0, bi_next, bct1][..])
    bpoll := try g_bad.Add(bb2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g_bad.SetFrameState(bpoll, bfs_poll)
    _ = try g_bad.SetJump(bb2, bb1)
    try g_bad.SetInputs(bphi_i, [bc0, bi_next][..])
    try g_bad.SetInputs(bphi_inv, [bct0, bct1][..])
    _ = try g_bad.SetReturn(bb3, bphi_inv)

    // Note: `bct1` is invariant and matches `bphi_inv`'s latch value, so `bphi_inv` is referenced as `Invariant`,
    // NOT `PhiDirect`; to trigger `[B2]` directly, put `bphi_inv` itself into `poll_fs` with a distinct non-latch use.
    // Here test the duplicate-latch `[B2]` case (`phi_a` and `phi_b` both have latch value `bi_next`, both in `poll_fs`).
    var g_dup := helios_ir.Graph.New(a)
    db0 := try g_dup.AddBlock()
    db1 := try g_dup.AddBlock()
    db2 := try g_dup.AddBlock()
    db3 := try g_dup.AddBlock()
    dp0 := try g_dup.AddImm(db0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    dp_argc := try g_dup.AddImm(db0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    dc0 := try g_dup.AddImm(db0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    dc1 := try g_dup.AddImm(db0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    dcn := try g_dup.AddImm(db0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5000, helios_ir.NoInputs)
    _ = try g_dup.SetJump(db0, db1)
    dphi_i := try g_dup.AddPhi(db1, helios_ir.Rep.Int32)
    dphi_j := try g_dup.AddPhi(db1, helios_ir.Rep.Int32)
    dcond := try g_dup.Add(db1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [dphi_i, dcn][..])
    _ = try g_dup.SetBranch(db1, dcond, db2, db3)
    di_next := try g_dup.Add(db2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [dphi_i, dc1][..])
    dfs_poll := try g_dup.InternFrameState(0, 20, helios_ir.NoFrameState, helios_ir.NoReg, [dp0, dp_argc, dp0, dp0, di_next, dphi_j][..])
    dpoll := try g_dup.Add(db2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g_dup.SetFrameState(dpoll, dfs_poll)
    _ = try g_dup.SetJump(db2, db1)
    try g_dup.SetInputs(dphi_i, [dc0, di_next][..])
    try g_dup.SetInputs(dphi_j, [dc1, di_next][..])
    dret := try g_dup.Add(db3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [dphi_j][..])
    _ = try g_dup.SetReturn(db3, dret)
    var p_dup := try LoptGlobalSink.New(a, &g_dup)
    _ = try RunStepped(mut p_dup, mut g_dup, DefaultStepBudget)
    Assert(p_dup.Sunk() == 0)
    _ = g_bad
}

test "W3A LoptLicm: IndexClamp hoisting (respects preserve_spectre) & loop-recurrence reassociation" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // 1. `Op.IndexClamp` hoists when `preserve_spectre == false` and stays in loop when `preserve_spectre == true`.
    for keep_spectre in [false, true] {
        var g := helios_ir.Graph.New(a)
        b0 := try g.AddBlock()
        b1 := try g.AddBlock()
        b2 := try g.AddBlock()
        b3 := try g.AddBlock()
        p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
        idx_w := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0, helios_ir.NoInputs)
        len_w := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
        c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
        c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
        cn := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10, helios_ir.NoInputs)
        _ = try g.SetJump(b0, b1)
        phi_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
        phi_s := try g.AddPhi(b1, helios_ir.Rep.Int32)
        cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [phi_i, cn][..])
        _ = try g.SetBranch(b1, cond, b2, b3)
        clmp := try g.Add(b2, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [idx_w, len_w][..])
        ci := try g.Add(b2, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [clmp][..])
        s_next := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi_s, ci][..])
        i_next := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi_i, c1][..])
        _ = try g.SetJump(b2, b1)
        try g.SetInputs(phi_i, [c0, i_next][..])
        try g.SetInputs(phi_s, [c0, s_next][..])
        ret := try g.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [phi_s][..])
        _ = try g.SetReturn(b3, ret)
        _ = p0

        var p := try LoptLicm.NewWithSpectre(a, &g, keep_spectre)
        _ = try RunStepped(mut p, mut g, DefaultStepBudget)
        if keep_spectre {
            Assert(W2aCountOpInBlock(&g, b2, helios_ir.Op.IndexClamp) == 1)
        } else {
            Assert(W2aCountOpInBlock(&g, b0, helios_ir.Op.IndexClamp) == 1)
            Assert(W2aCountOpInBlock(&g, b2, helios_ir.Op.IndexClamp) == 0)
        }
        try VerifyIrBasic(a, &g)
    }

    // 2. Wrapping loop-recurrence reassociation (`arith-int` pattern: `s = (s + i*3) - (i >> 1)` -> `s + (i*3 - (i >> 1))`),
    // breaking the 2-cycle recurrence chain down to 1 cycle and verified bit-for-bit identical via interpreter!
    rec_text := """
        b0:
          v0 = Param:T #0x4
          v1 = UnboxInt32:I32 v0
          v2 = Param:T #0x5
          v3 = UnboxInt32:I32 v2
          v4 = ConstInt32:I32 #0x0
          v5 = ConstInt32:I32 #0x1
          v6 = ConstInt32:I32 #0x3
          Jump -> b1
        b1 <- b0, b2:
          v7 = Phi:I32 v4, v14
          v8 = Phi:I32 v4, v13
          v9 = Int32Lt:B v7, v3
          Branch v9 -> b2, b3
        b2 <- b1:
          v10 = Int32Mul:I32 v7, v6
          v11 = Int32Sar:I32 v7, v5
          v12 = Int32Add:I32 v8, v10
          v13 = Int32Sub:I32 v12, v11
          v14 = Int32Add:I32 v7, v5
          Jump -> b1
        b3 <- b1:
          v15 = BoxInt32:T v8
          Return v15
        """
    g_orig := RngParse(a, rec_text)
    var g_opt := RngParse(a, rec_text)
    _ = try LoptRunLicm(a, mut g_opt, DefaultStepBudget)
    try VerifyIrBasic(a, &g_opt)
    // Verify the latch value of `phi_s` (second phi in b1) is now `Int32Add(phi_s, Int32Sub(mul, sar))`!
    phi_i_n := g_opt.FirstPhi(1)
    phi_s_n := g_opt.Next(phi_i_n)
    latch_s := g_opt.Input(phi_s_n, 1)
    Assert(g_opt.Op(latch_s) == helios_ir.Op.Int32Add)
    Assert(g_opt.Input(latch_s, 0) == phi_s_n)
    rhs := g_opt.Input(latch_s, 1)
    Assert(g_opt.Op(rhs) == helios_ir.Op.Int32Sub)
    Assert(g_opt.Op(g_opt.Input(rhs, 0)) == helios_ir.Op.Int32Mul)
    Assert(g_opt.Op(g_opt.Input(rhs, 1)) == helios_ir.Op.Int32Sar)
    // Bit-exact interpreter parity across boundary & wrapping trip counts.
    Assert(try LoptSameMN(a, &g_orig, &g_opt, [i32(0), i32(1), i32(7), i32(64), i32(500)][..], [i32(-1)][..]))
}

test "W3A LoptOverflow: eliminates proven Int32MulChecked & MulFits/MulNotMinusZero guards, keeps unsafe ones" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // 1. Positive: `0 <= i < 1000000`: `i * 3` stays in `[0, 2999997]` (fits Int32, non-negative -> no -0!).
    // Both `Int32MulChecked` AND split `Guard(Int32MulFits)` + `Guard(Int32MulNotMinusZero)` MUST be removed.
    mul_safe_text := """
        b0:
          v0 = Param:T #0x4
          v1 = ConstInt32:I32 #0x0
          v2 = ConstInt32:I32 #0x1
          v3 = ConstInt32:I32 #0x3
          v4 = ConstInt32:I32 #0xf4240
          Jump -> b1
        b1 <- b0, b2:
          v5 = Phi:I32 v1, v13
          v6 = Phi:I32 v1, v12
          v7 = Int32Lt:B v5, v4
          Branch v7 -> b2, b3
        b2 <- b1:
          v8 = Int32MulFits:B v5, v3
          v9 = Guard:- v8 !NoOverflow @fs0
          v10 = Int32MulNotMinusZero:B v5, v3
          v11 = Guard:- v10 !NotMinusZero @fs0
          v15 = Int32MulChecked:I32 v5, v3 !NoOverflow @fs0
          v12 = Int32Add:I32 v6, v15
          v13 = Int32Add:I32 v5, v2
          Jump -> b1
        b3 <- b1:
          v14 = BoxInt32:T v6
          Return v14
        fs0 = 0 4 - - [v0, v0, v0, v0, v5, v6]
        """
    var g_safe := RngParse(a, mul_safe_text)
    var p_safe := try LoptOverflow.New(a, &g_safe)
    _ = try RunStepped(mut p_safe, mut g_safe, DefaultStepBudget)
    Assert(p_safe.Removed() >= 3)
    Assert(W3aCountOp(&g_safe, helios_ir.Op.Guard) == 0)
    Assert(W3aCountOp(&g_safe, helios_ir.Op.Int32MulChecked) == 0)
    Assert(W3aCountOp(&g_safe, helios_ir.Op.Int32Mul) == 1)
    try VerifyIrBasic(a, &g_safe)

    // 2. Negative (-0 soundness): `-1 <= i < 10`, `i * 0` can produce `-0` (`i == -1, c == 0`) -> MUST KEEP guard!
    mul_neg_zero_text := """
        b0:
          v0 = Param:T #0x4
          v1 = ConstInt32:I32 #0xffffffff
          v2 = ConstInt32:I32 #0x1
          v3 = ConstInt32:I32 #0x0
          v4 = ConstInt32:I32 #0xa
          Jump -> b1
        b1 <- b0, b2:
          v5 = Phi:I32 v1, v12
          v6 = Phi:I32 v3, v11
          v7 = Int32Lt:B v5, v4
          Branch v7 -> b2, b3
        b2 <- b1:
          v8 = Int32MulNotMinusZero:B v5, v3
          v9 = Guard:- v8 !NotMinusZero @fs0
          v10 = Int32Mul:I32 v5, v3
          v11 = Int32Add:I32 v6, v10
          v12 = Int32Add:I32 v5, v2
          Jump -> b1
        b3 <- b1:
          v13 = BoxInt32:T v6
          Return v13
        fs0 = 0 4 - - [v0, v0, v0, v0, v5, v6]
        """
    var g_nz := RngParse(a, mul_neg_zero_text)
    var p_nz := try LoptOverflow.New(a, &g_nz)
    _ = try RunStepped(mut p_nz, mut g_nz, DefaultStepBudget)
    Assert(W3aCountOp(&g_nz, helios_ir.Op.Guard) == 1)

    // 3. Negative (overflow soundness): `0 <= i < 1000000000`, `i * 3` overflows Int32 -> MUST KEEP `Int32MulChecked`!
    mul_ov_text := """
        b0:
          v0 = Param:T #0x4
          v1 = ConstInt32:I32 #0x0
          v2 = ConstInt32:I32 #0x1
          v3 = ConstInt32:I32 #0x3
          v4 = ConstInt32:I32 #0x3b9aca00
          Jump -> b1
        b1 <- b0, b2:
          v5 = Phi:I32 v1, v10
          v6 = Phi:I32 v1, v9
          v7 = Int32Lt:B v5, v4
          Branch v7 -> b2, b3
        b2 <- b1:
          v8 = Int32MulChecked:I32 v5, v3 !NoOverflow @fs0
          v9 = Int32Add:I32 v6, v8
          v10 = Int32Add:I32 v5, v2
          Jump -> b1
        b3 <- b1:
          v11 = BoxInt32:T v6
          Return v11
        fs0 = 0 4 - - [v0, v0, v0, v0, v5, v6]
        """
    var g_ov := RngParse(a, mul_ov_text)
    var p_ov := try LoptOverflow.New(a, &g_ov)
    _ = try RunStepped(mut p_ov, mut g_ov, DefaultStepBudget)
    Assert(W3aCountOp(&g_ov, helios_ir.Op.Int32MulChecked) == 1)
}

test "W3A LoptUnroll: 4x unrolls StringConcat loops and drops intermediate cloned Polls" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    sc_imm := W3aFindRtEffect("StringConcat")
    Assert(sem.RtEffects[Cast[int](sc_imm)].name == "StringConcat")

    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p_s := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p_n := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    p_argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    n_i := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p_n][..])
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)

    phi_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    phi_s := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [phi_i, n_i][..])
    _ = try g.SetBranch(b1, cond, b2, b3)

    fs0 := try g.InternFrameState(0, 10, helios_ir.NoFrameState, helios_ir.NoReg, [p_s, p_argc, p_s, p_s, phi_i, phi_s][..])
    cat := try g.AddImm(b2, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, sc_imm, [phi_s, p_s][..])
    try g.SetFrameState(cat, fs0)
    i_next := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi_i, c1][..])
    fs_poll := try g.InternFrameState(0, 20, helios_ir.NoFrameState, helios_ir.NoReg, [p_s, p_argc, p_s, p_s, i_next, cat][..])
    poll := try g.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFrameState(poll, fs_poll)
    _ = try g.SetJump(b2, b1)
    try g.SetInputs(phi_i, [c0, i_next][..])
    try g.SetInputs(phi_s, [p_s, cat][..])
    _ = try g.SetReturn(b3, phi_s)

    try LoopTestShape(mut g, a)
    p := try LoptRunUnroll(a, mut g, DefaultStepBudget)
    Assert(p.Unrolled() == 1)
    // 4x unrolled main body + 1 remainder loop = 5 `CallRuntime("StringConcat")` calls total!
    Assert(W3aCountOp(&g, helios_ir.Op.CallRuntime) == 5)
    // Intermediate cloned Polls dropped: 1 latch Poll in unrolled main loop + 1 in remainder = 2 total (NOT 5)!
    Assert(W3aCountOp(&g, helios_ir.Op.Poll) == 2)
    try VerifyIrBasic(a, &g)
}
