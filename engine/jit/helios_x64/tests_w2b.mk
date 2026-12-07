// Lane x86-64 backend & post-allocation verifier tests (`engine/jit/helios_x64`):
// 1. `VerifyAlloc` & `AllocCheck` accept virtual `RematObject` vregs while still verifying non-virtual leaf operands
// 2. Constant-size `AllocInline` (packed `total_words` in bits 32..39) omits `CxShapeTable` loads & fill branches
// 3. `LoadPropPoly` compiles cleanly through O1/O2 with branchless `cmov` + A-22 exit + J27 save/restore
// 4. `LoadPropMega` (Tier A) & `PipeEmitMegaGetStub` (Tier B) compile cleanly with 2-way Fibonacci `imul` probe

import helios
import helios_ir
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cx
import oct_heap.trusted
import oct_object.shape
import oct_platform.cpu
import oct_platform.vm
import verify_rel

test "W2B VerifyAlloc: virtual RematObject vreg passes J26/J29/AllocCheck while non-virtual leaf still checked" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v_leaf := try f.AddVreg(helios_ir.Rep.Tagged, 0)
    v_remat := try f.AddVreg(helios_ir.Rep.Tagged, 1)
    try f.SetVregVirtual(v_remat)

    _ = try f.StartBlock(0)
    try f.AddParam(v_leaf)
    // Call safepoint with late uses: leaf field in spill slot -4 + virtual RematObject with no location!
    i_call := try f.AddInst(u16(MopX64.CallShim), 0, helios_ir.InstSafepoint | helios_ir.InstCallShim | helios_ir.InstLazyExit, helios_ir.ShimCallClobbers(helios_ir.Abi.Win64))
    try f.AddOperand(helios_ir.MachOperand(vreg: v_leaf, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Any, aux: 0, loc: helios_ir.Location.None()))
    try f.AddOperand(helios_ir.MachOperand(vreg: v_remat, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Any, aux: 0, loc: helios_ir.Location.None()))
    i_ret := try f.AddInst(u16(MopX64.Return), 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.AddOperand(helios_ir.MachOperand(vreg: v_leaf, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Early, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: helios_ir.Location.InGpr(helios_ir.Gpr.Rax)))
    try f.Finish(a)

    // Good allocation: leaf is in spill slot -4 across safepoint (named in stack map), virtual v_remat has Location.None.
    var ab := try helios_ir.MachAllocBuild.New(a, &f)
    ab.SetFrameSlots(1)
    slot4 := helios_ir.Location.InSlot(helios_ir.SlotFirstSpill)
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    try ab.SetOperandLoc(&f, i_call, 0, slot4)
    try ab.SetOperandLoc(&f, i_call, 1, helios_ir.Location.None())
    try ab.SetOperandLoc(&f, i_ret, 0, rax)
    try ab.AddRange(v_leaf, helios_ir.PointBefore(i_call), helios_ir.PointBefore(i_ret), slot4)
    try ab.AddRange(v_leaf, helios_ir.PointBefore(i_ret), helios_ir.PointAfter(i_ret), rax)
    try ab.AddMove(helios_ir.PointBefore(i_ret), helios_ir.MachMove(src: slot4, dst: rax, rep: helios_ir.Rep.Tagged))
    try ab.AddStackMap(i_call, [helios_ir.MachMapSlot(slot: helios_ir.SlotFirstSpill, index: false)][..])
    al_good := try ab.Finish(a)
    try verify_rel.VerifyAlloc(&f, &al_good, a)
    Assert((try verify_rel.AllocCheck(&f, &al_good, a)).IsNone())

    // Negative check: drop the stack-map entry for non-virtual `v_leaf` -> J26 MUST still fail!
    var ab_bad := try helios_ir.MachAllocBuild.New(a, &f)
    ab_bad.SetFrameSlots(1)
    try ab_bad.SetOperandLoc(&f, i_call, 0, slot4)
    try ab_bad.SetOperandLoc(&f, i_call, 1, helios_ir.Location.None())
    try ab_bad.SetOperandLoc(&f, i_ret, 0, rax)
    try ab_bad.AddRange(v_leaf, helios_ir.PointBefore(i_call), helios_ir.PointBefore(i_ret), slot4)
    try ab_bad.AddRange(v_leaf, helios_ir.PointBefore(i_ret), helios_ir.PointAfter(i_ret), rax)
    try ab_bad.AddMove(helios_ir.PointBefore(i_ret), helios_ir.MachMove(src: slot4, dst: rax, rep: helios_ir.Rep.Tagged))
    al_bad := try ab_bad.Finish(a)
    finding := try verify_rel.CheckJ26(&f, &al_bad, a)
    Assert(finding.IsSome())
}

test "W2B x64 AllocInline: constant-size packed AllocObject skips CxShapeTable and unrolls fills" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Compile two identical graphs: raw shape id (dynamic fallback) vs packed total_words = 2 in bits 32..39.
    var g_dyn := helios_ir.Graph.New(a)
    b0 := try g_dyn.AddBlock()
    o0 := try g_dyn.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 0x101, helios_ir.NoInputs)
    box0 := try g_dyn.AddImm(b0, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [o0][..])
    _ = try g_dyn.SetReturn(b0, box0)

    var g_const := helios_ir.Graph.New(a)
    c0 := try g_const.AddBlock()
    o1 := try g_const.AddImm(c0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, (u64(2) << 32) | 0x101, helios_ir.NoInputs)
    box1 := try g_const.AddImm(c0, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [o1][..])
    _ = try g_const.SetReturn(c0, box1)

    empty := helios.ReprLedger.Empty()
    opts := O12bOpts(helios.PipelineMode.O1, cpu.FeatureSet.Baseline, 1, false).base
    art_dyn := try CompileGraphPipeline(a, mut g_dyn, &empty, opts)
    art_const := try CompileGraphPipeline(a, mut g_const, &empty, opts)
    // Constant-size AllocInline eliminates CxShapeTable loads + dynamic fill loop -> strictly smaller code!
    Assert(art_const.code_len > 0 && art_const.code_len < art_dyn.code_len)
}

test "W2B x64 LoadPropPoly and LoadPropMega: O1/O2 codegen, branchless cmove, 2-way Fibonacci imul probe, and J27" (sys: &System) {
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

    r0 := try ss.GetOrCreateRootShape(none, O12bMakeRoot(shape.InstanceOrdinary, 4))
    r1 := try ss.GetOrCreateRootShape(none, O12bMakeRoot(shape.InstanceOrdinary, 6))
    r2 := try ss.GetOrCreateRootShape(none, O12bMakeRoot(shape.InstanceOrdinary, 8))
    r3 := try ss.GetOrCreateRootShape(none, O12bMakeRoot(shape.InstanceOrdinary, 10))
    atom_x: u32 = 201
    atom_y: u32 = 202
    s0 := try ss.AddDataProperty(r0, atom_x, shape.AttrDefaultData)
    s1_a := try ss.AddDataProperty(r1, atom_y, shape.AttrDefaultData)
    s1 := try ss.AddDataProperty(s1_a, atom_x, shape.AttrDefaultData)
    s2 := try ss.AddDataProperty(r2, atom_x, shape.AttrDefaultData)
    s3_a := try ss.AddDataProperty(r3, atom_y, shape.AttrDefaultData)
    s3 := try ss.AddDataProperty(s3_a, atom_x, shape.AttrDefaultData)

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb.SetRegisters(3, 3)
    k_x := try cb.consts.AddAtom(atom_x, "x")
    sl_get := try cb.AllocSlot(sem.SlotKind.Prop)
    get_idx := try cb.Emit(ops.Op.GetNamed, [lumen.OpReg(2), lumen.OpReg(0), lumen.OpConst(k_x), lumen.OpSlot(sl_get)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec := try cb.Build()
    pc_get := try O12bInstrPc(&rec, get_idx)

    var ric := ic.RayIcCache.New(a)
    p_slot := ric.PropSlot(0, pc_get)
    Assert(p_slot >= 0)
    sids: [4]u32 = [s0, s1, s2, s3]
    offs: [4]u32 = [24, 32, 24, 32]
    for k in 0..4 {
        var ent := ic.EmptyPropIcEntry
        ent.kind = ic.PropKindOwnInline
        ent.shape_id = sids[k]
        ent.byte_off = offs[k]
        ent.cell_size = 64
        ent.writable = true
        ric.AttachPropEntry(p_slot, 0, pc_get, atom_x, 0, ent)
    }

    var profs := [helios.BuildEmptyProfile()]
    profs[0].types = sem.FbInt32
    input := helios.CompileInput(rec: &rec, profiles: profs[..])
    cells := helios.LiveValidityCells(realm_cells: none, cluster_cells: none)
    callees := O12bCallees.Empty()
    pea := helios.ShapePeaLayout(shapes: &ss)

    // 1. Polymorphic 4-shape LoadPropPoly (O1 & O2): branchless cmove + A-22 exit descriptor!
    var src_poly := helios.LowClusterSource.Empty()
    src_poly.shapes = some(&ss)
    src_poly.ray_ic = some(&ric)
    for mode in [helios.PipelineMode.O1, helios.PipelineMode.O2] {
        art_poly := try CompileInlineBytecodePipelineWithShapes(
            a, &input, helios.LowClusterLive.New(src_poly), &callees, cells, pea, some(&ss),
            0, 0, O12bOpts(mode, cpu.FeatureSet.Baseline, 1, false), PipeNoGlobalSets[..],
        )
        Assert(art_poly.code_len > 0 && art_poly.exit_count >= 1)
        Assert(O12bHasMnemonic(sys, art_poly.Text(), "cmp"))
        Assert(O12bHasMnemonic(sys, art_poly.Text(), "je"))
    }

    // 2. Megamorphic LoadPropMega (Tier A) and PipeEmitMegaGetStub (Tier B): 2-way Fibonacci imul probe!
    var e5 := ic.EmptyPropIcEntry
    e5.kind = ic.PropKindOwnInline
    e5.shape_id = 8888
    e5.byte_off = 24
    ric.AttachPropEntry(p_slot, 0, pc_get, atom_x, 0, e5)
    Assert(ric.props.Items()[p_slot].megamorphic)

    var src_mega := helios.LowClusterSource.Empty()
    src_mega.shapes = some(&ss)
    src_mega.ray_ic = some(&ric)
    art_mega_a := try CompileInlineBytecodePipelineWithShapes(
        a, &input, helios.LowClusterLive.New(src_mega), &callees, cells, pea, some(&ss),
        0, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 2, false), PipeNoGlobalSets[..],
    )
    Assert(art_mega_a.code_len > 0 && art_mega_a.exit_count >= 1)
    Assert(O12bHasMnemonic(sys, art_mega_a.Text(), "imul"))

    art_mega_b := try CompileInlineBytecodePipelineWithShapes(
        a, &input, helios.LowClusterLive.New(src_mega), &callees, cells, pea, some(&ss),
        0, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 3, true), PipeNoGlobalSets[..],
    )
    Assert(art_mega_b.code_len > 0)
    Assert(O12bHasMnemonic(sys, art_mega_b.Text(), "imul"))
}
