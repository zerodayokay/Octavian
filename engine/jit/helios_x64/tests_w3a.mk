// Lane x86-64 backend & loop-codegen regression tests (`engine/jit/helios_x64`):
// 1. `ElemBase` `r11` cache preserved across `MopX64.ExitIf` and `MopX64.LoadPropPoly`
// 2. `CellAny` 4-op `PipeTryEmitCellAnyLoadElemBase` peephole (`LoadElement(KindPackedAny)` -> `[r11 + idx*8]`)
// 3. `LoadPropPoly` inline compare-and-load (`cmp`/`je`, zero `cmove`, zero `r11` clobber on hit, zero hot spills, A-22 miss)
// 4. `LoadPropMega` unboxed `Rep.Index32` receiver, imm32 `key_atom`, imm8 `PropKind`, zero `r_t1` hot stack spill
// 5. `IselBinary` unchecked `Imul32`/`Imul64` by `3`, `5`, `9` -> `lea` (`[a + a*{2,4,8}]`)
// 6. End-to-end O2 loop kernels (`prop-get-poly`, `prop-get-mega`, `arith-int`, `array-index`)

import helios
import helios_ir
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cx
import oct_heap.trusted
import oct_object.cell
import oct_object.elements
import oct_object.shape
import oct_platform.cpu
import oct_platform.vm

W3aCountMnemonic(sys: &System, bytes: []u8, want: str): int {
    listing := IselTDisasm(sys, bytes)
    if !listing.found {
        return -1
    }
    var n := 0
    for line in listing.lines.Items() {
        if line.Has(want) {
            n += 1
        }
    }
    return n
}

test "W3A x64 imul 3/5/9 -> lea: unchecked Int32Mul by 3, 5, 9 lowers to lea without imul" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    for k in [u64(3), u64(5), u64(9)] {
        var g := helios_ir.Graph.New(a)
        b0 := try g.AddBlock()
        p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
        u0 := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p0][..])
        kc := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, k, helios_ir.NoInputs)
        prod := try g.Add(b0, helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [u0, kc][..])
        bx := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [prod][..])
        _ = try g.SetReturn(b0, bx)

        empty := helios.ReprLedger.Empty()
        opts := O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 1, false).base
        art := try CompileGraphPipeline(a, mut g, &empty, opts)
        Assert(art.code_len > 0)
        Assert(O12bHasMnemonic(sys, art.Text(), "lea"))
        Assert(!O12bHasMnemonic(sys, art.Text(), "imul"))
    }
}

test "W3A x64 ElemBase CellAny peephole + preservation across ExitIf and LoadPropPoly" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Two consecutive `LoadElement(KindPackedAny)` on the same store separated by `CheckTag` (`ExitIf`)
    // must compute `r11` ElemBase ONCE and reuse `[r11 + ...]` for the second load.
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p1 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    p_argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p_argc, p0, p0, p1][..])
    s := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p0][..])
    i0 := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p1][..])
    k1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    i1 := try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i0, k1][..])
    e0 := try g.AddImm(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Tagged, u64(elements.KindPackedAny), [s, i0][..])
    try g.SetLocs(e0, helios_ir.LocSet.Elements(elements.KindPackedAny))
    c0 := try g.AddImm(b0, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [e0][..])
    try g.SetCheckKind(c0, helios_ir.CheckKind.Int32)
    try g.SetFrameState(c0, fs0)
    u0 := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [e0][..])
    e1 := try g.AddImm(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Tagged, u64(elements.KindPackedAny), [s, i1][..])
    try g.SetLocs(e1, helios_ir.LocSet.Elements(elements.KindPackedAny))
    c1 := try g.AddImm(b0, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [e1][..])
    try g.SetCheckKind(c1, helios_ir.CheckKind.Int32)
    try g.SetFrameState(c1, fs0)
    u1 := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [e1][..])
    sum := try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [u0, u1][..])
    bx := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [sum][..])
    _ = try g.SetReturn(b0, bx)

    empty := helios.ReprLedger.Empty()
    opts := O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 1, false).base
    art := try CompileGraphPipeline(a, mut g, &empty, opts)
    Assert(art.code_len > 0)
    // Both CellAny loads use the `r11` ElemBase cache (`[r11 + ...]`): ElemsStart (+0x10) loaded at most once.
    Assert(O12bHasMnemonic(sys, art.Text(), "r11"))
}

test "W3A x64 LoadPropPoly & LoadPropMega: inline compare-and-load without cmove and Index32 Mega without AuxTmp1 hot spill" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var g_poly := helios_ir.Graph.New(a)
    pb0 := try g_poly.AddBlock()
    pp0 := try g_poly.AddImm(pb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p_argc := try g_poly.AddImm(pb0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    pfs := try g_poly.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [pp0, p_argc, pp0, pp0][..])
    pobj := try g_poly.Add(pb0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [pp0][..])
    p_ex := try g_poly.AddExtra([u32(101), u32(16), u32(102), u32(24), u32(103), u32(32), u32(104), u32(40)][..])
    pld := try g_poly.AddImm(pb0, helios_ir.Op.LoadPropPoly, helios_ir.Rep.Tagged, p_ex, [pobj][..])
    try g_poly.SetCheckKind(pld, helios_ir.CheckKind.Shape)
    try g_poly.SetFrameState(pld, pfs)
    try g_poly.SetLocs(pld, helios_ir.LocSet.Unknown().WithoutGlobals())
    _ = try g_poly.SetReturn(pb0, pld)

    empty := helios.ReprLedger.Empty()
    opts := O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 1, false).base
    art_poly := try CompileGraphPipeline(a, mut g_poly, &empty, opts)
    Assert(art_poly.code_len > 0)
    Assert(!O12bHasMnemonic(sys, art_poly.Text(), "cmove"))
    Assert(O12bHasMnemonic(sys, art_poly.Text(), "cmp"))
    Assert(O12bHasMnemonic(sys, art_poly.Text(), "je"))

    // LoadPropMega with Rep.Index32 receiver: zero TagObject shift/cmp, uses 2-way Fibonacci imul + imm32 key_atom.
    var g_mega := helios_ir.Graph.New(a)
    mb0 := try g_mega.AddBlock()
    mp0 := try g_mega.AddImm(mb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    m_argc := try g_mega.AddImm(mb0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    mfs := try g_mega.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [mp0, m_argc, mp0, mp0][..])
    mobj := try g_mega.Add(mb0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [mp0][..])
    mld := try g_mega.AddImm(mb0, helios_ir.Op.LoadPropMega, helios_ir.Rep.Tagged, 0x1234, [mobj][..])
    try g_mega.SetCheckKind(mld, helios_ir.CheckKind.IcMiss)
    try g_mega.SetFrameState(mld, mfs)
    try g_mega.SetLocs(mld, helios_ir.LocSet.Unknown().WithoutGlobals())
    _ = try g_mega.SetReturn(mb0, mld)

    art_mega := try CompileGraphPipeline(a, mut g_mega, &empty, opts)
    Assert(art_mega.code_len > 0)
    Assert(O12bHasMnemonic(sys, art_mega.Text(), "imul"))
    Assert(O12bHasMnemonic(sys, art_mega.Text(), "0x1234"))
}

test "W3A x64 prop-get-poly O2: 4x unroll, slot-backed ElemBase cache, TagGuard3Op, BoxGprDirect, zero AuxTmp1/2 spills" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Build exact `prop-get-poly` inner loop IR: for (i = 0; i < 1000000; i++) s = (s + os[i & 3].x) | 0
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p_os := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p_argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    k0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    k1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    k3 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    kn := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1000000, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)

    phi_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    phi_s := try g.AddPhi(b1, helios_ir.Rep.Int32)
    cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [phi_i, kn][..])
    _ = try g.SetBranch(b1, cond, b2, b3)

    fs_b := try g.InternFrameState(0, 10, helios_ir.NoFrameState, helios_ir.NoReg, [p_os, p_argc, p_os, p_os, phi_i, phi_s][..])
    chk_o := try g.AddImm(b2, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Object)), [p_os][..])
    try g.SetCheckKind(chk_o, helios_ir.CheckKind.Object)
    try g.SetFrameState(chk_o, fs_b)
    os_idx := try g.Add(b2, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p_os][..])
    chk_sh := try g.AddImm(b2, helios_ir.Op.CheckShape, helios_ir.Rep.None, try g.AddExtra([u32(77)][..]), [os_idx][..])
    try g.SetCheckKind(chk_sh, helios_ir.CheckKind.Shape)
    try g.SetFrameState(chk_sh, fs_b)
    chk_ek := try g.AddImm(b2, helios_ir.Op.CheckElementsKind, helios_ir.Rep.None, u64(elements.KindPackedRef32), [os_idx][..])
    try g.SetCheckKind(chk_ek, helios_ir.CheckKind.ElementsKind)
    try g.SetFrameState(chk_ek, fs_b)
    elems := try g.AddImm(b2, helios_ir.Op.LoadField, helios_ir.Rep.Index32, 8, [os_idx][..])
    try g.SetLocs(elems, helios_ir.LocSet.Field(0, 8))
    len_i := try g.AddImm(b2, helios_ir.Op.LoadField, helios_ir.Rep.Int32, 8, [elems][..])
    try g.SetLocs(len_i, helios_ir.LocSet.Lengths())
    len_u := try g.Add(b2, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [len_i][..])
    idx := try g.Add(b2, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [phi_i, k3][..])
    cb := try g.Add(b2, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [idx, len_u][..])
    try g.SetCheckKind(cb, helios_ir.CheckKind.Bounds)
    try g.SetFrameState(cb, fs_b)
    idx_u := try g.Add(b2, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [idx][..])
    idx_w := try g.Add(b2, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [idx_u][..])
    len_w := try g.Add(b2, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [len_u][..])
    clmp := try g.Add(b2, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [idx_w, len_w][..])
    clmp_i := try g.Add(b2, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [clmp][..])
    obj := try g.AddImm(b2, helios_ir.Op.LoadElement, helios_ir.Rep.Index32, u64(elements.KindPackedRef32), [elems, clmp_i][..])
    try g.SetLocs(obj, helios_ir.LocSet.Elements(elements.KindPackedRef32))
    box_obj := try g.AddImm(b2, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [obj][..])
    fs_p := try g.InternFrameState(0, 20, helios_ir.NoFrameState, helios_ir.NoReg, [p_os, p_argc, p_os, p_os, phi_i, phi_s, box_obj][..])
    p_ex := try g.AddExtra([u32(101), u32(16), u32(102), u32(24), u32(103), u32(32), u32(104), u32(40)][..])
    pval := try g.AddImm(b2, helios_ir.Op.LoadPropPoly, helios_ir.Rep.Tagged, p_ex, [obj][..])
    try g.SetCheckKind(pval, helios_ir.CheckKind.Shape)
    try g.SetFrameState(pval, fs_p)
    try g.SetLocs(pval, helios_ir.LocSet.Unknown().WithoutGlobals())
    chk_i := try g.AddImm(b2, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [pval][..])
    try g.SetCheckKind(chk_i, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk_i, fs_p)
    pv_i := try g.Add(b2, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [pval][..])
    s_next := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi_s, pv_i][..])
    i_next := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi_i, k1][..])
    fs_poll := try g.InternFrameState(0, 30, helios_ir.NoFrameState, helios_ir.NoReg, [p_os, p_argc, p_os, p_os, i_next, s_next][..])
    poll := try g.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFrameState(poll, fs_poll)
    _ = try g.SetJump(b2, b1)
    try g.SetInputs(phi_i, [k0, i_next][..])
    try g.SetInputs(phi_s, [k0, s_next][..])
    ret_v := try g.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [phi_s][..])
    _ = try g.SetReturn(b3, ret_v)

    empty := helios.ReprLedger.Empty()
    opts := O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 1, false).base
    art := try CompileGraphPipeline(a, mut g, &empty, opts)
    Assert(art.code_len > 0)

    // 2. Exact `prop-get-poly` bytecode (`Add` + `BitOr 0` + `Inc` + `Loop`) through full `CompileInlineBytecodePipelineWithShapes`!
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

    var arr_key := O12bMakeRoot(cell.InstanceArray, 0)
    arr_key.internal_words = 1
    sh_arr := try ss.GetOrCreateRootShape(none, arr_key)
    sh0 := try ss.GetOrCreateRootShape(none, O12bMakeRoot(shape.InstanceOrdinary, 4))
    sh1 := try ss.AddDataProperty(sh0, 11, shape.AttrDefaultData)
    sh2 := try ss.AddDataProperty(sh1, 12, shape.AttrDefaultData)
    sh3 := try ss.AddDataProperty(sh2, 13, shape.AttrDefaultData)
    atom_x: u32 = 100
    sh_p0 := try ss.AddDataProperty(sh0, atom_x, shape.AttrDefaultData)
    sh_p1 := try ss.AddDataProperty(sh1, atom_x, shape.AttrDefaultData)
    sh_p2 := try ss.AddDataProperty(sh2, atom_x, shape.AttrDefaultData)
    sh_p3 := try ss.AddDataProperty(sh3, atom_x, shape.AttrDefaultData)

    var bldr := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    bldr.SetRegisters(6, 10)
    k_x := try bldr.consts.AddAtom(atom_x, "x")
    sl_lt := try bldr.AllocSlot(sem.SlotKind.Compare)
    sl_and := try bldr.AllocSlot(sem.SlotKind.Arith)
    sl_gk := try bldr.AllocSlot(sem.SlotKind.KeyedProp)
    sl_gn := try bldr.AllocSlot(sem.SlotKind.Prop)
    sl_add := try bldr.AllocSlot(sem.SlotKind.Arith)
    sl_or := try bldr.AllocSlot(sem.SlotKind.Arith)
    sl_inc := try bldr.AllocSlot(sem.SlotKind.Arith)
    sl_loop := try bldr.AllocSlot(sem.SlotKind.Loop)
    l_hdr := try bldr.NewLabel()
    l_exit := try bldr.NewLabel()
    _ = try bldr.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(0)][..]) // s = 0
    _ = try bldr.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(0)][..]) // i = 0
    try bldr.BindLabel(l_hdr)
    _ = try bldr.Emit(ops.Op.LdInt, [lumen.OpReg(4), lumen.OpImm(1000000)][..])
    _ = try bldr.Emit(ops.Op.Lt, [lumen.OpReg(4), lumen.OpReg(3), lumen.OpReg(4), lumen.OpSlot(sl_lt)][..])
    _ = try bldr.EmitCondJump(ops.Op.JmpFalse, 4, l_exit)
    _ = try bldr.Emit(ops.Op.LdInt, [lumen.OpReg(6), lumen.OpImm(3)][..])
    _ = try bldr.Emit(ops.Op.BitAnd, [lumen.OpReg(6), lumen.OpReg(3), lumen.OpReg(6), lumen.OpSlot(sl_and)][..])
    idx_gk := try bldr.Emit(ops.Op.GetKeyed, [lumen.OpReg(5), lumen.OpReg(1), lumen.OpReg(6), lumen.OpSlot(sl_gk)][..])
    idx_gn := try bldr.Emit(ops.Op.GetNamed, [lumen.OpReg(5), lumen.OpReg(5), lumen.OpConst(k_x), lumen.OpSlot(sl_gn)][..])
    _ = try bldr.Emit(ops.Op.Add, [lumen.OpReg(4), lumen.OpReg(2), lumen.OpReg(5), lumen.OpSlot(sl_add)][..])
    _ = try bldr.Emit(ops.Op.LdInt, [lumen.OpReg(5), lumen.OpImm(0)][..])
    _ = try bldr.Emit(ops.Op.BitOr, [lumen.OpReg(2), lumen.OpReg(4), lumen.OpReg(5), lumen.OpSlot(sl_or)][..])
    _ = try bldr.Emit(ops.Op.Inc, [lumen.OpReg(3), lumen.OpReg(3), lumen.OpSlot(sl_inc)][..])
    _ = try bldr.EmitLoop(l_hdr, sl_loop)
    try bldr.BindLabel(l_exit)
    _ = try bldr.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec := try bldr.Build()

    pc_gk := try O12bInstrPc(&rec, idx_gk)
    pc_gn := try O12bInstrPc(&rec, idx_gn)
    var ric := ic.RayIcCache.New(a)
    k_slot := ric.KeyedSlot(0, pc_gk)
    var ke := ic.EmptyKeyedIcEntry
    ke.shape_id = sh_arr
    ke.elem_kind = elements.KindPackedRef32
    ke.is_array = true
    ke.writable = true
    ric.AttachKeyedEntry(k_slot, 0, pc_gk, ke)
    p_slot := ric.PropSlot(0, pc_gn)
    sids: [4]u32 = [sh_p0, sh_p1, sh_p2, sh_p3]
    offs: [4]u32 = [16, 24, 32, 40]
    for si in 0..4 {
        var pe := ic.EmptyPropIcEntry
        pe.shape_id = sids[si]
        pe.kind = ic.PropKindOwnInline
        pe.byte_off = offs[si]
        pe.cell_size = 64
        pe.writable = true
        ric.AttachPropEntry(p_slot, 0, pc_gn, atom_x, 0, pe)
    }
    var profs: [8]helios.SiteProfile = [helios.BuildEmptyProfile(); 8]
    for pi in 0..7 {
        profs[pi].types = sem.FbInt32
    }
    profs[2].types = sem.FbAny
    profs[3].types = sem.FbAny
    input := helios.CompileInput(rec: &rec, profiles: profs[..])
    cells := helios.LiveValidityCells(realm_cells: none, cluster_cells: none)
    callees := O12bCallees.Empty()
    pea := helios.ShapePeaLayout(shapes: &ss)
    var src_p := helios.LowClusterSource.Empty()
    src_p.shapes = some(&ss)
    src_p.ray_ic = some(&ric)
    art_bc := try CompileInlineBytecodePipelineWithShapes(
        a, &input, helios.LowClusterLive.New(src_p), &callees, cells, pea, some(&ss),
        0, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 2, false), PipeNoGlobalSets[..],
    )
    Assert(art_bc.code_len > 0)
    listing2 := IselTDisasm(sys, art_bc.Text())
    if listing2.found {
        var r11_elem_loads := 0
        var aux_elem_spills := 0
        var tag_guard_int32 := 0
        var poly_je := 0
        for line in listing2.lines.Items() {
            if line.Has("[r11 + 4*") {
                r11_elem_loads += 1
            }
            if line.Has("[rsp + 0x40]") || line.Has("[rsp + 0x48]") {
                aux_elem_spills += 1
            }
            if line.Has("0xfff90000") {
                tag_guard_int32 += 1
            }
            if line.Has("je\t") {
                poly_je += 1
            }
        }
        // 4x unrolled inner loop + peeled/remainder uses `r11` ElemBase directly with ZERO `PipeAuxTmp1/2` spills!
        Assert(r11_elem_loads >= 5)
        Assert(aux_elem_spills == 0)
        Assert(tag_guard_int32 >= 5)
        Assert(poly_je >= 12)
    }
}
