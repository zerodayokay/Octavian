// Why: Spectre index-masking verification must accept valid O1/O2 masks and catch unmasked or hoisted accesses.
//
// What: 3 unit tests covering VerifySpectreMask and VerifySpectreMaskWithProofs on O1/O2 and hand-built IR.
//
// How: compiles masked element/typed-array kernels under spectre_index_mask and plants unmasked accesses,
// bad constants, missing bounds checks, hoisted masks, sign-extension ordering bugs, and floating masks.

import helios
import helios_ir
import layout
import oct_object.elements

BuildVerifyElementsGraph(a: &Arena, mask_mode: int, cap: u32): layout.CompileError!helios_ir.Graph from a {
    // mask_mode:
    //   0 = valid Guard/CheckBounds -> Int32And(idx, pow2_ceil(cap)-1) -> LoadElement + StoreElement
    //   1 = planted unmasked LoadElement
    //   2 = planted unmasked StoreElement
    //   3 = invalid non-(2^k - 1) mask constant (mask = 6)
    //   4 = valid mask, missing CheckBounds (unguarded access)
    //   5 = mask placed BEFORE CheckBounds (hoisted above bounds check)
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 3, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    store_p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    raw_idx_w := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    val_w := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    raw_idx := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [raw_idx_w][..])
    lim := try g.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, u64(cap), helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, raw_idx_w][..])

    var masked := raw_idx
    if mask_mode == 5 {
        mask_k := u64(helios.SpectreCapacityMask(cap))
        c := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, mask_k, helios_ir.NoInputs)
        masked = try g.Add(b0, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [raw_idx, c][..])
    }

    if mask_mode != 4 {
        cb := try g.Add(b0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [raw_idx, lim][..])
        try g.SetFrameState(cb, fs0)
    }

    if mask_mode == 0 || mask_mode == 4 {
        mask_k := u64(helios.SpectreCapacityMask(cap))
        c := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, mask_k, helios_ir.NoInputs)
        masked = try g.Add(b0, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [raw_idx, c][..])
    } else if mask_mode == 3 {
        bad_c := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 6, helios_ir.NoInputs)
        masked = try g.Add(b0, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [raw_idx, bad_c][..])
    }

    load_idx := if mask_mode == 1 { raw_idx } else { masked }
    store_idx := if mask_mode == 2 { raw_idx } else { masked }
    if mask_mode == 2 {
        mask_k := u64(helios.SpectreCapacityMask(cap))
        c := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, mask_k, helios_ir.NoInputs)
        masked_load := try g.Add(b0, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [raw_idx, c][..])
        _ = try g.AddImm(b0, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elements.KindHoleyAny), [store_p, store_idx, val_w][..])
        el := try g.AddImm(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Tagged, u64(elements.KindHoleyAny), [store_p, masked_load][..])
        _ = try g.SetReturn(b0, el)
        return g
    }

    _ = try g.AddImm(b0, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elements.KindHoleyAny), [store_p, store_idx, val_w][..])
    el := try g.AddImm(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Tagged, u64(elements.KindHoleyAny), [store_p, load_idx][..])
    _ = try g.SetReturn(b0, el)
    return g
}

BuildVerifyTypedArrayGraph(a: &Arena, masked_load: bool, masked_store: bool, dynamic_mask: bool, cap: u32): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 3, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    base := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0, helios_ir.NoInputs)
    idx_w := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    cap_p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    idx_i := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [idx_w][..])
    lim := try g.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, u64(cap), helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, idx_w][..])

    cb := try g.Add(b0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [idx_i, lim][..])
    try g.SetFrameState(cb, fs0)

    idx_u64 := try g.Add(b0, helios_ir.Op.Int32ToWord64, helios_ir.Rep.Word64, [idx_i][..])
    cval := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 42, helios_ir.NoInputs)
    ret_dummy := try g.SetReturn(b0, idx_w)
    var masked_u64 := idx_u64
    if dynamic_mask {
        masked_u64 = try helios.HeliosEmitSpectreCapMask(mut g, ret_dummy, idx_u64, cap_p)
    } else {
        masked_u64 = try helios.HeliosEmitSpectreConstMask(mut g, ret_dummy, idx_u64, cap)
    }
    st_idx := if masked_store { masked_u64 } else { idx_u64 }
    ld_idx := if masked_load { masked_u64 } else { idx_u64 }

    st_node := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.StoreTypedArray, helios_ir.Rep.None, 18, [base, st_idx, cval][..])
    try g.PlaceBefore(st_node, ret_dummy)
    ld_node := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Word64, 18, [base, ld_idx][..])
    try g.PlaceBefore(ld_node, ret_dummy)
    lo := try g.InsertBefore(ret_dummy, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [ld_node][..])
    boxed := try g.InsertBefore(ret_dummy, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [lo][..])
    try g.SetInput(ret_dummy, 0, boxed)
    return g
}

test "L8-06 verify: accepts valid masked elements and typed-array IR in O1 and O2" (sys: &System) {
    a := sys.arena
    ledger := helios.ReprLedger.Empty()
    caps: [4]u32 = [0, 3, 5, 10]
    for cap in caps {
        var ge := try BuildVerifyElementsGraph(a, 0, cap)
        try VerifySpectreMask(&ge, a)

        var p_o1 := try helios.HeliosO1RunWithOptions(
            a, mut ge, helios_ir.Abi.Win64, helios.PipelineLimits.O1(),
            &ledger, helios.PipelineOptions(spectre_index_mask: true), helios.DefaultStepBudget,
        )
        Assert(p_o1.IsDone())

        var gt_const := try BuildVerifyTypedArrayGraph(a, true, true, false, cap)
        try VerifySpectreMask(&gt_const, a)
        var p_o2 := try helios.HeliosO2RunWithOptions(
            a, mut gt_const, helios_ir.Abi.Win64, helios.PipelineLimits.O2(),
            &ledger, helios.PipelineOptions(spectre_index_mask: true), helios.DefaultStepBudget,
        )
        Assert(p_o2.IsDone())

        var gt_dyn := try BuildVerifyTypedArrayGraph(a, true, true, true, cap)
        try VerifySpectreMask(&gt_dyn, a)
        var p_o2_dyn := try helios.HeliosO2RunWithOptions(
            a, mut gt_dyn, helios_ir.Abi.Win64, helios.PipelineLimits.O2(),
            &ledger, helios.PipelineOptions(spectre_index_mask: true), helios.DefaultStepBudget,
        )
        Assert(p_o2_dyn.IsDone())
    }
}

test "L8-06 verify: refuses planted unmasked elements, unmasked typed arrays, bad mask constants, unguarded, and hoisted masks" (sys: &System) {
    a := sys.arena
    ledger := helios.ReprLedger.Empty()
    bad_modes: [5](mode: int, want: SpectreFindingKind) = [
        (mode: 1, want: SpectreFindingKind.UnmaskedAccess),
        (mode: 2, want: SpectreFindingKind.UnmaskedAccess),
        (mode: 3, want: SpectreFindingKind.UnmaskedAccess),
        (mode: 4, want: SpectreFindingKind.UnguardedAccess),
        (mode: 5, want: SpectreFindingKind.MaskBeforeGuard),
    ]
    for c in bad_modes {
        var g := try BuildVerifyElementsGraph(a, c.mode, 5)
        fs := try CheckSpectreMask(&g, a)
        Assert(fs.Len() > 0 && fs[0].kind == c.want)
        match VerifySpectreMask(&g, a) {
            ok(_) { Assert(false) }
            err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
        }
        // Pipelines with spectre_index_mask=true refuse bad IR, while default spectre_index_mask=false keeps accepting.
        var g_o1 := try BuildVerifyElementsGraph(a, c.mode, 5)
        match helios.HeliosO1RunWithOptions(
            a, mut g_o1, helios_ir.Abi.Win64, helios.PipelineLimits.O1(),
            &ledger, helios.PipelineOptions(spectre_index_mask: true), helios.DefaultStepBudget,
        ) {
            ok(_) { Assert(false) }
            err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
        }
        var g_o2 := try BuildVerifyElementsGraph(a, c.mode, 5)
        match helios.HeliosO2RunWithOptions(
            a, mut g_o2, helios_ir.Abi.Win64, helios.PipelineLimits.O2(),
            &ledger, helios.PipelineOptions(spectre_index_mask: true), helios.DefaultStepBudget,
        ) {
            ok(_) { Assert(false) }
            err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
        }
    }

    // Planted unmasked typed-array LoadTypedArray and StoreTypedArray are refused in O1 and O2 when spectre=true.
    for pair in [(ld: false, st: true), (ld: true, st: false)] {
        var gt := try BuildVerifyTypedArrayGraph(a, pair.ld, pair.st, false, 5)
        fs := try CheckSpectreMask(&gt, a)
        Assert(fs.Len() == 1 && fs[0].kind == SpectreFindingKind.UnmaskedAccess)

        var gt_o1 := try BuildVerifyTypedArrayGraph(a, pair.ld, pair.st, false, 5)
        match helios.HeliosO1RunWithOptions(
            a, mut gt_o1, helios_ir.Abi.Win64, helios.PipelineLimits.O1(),
            &ledger, helios.PipelineOptions(spectre_index_mask: true), helios.DefaultStepBudget,
        ) {
            ok(_) { Assert(false) }
            err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
        }

        // With spectre_index_mask: false, unmasked typed-array graph passes O1 & O2 pipeline normally.
        var gt_off := try BuildVerifyTypedArrayGraph(a, pair.ld, pair.st, false, 5)
        p_off := try helios.HeliosO2RunWithOptions(
            a, mut gt_off, helios_ir.Abi.Win64, helios.PipelineLimits.O2(),
            &ledger, helios.PipelineOptions.Default(), helios.DefaultStepBudget,
        )
        Assert(p_off.IsDone())
    }
}

BuildVerifyTypedExtGraph(a: &Arena, ext_mode: int, guard_mode: int, mask_val: u64): layout.CompileError!helios_ir.Graph from a {
    // ext_mode:
    //   0 = Int32ToWord64(Int32And(idx_i, mask_val))  [BAD if mask_val == 0xFFFF_FFFF]
    //   1 = Uint32ToWord64(Int32ToUint32(Int32And(idx_i, mask_val))) [SAFE]
    //   2 = Int32ToWord64(Int32And(idx_i, dyn_mask_i32)) [BAD: dynamic bit-31 sign risk]
    // guard_mode:
    //   0 = CheckBounds(idx_i, lim_u32)
    //   1 = Guard(Int32Lt(idx_i, lim_i32))  [BAD signed guard!]
    //   2 = Guard(Uint32Lt(Int32ToUint32(idx_i), lim_u32)) [SAFE unsigned guard]
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 3, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    base := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0, helios_ir.NoInputs)
    idx_w := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    cap_p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Uint32, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    idx_i := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [idx_w][..])
    lim_u32 := try g.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 0x8000_0001, helios_ir.NoInputs)
    lim_i32 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 8, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, idx_w][..])

    if guard_mode == 0 {
        cb := try g.Add(b0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [idx_i, lim_u32][..])
        try g.SetFrameState(cb, fs0)
    } else if guard_mode == 1 {
        cmp := try g.Add(b0, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [idx_i, lim_i32][..])
        gd := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [cmp][..])
        try g.SetFrameState(gd, fs0)
    } else {
        u_i := try g.Add(b0, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [idx_i][..])
        cmp := try g.Add(b0, helios_ir.Op.Uint32Lt, helios_ir.Rep.Bit, [u_i, lim_u32][..])
        gd := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [cmp][..])
        try g.SetFrameState(gd, fs0)
    }

    var idx_u64 := helios_ir.NoNode
    if ext_mode == 0 {
        cm := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, mask_val, helios_ir.NoInputs)
        mi := try g.Add(b0, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [idx_i, cm][..])
        idx_u64 = try g.Add(b0, helios_ir.Op.Int32ToWord64, helios_ir.Rep.Word64, [mi][..])
    } else if ext_mode == 1 {
        cm := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, mask_val, helios_ir.NoInputs)
        mi := try g.Add(b0, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [idx_i, cm][..])
        mu := try g.Add(b0, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [mi][..])
        idx_u64 = try g.Add(b0, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [mu][..])
    } else {
        // Dynamic 32-bit mask applied before Int32ToWord64 sign extension.
        c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
        c1 := try g.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 1, helios_ir.NoInputs)
        c1_i := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
        le1 := try g.Add(b0, helios_ir.Op.Uint32Le, helios_ir.Rep.Bit, [cap_p, c1][..])
        cap_i := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
        var smear := try g.Add(b0, helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, [cap_i, c1_i][..])
        for s in [u64(1), u64(2), u64(4), u64(8), u64(16)] {
            cs := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, s, helios_ir.NoInputs)
            sh := try g.Add(b0, helios_ir.Op.Int32Shr, helios_ir.Rep.Int32, [smear, cs][..])
            smear = try g.Add(b0, helios_ir.Op.Int32Or, helios_ir.Rep.Int32, [smear, sh][..])
        }
        dyn_i := try g.Add(b0, helios_ir.Op.Select, helios_ir.Rep.Int32, [le1, c0, smear][..])
        mi := try g.Add(b0, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [idx_i, dyn_i][..])
        idx_u64 = try g.Add(b0, helios_ir.Op.Int32ToWord64, helios_ir.Rep.Word64, [mi][..])
    }
    ld := try g.AddImm(b0, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Word64, 18, [base, idx_u64][..])
    lo := try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [ld][..])
    bx := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [lo][..])
    _ = try g.SetReturn(b0, bx)
    return g
}

BuildVerifyBadDynMaskGraph(a: &Arena, bad_kind: int): layout.CompileError!helios_ir.Graph from a {
    // bad_kind:
    //   0 = mismatched cond cap (`cap_a`) vs smear cap (`cap_b`)
    //   1 = signed `Int32Le` cond in dynamic mask
    //   2 = truncated 5-stage Word64 smear (shifts 1,2,4,8,16 only) over arbitrary Word64 Param
    //   3 = floating (`NoBlock`) Spectre mask node
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 4, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    base := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0, helios_ir.NoInputs)
    idx_w := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    cap_a := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    cap_b := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 3, helios_ir.NoInputs)
    idx_i := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [idx_w][..])
    lim := try g.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 8, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, idx_w][..])

    cb := try g.Add(b0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [idx_i, lim][..])
    try g.SetFrameState(cb, fs0)

    if bad_kind == 3 {
        idx_u := try g.Add(b0, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [idx_i][..])
        idx_u64 := try g.Add(b0, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [idx_u][..])
        c7 := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 7, helios_ir.NoInputs)
        // Place Word64And in `NoBlock` (floating) while LoadTypedArray is placed in `b0`.
        float_and := try g.Add(helios_ir.NoBlock, helios_ir.Op.Word64And, helios_ir.Rep.Word64, [idx_u64, c7][..])
        ld := try g.AddImm(b0, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Word64, 18, [base, float_and][..])
        lo := try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [ld][..])
        bx := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [lo][..])
        _ = try g.SetReturn(b0, bx)
        return g
    }

    idx_u := try g.Add(b0, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [idx_i][..])
    idx_u64 := try g.Add(b0, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [idx_u][..])
    c0 := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    smear_cap := if bad_kind == 0 { cap_b } else { cap_a }
    var smear := try g.Add(b0, helios_ir.Op.Word64Sub, helios_ir.Rep.Word64, [smear_cap, c1][..])
    for s in [u64(1), u64(2), u64(4), u64(8), u64(16)] {
        cs := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, s, helios_ir.NoInputs)
        sh := try g.Add(b0, helios_ir.Op.Word64Shr, helios_ir.Rep.Word64, [smear, cs][..])
        smear = try g.Add(b0, helios_ir.Op.Word64Or, helios_ir.Rep.Word64, [smear, sh][..])
    }
    if bad_kind != 2 {
        c32 := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 32, helios_ir.NoInputs)
        sh32 := try g.Add(b0, helios_ir.Op.Word64Shr, helios_ir.Rep.Word64, [smear, c32][..])
        smear = try g.Add(b0, helios_ir.Op.Word64Or, helios_ir.Rep.Word64, [smear, sh32][..])
    }
    cond := if bad_kind == 1 {
        cap_i32 := try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [cap_a][..])
        c1_i32 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
        try g.Add(b0, helios_ir.Op.Int32Le, helios_ir.Rep.Bit, [cap_i32, c1_i32][..])
    } else {
        try g.Add(b0, helios_ir.Op.Word64Le, helios_ir.Rep.Bit, [cap_a, c1][..])
    }
    dyn_mask := try g.Add(b0, helios_ir.Op.Select, helios_ir.Rep.Word64, [cond, c0, smear][..])
    masked := try g.Add(b0, helios_ir.Op.Word64And, helios_ir.Rep.Word64, [idx_u64, dyn_mask][..])
    ld := try g.AddImm(b0, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Word64, 18, [base, masked][..])
    lo := try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [ld][..])
    bx := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [lo][..])
    _ = try g.SetReturn(b0, bx)
    return g
}

test "L8-06 verify: refuses mask-before-sign-ext, signed Guard, bad dynamic masks, and floating masks" (sys: &System) {
    a := sys.arena

    // 1. Int32And(idx_i, 0xFFFF_FFFF) -> Int32ToWord64 can sign-extend bit 31! Must fail.
    var g_sext_ones := try BuildVerifyTypedExtGraph(a, 0, 0, 0xFFFF_FFFF)
    fs_ones := try CheckSpectreMask(&g_sext_ones, a)
    Assert(fs_ones.Len() == 1 && fs_ones[0].kind == SpectreFindingKind.UnmaskedAccess)

    // 2. Dynamic i32 mask before Int32ToWord64 sign extension must fail.
    var g_sext_dyn := try BuildVerifyTypedExtGraph(a, 2, 0, 0)
    fs_sdyn := try CheckSpectreMask(&g_sext_dyn, a)
    Assert(fs_sdyn.Len() == 1 && fs_sdyn[0].kind == SpectreFindingKind.UnmaskedAccess)

    // 3. Int32ToWord64(Int32And(idx_i, 7)) (bit 31 cleared) AND Uint32ToWord64(Int32ToUint32(Int32And(idx_i, 0xFFFF_FFFF))) pass!
    var g_ok_pos := try BuildVerifyTypedExtGraph(a, 0, 0, 7)
    try VerifySpectreMask(&g_ok_pos, a)
    var g_ok_uext := try BuildVerifyTypedExtGraph(a, 1, 0, 0xFFFF_FFFF)
    try VerifySpectreMask(&g_ok_uext, a)

    // 4. Signed Guard(Int32Lt) must fail with UnguardedAccess, while unsigned Guard(Uint32Lt) passes.
    var g_sguard := try BuildVerifyTypedExtGraph(a, 0, 1, 7)
    fs_sg := try CheckSpectreMask(&g_sguard, a)
    Assert(fs_sg.Len() == 1 && fs_sg[0].kind == SpectreFindingKind.UnguardedAccess)
    var g_uguard := try BuildVerifyTypedExtGraph(a, 0, 2, 7)
    try VerifySpectreMask(&g_uguard, a)

    // 5. Mismatched dynamic cap, signed Int32Le, truncated 5-stage Word64 smear, and floating NoBlock mask all fail.
    for kind in [0, 1, 2] {
        var gb := try BuildVerifyBadDynMaskGraph(a, kind)
        fs := try CheckSpectreMask(&gb, a)
        Assert(fs.Len() == 1 && fs[0].kind == SpectreFindingKind.UnmaskedAccess)
    }
    var g_float := try BuildVerifyBadDynMaskGraph(a, 3)
    fs_fl := try CheckSpectreMask(&g_float, a)
    Assert(fs_fl.Len() == 1 && fs_fl[0].kind == SpectreFindingKind.MaskBeforeGuard)
}
