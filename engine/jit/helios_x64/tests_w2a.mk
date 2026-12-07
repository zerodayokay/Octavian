// Focused x86-64 codegen tests for Lane (Opts 5 and 6-x64):
// - Opt 5: 3-op `IndexClamp` (`xor d32, d32; cmp a, b; cmovb d, a` — zero `r11` clobber) and block-local `r11`
// `ElemBase` cache sharing across back-to-back `CellInt32` element accesses + invalidation across calls/blocks
// - Opt 6-x64: `IselEmitCmp` dual 64-bit non-imm32 `LocKind.Const` folding without `IselUnsupported`

import helios
import helios_ir
import oct_heap.word
import oct_object.elements
import oct_platform.cpu

W2aCountSubstr(lines: []str, needle: str): int {
    var cnt := 0
    for ln in lines {
        if ln.Has(needle) {
            cnt += 1
        }
    }
    return cnt
}

test "W2A Opt 6-x64: IselEmitCmp handles dual 64-bit non-imm32 LocKind.Const without IselUnsupported" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Build a graph whose `TaggedEq` and `Word64Lt` compare two 64-bit constants that do NOT fit in signed imm32,
    // running directly through O1 selection + machine encoding without constant-folding them away first.
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    k1 := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0x0001_0000_0000_0005, helios_ir.NoInputs)
    k2 := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0x0001_0000_0000_0009, helios_ir.NoInputs)
    lt := try g.Add(b0, helios_ir.Op.Word64Lt, helios_ir.Rep.Bit, [k1, k2][..])
    t1 := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Null, helios_ir.NoInputs)
    t2 := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    teq := try g.Add(b0, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [t1, t2][..])
    comb := try g.Add(b0, helios_ir.Op.BitXor, helios_ir.Rep.Bit, [lt, teq][..])
    _ = try g.SetReturn(b0, try g.Add(b0, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [comb][..]))

    // Allocate directly and invoke `IselRun` (bypassing `LinConstFold`) to exercise `IselEmitCmp`'s dual-const path.
    var lsra := try helios.Lsra.New(a, helios_ir.Abi.Win64)
    _ = try helios.RunStepped(mut lsra, mut g, helios.DefaultStepBudget)
    sel := try IselRun(&g, lsra.Func(), lsra.Alloc(), cpu.FeatureSet.Baseline, a)
    opts := CompilePipelineOptions.Default(helios.PipelineMode.O1, helios_ir.Abi.Win64, 1)
    enc := try CompileEmitIsel(a, &g, &sel.func, &sel.alloc, opts)
    Assert(enc.code_len > 0)
    listing := IselTDisasm(sys, enc.bytes[0..enc.code_len])
    if listing.found {
        Assert(listing.lines.Len() > 0)
    }
}

test "W2A Opt 5: 3-op IndexClamp peephole and block-local r11 ElemBase cache across dense Int32 loads" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Back-to-back `IndexClamp` + `LoadElement(KindPackedInt32)` on the same `(elems, scale=2)` inside one block:
    // 3-op `IndexClamp` avoids clobbering `r11`, so the second `LoadElement` hits the `r11` `ElemBase` cache!
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    elems := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    i0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    len_w := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    k1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    w0 := try g.Add(b0, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [try g.Add(b0, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [i0][..])][..])
    cl0 := try g.Add(b0, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [w0, len_w][..])
    ci0 := try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [cl0][..])
    ld0 := try g.AddImm(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Int32, u64(elements.KindPackedInt32), [elems, ci0][..])
    try g.SetLocs(ld0, helios_ir.LocSet.Elements(elements.KindPackedInt32))

    i1 := try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i0, k1][..])
    w1 := try g.Add(b0, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [try g.Add(b0, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [i1][..])][..])
    cl1 := try g.Add(b0, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [w1, len_w][..])
    ci1 := try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [cl1][..])
    ld1 := try g.AddImm(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Int32, u64(elements.KindPackedInt32), [elems, ci1][..])
    try g.SetLocs(ld1, helios_ir.LocSet.Elements(elements.KindPackedInt32))

    // Keep `w0` live across `cl0` (testing disjoint 3-op `cmovb`) while `w1` dies at `cl1` (testing in-place `cmovae [rip+0]`):
    // BOTH preserve `r11` so `[r14 + elems*8 + ElemsStart]` + `shl r11, 2` is emitted ONCE for BOTH loads!
    sum0 := try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ld0, ld1][..])
    sum := try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [sum0, try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [w0][..])][..])
    _ = try g.SetReturn(b0, try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [sum][..]))

    ledger := helios.ReprLedger.Empty()
    opts := CompilePipelineOptions.Default(helios.PipelineMode.O2, helios_ir.Abi.Win64, 2)
    art := try CompileGraphPipeline(a, mut g, &ledger, opts)
    try PipeVerifyArtifact(sys, a, &art, false)

    listing := IselTDisasm(sys, art.Text())
    if listing.found {
        // 3-op `IndexClamp` uses `cmovb` for disjoint `d != a` and `cmovae` for in-place `d == a` — ZERO `r11` clobber,
        // so the `r11` `ElemBase` cache computes `shl r11, 0x2` ONCE for BOTH `LoadElement` accesses!
        Assert(W2aCountSubstr(listing.lines.Items(), "cmovb\t") >= 1)
        Assert(W2aCountSubstr(listing.lines.Items(), "shl\tr11, 0x2") == 1)
    }

    // Invalidation test (J26 / B-9): an intervening `CallRuntime` MUST invalidate the `r11` `ElemBase`
    // cache so the second `LoadElement` recomputes `ElemsStart` (`shl r11, 0x2` emitted TWICE).
    var g2 := helios_ir.Graph.New(a)
    nb0 := try g2.AddBlock()
    p0 := try g2.AddImm(nb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    pargc := try g2.AddImm(nb0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 2, helios_ir.NoInputs)
    pnt := try g2.AddImm(nb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    p1 := try g2.AddImm(nb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    nel := try g2.AddImm(nb0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    ni0 := try g2.AddImm(nb0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    nk1 := try g2.AddImm(nb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    ni1 := try g2.Add(nb0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ni0, nk1][..])
    nld0 := try g2.AddImm(nb0, helios_ir.Op.LoadElement, helios_ir.Rep.Int32, u64(elements.KindPackedInt32), [nel, ni0][..])
    try g2.SetLocs(nld0, helios_ir.LocSet.Elements(elements.KindPackedInt32))
    nfs := try g2.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, pargc, pnt, p1][..])
    ncall := try g2.AddImm(nb0, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, 1, [p0, p1][..])
    try g2.SetFlags(ncall, 0)
    try g2.SetFrameState(ncall, nfs)
    nld1 := try g2.AddImm(nb0, helios_ir.Op.LoadElement, helios_ir.Rep.Int32, u64(elements.KindPackedInt32), [nel, ni1][..])
    try g2.SetLocs(nld1, helios_ir.LocSet.Elements(elements.KindPackedInt32))
    nsum := try g2.Add(nb0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [nld0, nld1][..])
    _ = try g2.SetReturn(nb0, try g2.Add(nb0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [nsum][..]))
    art2 := try CompileGraphPipeline(a, mut g2, &ledger, CompilePipelineOptions.Default(helios.PipelineMode.O2, helios_ir.Abi.Win64, 3))
    try PipeVerifyArtifact(sys, a, &art2, false)
    listing2 := IselTDisasm(sys, art2.Text())
    if listing2.found {
        Assert(W2aCountSubstr(listing2.lines.Items(), "shl\tr11, 0x2") == 2)
    }
}

test "W2A review [B1]: StoreElement r11 ElemBase cache does not clobber i_loc in rax when v_loc is non-GPR" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Case A: `v_loc` is `LocKind.Const` (42), `s_loc` is `rbx`, `i_loc` is `rax` (`CellInt32`).
    // Case B: `v_loc` is `LocKind.Slot` (spilled), `s_loc` is `rbx`, `i_loc` is `rax` (`CellAny`).
    for case_i in 0..2 {
        is_slot := case_i == 1
        kind := if is_slot { u64(elements.KindPackedAny) } else { u64(elements.KindPackedInt32) }
        val_rep := if is_slot { helios_ir.Rep.Tagged } else { helios_ir.Rep.Int32 }
        var g := helios_ir.Graph.New(a)
        b0 := try g.AddBlock()
        el := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
        idx := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
        val := if is_slot {
            try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
        } else {
            try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 42, helios_ir.NoInputs)
        }
        st := try g.AddImm(b0, helios_ir.Op.StoreElement, helios_ir.Rep.None, kind, [el, idx, val][..])
        try g.SetLocs(st, helios_ir.LocSet.Elements(elements.KindPackedInt32))
        ret_v := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [idx][..])
        _ = try g.SetReturn(b0, ret_v)

        var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
        v_el := try f.AddVreg(helios_ir.Rep.Index32, el)
        v_idx := try f.AddVreg(helios_ir.Rep.Int32, idx)
        v_val := try f.AddVreg(val_rep, val)
        var c_loc := helios_ir.Location.InSlot(0)
        if !is_slot {
            ck := try f.AddConst(42, helios_ir.Rep.Int32)
            c_loc = helios_ir.Location.OfConst(ck)
        }
        _ = try f.StartBlock(0)
        i_st := try f.AddInst(u16(MopX64.MemMacro), kind, 0, helios_ir.RegSet.None())
        try f.SetInstNode(i_st, st)
        rbx := helios_ir.Location.InGpr(helios_ir.Gpr.Rbx)
        rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
        try f.AddOperand(helios_ir.MachOperand(vreg: v_el, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Early, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: rbx))
        try f.AddOperand(helios_ir.MachOperand(vreg: v_idx, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Early, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: rax))
        try f.AddOperand(helios_ir.MachOperand(vreg: v_val, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Early, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: c_loc))
        i_ret := try f.AddInst(u16(MopX64.Return), 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
        try f.AddOperand(helios_ir.MachOperand(vreg: v_idx, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Early, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: rax))
        try f.Finish(a)

        var ab := try helios_ir.MachAllocBuild.New(a, &f)
        if is_slot {
            ab.SetFrameSlots(1)
        }
        try ab.SetOperandLoc(&f, i_st, 0, rbx)
        try ab.SetOperandLoc(&f, i_st, 1, rax)
        try ab.SetOperandLoc(&f, i_st, 2, c_loc)
        try ab.SetOperandLoc(&f, i_ret, 0, rax)
        al := try ab.Finish(a)

        opts := CompilePipelineOptions.Default(helios.PipelineMode.O2, helios_ir.Abi.Win64, 1)
        enc := try CompileEmitIsel(a, &g, &f, &al, opts)
        Assert(enc.code_len > 0)
        listing := IselTDisasm(sys, enc.bytes[0..enc.code_len])
        if listing.found {
            // `i_loc` is `rax`: temp MUST be `rcx`/`ecx` so `rax` is NOT clobbered before `[r11 + scale*rax]`!
            if is_slot {
                Assert(W2aCountSubstr(listing.lines.Items(), "[r11 + 8*rax], rcx") == 1)
                Assert(W2aCountSubstr(listing.lines.Items(), "[r11 + 8*rax], rax") == 0)
            } else {
                Assert(W2aCountSubstr(listing.lines.Items(), "[r11 + 4*rax], ecx") == 1)
                Assert(W2aCountSubstr(listing.lines.Items(), "[r11 + 4*rax], eax") == 0)
            }
        }
    }
}
