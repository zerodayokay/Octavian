// Why: Verifies Spectre v1 bounds-check index masking (`SpectreCapacityMask`, `SpectreMaskIndex*`, `BoundsCheckMask*`) and element/TypedArray macros with masking disabled and enabled.
// What: `HasLineSubstr` and tests for `pow2_ceil(cap) - 1` masking, `Cpu` emulation across edge capacities, register constraint refusals, `llvm-objdump` diffs, and guard/ring-buffer lowering.
// How: Evaluates `SpectreMaskIndex` on `Cpu` for capacities `0..10` and compares `llvm-objdump` listings with `SetSpectreIndexMask(false)` vs `true`.

HasLineSubstr(lines: []str, needle: str): bool {
    for l in lines {
        if l.Has(needle) {
            return true
        }
    }
    return false
}

test "L8-06 masm: SpectreCapacityMask rounds cap up to power of two minus one and handles edge caps" {
    Assert(SpectreCapacityMask(0) == 0)
    Assert(SpectreCapacityMask(1) == 0)
    Assert(SpectreCapacityMask(2) == 1)
    Assert(SpectreCapacityMask(3) == 3)
    Assert(SpectreCapacityMask(4) == 3)
    Assert(SpectreCapacityMask(5) == 7)
    Assert(SpectreCapacityMask(6) == 7)
    Assert(SpectreCapacityMask(8) == 7)
    Assert(SpectreCapacityMask(9) == 15)
    Assert(SpectreCapacityMask(10) == 15)
    Assert(SpectreCapacityMask(16) == 15)
    Assert(SpectreCapacityMask(17) == 31)
    Assert(SpectreCapacityMask(0x4000_0000) == 0x3FFF_FFFF)
    Assert(SpectreCapacityMask(0x8000_0000) == 0x7FFF_FFFF)
    Assert(SpectreCapacityMask(0x8000_0001) == 0xFFFF_FFFF)
    Assert(SpectreCapacityMask(0xFFFF_FFFF) == 0xFFFF_FFFF)
}

test "L8-06 masm: dynamic SpectreMaskIndex matches SpectreCapacityMask under Cpu emulation (including cap 0, 1, 3, 5, 10)" (sys: &System) {
    a := sys.arena
    var g := Glint.New(a)
    g.SpectreMaskIndex(Gpr.Rax, Gpr.Rdx, Gpr.R8, Gpr.Rcx)
    g.code.enc.Ud2()
    Fin(mut g) else {
        Assert(false)
        return
    }
    code := Code(&g)

    caps: [13]u32 = [0, 1, 2, 3, 4, 5, 10, 16, 17, 1000, 0x8000_0000, 0x8000_0001, 0xFFFF_FFFF]
    idxs: [8]u64 = [0, 1, 2, 3, 7, 15, 0xFFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF]
    for cap in caps {
        expected_mask := u64(SpectreCapacityMask(cap))
        for idx in idxs {
            regs: [2](r: Gpr, v: u64) = [(r: Gpr.Rax, v: idx), (r: Gpr.Rdx, v: u64(cap))]
            m := Run(code, regs[..])
            Assert(m.halt == Halt.Trap)
            Assert(m.r[0] == (u64(Trunc[u32](idx)) & expected_mask))
            Assert(m.r[2] == u64(cap))
        }
    }
}

test "L8-06 masm: SpectreMaskIndex refuses cl_tmp != rcx, aliased regs, and pinned regs" (sys: &System) {
    a := sys.arena
    var bad_cl := Glint.New(a)
    bad_cl.SpectreMaskIndex(Gpr.Rax, Gpr.Rdx, Gpr.R8, Gpr.R9)
    Assert(bad_cl.Failure() == Fault.BadForm)

    var alias := Glint.New(a)
    alias.SpectreMaskIndex(Gpr.Rax, Gpr.Rax, Gpr.R8, Gpr.Rcx)
    Assert(alias.Failure() == Fault.BadForm)

    var pinned := Glint.New(a)
    pinned.SpectreMaskIndex(Gpr.R14, Gpr.Rdx, Gpr.R8, Gpr.Rcx)
    Assert(pinned.Failure() == Fault.PinnedWrite)
}

test "L8-06 masm: BoundsCheckMaskConst flag false vs true and llvm-objdump disassembly" (sys: &System) {
    a := sys.arena

    // Flag false: unchanged unmasked bounds check.
    var g_off := Glint.New(a)
    oob_off := g_off.NewLabel()
    Assert(!g_off.SpectreIndexMask())
    g_off.BoundsCheckMaskConst(Gpr.Rax, Gpr.Rdx, 5, oob_off)
    g_off.code.enc.MovRI(Width.W32, Gpr.R8, 1)
    g_off.Bind(oob_off)
    g_off.code.enc.Ud2()
    Fin(mut g_off) else {
        Assert(false)
        return
    }
    Assert(g_off.SpectreMaskSites().Len() == 0)

    res_off := Disasm(sys, Code(&g_off)) else {
        Assert(false)
        return
    }
    if got_off := res_off {
        Assert(!HasLineSubstr(got_off.Items(), "and"))
        Assert(HasLineSubstr(got_off.Items(), "cmp\teax, edx"))
        Assert(HasLineSubstr(got_off.Items(), "jae"))
    }

    // Flag true with cap=5 -> pow2_ceil(5)-1 = 7.
    var g_on := Glint.New(a)
    oob_on := g_on.NewLabel()
    g_on.SetSpectreIndexMask(true)
    Assert(g_on.SpectreIndexMask())
    g_on.BoundsCheckMaskConst(Gpr.Rax, Gpr.Rdx, 5, oob_on)
    g_on.code.enc.MovRI(Width.W32, Gpr.R8, 1)
    g_on.Bind(oob_on)
    g_on.code.enc.Ud2()
    Fin(mut g_on) else {
        Assert(false)
        return
    }
    sites := g_on.SpectreMaskSites()
    Assert(sites.Len() == 1 && sites[0].kind == SpectreMaskKind.Const && sites[0].cap_const == 5 && sites[0].mask_const == 7)

    res_on := Disasm(sys, Code(&g_on)) else {
        Assert(false)
        return
    }
    if got_on := res_on {
        Assert(HasLineSubstr(got_on.Items(), "cmp\teax, edx"))
        Assert(HasLineSubstr(got_on.Items(), "and\teax, 0x7"))
    }

    // Dynamic typed-array and elements macros emit masks for all widths (1/2/4/8) when flag true.
    kinds := [
        TypedArrayScalarKind.Int8, TypedArrayScalarKind.Uint8, TypedArrayScalarKind.Uint8Clamped,
        TypedArrayScalarKind.Int16, TypedArrayScalarKind.Uint16, TypedArrayScalarKind.Int32,
        TypedArrayScalarKind.Uint32, TypedArrayScalarKind.Float32, TypedArrayScalarKind.Float64,
        TypedArrayScalarKind.BigInt64, TypedArrayScalarKind.BigUint64,
    ]
    for kind in kinds {
        var gm := Glint.New(a)
        gm.SetSpectreIndexMask(true)
        oob := gm.NewLabel()
        gm.LoadTypedArray(kind, Gpr.R9, Xmm.X0, Gpr.Rsi, Gpr.Rax, Gpr.Rdx, Gpr.R8, Gpr.Rcx, oob)
        gm.StoreTypedArray(kind, Gpr.Rsi, Gpr.Rax, Gpr.R9, Xmm.X0, Gpr.Rdx, Gpr.R8, Gpr.Rcx, oob)
        gm.Bind(oob)
        gm.code.enc.Ud2()
        Fin(mut gm) else {
            Assert(false)
            return
        }
        Assert(gm.SpectreMaskSites().Len() == 2)
        res_m := Disasm(sys, Code(&gm)) else {
            Assert(false)
            return
        }
        if lines := res_m {
            Assert(HasLineSubstr(lines.Items(), "bsr\tecx, ecx"))
            Assert(HasLineSubstr(lines.Items(), "cmovbe\tr8d, ecx"))
            Assert(HasLineSubstr(lines.Items(), "and\teax, r8d"))
        }
    }
}

test "L8-06 masm: flag false validates cl_tmp/aliasing, wraps ElemsStart, clears high index bits, and guards emit cleanly" (sys: &System) {
    a := sys.arena

    // Invalid register constraints fail cleanly even when spectre_index_mask == false.
    var bad_bcm := Glint.New(a)
    oob_bcm := bad_bcm.NewLabel()
    bad_bcm.BoundsCheckMask(Gpr.Rax, Gpr.Rdx, Gpr.Rbx, Gpr.R8, Gpr.R9, oob_bcm)
    Assert(bad_bcm.Failure() == Fault.BadForm)

    var bad_ld := Glint.New(a)
    oob_ld := bad_ld.NewLabel()
    bad_ld.LoadElementTagged(Gpr.R9, Gpr.Rsi, Gpr.Rax, Gpr.Rdx, Gpr.R8, Gpr.R10, oob_ld)
    Assert(bad_ld.Failure() == Fault.BadForm)

    var bad_st := Glint.New(a)
    oob_st := bad_st.NewLabel()
    bad_st.StoreElementTagged(Gpr.Rsi, Gpr.Rax, Gpr.R9, Gpr.Rdx, Gpr.R8, Gpr.R10, oob_st)
    Assert(bad_st.Failure() == Fault.BadForm)

    // LoadTypedArray / StoreTypedArray with spectre_index_mask == false zero high 32 bits (`mov eax, eax`) before indexing.
    var g_ta_off := Glint.New(a)
    oob_ta := g_ta_off.NewLabel()
    Assert(!g_ta_off.SpectreIndexMask())
    g_ta_off.LoadTypedArray(TypedArrayScalarKind.Uint32, Gpr.R9, Xmm.X0, Gpr.Rsi, Gpr.Rax, Gpr.Rdx, Gpr.R8, Gpr.Rcx, oob_ta)
    g_ta_off.StoreTypedArray(TypedArrayScalarKind.Float64, Gpr.Rsi, Gpr.Rax, Gpr.R9, Xmm.X0, Gpr.Rdx, Gpr.R8, Gpr.Rcx, oob_ta)
    g_ta_off.Bind(oob_ta)
    g_ta_off.code.enc.Ud2()
    Fin(mut g_ta_off) else {
        Assert(false)
        return
    }
    Assert(g_ta_off.SpectreMaskSites().Len() == 0)
    res_ta := Disasm(sys, Code(&g_ta_off)) else {
        Assert(false)
        return
    }
    if lines_ta := res_ta {
        Assert(HasLineSubstr(lines_ta.Items(), "mov\teax, eax"))
        Assert(!HasLineSubstr(lines_ta.Items(), "bsr\tecx, ecx"))
    }

    // LoadElementTagged / StoreElementTagged wrap ElemsStart (flag false AND true) and masm.Glint security guards lower cleanly.
    for masked in [false, true] {
        var g_el := Glint.New(a)
        g_el.SetSpectreIndexMask(masked)
        oob_el := g_el.NewLabel()
        g_el.GuardObjectCagePtr(Gpr.Rsi, Gpr.Rsi, Gpr.R8, oob_el)
        g_el.GuardElementsAnyStore(Gpr.Rsi, Gpr.Rsi, Gpr.R8, oob_el)
        g_el.LoadElementTagged(Gpr.R9, Gpr.Rsi, Gpr.Rax, Gpr.Rdx, Gpr.R8, Gpr.Rcx, oob_el)
        g_el.GuardNotHole(Gpr.R9, Gpr.R8, oob_el)
        g_el.GuardPreStoreBarrier(Gpr.Rsi, Gpr.R9, Gpr.R8, oob_el)
        g_el.StoreElementTagged(Gpr.Rsi, Gpr.Rax, Gpr.R9, Gpr.Rdx, Gpr.R8, Gpr.Rcx, oob_el)
        g_el.GuardTypedUint32DataAndLen(Gpr.Rsi, Gpr.Rdx, Gpr.Rsi, Gpr.R8, Gpr.R9, Gpr.Rcx, oob_el)
        g_el.GuardUint32Boxable(Gpr.R9, oob_el)
        g_el.Bind(oob_el)
        g_el.code.enc.Ud2()
        Fin(mut g_el) else {
            Assert(false)
            return
        }
        Assert(g_el.SpectreMaskSites().Len() == (if masked { 2 } else { 0 }))
        res_el := Disasm(sys, Code(&g_el)) else {
            Assert(false)
            return
        }
        if lines_el := res_el {
            Assert(HasLineSubstr(lines_el.Items(), "add\tedx, eax"))
            Assert(HasLineSubstr(lines_el.Items(), "mov\teax, edx"))
            Assert(HasLineSubstr(lines_el.Items(), "bsr\tecx, ecx") == masked)
        }
    }
}
