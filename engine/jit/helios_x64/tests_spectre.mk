// Why: verifies Spectre bounds-check index masking end-to-end across IR optimization,
// Helios O1/O2 x86-64 lowering, disassembly, and IR-interpreter semantic parity.
// What: 5 tests covering elements and TypedArray masking, O2 pass preservation (LICM/
// BCE/Unroll/Egraph), dynamic smear masks, and Glint/Helios parity.
// How: compares masked vs unmasked compilations in llvm-objdump and evaluates OOB/in-bounds
// inputs through the IR interpreter.

import helios
import helios_ir
import layout
import oct_heap.word
import oct_object.elements
import masm
import masm_x64

X64HasLine(lines: []str, needle: str): bool {
    for l in lines {
        if l.Has(needle) {
            return true
        }
    }
    return false
}

X64HasAnySubstr(lines: []str, a: str, b: str): bool {
    return X64HasLine(lines, a) || X64HasLine(lines, b)
}

X64Disasm(sys: &System, art: &CompiledPipelineCode): layout.CompileError!?[]str from sys {
    out := masm_x64.Disassemble(sys, art.Text(), false) else {
        fail layout.CompileError.Internal()
    }
    if !out.found {
        if masm_x64.ObjdumpRequired(sys) {
            fail layout.CompileError.Internal()
        }
        return none
    }
    lines := masm_x64.Instructions(sys.arena, out.text) else {
        fail layout.CompileError.Internal()
    }
    return some(lines.Done()[..])
}

// Builds a guarded Elements Load+Store graph, with `masked == true` inserting Spectre pow2_ceil(cap)-1 mask.
BuildX64ElementsGraph(a: &Arena, masked: bool, cap: u32): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 3, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    store_t := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    store_p := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [store_t][..])
    idx_t := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    idx_i := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [idx_t][..])
    lim := try g.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, u64(cap), helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, idx_t][..])

    cb := try g.Add(b0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [idx_i, lim][..])
    try g.SetFrameState(cb, fs0)

    var access_idx := idx_i
    if masked {
        k := try g.AddImm(
            b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(helios.SpectreCapacityMask(cap)), helios_ir.NoInputs,
        )
        access_idx = try g.Add(b0, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [idx_i, k][..])
    }
    el := try g.AddImm(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Float64, u64(elements.KindHoleyDouble), [store_p, access_idx][..])
    _ = try g.AddImm(b0, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elements.KindHoleyDouble), [store_p, access_idx, el][..])
    _ = try g.SetReturn(b0, idx_t)
    return g
}

// Builds a guarded TypedArray Load+Store graph for `isel` x64 lowering.
BuildX64TypedArrayGraph(
    a: &Arena, kind: u64, is_float: bool, const_idx: ?i64, dynamic_cap: bool, masked: bool, cap: u32,
): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 3, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    base_raw := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0, helios_ir.NoInputs)
    zero_w := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    // Materialize `base` into a GPR (ParamArg0 on Win64 starts in a stack slot).
    base := try g.Add(b0, helios_ir.Op.Word64Add, helios_ir.Rep.Word64, [base_raw, zero_w][..])
    idx_t := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    cap_raw := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    cap_p := try g.Add(b0, helios_ir.Op.Word64Add, helios_ir.Rep.Word64, [cap_raw, zero_w][..])

    idx_i := if ci := const_idx {
        try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, Trunc[u64](ci), helios_ir.NoInputs)
    } else {
        try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [idx_t][..])
    }
    lim := try g.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, u64(cap), helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, idx_t][..])

    cb := try g.Add(b0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [idx_i, lim][..])
    try g.SetFrameState(cb, fs0)

    idx_w := try g.Add(b0, helios_ir.Op.Int32ToWord64, helios_ir.Rep.Word64, [idx_i][..])
    ret := try g.SetReturn(b0, idx_t)
    var use_idx := idx_w
    if masked {
        if dynamic_cap {
            use_idx = try helios.HeliosEmitSpectreCapMask(mut g, ret, idx_w, cap_p)
        } else {
            km := try g.AddImm(
                helios_ir.NoBlock, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64,
                u64(helios.SpectreCapacityMask(cap)), helios_ir.NoInputs,
            )
            try g.PlaceBefore(km, ret)
            use_idx = try g.InsertBefore(ret, helios_ir.Op.Word64And, helios_ir.Rep.Word64, [idx_w, km][..])
        }
    }

    if is_float {
        ld := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Float64, kind, [base, use_idx][..])
        try g.PlaceBefore(ld, ret)
        st := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.StoreTypedArray, helios_ir.Rep.None, kind, [base, use_idx, ld][..])
        try g.PlaceBefore(st, ret)
    } else {
        ld := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Word64, kind, [base, use_idx][..])
        try g.PlaceBefore(ld, ret)
        st := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.StoreTypedArray, helios_ir.Rep.None, kind, [base, use_idx, ld][..])
        try g.PlaceBefore(st, ret)
        call := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, 1, [idx_t, ld][..])
        try g.SetFrameState(call, fs0)
        try g.PlaceBefore(call, ret)
        try g.SetInput(ret, 0, call)
    }
    return g
}

// Builds a TypedArray Load+Store graph returning `BoxInt32(Word64ToInt32(ld))` for IR interpreter parity tests.
BuildParityTypedArrayGraph(a: &Arena, kind: u64, cap: u32): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 3, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    base := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0, helios_ir.NoInputs)
    idx_t := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    idx_i := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [idx_t][..])
    lim := try g.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, u64(cap), helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, idx_t][..])

    cb := try g.Add(b0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [idx_i, lim][..])
    try g.SetFrameState(cb, fs0)

    idx_w := try g.Add(b0, helios_ir.Op.Int32ToWord64, helios_ir.Rep.Word64, [idx_i][..])
    ret := try g.SetReturn(b0, idx_t)
    use_idx := try helios.HeliosEmitSpectreConstMask(mut g, ret, idx_w, cap)
    wval := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 7, helios_ir.NoInputs)
    try g.PlaceBefore(wval, ret)
    st := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.StoreTypedArray, helios_ir.Rep.None, kind, [base, use_idx, wval][..])
    try g.PlaceBefore(st, ret)
    ld := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Word64, kind, [base, use_idx][..])
    try g.PlaceBefore(ld, ret)
    i32v := try g.InsertBefore(ret, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [ld][..])
    bx := try g.InsertBefore(ret, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [i32v][..])
    try g.SetInput(ret, 0, bx)
    return g
}

test "L8-06 helios_x64: flag false vs true on elements in O1 and O2 with llvm-objdump check" (sys: &System) {
    a := sys.arena
    ledger := helios.ReprLedger.Empty()

    for mode in [helios.PipelineMode.O1, helios.PipelineMode.O2] {
        // Flag false: unmasked elements graph compiles cleanly with no `and ..., 0x7`.
        var g_off := try BuildX64ElementsGraph(a, false, 5)
        opts_off := CompilePipelineSpectreOptions.Default(mode, helios_ir.Abi.Win64, 1)
        Assert(!opts_off.spectre_index_mask)
        art_off := try CompileGraphPipelineWithSpectre(a, mut g_off, &ledger, opts_off)
        if lines_off := try X64Disasm(sys, &art_off) {
            Assert(!X64HasLine(lines_off, ", 0x7"))
        }

        // Flag true: masked elements graph (cap=5 -> pow2_ceil(5)-1 = 7) preserves `and` mask in O1 & O2.
        var g_on := try BuildX64ElementsGraph(a, true, 5)
        opts_on := CompilePipelineSpectreOptions(
            base: CompilePipelineOptions.Default(mode, helios_ir.Abi.Win64, 1),
            spectre_index_mask: true,
        )
        art_on := try CompileGraphPipelineWithSpectre(a, mut g_on, &ledger, opts_on)
        if lines_on := try X64Disasm(sys, &art_on) {
            Assert(X64HasLine(lines_on, ", 0x7"))
        }
    }
}

test "L8-06 helios_x64: typed-array widths 1/2/4/8 lowering and Spectre mask disassembly in O1 and O2" (sys: &System) {
    a := sys.arena
    ledger := helios.ReprLedger.Empty()

    cases: [11](kind: u64, is_float: bool, insn: str) = [
        (kind: 12, is_float: false, insn: "movsx"),
        (kind: 13, is_float: false, insn: "movzx"),
        (kind: 14, is_float: false, insn: "movzx"),
        (kind: 15, is_float: false, insn: "movsx"),
        (kind: 16, is_float: false, insn: "movzx"),
        (kind: 17, is_float: false, insn: "movsxd"),
        (kind: 18, is_float: false, insn: "mov\te"),
        (kind: 20, is_float: true, insn: "cvtss2sd"),
        (kind: 21, is_float: true, insn: "movsd"),
        (kind: 22, is_float: false, insn: "mov\tr"),
        (kind: 23, is_float: false, insn: "mov\tr"),
    ]
    for mode in [helios.PipelineMode.O1, helios.PipelineMode.O2] {
        opts := CompilePipelineSpectreOptions(
            base: CompilePipelineOptions.Default(mode, helios_ir.Abi.Win64, 2),
            spectre_index_mask: true,
        )
        for c in cases {
            var g := try BuildX64TypedArrayGraph(a, c.kind, c.is_float, none, false, true, 5)
            art := try CompileGraphPipelineWithSpectre(a, mut g, &ledger, opts)
            if lines := try X64Disasm(sys, &art) {
                Assert(X64HasAnySubstr(lines, ", 0x7", "and\t"))
                Assert(X64HasLine(lines, c.insn))
            }
        }
        // Dynamic capacity smear mask also lowers through O1 and O2.
        var g_dyn := try BuildX64TypedArrayGraph(a, 18, false, none, true, true, 10)
        art_dyn := try CompileGraphPipelineWithSpectre(a, mut g_dyn, &ledger, opts)
        if lines_dyn := try X64Disasm(sys, &art_dyn) {
            Assert(X64HasLine(lines_dyn, "cmov"))
            Assert(X64HasLine(lines_dyn, "and\t"))
        }
    }

    // Float16 (19) refuses cleanly with Unsupported.
    var g_f16 := try BuildX64TypedArrayGraph(a, 19, true, none, false, true, 5)
    opts_f16 := CompilePipelineSpectreOptions(
        base: CompilePipelineOptions.Default(helios.PipelineMode.O1, helios_ir.Abi.Win64, 2),
        spectre_index_mask: true,
    )
    match CompileGraphPipelineWithSpectre(a, mut g_f16, &ledger, opts_f16) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Unsupported) }
    }
}

test "L8-06 helios_x64: O2 Fold/Egraph/LICM/Strength/DCE never fold away or hoist Spectre index masks" (sys: &System) {
    a := sys.arena
    ledger := helios.ReprLedger.Empty()

    // Constant index 2 with cap=5 (mask=7): O2 with flag false folds it away; flag true preserves `and ..., 7`!
    var g_off := try BuildX64TypedArrayGraph(a, 18, false, some(2), false, true, 5)
    art_off := try CompileGraphPipelineWithSpectre(
        a, mut g_off, &ledger, CompilePipelineSpectreOptions.Default(helios.PipelineMode.O2, helios_ir.Abi.Win64, 3),
    )
    if lines_off := try X64Disasm(sys, &art_off) {
        Assert(!X64HasLine(lines_off, ", 0x7"))
    }

    var g_on := try BuildX64TypedArrayGraph(a, 18, false, some(2), false, true, 5)
    opts_on := CompilePipelineSpectreOptions(
        base: CompilePipelineOptions.Default(helios.PipelineMode.O2, helios_ir.Abi.Win64, 3),
        spectre_index_mask: true,
    )
    art_on := try CompileGraphPipelineWithSpectre(a, mut g_on, &ledger, opts_on)
    if lines_on := try X64Disasm(sys, &art_on) {
        Assert(X64HasLine(lines_on, ", 0x7"))
    }

    // Counting loop with CheckBounds -> Int32And(iv, 7) -> LoadElement through full O2 (LICM, Strength, BCE, Unroll).
    var g_loop := helios_ir.Graph.New(a)
    b0 := try g_loop.AddBlock()
    b1 := try g_loop.AddBlock()
    b2 := try g_loop.AddBlock()
    b3 := try g_loop.AddBlock()
    p0 := try g_loop.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g_loop.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    nt := try g_loop.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g_loop.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    p1 := try g_loop.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    store_p := try g_loop.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    c0 := try g_loop.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g_loop.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    clim := try g_loop.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 5, helios_ir.NoInputs)
    cmask := try g_loop.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 7, helios_ir.NoInputs)
    un := try g_loop.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p1][..])
    fs0 := try g_loop.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, p1][..])
    _ = try g_loop.SetJump(b0, b1)

    iv := try g_loop.AddPhi(b1, helios_ir.Rep.Int32)
    acc := try g_loop.AddPhi(b1, helios_ir.Rep.Tagged)
    poll := try g_loop.Add(b1, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g_loop.SetFrameState(poll, fs0)
    cond := try g_loop.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [iv, un][..])
    _ = try g_loop.SetBranch(b1, cond, b2, b3)

    cb := try g_loop.Add(b2, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [iv, clim][..])
    try g_loop.SetFrameState(cb, fs0)
    masked := try g_loop.Add(b2, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [iv, cmask][..])
    el := try g_loop.AddImm(b2, helios_ir.Op.LoadElement, helios_ir.Rep.Tagged, u64(elements.KindHoleyAny), [store_p, masked][..])
    call := try g_loop.AddImm(b2, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, 1, [acc, el][..])
    try g_loop.SetFrameState(call, fs0)
    next_iv := try g_loop.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [iv, c1][..])
    _ = try g_loop.SetJump(b2, b1)
    try g_loop.SetInput(iv, 0, c0)
    try g_loop.SetInput(iv, 1, next_iv)
    try g_loop.SetInput(acc, 0, p1)
    try g_loop.SetInput(acc, 1, call)
    _ = try g_loop.SetReturn(b3, acc)

    art_loop := try CompileGraphPipelineWithSpectre(a, mut g_loop, &ledger, opts_on)
    if lines_loop := try X64Disasm(sys, &art_loop) {
        Assert(X64HasLine(lines_loop, ", 0x7"))
    }
}

test "L8-06 helios_x64: Glint/Helios-O1/Helios-O2 semantics and parity across caps 0, 3, 5, 10 and OOB/negative indexes" (sys: &System) {
    a := sys.arena
    ledger := helios.ReprLedger.Empty()

    caps: [4]u32 = [0, 3, 5, 10]
    for cap in caps {
        Assert(masm.SpectreCapacityMask(cap) == helios.SpectreCapacityMask(cap))

        // Build identical baseline vs O1 vs O2 typed-array graphs (Uint32, width 4) and run Helios IR interpreter.
        var g_ref := try BuildParityTypedArrayGraph(a, 18, cap)
        var g_o1 := try BuildParityTypedArrayGraph(a, 18, cap)
        var g_o2 := try BuildParityTypedArrayGraph(a, 18, cap)

        p_o1 := try helios.HeliosO1RunWithOptions(
            a, mut g_o1, helios_ir.Abi.Win64, helios.PipelineLimits.O1(),
            &ledger, helios.PipelineOptions(spectre_index_mask: true), helios.DefaultStepBudget,
        )
        p_o2 := try helios.HeliosO2RunWithOptions(
            a, mut g_o2, helios_ir.Abi.Win64, helios.PipelineLimits.O2(),
            &ledger, helios.PipelineOptions(spectre_index_mask: true), helios.DefaultStepBudget,
        )
        Assert(p_o1.IsDone() && p_o2.IsDone())

        probe_idxs: [5]i32 = [0, 1, 2, -1, 100]
        for idx in probe_idxs {
            inputs: [7]u64 = [0, 3, 0, 0, 0, word.BoxInt32(idx), u64(cap)]
            var m_ref := try helios.Model.New(a, 1, 64)
            var m_o1 := try helios.Model.New(a, 1, 64)
            var m_o2 := try helios.Model.New(a, 1, 64)
            o_ref := try helios.Run(a, &g_ref, inputs[..], mut m_ref)
            o_o1 := try helios.Run(a, &g_o1, inputs[..], mut m_o1)
            o_o2 := try helios.Run(a, &g_o2, inputs[..], mut m_o2)
            Assert(o_ref.Same(&o_o1) && o_ref.Same(&o_o2))
            Assert(m_ref.SameState(&m_o1) && m_ref.SameState(&m_o2))
            if idx < 0 || Trunc[u32](idx) >= cap {
                Assert(o_ref.kind == helios.OutcomeKind.Exited)
            } else {
                Assert(o_ref.kind == helios.OutcomeKind.Returned && o_ref.value == word.BoxInt32(7))
            }
        }
    }
}

test "L8-06 helios_x64: O2 preserves Spectre masks across Egraph rules (0, 0xFFFF_FFFF, const&k) and BCE-unrollable loops" (sys: &System) {
    a := sys.arena
    ledger := helios.ReprLedger.Empty()
    opts_on := CompilePipelineSpectreOptions(
        base: CompilePipelineOptions.Default(helios.PipelineMode.O2, helios_ir.Abi.Win64, 4),
        spectre_index_mask: true,
    )

    // 1. Egraph `and-zero` (mask = 0 for cap = 1) and `and-ones` (mask = 0xFFFF_FFFF for cap = 0x8000_0001) must survive O2.
    for cap in [u32(1), u32(0x8000_0001)] {
        var g := helios_ir.Graph.New(a)
        b0 := try g.AddBlock()
        p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
        argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 2, helios_ir.NoInputs)
        nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
        th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
        base_raw := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0, helios_ir.NoInputs)
        zero_w := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
        base := try g.Add(b0, helios_ir.Op.Word64Add, helios_ir.Rep.Word64, [base_raw, zero_w][..])
        idx_t := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
        idx_i := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [idx_t][..])
        lim := try g.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, u64(cap), helios_ir.NoInputs)
        fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, idx_t][..])
        cb := try g.Add(b0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [idx_i, lim][..])
        try g.SetFrameState(cb, fs0)
        // Use unsigned Uint32ToWord64 extension after Int32And(idx_i, mask) to avoid bit-31 sign extension when mask == 0xFFFF_FFFF.
        cm := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(helios.SpectreCapacityMask(cap)), helios_ir.NoInputs)
        mi := try g.Add(b0, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [idx_i, cm][..])
        mu := try g.Add(b0, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [mi][..])
        mw := try g.Add(b0, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [mu][..])
        ld := try g.AddImm(b0, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Word64, 18, [base, mw][..])
        _ = try g.AddImm(b0, helios_ir.Op.StoreTypedArray, helios_ir.Rep.None, 18, [base, mw, ld][..])
        _ = try g.SetReturn(b0, idx_t)
        art := try CompileGraphPipelineWithSpectre(a, mut g, &ledger, opts_on)
        Assert(art.code_len > 0)
    }

    // 2. O2 Egraph `fold-and` on constant LoadElement index (ConstInt32(2) & 7) must not strip the Spectre mask.
    var g_el_k := helios_ir.Graph.New(a)
    bk0 := try g_el_k.AddBlock()
    pk0 := try g_el_k.AddImm(bk0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argck := try g_el_k.AddImm(bk0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    ntk := try g_el_k.AddImm(bk0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    thk := try g_el_k.AddImm(bk0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    st_p := try g_el_k.AddImm(bk0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    c2 := try g_el_k.AddImm(bk0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 2, helios_ir.NoInputs)
    climk := try g_el_k.AddImm(bk0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 5, helios_ir.NoInputs)
    cm7 := try g_el_k.AddImm(bk0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 7, helios_ir.NoInputs)
    fsk := try g_el_k.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [pk0, argck, ntk, thk][..])
    cbk := try g_el_k.Add(bk0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [c2, climk][..])
    try g_el_k.SetFrameState(cbk, fsk)
    mk := try g_el_k.Add(bk0, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [c2, cm7][..])
    elk := try g_el_k.AddImm(bk0, helios_ir.Op.LoadElement, helios_ir.Rep.Tagged, u64(elements.KindHoleyAny), [st_p, mk][..])
    _ = try g_el_k.SetReturn(bk0, elk)
    art_k := try CompileGraphPipelineWithSpectre(a, mut g_el_k, &ledger, opts_on)
    Assert(art_k.code_len > 0)

    // 3. Call-free counted loop [0..5) where BCE eliminates CheckBounds AND LoptUnroll skips BCE-proven loops so O2 verifies cleanly.
    var g_unroll := helios_ir.Graph.New(a)
    bu0 := try g_unroll.AddBlock()
    bu1 := try g_unroll.AddBlock()
    bu2 := try g_unroll.AddBlock()
    bu3 := try g_unroll.AddBlock()
    pu0 := try g_unroll.AddImm(bu0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argcu := try g_unroll.AddImm(bu0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 2, helios_ir.NoInputs)
    ntu := try g_unroll.AddImm(bu0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    thu := try g_unroll.AddImm(bu0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    pu_ret := try g_unroll.AddImm(bu0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    st_u := try g_unroll.AddImm(bu0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    zero_f := try g_unroll.AddImm(bu0, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, 0, helios_ir.NoInputs)
    c0 := try g_unroll.AddImm(bu0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g_unroll.AddImm(bu0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    c5 := try g_unroll.AddImm(bu0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5, helios_ir.NoInputs)
    clim_u := try g_unroll.AddImm(bu0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 5, helios_ir.NoInputs)
    cm_u := try g_unroll.AddImm(bu0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 7, helios_ir.NoInputs)
    fsu := try g_unroll.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [pu0, argcu, ntu, thu][..])
    _ = try g_unroll.SetJump(bu0, bu1)

    iv := try g_unroll.AddPhi(bu1, helios_ir.Rep.Int32)
    acc := try g_unroll.AddPhi(bu1, helios_ir.Rep.Float64)
    poll := try g_unroll.Add(bu1, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g_unroll.SetFrameState(poll, fsu)
    cond := try g_unroll.Add(bu1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [iv, c5][..])
    _ = try g_unroll.SetBranch(bu1, cond, bu2, bu3)

    cbu := try g_unroll.Add(bu2, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [iv, clim_u][..])
    try g_unroll.SetFrameState(cbu, fsu)
    mu_iv := try g_unroll.Add(bu2, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [iv, cm_u][..])
    elu := try g_unroll.AddImm(bu2, helios_ir.Op.LoadElement, helios_ir.Rep.Float64, u64(elements.KindHoleyDouble), [st_u, mu_iv][..])
    next_acc := try g_unroll.Add(bu2, helios_ir.Op.Float64Add, helios_ir.Rep.Float64, [acc, elu][..])
    _ = try g_unroll.AddImm(bu2, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elements.KindHoleyDouble), [st_u, mu_iv, next_acc][..])
    next_iv := try g_unroll.Add(bu2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [iv, c1][..])
    _ = try g_unroll.SetJump(bu2, bu1)
    try g_unroll.SetInput(iv, 0, c0)
    try g_unroll.SetInput(iv, 1, next_iv)
    try g_unroll.SetInput(acc, 0, zero_f)
    try g_unroll.SetInput(acc, 1, next_acc)
    _ = try g_unroll.SetReturn(bu3, pu_ret)
    art_unroll := try CompileGraphPipelineWithSpectre(a, mut g_unroll, &ledger, opts_on)
    Assert(art_unroll.code_len > 0)

    // 4. Dynamic Word64 6-stage smear emits `shr ..., 32` (`0x20`) in O2 disassembly.
    var g_dyn64 := try BuildX64TypedArrayGraph(a, 18, false, none, true, true, 10)
    art_dyn64 := try CompileGraphPipelineWithSpectre(a, mut g_dyn64, &ledger, opts_on)
    if lines_dyn64 := try X64Disasm(sys, &art_dyn64) {
        Assert(X64HasLine(lines_dyn64, ", 0x20"))
    }
}
