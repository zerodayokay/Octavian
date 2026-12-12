// Why: verifies end-to-end Helios O1/O2 x86-64 compilation from bytecode and IR
// graphs across Win64 and SysV ABIs, including disassembly and failure handling.
// What: 5 pipeline tests covering constant folding, loops/polls/calls/switches,
// budget and malformed-IR failures, CheckShape stubs, and CallJs overlay reads.
// How: runs CompileBytecodePipeline and CompileGraphPipeline and checks relocs, maps,
// exit tables, and llvm-objdump output.

import helios
import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.stack
import oct_heap.word
import oct_object.elements
import masm_x64
import verify_rel

// Verifies that `art` disassembles cleanly with llvm-objdump (when present or required via OCT_REQUIRE_LLVM_OBJDUMP=1),
// satisfies stack-map and recipe invariants, opens cleanly as an ExitTable, and exposes valid stack maps.
PipeVerifyArtifact(sys: &System, a: &Arena, art: &CompiledPipelineCode, want_relocs: bool): layout.CompileError!void {
    if art.code_len <= 0 || art.code_len > art.bytes.Len() {
        fail layout.CompileError.Verify()
    }
    try verify_rel.VerifyAlloc(&art.func, &art.alloc, a)
    try verify_rel.VerifyJ27(&art.func, &art.alloc)

    et := helios.ExitTable.Open(art.exit_bytes) else { fail layout.CompileError.Verify() }
    if et.Count() != art.exit_count {
        fail layout.CompileError.Verify()
    }

    // Stack maps must parse cleanly and cover every ShimSlot call return PC in body/cold tails.
    maps := stack.StackMaps.Of(art.smap_words)
    var code_obj_relocs := 0
    var shim_relocs := 0
    for r in art.relocs {
        match r.kind {
            .Imm32CodeObject { code_obj_relocs += 1 }
            .ShimSlot {
                shim_relocs += 1
                ret_pc := r.at + 4
                m := maps.Lookup(ret_pc) else { fail layout.CompileError.Verify() }
                if !IselTMapIs(&m, &[i64(layout.HeliosClosure)], &[true]) && m.Len() < 1 {
                    fail layout.CompileError.Verify()
                }
            }
            _ {}
        }
    }
    if code_obj_relocs < 1 {
        fail layout.CompileError.Verify()
    }
    if want_relocs && shim_relocs < 1 {
        fail layout.CompileError.Verify()
    }

    // LLVM objdump decode check (all bytes decoded, no decode failure).
    listing := IselTDisasm(sys, art.Text())
    if !listing.found {
        if masm_x64.ObjdumpRequired(sys) {
            fail layout.CompileError.Internal()
        }
        return
    }
    if listing.lines.Len() == 0 {
        fail layout.CompileError.Verify()
    }
    for line in listing.lines.Items() {
        if line == "<none>" || line == "" {
            fail layout.CompileError.Verify()
        }
    }
}

// Builds a counting loop with Poll, CheckBounds, LoadElement, CallRuntime (MopX64.CallShim), and Return.
PipeX64LoopCallGraph(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()

    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    p1 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    store_p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    clim := try g.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 8, helios_ir.NoInputs)
    un := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[p1])
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, &[p0, argc, nt, th, p1])
    _ = try g.SetJump(b0, b1)

    iv := try g.AddPhi(b1, helios_ir.Rep.Int32)
    acc := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    poll := try g.Add(b1, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFrameState(poll, fs0)
    cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, &[iv, un])
    _ = try g.SetBranch(b1, cond, b2, b3)

    cb := try g.Add(b2, helios_ir.Op.CheckBounds, helios_ir.Rep.None, &[iv, clim])
    try g.SetFrameState(cb, fs0)
    el := try g.AddImm(b2, helios_ir.Op.LoadElement, helios_ir.Rep.Tagged, u64(elements.KindHoleyAny), &[store_p, iv])
    call := try g.AddImm(b2, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, 1, &[acc, el])
    try g.SetFrameState(call, fs0)
    next_iv := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, &[iv, c1])
    _ = try g.SetJump(b2, b1)

    try g.SetInput(iv, 0, c0)
    try g.SetInput(iv, 1, next_iv)
    try g.SetInput(acc, 0, p1)
    try g.SetInput(acc, 1, call)

    _ = try g.SetReturn(b3, acc)
    return g
}

// Builds a Switch + guard (Int32AddChecked for O1 or CheckBounds for O2) + Branch + ReturnSentinel graph.
PipeX64SwitchExitGraph(a: &Arena, checked_arith: bool): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    b4 := try g.AddBlock()

    cl := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    x := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[p0])
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, &[cl, argc, nt, th, p0])
    var sw_key := helios_ir.NoNode
    if checked_arith {
        add := try g.Add(b0, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, &[x, c1])
        try g.SetCheckKind(add, helios_ir.CheckKind.NoOverflow)
        try g.SetFrameState(add, fs0)
        sw_key = add
    } else {
        clim := try g.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 8, helios_ir.NoInputs)
        cb := try g.Add(b0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, &[x, clim])
        try g.SetCheckKind(cb, helios_ir.CheckKind.Bounds)
        try g.SetFrameState(cb, fs0)
        sw_key = try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, &[x, c1])
    }
    cases := [u32(0), u32(1)]
    targets := [b1, b2]
    _ = try g.SetSwitch(b0, sw_key, &cases, &targets, b3)

    t0 := try g.AddImm(b1, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.True, helios_ir.NoInputs)
    _ = try g.SetJump(b1, b4)

    f0 := try g.AddImm(b2, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.False, helios_ir.NoInputs)
    _ = try g.SetJump(b2, b4)

    _ = try g.SetReturnSentinel(b3, word.Exc)

    res := try g.AddPhi(b4, helios_ir.Rep.Tagged)
    try g.SetInput(res, 0, t0)
    try g.SetInput(res, 1, f0)
    _ = try g.SetReturn(b4, res)
    return g
}

test "Pipeline x64 bytecode: CompileBytecodePipeline O1 and O2 constant fold, default_entry, and llvm-objdump" (sys: &System) {
    a := sys.arena
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb.SetRegisters(2, 2)
    s0 := try cb.AllocSlot(sem.SlotKind.Arith)
    _ = try cb.Emit(ops.Op.LdInt, &[lumen.OpReg(1), lumen.OpImm(17)])
    _ = try cb.Emit(ops.Op.AddImm, &[lumen.OpReg(1), lumen.OpReg(1), lumen.OpImm(19), lumen.OpSlot(s0)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(1)])
    rec := try cb.Build()
    var profs := [helios.BuildEmptyProfile()]
    profs[0].types = sem.FbInt32

    input := helios.CompileInput(rec: &rec, profiles: &profs)
    cells := helios.PipelineNoCells(unused: 0)
    src := helios.LowStubSource(unused: 0)

    // Win64 default_entry=true (PrologueHeliosDefault + 3 cold shim stack maps) for both O1 and O2.
    for mode in [helios.PipelineMode.O1, helios.PipelineMode.O2] {
        var opts := CompilePipelineOptions.Default(mode, helios_ir.Abi.Win64, 7)
        opts.default_entry = true
        opts.step_budget = 1
        art := try CompileBytecodePipeline(a, &input, src, cells, 0, opts)
        try PipeVerifyArtifact(sys, a, &art, true)
        maps := stack.StackMaps.Of(art.smap_words)
        Assert(maps.Count() >= 3)

        // Compare against unstepped execution.
        var opts_fast := opts
        opts_fast.step_budget = 1 << 20
        art_fast := try CompileBytecodePipeline(a, &input, src, cells, 0, opts_fast)
        Assert(art.pipeline_work == art_fast.pipeline_work)
        Assert(art.bytes.Len() == art_fast.bytes.Len())
        for i in 0..art.bytes.Len() {
            Assert(art.bytes[i] == art_fast.bytes[i])
        }
    }

    // SysV and Win64 witness modes.
    for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
        for mode in [helios.PipelineMode.O1, helios.PipelineMode.O2] {
            opts := CompilePipelineOptions.Default(mode, abi, 11)
            art := try CompileBytecodePipeline(a, &input, src, cells, 0, opts)
            try PipeVerifyArtifact(sys, a, &art, false)
        }
    }
}

test "Pipeline x64 IR: CompileGraphPipeline O1 and O2 over loops, Poll, CallRuntime, ExitIf, Switch (Win64/SysV + llvm-objdump)" (sys: &System) {
    a := sys.arena
    empty := helios.ReprLedger.Empty()

    for mode in [helios.PipelineMode.O1, helios.PipelineMode.O2] {
        for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
            // Loop + Poll + CheckBounds + LoadElement + CallRuntime (CallShim + stack maps).
            var g_loop := try PipeX64LoopCallGraph(a)
            var opts := CompilePipelineOptions.Default(mode, abi, 3)
            opts.step_budget = 1
            art_loop := try CompileGraphPipeline(a, mut g_loop, &empty, opts)
            try PipeVerifyArtifact(sys, a, &art_loop, true)
            maps := stack.StackMaps.Of(art_loop.smap_words)
            // Poll + CallShim (+ Exit stub on O2/O1) produce safepoint entries.
            Assert(maps.Count() >= 2)

            // Parity with large step budget.
            var g_loop2 := try PipeX64LoopCallGraph(a)
            var opts2 := opts
            opts2.step_budget = 1 << 20
            art_loop2 := try CompileGraphPipeline(a, mut g_loop2, &empty, opts2)
            Assert(art_loop.pipeline_work == art_loop2.pipeline_work)
            Assert(art_loop.bytes.Len() == art_loop2.bytes.Len())
            for i in 0..art_loop.bytes.Len() {
                Assert(art_loop.bytes[i] == art_loop2.bytes[i])
            }

            // Switch + ExitIf (ExitEncode) + ReturnSentinel.
            var g_sw := try PipeX64SwitchExitGraph(a, mode == helios.PipelineMode.O1)
            art_sw := try CompileGraphPipeline(a, mut g_sw, &empty, opts)
            try PipeVerifyArtifact(sys, a, &art_sw, false)
            Assert(art_sw.exit_count >= 1)
        }
    }
}

test "Pipeline x64 failures: budget limit, malformed IR, and unsupported ops fail cleanly (G1)" (sys: &System) {
    a := sys.arena
    empty := helios.ReprLedger.Empty()

    // 1. Budget limit exhaustion fails with CompileErrorKind.Limit.
    var g_lim := try PipeX64LoopCallGraph(a)
    var opts_lim := CompilePipelineOptions.Default(helios.PipelineMode.O2, helios_ir.Abi.Win64, 1)
    opts_lim.limits.work_limit = 3
    match CompileGraphPipeline(a, mut g_lim, &empty, opts_lim) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Limit) }
    }

    // 2. Malformed empty graph fails with CompileErrorKind.Verify.
    var g_bad := helios_ir.Graph.New(a)
    opts_ok := CompilePipelineOptions.Default(helios.PipelineMode.O1, helios_ir.Abi.Win64, 1)
    match CompileGraphPipeline(a, mut g_bad, &empty, opts_ok) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }

    // 3. BoxInt32 compiles cleanly; Float16 TypedArray fails cleanly with IselUnsupported (never panics).
    var g_box := helios_ir.Graph.New(a)
    b0 := try g_box.AddBlock()
    p0 := try g_box.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    ux := try g_box.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[p0])
    bx := try g_box.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, &[ux])
    _ = try g_box.SetReturn(b0, bx)
    art_box := try CompileGraphPipeline(a, mut g_box, &empty, opts_ok)
    Assert(art_box.code_len > 0)

    var g_unsup := helios_ir.Graph.New(a)
    u0 := try g_unsup.AddBlock()
    ub := try g_unsup.AddImm(u0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0, helios_ir.NoInputs)
    ui := try g_unsup.AddImm(u0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    uf16 := try g_unsup.AddImm(u0, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Float64, 19, &[ub, ui])
    ubx := try g_unsup.Add(u0, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, &[uf16])
    _ = try g_unsup.SetReturn(u0, ubx)
    match CompileGraphPipeline(a, mut g_unsup, &empty, opts_ok) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Unsupported) }
    }

    // 4. SysV with default_entry=true compiles like Win64: the default prologue and its exit save area.
    var g_sysv := try PipeX64SwitchExitGraph(a, true)
    var opts_sysv := CompilePipelineOptions.Default(helios.PipelineMode.O1, helios_ir.Abi.SysV, 1)
    opts_sysv.default_entry = true
    art_sysv := try CompileGraphPipeline(a, mut g_sysv, &empty, opts_sysv)
    Assert(art_sysv.code_len > 0 && art_sysv.frame_unwind.push_rbp == 1 && art_sysv.frame_unwind.set_rbp == 4)

    // 5. A dependency entry still needs the default entry on either ABI and refuses cleanly with Unsupported.
    for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
        var g_dep := try PipeX64SwitchExitGraph(a, true)
        var opts_dep := CompilePipelineOptions.Default(helios.PipelineMode.O1, abi, 1)
        opts_dep.dep_entry = true
        opts_dep.default_entry = false
        match CompileGraphPipeline(a, mut g_dep, &empty, opts_dep) {
            ok(_) { Assert(false) }
            err(e) { Assert(e.kind == layout.CompileErrorKind.Unsupported) }
        }
    }
}

test "Pipeline x64 regression: Bytecode work_limit parity, Poll InterruptStep exit wiring, ReturnSentinel Term, and bad Cond imm" (sys: &System) {
    a := sys.arena
    empty := helios.ReprLedger.Empty()

    // 1. CompileBytecodePipeline tight work_limit must reject identically for step_budget=1 and step_budget=1<<20.
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb.SetRegisters(2, 2)
    s0 := try cb.AllocSlot(sem.SlotKind.Arith)
    _ = try cb.Emit(ops.Op.LdInt, &[lumen.OpReg(1), lumen.OpImm(17)])
    _ = try cb.Emit(ops.Op.AddImm, &[lumen.OpReg(1), lumen.OpReg(1), lumen.OpImm(19), lumen.OpSlot(s0)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(1)])
    rec := try cb.Build()
    var profs := [helios.BuildEmptyProfile()]
    profs[0].types = sem.FbInt32
    input := helios.CompileInput(rec: &rec, profiles: &profs)
    cells := helios.PipelineNoCells(unused: 0)
    src := helios.LowStubSource(unused: 0)

    for budget in [1, 1 << 20] {
        var opts_lim := CompilePipelineOptions.Default(helios.PipelineMode.O1, helios_ir.Abi.Win64, 5)
        opts_lim.step_budget = budget
        opts_lim.limits.work_limit = 2
        match CompileBytecodePipeline(a, &input, src, cells, 0, opts_lim) {
            ok(_) { Assert(false) }
            err(e) { Assert(e.kind == layout.CompileErrorKind.Limit) }
        }
    }

    // 2. Poll with FrameState alone (no CheckBounds/Exit) must emit Poll InterruptStep -> Exit stub + stack map.
    for mode in [helios.PipelineMode.O1, helios.PipelineMode.O2] {
        for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
            var g_poll := helios_ir.Graph.New(a)
            pb0 := try g_poll.AddBlock()
            pcl := try g_poll.AddImm(pb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
            pargc := try g_poll.AddImm(pb0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
            pnt := try g_poll.AddImm(pb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
            pth := try g_poll.AddImm(pb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
            pa0 := try g_poll.AddImm(pb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
            pfs := try g_poll.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, &[pcl, pargc, pnt, pth, pa0])
            poll := try g_poll.Add(pb0, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
            try g_poll.SetFrameState(poll, pfs)
            _ = try g_poll.SetReturn(pb0, pa0)
            opts_p := CompilePipelineOptions.Default(mode, abi, 9)
            art_p := try CompileGraphPipeline(a, mut g_poll, &empty, opts_p)
            try PipeVerifyArtifact(sys, a, &art_p, true)
            Assert(art_p.exit_count == 1)
            maps_p := stack.StackMaps.Of(art_p.smap_words)
            // Poll slow-path Interrupt return + shared Exit stub return.
            Assert(maps_p.Count() >= 2)
        }
    }

    // 3. ReturnSentinel(word.Term) compiles and disassembles cleanly on Win64 (default_entry) and SysV.
    for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
        var g_term := helios_ir.Graph.New(a)
        tb0 := try g_term.AddBlock()
        _ = try g_term.SetReturnSentinel(tb0, word.Term)
        var opts_t := CompilePipelineOptions.Default(helios.PipelineMode.O2, abi, 12)
        if abi == helios_ir.Abi.Win64 {
            opts_t.default_entry = true
        }
        art_t := try CompileGraphPipeline(a, mut g_term, &empty, opts_t)
        try PipeVerifyArtifact(sys, a, &art_t, abi == helios_ir.Abi.Win64)
    }

    // 4. Out-of-range Jcc condition code (> 15) in MachFunc fails CompileEmitIsel with Verify (never panics).
    var g_one := helios_ir.Graph.New(a)
    ob0 := try g_one.AddBlock()
    ov := try g_one.AddImm(ob0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    _ = try g_one.SetReturn(ob0, ov)

    var f_bad := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    empty_args: [0]helios_ir.Vreg = []
    _ = try f_bad.StartBlock(0)
    _ = try f_bad.AddInst(u16(MopX64.Jcc), 20, helios_ir.InstTerminator, helios_ir.RegSet.None())
    _ = try f_bad.AddSucc(1, &empty_args)
    _ = try f_bad.AddSucc(1, &empty_args)
    _ = try f_bad.StartBlock(1)
    _ = try f_bad.AddInst(u16(MopX64.Return), 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f_bad.Finish(a)
    var ab_bad := try helios_ir.MachAllocBuild.New(a, &f_bad)
    al_bad := try ab_bad.Finish(a)
    match CompileEmitIsel(a, &g_one, &f_bad, &al_bad, CompilePipelineOptions.Default(helios.PipelineMode.O1, helios_ir.Abi.Win64, 1)) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }
}

test "L6-15 Pipeline x64 Helios O1: CheckShape A-22 exit stub and CallJs overlay read (llvm-objdump)" (sys: &System) {
    a := sys.arena
    empty := helios.ReprLedger.Empty()

    // 1. Helios O1 graph with CheckShape (both 1-shape and 2-shape guards) + CallJs.
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    recv := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    callee := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, &[p0, argc, nt, th, recv, callee])

    recv_idx := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[recv])
    s1 := try g.AddExtra(&[u32(257)])
    chk1 := try g.AddImm(b0, helios_ir.Op.CheckShape, helios_ir.Rep.None, s1, &[recv_idx])
    try g.SetFrameState(chk1, fs0)
    try g.SetSite(chk1, 0, 12)

    s2 := try g.AddExtra(&[u32(257), u32(258)])
    chk2 := try g.AddImm(b0, helios_ir.Op.CheckShape, helios_ir.Rep.None, s2, &[recv_idx])
    try g.SetFrameState(chk2, fs0)
    try g.SetSite(chk2, 0, 20)

    res := try g.Add(b0, helios_ir.Op.CallJs, helios_ir.Rep.Tagged, &[callee, th, recv])
    try g.SetFrameState(res, fs0)
    _ = try g.SetReturn(b0, res)

    // With owner_agent == 3 (agent-owned code) and with owner_agent == 0 (dynamic cx.agent_id compare).
    for owner in [u32(3), u32(0)] {
        var opts := CompilePipelineOptions.Default(helios.PipelineMode.O1, helios_ir.Abi.Win64, 17)
        opts.default_entry = true
        opts.owner_agent = owner
        art := try CompileGraphPipeline(a, mut g, &empty, opts)
        try PipeVerifyArtifact(sys, a, &art, true)
        Assert(art.exit_count == 2)

        listing := IselTDisasm(sys, art.Text())
        Assert(listing.found || !masm_x64.ObjdumpRequired(sys))
        if listing.found {
            lines := listing.lines.Items()
            var saw_overlay := false
            var saw_shape_exit_stub := false
            var saw_shape_save := false
            for i in 0..lines.Len() {
                if i + 10 < lines.Len() &&
                    lines[i] == "mov\trcx, qword ptr [r15 + 0x40]" &&
                    lines[i + 1] == "test\trcx, rcx" &&
                    lines[i + 2].StartsWith("je\t") &&
                    lines[i + 3] == "cmp\teax, dword ptr [rcx - 0x40]" &&
                    lines[i + 4].StartsWith("jae\t") &&
                    lines[i + 5] == "shl\trax, 0x4" &&
                    lines[i + 6] == "mov\trcx, qword ptr [rcx + rax + 0x8]" &&
                    lines[i + 7] == "test\trcx, rcx" &&
                    lines[i + 8].StartsWith("jne\t") &&
                    lines[i + 9] == "mov\trcx, qword ptr [r8 + 0x8]" &&
                    lines[i + 10] == "call\trcx" {
                    saw_overlay = true
                }
                if lines[i] == "or\tr11d, 0x40000000" {
                    if i + 2 < lines.Len() &&
                        lines[i + 1].StartsWith("lea\trdx, [rbp") &&
                        lines[i + 2] == "mov\tr8d, r11d" {
                        saw_shape_exit_stub = true
                    }
                }
                if lines[i].StartsWith("mov\tdword ptr [rbp") && lines[i].EndsWith(", r11d") &&
                    i + 2 < lines.Len() && lines[i + 1].StartsWith("mov\tr11d, ") && lines[i + 2].StartsWith("jmp\t") {
                    saw_shape_save = true
                }
            }
            Assert(saw_overlay)
            Assert(saw_shape_exit_stub)
            Assert(saw_shape_save)
        }
        // Rebuild graph because CompileGraphPipeline mutates passes in place.
        if owner == 3 {
            g = helios_ir.Graph.New(a)
            b0_b := try g.AddBlock()
            p0_b := try g.AddImm(b0_b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
            argc_b := try g.AddImm(b0_b, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
            nt_b := try g.AddImm(b0_b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
            th_b := try g.AddImm(b0_b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
            recv_b := try g.AddImm(b0_b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
            callee_b := try g.AddImm(b0_b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
            fs0_b := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, &[p0_b, argc_b, nt_b, th_b, recv_b, callee_b])
            ri_b := try g.Add(b0_b, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[recv_b])
            s1_b := try g.AddExtra(&[u32(257)])
            c1_b := try g.AddImm(b0_b, helios_ir.Op.CheckShape, helios_ir.Rep.None, s1_b, &[ri_b])
            try g.SetFrameState(c1_b, fs0_b)
            try g.SetSite(c1_b, 0, 12)
            res_b := try g.Add(b0_b, helios_ir.Op.CallJs, helios_ir.Rep.Tagged, &[callee_b, th_b, recv_b])
            try g.SetFrameState(res_b, fs0_b)
            _ = try g.SetReturn(b0_b, res_b)
        }
    }
}
