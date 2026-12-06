// Why: exposes the public x86-64 compilation entry points and entry-block parameter/
// OSR-value lowering helpers for Helios O1 and O2.
// What: CompileGraphPipeline*, CompileBytecodePipeline*, CompileInlineBytecodePipeline*,
// CompileOsrBytecodePipeline*, and frame/param/shim prologue helpers.
// How: lowers Op.Param and Op.OsrValue from rbx while live (falling back to the saved
// frame offset), scans frame scratch/YMM requirements, and drives compile_pipeline.mk.

import helios
import helios_ir
import layout
import masm
import masm_x64
import oct_heap.stack
import oct_heap.word
import oct_platform.cpu

// Maps `helios_ir.Gpr` to `masm_x64.Gpr`.
PipeMasmGpr(r: helios_ir.Gpr): masm_x64.Gpr {
    return match r {
        .Rax { masm_x64.Gpr.Rax }
        .Rcx { masm_x64.Gpr.Rcx }
        .Rdx { masm_x64.Gpr.Rdx }
        .Rbx { masm_x64.Gpr.Rbx }
        .Rsp { masm_x64.Gpr.Rsp }
        .Rbp { masm_x64.Gpr.Rbp }
        .Rsi { masm_x64.Gpr.Rsi }
        .Rdi { masm_x64.Gpr.Rdi }
        .R8 { masm_x64.Gpr.R8 }
        .R9 { masm_x64.Gpr.R9 }
        .R10 { masm_x64.Gpr.R10 }
        .R11 { masm_x64.Gpr.R11 }
        .R12 { masm_x64.Gpr.R12 }
        .R13 { masm_x64.Gpr.R13 }
        .R14 { masm_x64.Gpr.R14 }
        .R15 { masm_x64.Gpr.R15 }
    }
}

PipeMasmXmm(x: int): masm_x64.Xmm {
    return Cast[masm_x64.Xmm](x)
}

PipeSlotMem(at: i32): masm_x64.Mem {
    return masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, at * Trunc[i32](layout.FrameWordBytes))
}

PipeSwitchKeyGpr(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, loc: helios_ir.Location): layout.CompileError!masm_x64.Gpr {
    match loc.kind {
        .Gpr { return PipeMasmGpr(loc.Gpr()) }
        .Slot {
            e.MovRM(masm_x64.Width.W32, masm_x64.Gpr.R11, PipeSlotMem(loc.at))
            return masm_x64.Gpr.R11
        }
        .Const {
            if int(loc.at) >= f.ConstCount() {
                fail layout.CompileError.Internal()
            }
            c := f.ConstAt(Trunc[u32](loc.at))
            e.MovRI(masm_x64.Width.W32, masm_x64.Gpr.R11, Trunc[i32](c.bits))
            return masm_x64.Gpr.R11
        }
        _ { fail layout.CompileError.Internal() }
    }
}

PipeEmitMovesAt(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, p: helios_ir.MachPoint): layout.CompileError!void {
    for m in al.MovesAt(p) {
        try IselEncMove(e, f, m)
    }
}

PipeEmitEdgeMoves(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, edge_id: u32): layout.CompileError!void {
    for m in al.EdgeMoves(edge_id) {
        try IselEncMove(e, f, m)
    }
}

PipeEdgeLabel(f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, edge_id: u32, block_labels: []masm_x64.Label, tramps: mut List[PipeTrampoline], e: mut masm_x64.Enc): layout.CompileError!masm_x64.Label {
    to := f.EdgeAt(edge_id).to
    if int(to) >= block_labels.Len() {
        fail layout.CompileError.Internal()
    }
    if al.EdgeMoves(edge_id).Len() == 0 {
        return block_labels[int(to)]
    }
    lbl := e.NewLabel()
    tramps.Push(PipeTrampoline(label: lbl, edge: edge_id, target: to)) else { fail helios_ir.LimitError() }
    return lbl
}

PipeEmitLoadLumenFrame(e: mut masm_x64.Enc) {
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    e.MovRM(w64, r11, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxVmBase)))
    e.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](layout.HeliosLumenOffset)))
}

// Loads an entry-block `Op.Param`: uses `rbx` directly while `rbx_live` holds (zero extra loads!),
// falling back to `[r15 + CxVmBase] + [rbp + HeliosLumenOffset]` once `rbx` has been clobbered.
PipeEmitParamLoad(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, param_imm: u64, rbx_live: bool): layout.CompileError!void {
    ops := f.Operands(ii)
    if ops.Len() < 1 || ops[0].kind != helios_ir.OperandKind.Def {
        return
    }
    dst := al.OperandLoc(f, ii, 0)
    if dst.kind == helios_ir.LocKind.None {
        return
    }
    var src_off := 0
    var bounds_check := false
    var arg_idx: i32 = 0
    if param_imm == helios_ir.ParamClosure {
        src_off = layout.LumenCallee
    } else if param_imm == helios_ir.ParamNewTarget {
        src_off = layout.LumenNewTarget
    } else if param_imm == helios_ir.ParamArgc {
        src_off = layout.LumenArgc
    } else if param_imm == helios_ir.ParamThis {
        src_off = layout.LumenThis
    } else if param_imm >= helios_ir.ParamArg0 {
        idx64 := param_imm - helios_ir.ParamArg0
        if idx64 > 0x0FFF_FFFF {
            fail helios_ir.UnsupportedError()
        }
        src_off = layout.LumenArgs + Cast[int](idx64) * layout.LumenCellBytes
        bounds_check = true
        arg_idx = Trunc[i32](idx64)
    } else {
        fail helios_ir.UnsupportedError()
    }
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    base := if rbx_live { masm_x64.Gpr.Rbx } else { r11 }
    if dst.kind == helios_ir.LocKind.Gpr {
        g := PipeMasmGpr(dst.Gpr())
        if g == masm_x64.Gpr.Rsp || g == masm_x64.Gpr.Rbp || g == masm_x64.Gpr.R11 || g == masm_x64.Gpr.R14 || g == masm_x64.Gpr.R15 {
            fail layout.CompileError.Internal()
        }
        if !rbx_live {
            PipeEmitLoadLumenFrame(e)
        }
        if bounds_check {
            done := e.NewLabel()
            if g == masm_x64.Gpr.Rbx && rbx_live {
                // Reading from rbx into rbx: copy base to r11 first!
                e.MovRR(w64, r11, masm_x64.Gpr.Rbx)
                e.MovImm64(g, Trunc[i64](word.Undefined))
                e.AluMI(masm_x64.AluOp.Cmp, w64, masm_x64.Mem.Plus(r11, Trunc[i32](layout.LumenArgc)), arg_idx)
                e.JccRelax(masm_x64.Cond.Be, done)
                e.MovRM(w64, g, masm_x64.Mem.Plus(r11, Trunc[i32](src_off)))
                e.Bind(done)
            } else {
                e.MovImm64(g, Trunc[i64](word.Undefined))
                e.AluMI(masm_x64.AluOp.Cmp, w64, masm_x64.Mem.Plus(base, Trunc[i32](layout.LumenArgc)), arg_idx)
                e.JccRelax(masm_x64.Cond.Be, done)
                e.MovRM(w64, g, masm_x64.Mem.Plus(base, Trunc[i32](src_off)))
                e.Bind(done)
            }
        } else {
            e.MovRM(w64, g, masm_x64.Mem.Plus(base, Trunc[i32](src_off)))
        }
        return
    }
    if dst.kind == helios_ir.LocKind.Slot {
        if !rbx_live {
            PipeEmitLoadLumenFrame(e)
        }
        if bounds_check {
            done := e.NewLabel()
            e.AluMI(masm_x64.AluOp.Cmp, w64, masm_x64.Mem.Plus(base, Trunc[i32](layout.LumenArgc)), arg_idx)
            e.MovImm64(r11, Trunc[i64](word.Undefined))
            e.JccRelax(masm_x64.Cond.Be, done)
            if !rbx_live {
                PipeEmitLoadLumenFrame(e)
            }
            e.MovRM(w64, r11, masm_x64.Mem.Plus(base, Trunc[i32](src_off)))
            e.Bind(done)
        } else {
            e.MovRM(w64, r11, masm_x64.Mem.Plus(base, Trunc[i32](src_off)))
        }
        e.MovMR(w64, PipeSlotMem(dst.at), r11)
        return
    }
    fail layout.CompileError.Internal()
}

// Loads an entry-block `Op.OsrValue` (Lumen frame cell index `cell_imm`) directly from `rbx` while `rbx_live`,
// falling back to `[r15 + CxVmBase] + [rbp + HeliosLumenOffset]`.
PipeEmitOsrValueLoad(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, cell_imm: u64, rbx_live: bool): layout.CompileError!void {
    ops := f.Operands(ii)
    if ops.Len() < 1 || ops[0].kind != helios_ir.OperandKind.Def {
        return
    }
    dst := al.OperandLoc(f, ii, 0)
    if dst.kind == helios_ir.LocKind.None {
        return
    }
    if cell_imm > 0x0FFF_FFFF {
        fail helios_ir.UnsupportedError()
    }
    src_off := Cast[int](cell_imm) * layout.LumenCellBytes
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    base := if rbx_live { masm_x64.Gpr.Rbx } else { r11 }
    if !rbx_live {
        PipeEmitLoadLumenFrame(e)
    }
    if dst.kind == helios_ir.LocKind.Gpr {
        g := PipeMasmGpr(dst.Gpr())
        if g == masm_x64.Gpr.Rsp || g == masm_x64.Gpr.Rbp || g == masm_x64.Gpr.R11 || g == masm_x64.Gpr.R14 || g == masm_x64.Gpr.R15 {
            fail layout.CompileError.Internal()
        }
        e.MovRM(w64, g, masm_x64.Mem.Plus(base, Trunc[i32](src_off)))
        return
    }
    if dst.kind == helios_ir.LocKind.Slot {
        e.MovRM(w64, r11, masm_x64.Mem.Plus(base, Trunc[i32](src_off)))
        e.MovMR(w64, PipeSlotMem(dst.at), r11)
        return
    }
    fail layout.CompileError.Internal()
}

PipeEmitShimCall(abi: helios_ir.Abi, frame: &masm.Frame, code: mut masm_x64.Asm, id: masm.ShimId, sentinel: ?masm_x64.Label): layout.CompileError!masm_x64.Label {
    if abi == helios_ir.Abi.Win64 {
        return frame.CallShim(code, id, sentinel)
    }
    if abi != helios_ir.Abi.SysV {
        fail helios_ir.UnsupportedError()
    }
    eff := id.Effects()
    if frame.SpOffset() <= 0 || (frame.SpOffset() % 16) != 0 || eff.may_throw != sentinel.IsSome() {
        code.enc.Refuse(masm_x64.Fault.BadForm)
        fail layout.CompileError.Internal()
    }
    ret := code.enc.NewLabel()
    if eff.NeedsExitRecord() {
        code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
        code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
        code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    }
    code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Gpr.R15)
    code.CallShim(id.Slot())
    code.enc.Bind(ret)
    if s := sentinel {
        frame.SentinelTest(code, s)
    }
    return ret
}

// Scans `f` for frame requirements: outgoing staging words, static RSP aux scratch area, and 256-bit YMM usage.
struct PipeScanInfo {
    js_call_words: int
    has_call_js: bool
    needs_aux: bool
    uses_ymm: bool
}

PipeScanFunc(g: &helios_ir.Graph, f: &helios_ir.MachFunc, features: cpu.FeatureSet): layout.CompileError!PipeScanInfo {
    var info := PipeScanInfo(js_call_words: 0, has_call_js: false, needs_aux: false, uses_ymm: false)
    v3 := features.Has(cpu.Feature.Avx2)
    for ii in 0..f.InstCount() {
        ins := f.InstAt(Trunc[u32](ii))
        mi := MopInfoOfTag(ins.op) else { fail layout.CompileError.Internal() }
        if mi.wide {
            info.uses_ymm = true
        }
        match mi.op {
            .CallJs {
                info.has_call_js = true
                if ins.node == helios_ir.NoNode || int(ins.node) >= g.NodeCount() {
                    fail layout.CompileError.Internal()
                }
                ninputs := g.InputCount(ins.node)
                if ninputs < 2 || ninputs - 2 > masm.JsCallMaxArgs {
                    fail layout.CompileError.Verify()
                }
                words := ninputs + 1
                if words > info.js_call_words {
                    info.js_call_words = words
                }
            }
            .CallFast {
                if ins.node != helios_ir.NoNode && helios.LowIsHostEntry(ins.imm) {
                    words := g.InputCount(ins.node) + 1
                    if words > info.js_call_words {
                        info.js_call_words = words
                    }
                }
                info.needs_aux = true
            }
            .AllocInline {
                if ins.node != helios_ir.NoNode && g.Op(ins.node) == helios_ir.Op.AllocArguments {
                    words := g.InputCount(ins.node) + 1
                    if words > info.js_call_words {
                        info.js_call_words = words
                    }
                }
                info.needs_aux = true
            }
            .CallShim | .CallStub {
                if ins.node != helios_ir.NoNode {
                    words := g.InputCount(ins.node) + 1
                    if words > info.js_call_words {
                        info.js_call_words = words
                    }
                }
                info.needs_aux = true
            }
            .Barrier | .IntDivMod | .FloatMacro | .TagMacro | .CheckGuard | .GlobalMacro | .AtomicMacro | .MemMacro {
                info.needs_aux = true
            }
            .VecMacro {
                info.needs_aux = true
                if v3 {
                    lanes := try IselDecodeLanes(ins.imm)
                    if IselLanesWide(lanes) {
                        info.uses_ymm = true
                    }
                    if ins.node != helios_ir.NoNode && g.Op(ins.node) == helios_ir.Op.VecConvert {
                        dst_lanes := try IselDecodeLanes(ins.imm >> 8)
                        if IselLanesWide(dst_lanes) {
                            info.uses_ymm = true
                        }
                    }
                }
            }
            .SelectMacro {
                info.needs_aux = true
                if v3 && ins.node != helios_ir.NoNode && g.RepOf(ins.node) == helios_ir.Rep.Vec {
                    info.uses_ymm = true
                }
            }
            _ {}
        }
    }
    if v3 && !info.uses_ymm {
        for vi in 0..f.VregCount() {
            if f.VregAt(Trunc[u32](vi)).rep == helios_ir.Rep.Vec {
                info.uses_ymm = true
                break
            }
        }
    }
    return info
}

PipeFrameSize(al: &helios_ir.MachAlloc, has_exit_save: bool, js_call_words: int, needs_aux: bool, uses_ymm: bool): int {
    base := layout.FrameDescriptor - layout.HeliosClosure
    spills := int(al.FrameSlots()) * layout.FrameWordBytes
    save := if has_exit_save { helios.ExitSaveAreaBytes } else { 0 }
    call_bytes := js_call_words * layout.FrameWordBytes
    aux := if needs_aux {
        if uses_ymm { PipeAuxScratchBytesYmm } else { PipeAuxScratchBytes }
    } else {
        0
    }
    var sz := base + spills + save + call_bytes + aux + masm.ShimShadowBytes
    if (sz & 15) != 8 {
        sz += layout.FrameWordBytes
    }
    return sz
}

PipeEmitStoreWordToSlot(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, loc: helios_ir.Location, slot_off: int): layout.CompileError!void {
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    dst := masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](slot_off))
    match loc.kind {
        .Gpr { e.MovMR(w64, dst, PipeMasmGpr(loc.Gpr())) }
        .Slot {
            e.MovRM(w64, r11, PipeSlotMem(loc.at))
            e.MovMR(w64, dst, r11)
        }
        .Const {
            if int(loc.at) >= f.ConstCount() {
                fail layout.CompileError.Internal()
            }
            c := f.ConstAt(Trunc[u32](loc.at))
            e.MovImm64(r11, Trunc[i64](c.bits))
            e.MovMR(w64, dst, r11)
        }
        _ { fail layout.CompileError.Internal() }
    }
}

PipeEmitExitSaves(e: mut masm_x64.Enc, save_off: int, skip_r11: bool) {
    w64 := masm_x64.Width.W64
    rbp := masm_x64.Gpr.Rbp
    for k, gpr in helios.ExitSavedGprs {
        if skip_r11 && k == ExitSaveR11Word {
            continue
        }
        slot_disp := save_off + layout.FrameWordBytes * k
        e.MovMR(w64, masm_x64.Mem.Plus(rbp, Trunc[i32](slot_disp)), PipeMasmGpr(gpr))
    }
    for x in 0..helios.ExitSaveXmmCount {
        xmm_disp := save_off + helios.ExitSaveGprCount * layout.FrameWordBytes + layout.FrameWordBytes * x
        e.SseStore(masm_x64.VecMove.Movsd, masm_x64.Mem.Plus(rbp, Trunc[i32](xmm_disp)), PipeMasmXmm(x))
    }
}

view struct PipeEncoded {
    bytes: []u8
    code_len: int
    relocs: []masm_x64.Reloc
    exit_bytes: []u8
    exit_count: int
    smap_words: []u32
    frame_unwind: masm.FrameUnwind
    cold_unwind: ?masm.FrameColdUnwind
    cold_returns: [3]int
    validate_return: int
    exit_return: int
    resume_return: int
    exit_save_offset: int
}

// True when any move at `p` writes `rbx`.
PipeMovesWriteRbx(al: &helios_ir.MachAlloc, p: helios_ir.MachPoint): bool {
    for m in al.MovesAt(p) {
        if m.dst.kind == helios_ir.LocKind.Gpr && m.dst.Gpr() == helios_ir.Gpr.Rbx {
            return true
        }
    }
    return false
}

// True when instruction `ii` writes or clobbers `rbx`.
PipeInstClobbersRbx(f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32): bool {
    ins := f.InstAt(ii)
    if ins.clobbers.HasGpr(helios_ir.Gpr.Rbx) {
        return true
    }
    for k, o in f.Operands(ii) {
        if o.kind != helios_ir.OperandKind.Use {
            loc := al.OperandLoc(f, ii, k)
            if loc.kind == helios_ir.LocKind.Gpr && loc.Gpr() == helios_ir.Gpr.Rbx {
                return true
            }
        }
    }
    return false
}

// Exit descriptors refer to compile-local ordinals, including duplicate call targets at different sites.
PipeInlineFunctions(a: &Arena, root: u32, frames: []helios.InlineFrame): layout.CompileError![]u32 from a {
    var indices := a.Slice[u32](frames.Len() + 1) else { fail helios_ir.LimitError() }
    indices.Fill(helios.BuildNoCell)
    indices[0] = root
    for frame in frames {
        if frame.code == 0 || int(frame.code) >= indices.Len() || indices[int(frame.code)] != helios.BuildNoCell { fail layout.CompileError.Verify() }
        indices[int(frame.code)] = frame.fn_index
    }
    return indices[..]
}

const PipeNoInlineFunctions: []u32 = []
const PipeEmptyDeps: []helios.Assumption = []

PipeCopyDeps(a: &Arena, deps: []helios.Assumption): layout.CompileError![]helios.Assumption from a {
    if deps.Len() == 0 {
        return PipeEmptyDeps
    }
    var out := a.Slice[helios.Assumption](deps.Len()) else { fail helios_ir.LimitError() }
    for i, d in deps {
        out[i] = d
    }
    return out[..]
}

CompileSelectedPipeline(a: &Arena, g: &helios_ir.Graph, lf: &helios_ir.MachFunc, la: &helios_ir.MachAlloc, opts: CompilePipelineOptions, work: int): layout.CompileError!CompiledPipelineCode from a {
    return try CompileSelectedPipelineWithGlobals(a, g, lf, la, opts, work, PipeNoGlobalSets[..])
}

CompileSelectedPipelineWithGlobals(a: &Arena, g: &helios_ir.Graph, lf: &helios_ir.MachFunc, la: &helios_ir.MachAlloc, opts: CompilePipelineOptions, work: int, global_sets: []PipeGlobalSetFast): layout.CompileError!CompiledPipelineCode from a {
    if opts.default_entry && opts.abi != helios_ir.Abi.Win64 {
        fail helios_ir.UnsupportedError()
    }
    if opts.dep_entry && (!opts.default_entry || opts.abi != helios_ir.Abi.Win64) {
        fail helios_ir.UnsupportedError()
    }
    isel := try IselRun(g, lf, la, opts.features, a)
    enc := try CompileEmitIselWithGlobals(a, g, &isel.func, &isel.alloc, opts, global_sets)
    IselOut(func: sf, alloc: sa) := isel
    return CompiledPipelineCode(
        bytes: enc.bytes,
        code_len: enc.code_len,
        relocs: enc.relocs,
        exit_bytes: enc.exit_bytes,
        exit_count: enc.exit_count,
        smap_words: enc.smap_words,
        func: sf,
        alloc: sa,
        pipeline_work: work,
        frame_unwind: enc.frame_unwind,
        cold_unwind: enc.cold_unwind,
        cold_returns: enc.cold_returns,
        validate_return: enc.validate_return,
        exit_return: enc.exit_return,
        resume_return: enc.resume_return,
        exit_save_offset: enc.exit_save_offset,
        inline_functions: PipeNoInlineFunctions,
        deps: PipeEmptyDeps,
    )
}

/// Compiles an IR graph `g` through the selected Helios O1/O2 x86-64 pipeline (`compile_pipeline.mk`).
export CompileGraphPipeline(a: &Arena, g: mut helios_ir.Graph, ledger: &helios.ReprLedger, opts: CompilePipelineOptions): layout.CompileError!CompiledPipelineCode from a {
    match opts.mode {
        .O1 {
            p := try helios.HeliosO1Run(a, g, opts.abi, opts.limits, ledger, opts.step_budget)
            return try CompileSelectedPipeline(a, &*g, try p.Func(), try p.Alloc(), opts, p.Work())
        }
        .O2 {
            p := try helios.HeliosO2Run(a, g, opts.abi, opts.limits, ledger, opts.step_budget)
            return try CompileSelectedPipeline(a, &*g, try p.Func(), try p.Alloc(), opts, p.Work())
        }
    }
}

/// Compiles verified Lumen bytecode `input` through Helios O1/O2 x86-64 codegen (`compile_pipeline.mk`).
export CompileBytecodePipeline[S: helios.LowSource + Plain, V: helios.ValidityCells + Plain](a: &Arena, input: &helios.CompileInput, src: S, cells: V, start_pc: u32, opts: CompilePipelineOptions): layout.CompileError!CompiledPipelineCode from a {
    return try CompileBytecodePipelineWithSpectre(
        a, input, src, cells, start_pc,
        CompilePipelineSpectreOptions(base: opts, spectre_index_mask: false),
    )
}

/// Compiles verified Lumen bytecode `input` through Helios O1/O2 x86-64 codegen with Spectre index-masking options.
export CompileBytecodePipelineWithSpectre[S: helios.LowSource + Plain, V: helios.ValidityCells + Plain](a: &Arena, input: &helios.CompileInput, src: S, cells: V, start_pc: u32, opts: CompilePipelineSpectreOptions): layout.CompileError!CompiledPipelineCode from a {
    var g := helios_ir.Graph.New(a)
    var b := helios.Builder.New(a, helios.CompileInput(rec: input.rec, profiles: input.profiles), helios.BuildFrame.Outer())
    try b.EnterDefault(mut g)
    lower := helios.LowSpectrum.New(a, src)
    var pass := helios.BuildPass.New(a, b, lower, cells, start_pc)
    var build_work := 0
    for {
        if build_work >= opts.base.limits.work_limit || g.NodeCount() > opts.base.limits.max_nodes {
            fail helios_ir.LimitError()
        }
        build_work += 1
        r := try pass.Step(mut g, 1)
        if r == helios.StepResult.Done {
            break
        }
    }
    ledger := try helios.PipelineCopyLedger(a, pass.Builder().Cfg().Ledger())
    rem := helios.PipelineLimits(
        work_limit: opts.base.limits.work_limit - build_work,
        max_nodes: opts.base.limits.max_nodes,
        bta_limit: opts.base.limits.bta_limit,
    )
    var rem_opts := opts
    rem_opts.base.limits = rem
    deps_copy := try PipeCopyDeps(a, pass.Builder().Deps())
    var out := try CompileGraphPipelineWithSpectre(a, mut g, &ledger, rem_opts)
    out.pipeline_work += build_work
    out.deps = deps_copy
    return out
}

/// Compiles verified Lumen bytecode `input` with speculative inlining (`InlinePass`) through Helios O1/O2 x86-64 codegen.
export CompileInlineBytecodePipeline[L: helios.BuildLowering + Plain, C: helios.InlineCallees, V: helios.ValidityCells + Plain](a: &Arena, input: &helios.CompileInput, inner: L, callees: &C, cells: V, fn_index: u32, start_pc: u32, opts: CompilePipelineOptions): layout.CompileError!CompiledPipelineCode from a {
    return try CompileInlineBytecodePipelineWithSpectre(
        a, input, inner, callees, cells, fn_index, start_pc,
        CompilePipelineSpectreOptions(base: opts, spectre_index_mask: false),
    )
}

/// Compiles an IR graph `g` through Helios O1/O2 x86-64 codegen with explicit Spectre index-masking options.
export CompileGraphPipelineWithSpectre(a: &Arena, g: mut helios_ir.Graph, ledger: &helios.ReprLedger, opts: CompilePipelineSpectreOptions): layout.CompileError!CompiledPipelineCode from a {
    base := opts.base
    pipe_opts := helios.PipelineOptions(spectre_index_mask: opts.spectre_index_mask)
    match base.mode {
        .O1 {
            p := try helios.HeliosO1RunWithOptions(a, g, base.abi, base.limits, ledger, pipe_opts, base.step_budget)
            return try CompileSelectedPipeline(a, &*g, try p.Func(), try p.Alloc(), base, p.Work())
        }
        .O2 {
            p := try helios.HeliosO2RunWithOptions(a, g, base.abi, base.limits, ledger, pipe_opts, base.step_budget)
            return try CompileSelectedPipeline(a, &*g, try p.Func(), try p.Alloc(), base, p.Work())
        }
    }
}

/// Compiles verified Lumen bytecode `input` with speculative inlining and Spectre options.
export CompileInlineBytecodePipelineWithSpectre[L: helios.BuildLowering + Plain, C: helios.InlineCallees, V: helios.ValidityCells + Plain](
    a: &Arena, input: &helios.CompileInput, inner: L, callees: &C, cells: V,
    fn_index: u32, start_pc: u32, opts: CompilePipelineSpectreOptions,
): layout.CompileError!CompiledPipelineCode from a {
    return try CompileInlineBytecodePipelineWithPea(
        a, input, inner, callees, cells, helios.PipelineNoPeaLayout(unused: 0), fn_index, start_pc, opts,
    )
}

/// Compiles bytecode `input` through `InlinePass` + O1/O2 with a live `PeaLayout` (e.g. `helios.ShapePeaLayout`)
/// and Spectre options.
export CompileInlineBytecodePipelineWithPea[L: helios.BuildLowering + Plain, C: helios.InlineCallees, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, inner: L, callees: &C, cells: V, pea_lay: P,
    fn_index: u32, start_pc: u32, opts: CompilePipelineSpectreOptions,
): layout.CompileError!CompiledPipelineCode from a {
    return try CompileInlineBytecodePipelineWithGlobals(a, input, inner, callees, cells, pea_lay, fn_index, start_pc, opts, PipeNoGlobalSets[..])
}

/// Compiles bytecode `input` through `InlinePass` + O1/O2 with `PeaLayout` and inline `Mutable` `SetGlobal` fast-path hints.
export CompileInlineBytecodePipelineWithGlobals[L: helios.BuildLowering + Plain, C: helios.InlineCallees, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, inner: L, callees: &C, cells: V, pea_lay: P,
    fn_index: u32, start_pc: u32, opts: CompilePipelineSpectreOptions, global_sets: []PipeGlobalSetFast,
): layout.CompileError!CompiledPipelineCode from a {
    base := opts.base
    pipe_opts := helios.PipelineOptions(spectre_index_mask: opts.spectre_index_mask)
    var g := helios_ir.Graph.New(a)
    match base.mode {
        .O1 {
            p := try helios.HeliosO1BuildRunWithOptions(
                a, mut g, input, inner, callees, cells, base.abi, base.limits, fn_index, start_pc, pipe_opts, base.step_budget,
            )
            deps_copy := try PipeCopyDeps(a, p.Deps())
            var out := try CompileSelectedPipelineWithGlobals(a, &g, try p.Func(), try p.Alloc(), base, p.Work(), global_sets)
            out.inline_functions = try PipeInlineFunctions(a, fn_index, p.Frames())
            out.deps = deps_copy
            return out
        }
        .O2 {
            p := if base.osr_entry {
                try helios.HeliosO2OsrBuildRunWithOptions(a, mut g, input, inner, callees, cells, pea_lay, base.abi,
                    base.limits, fn_index, start_pc, pipe_opts, base.step_budget)
            } else {
                try helios.HeliosO2BuildRunWithOptions(a, mut g, input, inner, callees, cells, pea_lay, base.abi,
                    base.limits, fn_index, start_pc, pipe_opts, base.step_budget)
            }
            deps_copy := try PipeCopyDeps(a, p.Deps())
            var out := try CompileSelectedPipelineWithGlobals(a, &g, try p.Func(), try p.Alloc(), base, p.Work(), global_sets)
            out.inline_functions = try PipeInlineFunctions(a, fn_index, p.Frames())
            out.deps = deps_copy
            return out
        }
    }
}

/// Compiles a Helios OSR entry starting at loop header `loop_pc` from live Lumen frame cells (`Op.OsrValue`),
/// using the standard `default_entry` + `dep_entry` prologue so `EnterJitOsr` enters Helios O1/O2 directly.
export CompileOsrBytecodePipelineWithPea[S: helios.LowSource + Plain, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, src: S, cells: V, pea_lay: P,
    fn_index: u32, loop_pc: u32, opts: CompilePipelineSpectreOptions,
): layout.CompileError!CompiledPipelineCode from a {
    return try CompileOsrBytecodePipelineWithGlobals(a, input, src, cells, pea_lay, fn_index, loop_pc, opts, PipeNoGlobalSets[..])
}

/// Compiles a Helios OSR entry with `PeaLayout` and inline `Mutable` `SetGlobal` fast-path hints.
export CompileOsrBytecodePipelineWithGlobals[S: helios.LowSource + Plain, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, src: S, cells: V, pea_lay: P,
    fn_index: u32, loop_pc: u32, opts: CompilePipelineSpectreOptions, global_sets: []PipeGlobalSetFast,
): layout.CompileError!CompiledPipelineCode from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    var b := helios.Builder.New(a, helios.CompileInput(rec: input.rec, profiles: input.profiles), helios.BuildFrame.Outer())
    b.SetFnIndex(fn_index)
    b.SetSpectreMask(opts.spectre_index_mask)
    try b.Enter(b0)
    // Use `Op.Param` for the outer header cells (matching `Builder.EnterDefault`) so `bta_exit` emits
    // `RecipeTag.Keep` for `OuterArgc` and `ExitEncode` admits every OSR deopt exit cleanly.
    callee := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    b.SetHeader(callee, argc, nt)
    for r in 0..b.RegCount() {
        rv := try g.AddImm(b0, helios_ir.Op.OsrValue, helios_ir.Rep.Tagged, stack.CellThis + Trunc[u64](r), helios_ir.NoInputs)
        try g.SetLocs(rv, helios_ir.LocSet.Frame())
        try b.InitReg(r, rv)
    }
    lower := helios.LowSpectrum.New(a, src)
    var pass := helios.BuildPass.New(a, b, lower, cells, loop_pc)
    var build_work := 0
    for {
        if build_work >= opts.base.limits.work_limit || g.NodeCount() > opts.base.limits.max_nodes {
            fail helios_ir.LimitError()
        }
        build_work += 1
        r := try pass.Step(mut g, 1)
        if r == helios.StepResult.Done {
            break
        }
    }
    ledger := try helios.PipelineCopyLedger(a, pass.Builder().Cfg().Ledger())
    deps_copy := try PipeCopyDeps(a, pass.Builder().Deps())
    rem := helios.PipelineLimits(
        work_limit: opts.base.limits.work_limit - build_work,
        max_nodes: opts.base.limits.max_nodes,
        bta_limit: opts.base.limits.bta_limit,
    )
    var rem_opts := opts
    rem_opts.base.limits = rem
    var base := rem_opts.base
    base.osr_entry = true
    pipe_opts := helios.PipelineOptions(spectre_index_mask: rem_opts.spectre_index_mask)
    var out := match base.mode {
        .O1 {
            p := try helios.HeliosO1RunWithOptions(a, mut g, base.abi, base.limits, &ledger, pipe_opts, base.step_budget)
            try CompileSelectedPipelineWithGlobals(a, &g, try p.Func(), try p.Alloc(), base, p.Work() + build_work, global_sets)
        }
        .O2 {
            p := try helios.HeliosO2RunWithOptionsAndPea(a, mut g, base.abi, base.limits, &ledger, pea_lay, pipe_opts, base.step_budget)
            try CompileSelectedPipelineWithGlobals(a, &g, try p.Func(), try p.Alloc(), base, p.Work() + build_work, global_sets)
        }
    }
    out.deps = deps_copy
    return out
}
