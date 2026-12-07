// Helios x86-64 frame/parameter/shim helpers and public `Compile*Pipeline*` entry points (`O12B`, split from `compile_pipeline.mk`).

import helios
import helios_ir
import layout
import masm
import masm_x64
import oct_heap.stack
import oct_heap.word
import oct_object.shape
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

// Scans `f` for frame requirements: outgoing staging words, static RSP aux scratch area, 256-bit YMM usage,
// and megamorphic property probes that can consume `const_realm_id` (`W4A`).
struct PipeScanInfo {
    js_call_words: int
    has_call_js: bool
    needs_aux: bool
    uses_ymm: bool
    uses_const_realm: bool
}

PipeScanFunc(g: &helios_ir.Graph, f: &helios_ir.MachFunc, features: cpu.FeatureSet): layout.CompileError!PipeScanInfo {
    var info := PipeScanInfo(js_call_words: 0, has_call_js: false, needs_aux: false, uses_ymm: false, uses_const_realm: false)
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
                if mi.op == MopX64.CallStub && (Trunc[u32](ins.imm >> 32) & 0x80) != 0 {
                    info.uses_const_realm = true
                }
                info.needs_aux = true
            }
            .LoadPropMega {
                info.needs_aux = true
                info.uses_const_realm = true
            }
            .Barrier | .IntDivMod | .FloatMacro | .TagMacro | .CheckGuard | .GlobalMacro | .AtomicMacro | .MemMacro | .LoadPropPoly {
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
    return try CompileSelectedPipelineWithRealm(a, g, lf, la, opts, work, PipeNoGlobalSets[..], 0)
}

CompileSelectedPipelineWithGlobals(a: &Arena, g: &helios_ir.Graph, lf: &helios_ir.MachFunc, la: &helios_ir.MachAlloc, opts: CompilePipelineOptions, work: int, global_sets: []PipeGlobalSetFast): layout.CompileError!CompiledPipelineCode from a {
    return try CompileSelectedPipelineWithRealm(a, g, lf, la, opts, work, global_sets, 0)
}

CompileSelectedPipelineWithRealm(a: &Arena, g: &helios_ir.Graph, lf: &helios_ir.MachFunc, la: &helios_ir.MachAlloc, opts: CompilePipelineOptions, work: int, global_sets: []PipeGlobalSetFast, const_realm_id: u32): layout.CompileError!CompiledPipelineCode from a {
    return try CompileSelectedPipelineWithWasm(a, g, lf, la, opts, work, global_sets, const_realm_id, PipeNoWasmCalls[..])
}

CompileSelectedPipelineWithWasm(a: &Arena, g: &helios_ir.Graph, lf: &helios_ir.MachFunc, la: &helios_ir.MachAlloc, opts: CompilePipelineOptions, work: int, global_sets: []PipeGlobalSetFast, const_realm_id: u32, wasm_calls: []PipeWasmCallFast): layout.CompileError!CompiledPipelineCode from a {
    if opts.default_entry && opts.abi != helios_ir.Abi.Win64 {
        fail helios_ir.UnsupportedError()
    }
    if opts.dep_entry && (!opts.default_entry || opts.abi != helios_ir.Abi.Win64) {
        fail helios_ir.UnsupportedError()
    }
    isel := try IselRun(g, lf, la, opts.features, a)
    enc := try CompileEmitIselWithWasm(a, g, &isel.func, &isel.alloc, opts, global_sets, const_realm_id, wasm_calls)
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
    return try CompileGraphPipelineWithWasm(a, g, ledger, opts, PipeNoWasmCalls[..])
}

/// Compiles an IR graph `g` with optional `PipeWasmCallFast` direct-call hints (`W1L`).
export CompileGraphPipelineWithWasm(a: &Arena, g: mut helios_ir.Graph, ledger: &helios.ReprLedger, opts: CompilePipelineOptions, wasm_calls: []PipeWasmCallFast): layout.CompileError!CompiledPipelineCode from a {
    match opts.mode {
        .O1 {
            p := try helios.HeliosO1Run(a, g, opts.abi, opts.limits, ledger, opts.step_budget)
            return try CompileSelectedPipelineWithWasm(a, &*g, try p.Func(), try p.Alloc(), opts, p.Work(), PipeNoGlobalSets[..], 0, wasm_calls)
        }
        .O2 {
            p := try helios.HeliosO2Run(a, g, opts.abi, opts.limits, ledger, opts.step_budget)
            return try CompileSelectedPipelineWithWasm(a, &*g, try p.Func(), try p.Alloc(), opts, p.Work(), PipeNoGlobalSets[..], 0, wasm_calls)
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

/// Compiles verified Lumen bytecode `input` through Helios O1/O2 x86-64 codegen with Spectre index-masking options (`L8-06`).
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

/// Compiles an IR graph `g` through Helios O1/O2 x86-64 codegen with explicit Spectre index-masking options (`L8-06`).
export CompileGraphPipelineWithSpectre(a: &Arena, g: mut helios_ir.Graph, ledger: &helios.ReprLedger, opts: CompilePipelineSpectreOptions): layout.CompileError!CompiledPipelineCode from a {
    return try CompileGraphPipelineWithRealm(a, g, ledger, opts, 0)
}

/// Compiles an IR graph `g` through Helios O1/O2 x86-64 codegen with Spectre options and compile-time `const_realm_id` (`W4A`).
export CompileGraphPipelineWithRealm(a: &Arena, g: mut helios_ir.Graph, ledger: &helios.ReprLedger, opts: CompilePipelineSpectreOptions, const_realm_id: u32): layout.CompileError!CompiledPipelineCode from a {
    base := opts.base
    pipe_opts := helios.PipelineOptions(spectre_index_mask: opts.spectre_index_mask)
    match base.mode {
        .O1 {
            p := try helios.HeliosO1RunWithOptions(a, g, base.abi, base.limits, ledger, pipe_opts, base.step_budget)
            return try CompileSelectedPipelineWithRealm(a, &*g, try p.Func(), try p.Alloc(), base, p.Work(), PipeNoGlobalSets[..], const_realm_id)
        }
        .O2 {
            p := try helios.HeliosO2RunWithOptions(a, g, base.abi, base.limits, ledger, pipe_opts, base.step_budget)
            return try CompileSelectedPipelineWithRealm(a, &*g, try p.Func(), try p.Alloc(), base, p.Work(), PipeNoGlobalSets[..], const_realm_id)
        }
    }
}

/// Compiles verified Lumen bytecode `input` with speculative inlining and Spectre options (`L8-06`).
export CompileInlineBytecodePipelineWithSpectre[L: helios.BuildLowering + Plain, C: helios.InlineCallees, V: helios.ValidityCells + Plain](
    a: &Arena, input: &helios.CompileInput, inner: L, callees: &C, cells: V,
    fn_index: u32, start_pc: u32, opts: CompilePipelineSpectreOptions,
): layout.CompileError!CompiledPipelineCode from a {
    return try CompileInlineBytecodePipelineWithPea(
        a, input, inner, callees, cells, helios.PipelineNoPeaLayout(unused: 0), fn_index, start_pc, opts,
    )
}

/// Compiles bytecode `input` through `InlinePass` + O1/O2 with a live `PeaLayout` (e.g. `helios.ShapePeaLayout`)
/// and Spectre options (`O12B`).
export CompileInlineBytecodePipelineWithPea[L: helios.BuildLowering + Plain, C: helios.InlineCallees, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, inner: L, callees: &C, cells: V, pea_lay: P,
    fn_index: u32, start_pc: u32, opts: CompilePipelineSpectreOptions,
): layout.CompileError!CompiledPipelineCode from a {
    return try CompileInlineBytecodePipelineWithGlobals(a, input, inner, callees, cells, pea_lay, fn_index, start_pc, opts, PipeNoGlobalSets[..])
}

// Packs immutable ordinary-object `total_words = u8(inline_cap + internal_words)` (1..=255, `internal_words == 0`)
// into bits 32..39 of every live `Op.AllocObject.imm` right before x64 ISel (`W2B`), so `PipeEmitAllocInline`
// skips `CxShapeTable` loads and emits straight-line unrolled `undefined` fills.
PipePackAllocObjectSizes(g: mut helios_ir.Graph, shapes: ?&shape.ShapeSpace): layout.CompileError!void {
    ss := shapes else { return }
    for ni in 0..g.NodeCount() {
        n := Trunc[u32](ni)
        if !helios_ir.IsLiveNode(&*g, n) || g.Op(n) != helios_ir.Op.AllocObject {
            continue
        }
        imm := g.NodeAt(n).imm
        if ((imm >> 32) & 0xFF) != 0 {
            continue
        }
        sid := Trunc[u32](imm)
        rec := ss.GetShape(sid)
        if !rec.IsValid() || rec.instance_type != shape.InstanceOrdinary || rec.internal_words != 0 {
            continue
        }
        total_words := u32(rec.inline_cap) + u32(rec.internal_words)
        if total_words == 0 || total_words > 255 {
            continue
        }
        try g.SetImm(n, u64(sid) | (u64(total_words) << 32))
    }
}

/// Compiles bytecode `input` through `InlinePass` + O1/O2 with `PeaLayout` and inline `Mutable` `SetGlobal` fast-path hints (`[B-11]`).
export CompileInlineBytecodePipelineWithGlobals[L: helios.BuildLowering + Plain, C: helios.InlineCallees, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, inner: L, callees: &C, cells: V, pea_lay: P,
    fn_index: u32, start_pc: u32, opts: CompilePipelineSpectreOptions, global_sets: []PipeGlobalSetFast,
): layout.CompileError!CompiledPipelineCode from a {
    return try CompileInlineBytecodePipelineWithShapes(a, input, inner, callees, cells, pea_lay, none, fn_index, start_pc, opts, global_sets)
}

/// Compiles bytecode `input` through `InlinePass` + O1/O2 with `PeaLayout`, `SetGlobal` hints, and optional
/// `ShapeSpace` for constant-size inline `AllocObject` packing (`W2B`).
export CompileInlineBytecodePipelineWithShapes[L: helios.BuildLowering + Plain, C: helios.InlineCallees, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, inner: L, callees: &C, cells: V, pea_lay: P, shapes: ?&shape.ShapeSpace,
    fn_index: u32, start_pc: u32, opts: CompilePipelineSpectreOptions, global_sets: []PipeGlobalSetFast,
): layout.CompileError!CompiledPipelineCode from a {
    return try CompileInlineBytecodePipelineWithRealm(a, input, inner, callees, cells, pea_lay, shapes, fn_index, start_pc, opts, global_sets, 0)
}

/// Compiles bytecode `input` through `InlinePass` + O1/O2 with `ShapeSpace` and compile-time `const_realm_id` (`W4A`).
export CompileInlineBytecodePipelineWithRealm[L: helios.BuildLowering + Plain, C: helios.InlineCallees, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, inner: L, callees: &C, cells: V, pea_lay: P, shapes: ?&shape.ShapeSpace,
    fn_index: u32, start_pc: u32, opts: CompilePipelineSpectreOptions, global_sets: []PipeGlobalSetFast, const_realm_id: u32,
): layout.CompileError!CompiledPipelineCode from a {
    return try CompileInlineBytecodePipelineWithWasm(
        a, input, inner, callees, cells, pea_lay, shapes, fn_index, start_pc, opts, global_sets, const_realm_id, PipeNoWasmCalls[..],
    )
}

/// Compiles bytecode `input` through `InlinePass` + O1/O2 with `ShapeSpace`, `const_realm_id`, and direct Wasm fast-call hints (`W1L`).
export CompileInlineBytecodePipelineWithWasm[L: helios.BuildLowering + Plain, C: helios.InlineCallees, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, inner: L, callees: &C, cells: V, pea_lay: P, shapes: ?&shape.ShapeSpace,
    fn_index: u32, start_pc: u32, opts: CompilePipelineSpectreOptions, global_sets: []PipeGlobalSetFast, const_realm_id: u32,
    wasm_calls: []PipeWasmCallFast,
): layout.CompileError!CompiledPipelineCode from a {
    base := opts.base
    pipe_opts := helios.PipelineOptions(spectre_index_mask: opts.spectre_index_mask)
    var g := helios_ir.Graph.New(a)
    match base.mode {
        .O1 {
            p := try helios.HeliosO1BuildRunWithOptions(
                a, mut g, input, inner, callees, cells, base.abi, base.limits, fn_index, start_pc, pipe_opts, base.step_budget,
            )
            try PipePackAllocObjectSizes(mut g, shapes)
            deps_copy := try PipeCopyDeps(a, p.Deps())
            var out := try CompileSelectedPipelineWithWasm(a, &g, try p.Func(), try p.Alloc(), base, p.Work(), global_sets, const_realm_id, wasm_calls)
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
            try PipePackAllocObjectSizes(mut g, shapes)
            deps_copy := try PipeCopyDeps(a, p.Deps())
            var out := try CompileSelectedPipelineWithWasm(a, &g, try p.Func(), try p.Alloc(), base, p.Work(), global_sets, const_realm_id, wasm_calls)
            out.inline_functions = try PipeInlineFunctions(a, fn_index, p.Frames())
            out.deps = deps_copy
            return out
        }
    }
}

/// Compiles a Helios OSR entry starting at loop header `loop_pc` from live Lumen frame cells (`Op.OsrValue`),
/// using the standard `default_entry` + `dep_entry` prologue so `EnterJitOsr` enters Helios O1/O2 directly (`O12B`).
export CompileOsrBytecodePipelineWithPea[S: helios.LowSource + Plain, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, src: S, cells: V, pea_lay: P,
    fn_index: u32, loop_pc: u32, opts: CompilePipelineSpectreOptions,
): layout.CompileError!CompiledPipelineCode from a {
    return try CompileOsrBytecodePipelineWithGlobals(a, input, src, cells, pea_lay, fn_index, loop_pc, opts, PipeNoGlobalSets[..])
}

/// Compiles a Helios OSR entry with `PeaLayout` and inline `Mutable` `SetGlobal` fast-path hints (`[B-11]`).
export CompileOsrBytecodePipelineWithGlobals[S: helios.LowSource + Plain, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, src: S, cells: V, pea_lay: P,
    fn_index: u32, loop_pc: u32, opts: CompilePipelineSpectreOptions, global_sets: []PipeGlobalSetFast,
): layout.CompileError!CompiledPipelineCode from a {
    return try CompileOsrBytecodePipelineWithShapes(a, input, src, cells, pea_lay, none, fn_index, loop_pc, opts, global_sets)
}

/// Compiles a Helios OSR entry with `PeaLayout`, `SetGlobal` hints, and optional `ShapeSpace` (`W2B`).
export CompileOsrBytecodePipelineWithShapes[S: helios.LowSource + Plain, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, src: S, cells: V, pea_lay: P, shapes: ?&shape.ShapeSpace,
    fn_index: u32, loop_pc: u32, opts: CompilePipelineSpectreOptions, global_sets: []PipeGlobalSetFast,
): layout.CompileError!CompiledPipelineCode from a {
    return try CompileOsrBytecodePipelineWithRealm(a, input, src, cells, pea_lay, shapes, fn_index, loop_pc, opts, global_sets, 0)
}

/// Compiles a Helios OSR entry with `ShapeSpace` and compile-time `const_realm_id` (`W4A`).
export CompileOsrBytecodePipelineWithRealm[S: helios.LowSource + Plain, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, src: S, cells: V, pea_lay: P, shapes: ?&shape.ShapeSpace,
    fn_index: u32, loop_pc: u32, opts: CompilePipelineSpectreOptions, global_sets: []PipeGlobalSetFast, const_realm_id: u32,
): layout.CompileError!CompiledPipelineCode from a {
    return try CompileOsrBytecodePipelineWithWasm(
        a, input, src, cells, pea_lay, shapes, fn_index, loop_pc, opts, global_sets, const_realm_id, PipeNoWasmCalls[..],
    )
}

/// Compiles a Helios OSR entry with `ShapeSpace`, `const_realm_id`, and direct Wasm fast-call hints (`W1L`).
export CompileOsrBytecodePipelineWithWasm[S: helios.LowSource + Plain, V: helios.ValidityCells + Plain, P: helios.PeaLayout + Plain](
    a: &Arena, input: &helios.CompileInput, src: S, cells: V, pea_lay: P, shapes: ?&shape.ShapeSpace,
    fn_index: u32, loop_pc: u32, opts: CompilePipelineSpectreOptions, global_sets: []PipeGlobalSetFast, const_realm_id: u32,
    wasm_calls: []PipeWasmCallFast,
): layout.CompileError!CompiledPipelineCode from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    var b := helios.Builder.New(a, helios.CompileInput(rec: input.rec, profiles: input.profiles), helios.BuildFrame.Outer())
    b.SetFnIndex(fn_index)
    b.SetSpectreMask(opts.spectre_index_mask)
    try b.Enter(b0)
    // Use `Op.Param` for the outer header cells (matching `Builder.EnterDefault`) so `bta_exit` emits
    // `RecipeTag.Keep` for `OuterArgc` and `ExitEncode` admits every OSR deopt exit cleanly (`[B-11]`).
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
            try PipePackAllocObjectSizes(mut g, shapes)
            try CompileSelectedPipelineWithWasm(a, &g, try p.Func(), try p.Alloc(), base, p.Work() + build_work, global_sets, const_realm_id, wasm_calls)
        }
        .O2 {
            p := try helios.HeliosO2RunWithOptionsAndPea(a, mut g, base.abi, base.limits, &ledger, pea_lay, pipe_opts, base.step_budget)
            try PipePackAllocObjectSizes(mut g, shapes)
            try CompileSelectedPipelineWithWasm(a, &g, try p.Func(), try p.Alloc(), base, p.Work() + build_work, global_sets, const_realm_id, wasm_calls)
        }
    }
    out.deps = deps_copy
    return out
}

// ---- Lazy Exit Rematerialization for FrameState-Only `BoxIndex` / `BoxInt32` (`W4A`) ----

view struct PipeLazyBoxPlan {
    boxes: []PipeLazyBox
    inst_map: []int
    needs_aux: bool
}

PipeLazyBoxTagHi(ins: &helios_ir.MachInst): ?u64 {
    op := Cast[helios_ir.Op](Trunc[u16](ins.imm & 0xFFFF))
    if op == helios_ir.Op.BoxInt32 {
        return some(u64(word.TagInt32) << 48)
    }
    if op != helios_ir.Op.BoxIndex {
        return none
    }
    tag_imm := Trunc[u8]((ins.imm >> 16) & 0xFF)
    tag := match Cast[helios_ir.TagKind](tag_imm) {
        .String { word.TagString }
        .Symbol { word.TagSymbol }
        .BigInt { word.TagBigInt }
        _ { word.TagObject }
    }
    return some(u64(tag) << 48)
}

PipeLazyBoxSourceAt(f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, a_vreg: helios_ir.Vreg, jj: u32): ?helios_ir.Location {
    loc := al.LocationAt(a_vreg, helios_ir.PointBefore(jj))
    if loc.kind == helios_ir.LocKind.Gpr {
        if loc.Gpr() != helios_ir.Gpr.R11 && !IselBadLocation(loc) {
            return some(loc)
        }
        return none
    }
    if loc.kind == helios_ir.LocKind.Slot {
        return some(loc)
    }
    konst := f.VregAt(a_vreg).konst
    if konst != helios_ir.NoConst && int(konst) < f.ConstCount() {
        return some(helios_ir.Location.OfConst(konst))
    }
    return none
}

PipeLazyExitFirstFs(op: MopX64): ?int {
    return match op {
        .ExitIf | .Exit { some(0) }
        .CheckShape { some(1) }
        .LoadPropPoly | .LoadPropMega { some(2) }
        _ { none }
    }
}

// Identifies single-block FrameState-only `BoxInt32`/`BoxIndex` instructions whose output is never read outside
// early FrameState operands of supported `InstExit` sites and never crosses a safepoint/call, so x64 codegen
// omits the hot-path `BoxMacro` and rematerializes it strictly inside per-exit cold trampolines (`W4A`).
PipeAnalyzeLazyBoxes(
    a: &Arena,
    f: &helios_ir.MachFunc,
    al: &helios_ir.MachAlloc,
    exits: &helios.ExitEncoding,
): layout.CompileError!PipeLazyBoxPlan from a {
    ninst := f.InstCount()
    var inst_map := a.Slice[int](ninst) else { fail helios_ir.LimitError() }
    inst_map.Fill(-1)
    var inst_blk := a.Slice[int](ninst) else { fail helios_ir.LimitError() }
    inst_blk.Fill(-1)
    for bi in 0..f.BlockCount() {
        blk := f.BlockAt(Trunc[u32](bi))
        for k in 0..int(blk.ninsts) {
            inst_blk[int(blk.insts_at) + k] = bi
        }
    }

    var boxes := List[PipeLazyBox].New(a)
    for bi in 0..f.BlockCount() {
        blk := f.BlockAt(Trunc[u32](bi))
        blk_end := blk.insts_at + blk.ninsts
        for k in 0..int(blk.ninsts) {
            ii := blk.insts_at + Trunc[u32](k)
            ins := f.InstAt(ii)
            if ins.op != u16(MopX64.BoxMacro) {
                continue
            }
            tag_hi := PipeLazyBoxTagHi(ins) else { continue }
            ops := f.Operands(ii)
            if ops.Len() != 2 || ops[0].kind != helios_ir.OperandKind.Use || ops[1].kind != helios_ir.OperandKind.Def {
                continue
            }
            a_vreg := ops[0].vreg
            d_vreg := ops[1].vreg
            d_loc := al.OperandLoc(f, ii, 1)
            d_ok := (d_loc.kind == helios_ir.LocKind.Gpr && d_loc.Gpr() != helios_ir.Gpr.R11 && !IselBadLocation(d_loc)) ||
                d_loc.kind == helios_ir.LocKind.Slot
            if !d_ok {
                continue
            }
            rs := al.RangesOf(d_vreg)
            if rs.Len() != 1 || !rs[0].loc.Same(d_loc) ||
                rs[0].from < helios_ir.PointAfter(ii) || rs[0].to > helios_ir.PointAfter(blk_end - 1) {
                continue
            }
            var bad := false
            var mp := helios_ir.PointAfter(ii)
            for mp <= rs[0].to {
                for mv in al.MovesAt(mp) {
                    if mv.src.Same(d_loc) {
                        bad = true
                        break
                    }
                }
                if bad {
                    break
                }
                mp += 1
            }
            if bad {
                continue
            }
            for ek in 0..int(blk.nsuccs) {
                eid := blk.succs_at + Trunc[u32](ek)
                for av in f.EdgeArgs(eid) {
                    if av == d_vreg {
                        bad = true
                        break
                    }
                }
                if !bad {
                    for mv in al.EdgeMoves(eid) {
                        if mv.src.Same(d_loc) {
                            bad = true
                            break
                        }
                    }
                }
                if bad {
                    break
                }
            }
            if bad {
                continue
            }
            var use_count := 0
            var last_use: u32 = ii
            for j_i in 0..ninst {
                jj := Trunc[u32](j_i)
                if jj == ii {
                    continue
                }
                jops := f.Operands(jj)
                var has_d := false
                for ko in 0..jops.Len() {
                    if jops[ko].vreg == d_vreg {
                        has_d = true
                        break
                    }
                }
                if !has_d {
                    continue
                }
                if inst_blk[j_i] != bi || jj <= ii {
                    bad = true
                    break
                }
                jins := f.InstAt(jj)
                if (jins.flags & helios_ir.InstExit) == 0 || exits.DescriptorOf(jj) == helios_ir.NoMachIndex {
                    bad = true
                    break
                }
                jinfo := MopInfoOfTag(jins.op) else {
                    bad = true
                    break
                }
                first_fs := PipeLazyExitFirstFs(jinfo.op) else {
                    bad = true
                    break
                }
                for ko in 0..jops.Len() {
                    if jops[ko].vreg == d_vreg {
                        if ko < first_fs || jops[ko].kind != helios_ir.OperandKind.Use ||
                            jops[ko].pos != helios_ir.OperandPos.Early ||
                            !al.OperandLoc(f, jj, ko).Same(d_loc) {
                            bad = true
                            break
                        }
                    }
                }
                if bad {
                    break
                }
                a_loc_j := PipeLazyBoxSourceAt(f, al, a_vreg, jj) else {
                    bad = true
                    break
                }
                if a_loc_j.Same(d_loc) {
                    bad = true
                    break
                }
                use_count += 1
                if jj > last_use {
                    last_use = jj
                }
            }
            if bad || use_count == 0 {
                continue
            }
            var m := ii
            for m <= last_use {
                if (f.InstAt(m).flags & (helios_ir.InstSafepoint | helios_ir.InstCallJs | helios_ir.InstCallShim)) != 0 {
                    bad = true
                    break
                }
                m += 1
            }
            if bad {
                continue
            }
            idx := boxes.Len()
            boxes.Push(PipeLazyBox(
                box_inst: ii,
                a_vreg: a_vreg,
                d_vreg: d_vreg,
                d_loc: d_loc,
                tag_hi: tag_hi,
            )) else { fail helios_ir.LimitError() }
            inst_map[int(ii)] = idx
        }
    }

    // Defensive check: ensure no two sunk boxes active at the same exit collide on `d_loc == other.a_loc`.
    if boxes.Len() > 1 {
        for j_i in 0..ninst {
            jj := Trunc[u32](j_i)
            jins := f.InstAt(jj)
            if (jins.flags & helios_ir.InstExit) == 0 {
                continue
            }
            jops := f.Operands(jj)
            for b1 in 0..boxes.Len() {
                if boxes[b1].box_inst == helios_ir.NoMachIndex {
                    continue
                }
                var used1 := false
                for ko in 0..jops.Len() {
                    if jops[ko].vreg == boxes[b1].d_vreg {
                        used1 = true
                        break
                    }
                }
                if !used1 {
                    continue
                }
                for b2 in 0..boxes.Len() {
                    if b1 == b2 || boxes[b2].box_inst == helios_ir.NoMachIndex {
                        continue
                    }
                    var used2 := false
                    for ko in 0..jops.Len() {
                        if jops[ko].vreg == boxes[b2].d_vreg {
                            used2 = true
                            break
                        }
                    }
                    if !used2 {
                        continue
                    }
                    if a2 := PipeLazyBoxSourceAt(f, al, boxes[b2].a_vreg, jj) {
                        if boxes[b1].d_loc.Same(a2) {
                            inst_map[int(boxes[b1].box_inst)] = -1
                            boxes[b1].box_inst = helios_ir.NoMachIndex
                            break
                        }
                    }
                }
            }
        }
    }

    var needs_aux := false
    for b in boxes.Items() {
        if b.box_inst != helios_ir.NoMachIndex && b.d_loc.kind == helios_ir.LocKind.Slot {
            needs_aux = true
            break
        }
    }
    return PipeLazyBoxPlan(boxes: boxes.Done()[..], inst_map: inst_map[..], needs_aux: needs_aux)
}

// True when GPR `r` holds the live unboxed source of any sunk FrameState-only `Box*` needed at exit `ii`.
PipeLazyBoxSourceGprAtExit(f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, lazy_boxes: []PipeLazyBox, ii: u32, r: masm_x64.Gpr): bool {
    if lazy_boxes.Len() == 0 {
        return false
    }
    ops := f.Operands(ii)
    for b in lazy_boxes {
        if b.box_inst == helios_ir.NoMachIndex {
            continue
        }
        var used := false
        for ko in 0..ops.Len() {
            if ops[ko].vreg == b.d_vreg {
                used = true
                break
            }
        }
        if used {
            if a_loc := PipeLazyBoxSourceAt(f, al, b.a_vreg, ii) {
                if a_loc.kind == helios_ir.LocKind.Gpr && PipeMasmGpr(a_loc.Gpr()) == r {
                    return true
                }
            }
        }
    }
    return false
}

// Returns the exit branch target for exiting instruction `ii` (`is_shape` selects `shape_exit_labels` when
// `ctx.has_exit_save`). When `ii`'s FrameState references any sunk `PipeLazyBox`, allocates and queues a cold
// rematerialization trampoline that materializes every needed boxed word before jumping to the real exit tail.
PipeExitLabelFor(ctx: mut PipeEmitCtx, ii: u32, is_shape: bool): layout.CompileError!masm_x64.Label {
    desc := ctx.exits.DescriptorOf(ii)
    if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() {
        fail layout.CompileError.Verify()
    }
    use_shape := is_shape && ctx.has_exit_save
    orig_lbl := if use_shape {
        ctx.shape_exit_used[int(desc)] = true
        ctx.shape_exit_labels[int(desc)]
    } else {
        ctx.exit_used[int(desc)] = true
        ctx.exit_labels[int(desc)]
    }
    if ctx.lazy_boxes.Len() == 0 {
        return orig_lbl
    }
    ops := ctx.f.Operands(ii)
    start_items := ctx.lazy_exit_items.Len()
    for b in ctx.lazy_boxes {
        if b.box_inst == helios_ir.NoMachIndex {
            continue
        }
        var used := false
        for ko in 0..ops.Len() {
            if ops[ko].vreg == b.d_vreg {
                used = true
                break
            }
        }
        if !used {
            continue
        }
        a_loc := PipeLazyBoxSourceAt(ctx.f, ctx.al, b.a_vreg, ii) else {
            fail layout.CompileError.Internal()
        }
        ctx.lazy_exit_items.Push(PipeLazyExitItem(
            a_loc: a_loc,
            d_loc: b.d_loc,
            tag_hi: b.tag_hi,
        )) else { fail helios_ir.LimitError() }
    }
    count := ctx.lazy_exit_items.Len() - start_items
    if count == 0 {
        return orig_lbl
    }
    tramp := ctx.code.enc.NewLabel()
    ctx.lazy_exit_stubs.Push(PipeLazyExitStub(
        label: tramp,
        target: orig_lbl,
        is_shape: use_shape,
        items_at: start_items,
        items_len: count,
    )) else { fail helios_ir.LimitError() }
    return tramp
}

// Emits one cold exit rematerialization trampoline for sunk FrameState-only `BoxInt32`/`BoxIndex` values (`W4A`).
// Preserves `r11d` (failing `shape_id` for A-22) whenever `s.is_shape` is true.
PipeEmitLazyExitStub(ctx: mut PipeEmitCtx, s: &PipeLazyExitStub) {
    e := mut ctx.code.enc
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11

    e.Bind(s.label)
    var need_save_r11 := false
    if s.is_shape {
        for k in s.items_at..(s.items_at + s.items_len) {
            if ctx.lazy_exit_items[k].d_loc.kind == helios_ir.LocKind.Slot {
                need_save_r11 = true
                break
            }
        }
    }
    if need_save_r11 {
        e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), r11)
    }
    for k in s.items_at..(s.items_at + s.items_len) {
        it := ctx.lazy_exit_items[k]
        if it.d_loc.kind == helios_ir.LocKind.Gpr {
            r_d := PipeMasmGpr(it.d_loc.Gpr())
            match it.a_loc.kind {
                .Gpr { e.MovRR(w32, r_d, PipeMasmGpr(it.a_loc.Gpr())) }
                .Slot { e.MovRM(w32, r_d, PipeSlotMem(it.a_loc.at)) }
                .Const {
                    c := ctx.f.ConstAt(Trunc[u32](it.a_loc.at))
                    e.MovImm64(r_d, Trunc[i64](it.tag_hi | (c.bits & 0xFFFF_FFFF)))
                    continue
                }
                _ {}
            }
            if !s.is_shape {
                e.MovImm64(r11, Trunc[i64](it.tag_hi))
                e.AluRR(masm_x64.AluOp.Or, w64, r_d, r11)
            } else {
                ck := e.Const64(it.tag_hi)
                e.AluRM(masm_x64.AluOp.Or, w64, r_d, masm_x64.Mem.Rip(ck))
            }
        } else {
            match it.a_loc.kind {
                .Gpr {
                    e.MovRR(w32, r11, PipeMasmGpr(it.a_loc.Gpr()))
                    ck := e.Const64(it.tag_hi)
                    e.AluRM(masm_x64.AluOp.Or, w64, r11, masm_x64.Mem.Rip(ck))
                }
                .Slot {
                    e.MovRM(w32, r11, PipeSlotMem(it.a_loc.at))
                    ck := e.Const64(it.tag_hi)
                    e.AluRM(masm_x64.AluOp.Or, w64, r11, masm_x64.Mem.Rip(ck))
                }
                .Const {
                    c := ctx.f.ConstAt(Trunc[u32](it.a_loc.at))
                    e.MovImm64(r11, Trunc[i64](it.tag_hi | (c.bits & 0xFFFF_FFFF)))
                }
                _ {}
            }
            e.MovMR(w64, PipeSlotMem(it.d_loc.at), r11)
        }
    }
    if need_save_r11 {
        e.MovRM(w64, r11, PipeRspMem(PipeAuxTmp0Off))
    }
    e.JmpRelax(s.target)
}
