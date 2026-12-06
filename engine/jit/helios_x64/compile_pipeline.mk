// Why: drives end-to-end Helios O1/O2 compilation from IR or Lumen bytecode through
// optimization, allocation, selection, verification, and x86-64 machine code emission.
// What: ExitSuppressLedger*/ExitShapeSaved*, CompilePipelineOptions, PipeGlobalSetFast,
// CompilePipelineSpectreOptions, CompiledPipelineCode, and core pipeline drivers.
// How: steps front-end/O2/LSRA/IselRun passes under a budget, checks VerifyAlloc and
// VerifyJ27, encodes blocks/exits/cold stubs with masm, and builds SmapBuild stack maps.

// End-to-end Helios x86-64 compilation pipeline:
// Lumen bytecode (`helios.CompileInput`) or IR `Graph` -> stepped `HeliosO1Pipeline` / `HeliosO2PipelineWith` ->
// `IselRun` -> `verify_rel` (`VerifyAlloc`, `VerifyJ27`) -> `ExitEncode` -> `masm` frame + x86-64 machine encoding +
// `SmapBuild` stack-map table. Macro expansions live in `compile_macros.mk`, `compile_macros_ops.mk`,
// `compile_macros_mem.mk`, and `compile_macros_vec.mk`.

import helios
import helios_ir
import layout
import masm
import masm_x64
import oct_heap.word
import oct_object.protector
import oct_platform.cpu
import verify_rel

/// Bit 31 set in the exit shim's descriptor argument when a `Shape` guard's A-22 exit-stub check already found
/// the failing shape is agent-local to a different agent and must record nothing in the site's ledger.
export const ExitSuppressLedgerBit: u8 = 31

/// Mask form of `ExitSuppressLedgerBit` (`0x8000_0000`).
export const ExitSuppressLedgerFlag: u32 = 0x8000_0000

/// Bit 30 set in the exit shim's descriptor argument by `CheckShape` exit stubs when the failing `u32` `shape_id`
/// was stashed in `ExitSaveArea` word `r11` (`ExitSaveR11Off`) for bounds-checked `ShapeTable` A-22 lookup inside `ShimId.Exit`.
export const ExitShapeSavedBit: u8 = 30

/// Mask form of `ExitShapeSavedBit` (`0x4000_0000`).
export const ExitShapeSavedFlag: u32 = 0x4000_0000

// Save-area word index and byte offset of scratch `r11` (`helios.ExitSavedGprs[9]`), unused by any exit recipe.
const ExitSaveR11Word: int = 9
const ExitSaveR11Off: int = ExitSaveR11Word * layout.FrameWordBytes

/// Configuration for end-to-end x86-64 compilation through Helios O1 or O2.
export struct CompilePipelineOptions {
    export mode: helios.PipelineMode
    export abi: helios_ir.Abi
    export features: cpu.FeatureSet
    export code_index: u32
    export owner_agent: u32
    export step_budget: int
    export default_entry: bool
    export osr_entry: bool
    export dep_entry: bool
    export limits: helios.PipelineLimits
}

/// Default compilation options for `mode`, `abi`, and `code_index`.
export CompilePipelineOptions.Default(mode: helios.PipelineMode, abi: helios_ir.Abi, code_index: u32): CompilePipelineOptions {
    limits := match mode {
        .O1 { helios.PipelineLimits.O1() }
        .O2 { helios.PipelineLimits.O2() }
    }
    return CompilePipelineOptions(
        mode: mode,
        abi: abi,
        features: cpu.FeatureSet.Baseline,
        code_index: code_index,
        owner_agent: 0,
        step_budget: helios.DefaultStepBudget,
        default_entry: false,
        osr_entry: false,
        dep_entry: false,
        limits: limits,
    )
}

/// Fast inline hint for a non-configurable, writable, non-accessor `Mutable` `SetGlobal` `CallGeneric` site (``).
export struct PipeGlobalSetFast {
    export op_code: u32
    export ins_pc: u32
    export next_pc: u32
    export slot: u32
    export key_atom: u32
    export realm_addr: u64
}

const PipeNoGlobalSets: [0]PipeGlobalSetFast = []

/// Extended compilation options adding Spectre bounds-check index masking.
export struct CompilePipelineSpectreOptions {
    export base: CompilePipelineOptions
    export spectre_index_mask: bool
}

/// Default Spectre compilation options (`spectre_index_mask: false`).
export CompilePipelineSpectreOptions.Default(mode: helios.PipelineMode, abi: helios_ir.Abi, code_index: u32): CompilePipelineSpectreOptions {
    return CompilePipelineSpectreOptions(
        base: CompilePipelineOptions.Default(mode, abi, code_index),
        spectre_index_mask: false,
    )
}

/// Compiled x86-64 machine artifact produced by `CompileGraphPipeline` or `CompileBytecodePipeline`.
export view struct CompiledPipelineCode {
    export bytes: []u8
    export code_len: int
    export relocs: []masm_x64.Reloc
    export exit_bytes: []u8
    export exit_count: int
    export smap_words: []u32
    export func: helios_ir.MachFunc
    export alloc: helios_ir.MachAlloc
    export pipeline_work: int
    export frame_unwind: masm.FrameUnwind
    export cold_unwind: ?masm.FrameColdUnwind
    export cold_returns: [3]int
    export validate_return: int
    export exit_return: int
    export resume_return: int
    export exit_save_offset: int
    export inline_functions: []u32
    export deps: []helios.Assumption
}

/// Returns the executable code slice suitable for `llvm-objdump` decoding.
export CompiledPipelineCode.Text(&self): []u8 from self {
    return self.bytes[0..self.code_len]
}

struct PipeTrampoline {
    label: masm_x64.Label
    edge: u32
    target: u32
}

struct PipePollStub {
    slow: masm_x64.Label
    resume: masm_x64.Label
    inst: u32
}

struct PipeSmapSite {
    label: masm_x64.Label
    inst: u32
}

struct PipeJsSlow {
    slow: masm.JsPushSlow
    inst: u32
}

// Mutable emission context shared across `compile_pipeline.mk` and `compile_macros*.mk`.
view struct PipeEmitCtx {
    g: &helios_ir.Graph
    f: &helios_ir.MachFunc
    al: &helios_ir.MachAlloc
    opts: CompilePipelineOptions
    global_sets: []PipeGlobalSetFast
    exits: &helios.ExitEncoding
    code: masm_x64.Asm
    frame: masm.Frame
    exit_labels: mut []masm_x64.Label
    exit_used: mut []bool
    shape_exit_labels: mut []masm_x64.Label
    shape_exit_used: mut []bool
    sentinel_exit: masm_x64.Label
    need_sentinel: bool
    uses_ymm: bool
    has_exit_save: bool
    save_off: int
    js_call_off: int
    smap_sites: List[PipeSmapSite]
    js_slows: List[PipeJsSlow]
    bar_slows: List[PipeBarrierSlow]
    alloc_slows: List[PipeAllocSlow]
    polls: List[PipePollStub]
    tramps: List[PipeTrampoline]
}

// Emits selected machine code, macros, exit snippets, poll/barrier/alloc/call slow paths, and stack-map table.
CompileEmitIsel(a: &Arena, g: &helios_ir.Graph, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, opts: CompilePipelineOptions): layout.CompileError!PipeEncoded from a {
    return try CompileEmitIselWithGlobals(a, g, f, al, opts, PipeNoGlobalSets[..])
}

CompileEmitIselWithGlobals(a: &Arena, g: &helios_ir.Graph, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, opts: CompilePipelineOptions, global_sets: []PipeGlobalSetFast): layout.CompileError!PipeEncoded from a {
    try verify_rel.VerifyAlloc(f, al, a)
    try verify_rel.VerifyJ27(f, al)
    exits := try helios.ExitEncode(g, f, al, a)
    scan := try PipeScanFunc(g, f, opts.features)

    has_exit_save := exits.Count() > 0 && opts.default_entry && opts.abi == helios_ir.Abi.Win64
    save_off := if has_exit_save { layout.HeliosClosure - int(al.FrameSlots()) * layout.FrameWordBytes - helios.ExitSaveAreaBytes } else { 0 }
    if scan.has_call_js && opts.abi != helios_ir.Abi.Win64 {
        fail helios_ir.UnsupportedError()
    }
    js_call_off := layout.HeliosClosure - int(al.FrameSlots()) * layout.FrameWordBytes - (if has_exit_save { helios.ExitSaveAreaBytes } else { 0 }) - scan.js_call_words * layout.FrameWordBytes

    var code := masm.HeliosFrameCode(a, opts.features)
    var frame := if opts.osr_entry { masm.Frame.NewHeliosOsr() } else { masm.Frame.New(layout.FrameKindHelios) }
    frame_size := PipeFrameSize(al, has_exit_save, scan.js_call_words, scan.needs_aux, scan.uses_ymm)
    dep_slow := code.enc.NewLabel()
    dep_homes := code.enc.NewLabel()
    dep_detour := code.enc.NewLabel()
    var validate_ret := code.enc.NewLabel()
    if opts.default_entry {
        frame.PrologueHeliosDefault(mut code, opts.code_index, frame_size)
        if opts.dep_entry {
            frame.DependencyTest(mut code, opts.code_index, masm_x64.Gpr.Rax, dep_slow)
            code.enc.Bind(dep_homes)
        }
        frame.LoadHeliosDefaultHomes(mut code)
    } else {
        frame.Prologue(mut code, opts.code_index, frame_size)
    }
    if code.enc.Failure() != masm_x64.Fault.None {
        fail layout.CompileError.Internal()
    }

    nb := f.BlockCount()
    var block_labels := a.Slice[masm_x64.Label](nb) else { fail helios_ir.LimitError() }
    for bi in 0..nb {
        block_labels[bi] = code.enc.NewLabel()
    }
    nex := exits.Count()
    if nex > 0x3FFF_FFFF {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    r11_word := helios.ExitSaveGprWord(u8(helios_ir.Gpr.R11)) else { fail layout.CompileError.Internal() }
    if r11_word != ExitSaveR11Word {
        fail layout.CompileError.Internal()
    }
    var exit_labels := a.Slice[masm_x64.Label](nex) else { fail helios_ir.LimitError() }
    var exit_used := a.Slice[bool](nex) else { fail helios_ir.LimitError() }
    var shape_exit_labels := a.Slice[masm_x64.Label](nex) else { fail helios_ir.LimitError() }
    var shape_exit_used := a.Slice[bool](nex) else { fail helios_ir.LimitError() }
    for ei in 0..nex {
        exit_labels[ei] = code.enc.NewLabel()
        shape_exit_labels[ei] = code.enc.NewLabel()
    }
    sentinel_exit := code.enc.NewLabel()

    var ctx := PipeEmitCtx(
        g: g,
        f: f,
        al: al,
        opts: opts,
        global_sets: global_sets,
        exits: &exits,
        code: code,
        frame: frame,
        exit_labels: exit_labels,
        exit_used: exit_used,
        shape_exit_labels: shape_exit_labels,
        shape_exit_used: shape_exit_used,
        sentinel_exit: sentinel_exit,
        need_sentinel: false,
        uses_ymm: scan.uses_ymm,
        has_exit_save: has_exit_save,
        save_off: save_off,
        js_call_off: js_call_off,
        smap_sites: List[PipeSmapSite].New(a),
        js_slows: List[PipeJsSlow].New(a),
        bar_slows: List[PipeBarrierSlow].New(a),
        alloc_slows: List[PipeAllocSlow].New(a),
        polls: List[PipePollStub].New(a),
        tramps: List[PipeTrampoline].New(a),
    )

    for bi in 0..nb {
        b := Trunc[u32](bi)
        ctx.code.enc.Bind(block_labels[bi])
        blk := f.BlockAt(b)
        var rbx_live := bi == 0 && opts.default_entry
        for k in 0..int(blk.ninsts) {
            ii := blk.insts_at + Trunc[u32](k)
            if rbx_live && PipeMovesWriteRbx(al, helios_ir.PointBefore(ii)) {
                rbx_live = false
            }
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointBefore(ii))
            ins := f.InstAt(ii)
            info := MopInfoOfTag(ins.op) else { fail layout.CompileError.Internal() }
            if !(info.terminator || info.call || info.macro) {
                if opts.default_entry && ins.op == u16(MopX64.Nop) &&
                    ins.node != helios_ir.NoNode && int(ins.node) < g.NodeCount() {
                    nop_op := g.Op(ins.node)
                    if nop_op == helios_ir.Op.Param {
                        try PipeEmitParamLoad(mut ctx.code.enc, f, al, ii, g.NodeAt(ins.node).imm, rbx_live)
                    } else if nop_op == helios_ir.Op.OsrValue {
                        try PipeEmitOsrValueLoad(mut ctx.code.enc, f, al, ii, g.NodeAt(ins.node).imm, rbx_live)
                    } else {
                        try IselEncode(mut ctx.code.enc, f, ii)
                    }
                } else {
                    try IselEncode(mut ctx.code.enc, f, ii)
                }
                if rbx_live && (PipeInstClobbersRbx(f, al, ii) || PipeMovesWriteRbx(al, helios_ir.PointAfter(ii))) {
                    rbx_live = false
                }
                try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
                continue
            }
            try PipeEmitMacroOrTerm(mut ctx, bi, nb, blk, ii, info.op, block_labels[..])
            if rbx_live && (PipeInstClobbersRbx(f, al, ii) || PipeMovesWriteRbx(al, helios_ir.PointAfter(ii))) {
                rbx_live = false
            }
        }
    }

    // Out-of-line trampolines, poll slow paths, barrier slow paths, alloc slow paths, CallJs push slows.
    for t in ctx.tramps.Items() {
        ctx.code.enc.Bind(t.label)
        try PipeEmitEdgeMoves(mut ctx.code.enc, f, al, t.edge)
        ctx.code.enc.JmpRelax(block_labels[int(t.target)])
    }
    for p in ctx.polls.Items() {
        ctx.code.enc.Bind(p.slow)
        if ctx.uses_ymm {
            ctx.code.enc.Vzeroupper()
        }
        ret := try PipeEmitShimCall(opts.abi, &ctx.frame, mut ctx.code, masm.ShimId.Interrupt, some(ctx.sentinel_exit))
        ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: p.inst)) else { fail helios_ir.LimitError() }
        desc := exits.DescriptorOf(p.inst)
        if desc != helios_ir.NoMachIndex {
            if int(desc) >= nex {
                fail layout.CompileError.Verify()
            }
            ctx.exit_used[int(desc)] = true
            ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, Trunc[i32](masm.InterruptStep))
            ctx.code.enc.JccRelax(masm_x64.Cond.E, ctx.exit_labels[int(desc)])
        }
        ctx.code.enc.JmpRelax(p.resume)
    }
    for bi_s in 0..ctx.bar_slows.Len() {
        b_s := ctx.bar_slows[bi_s]
        try PipeEmitBarrierSlow(mut ctx, &b_s)
    }
    for ai_s in 0..ctx.alloc_slows.Len() {
        a_s := ctx.alloc_slows[ai_s]
        try PipeEmitAllocSlow(mut ctx, &a_s)
    }
    for js in ctx.js_slows.Items() {
        push_ret := ctx.frame.EmitJsPushSlowRet(mut ctx.code, &js.slow)
        ctx.smap_sites.Push(PipeSmapSite(label: push_ret, inst: js.inst)) else { fail helios_ir.LimitError() }
    }

    // Deopt exit snippets, shared exit stub, sentinel exit, dep_slow, and frame epilogue.
    (exit_ret: exit_ret, resume_ret: resume_ret, any_exit: any_exit, has_resume_ret: has_resume_ret) := try PipeEmitExitTails(mut ctx)

    if ctx.need_sentinel {
        ctx.code.enc.Bind(ctx.sentinel_exit)
        if ctx.uses_ymm {
            ctx.code.enc.Vzeroupper()
        }
        ctx.code.enc.JmpRelax(ctx.frame.Exit())
    }
    if opts.default_entry && opts.dep_entry {
        ctx.code.enc.Bind(dep_slow)
        ctx.code.enc.AluMSite(masm_x64.RelocKind.Imm32CodeObject, masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Gpr.Rax, Trunc[i32](opts.code_index), i32(protector.DepUnvalidated))
        ctx.code.enc.JccRelax(masm_x64.Cond.Ne, dep_detour)
        ctx.frame.LoadHeliosDefaultHomes(mut ctx.code)
        validate_ret = ctx.frame.CallShim(mut ctx.code, masm.ShimId.Validate, none)
        ctx.frame.SentinelTest(mut ctx.code, ctx.frame.Exit())
        ctx.frame.DependencyTest(mut ctx.code, opts.code_index, masm_x64.Gpr.Rax, dep_detour)
        ctx.code.enc.JmpRelax(dep_homes)
        ctx.code.enc.Bind(dep_detour)
        if opts.osr_entry {
            ctx.code.enc.MovRI(masm_x64.Width.W64, masm_x64.Gpr.Rax, Trunc[i32](word.Fallback))
            ctx.code.enc.JmpRelax(ctx.frame.Exit())
        } else {
            _ = ctx.frame.DetourEnterRay(mut ctx.code)
        }
    }

    var cold_unwind: ?masm.FrameColdUnwind = none
    var cold_returns: [3]int = [0; 3]
    if opts.default_entry {
        if ctx.code.enc.Failure() != masm_x64.Fault.None {
            fail layout.CompileError.Internal()
        }
        ends := try ctx.frame.FinishHeliosDefaultWithUnwind(mut ctx.code)
        cold_unwind = some(ends.cold)
        cold_returns = ends.returns
    } else {
        ctx.frame.TailWitness(mut ctx.code)
        if ctx.code.enc.Failure() != masm_x64.Fault.None {
            fail layout.CompileError.Internal()
        }
        try ctx.code.enc.Finish()
    }
    return try PipeFinalizeEncoded(a, &ctx, opts, cold_unwind, cold_returns, validate_ret, exit_ret, resume_ret, any_exit, has_resume_ret)
}

// Dispatches every terminator, call, and macro opcode in `CompileEmitIsel`.
PipeEmitMacroOrTerm(ctx: mut PipeEmitCtx, bi: int, nb: int, blk: &helios_ir.MachBlock, ii: u32, op: MopX64, block_labels: []masm_x64.Label): layout.CompileError!void {
    f := ctx.f
    al := ctx.al
    ins := f.InstAt(ii)
    match op {
        .Jmp {
            if blk.nsuccs != 1 || al.MovesAt(helios_ir.PointAfter(ii)).Len() != 0 {
                fail layout.CompileError.Internal()
            }
            e_id := blk.succs_at
            try PipeEmitEdgeMoves(mut ctx.code.enc, f, al, e_id)
            to := int(f.EdgeAt(e_id).to)
            if to >= nb {
                fail layout.CompileError.Internal()
            }
            if to != bi + 1 {
                ctx.code.enc.JmpRelax(block_labels[to])
            }
        }
        .Jcc {
            if blk.nsuccs != 2 || al.MovesAt(helios_ir.PointAfter(ii)).Len() != 0 {
                fail layout.CompileError.Internal()
            }
            if ins.imm > 15 {
                fail layout.CompileError.Verify()
            }
            e_true := blk.succs_at
            e_false := blk.succs_at + 1
            cc := Cast[masm_x64.Cond](Trunc[u8](ins.imm))
            t_lbl := try PipeEdgeLabel(f, al, e_true, block_labels, mut ctx.tramps, mut ctx.code.enc)
            ctx.code.enc.JccRelax(cc, t_lbl)
            try PipeEmitEdgeMoves(mut ctx.code.enc, f, al, e_false)
            to_f := int(f.EdgeAt(e_false).to)
            if to_f >= nb {
                fail layout.CompileError.Internal()
            }
            if to_f != bi + 1 {
                ctx.code.enc.JmpRelax(block_labels[to_f])
            }
        }
        .Switch {
            if al.MovesAt(helios_ir.PointAfter(ii)).Len() != 0 || ins.nops < 1 {
                fail layout.CompileError.Internal()
            }
            cases := ctx.g.ExtraRun(ins.imm)
            if int(blk.nsuccs) != cases.Len() + 1 {
                fail layout.CompileError.Internal()
            }
            key_gpr := try PipeSwitchKeyGpr(mut ctx.code.enc, f, al.OperandLoc(f, ii, 0))
            for ci, cv in cases {
                edge_c := blk.succs_at + Trunc[u32](ci)
                c_lbl := try PipeEdgeLabel(f, al, edge_c, block_labels, mut ctx.tramps, mut ctx.code.enc)
                ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, key_gpr, Trunc[i32](i64(cv)))
                ctx.code.enc.JccRelax(masm_x64.Cond.E, c_lbl)
            }
            e_def := blk.succs_at + Trunc[u32](cases.Len())
            try PipeEmitEdgeMoves(mut ctx.code.enc, f, al, e_def)
            to_d := int(f.EdgeAt(e_def).to)
            if to_d >= nb {
                fail layout.CompileError.Internal()
            }
            if to_d != bi + 1 {
                ctx.code.enc.JmpRelax(block_labels[to_d])
            }
        }
        .Return {
            if al.MovesAt(helios_ir.PointAfter(ii)).Len() != 0 {
                fail layout.CompileError.Internal()
            }
            if ctx.uses_ymm {
                ctx.code.enc.Vzeroupper()
            }
            ctx.code.enc.JmpRelax(ctx.frame.Exit())
        }
        .ReturnSentinel {
            if al.MovesAt(helios_ir.PointAfter(ii)).Len() != 0 {
                fail layout.CompileError.Internal()
            }
            if ctx.uses_ymm {
                ctx.code.enc.Vzeroupper()
            }
            ctx.code.enc.MovImm64(masm_x64.Gpr.Rax, Trunc[i64](ins.imm))
            ctx.code.enc.JmpRelax(ctx.frame.Exit())
        }
        .Exit {
            if al.MovesAt(helios_ir.PointAfter(ii)).Len() != 0 {
                fail layout.CompileError.Internal()
            }
            desc := ctx.exits.DescriptorOf(ii)
            if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() {
                fail layout.CompileError.Verify()
            }
            ctx.exit_used[int(desc)] = true
            ctx.code.enc.JmpRelax(ctx.exit_labels[int(desc)])
        }
        .ExitIf {
            desc := ctx.exits.DescriptorOf(ii)
            if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() || ins.imm > 15 {
                fail layout.CompileError.Verify()
            }
            ctx.exit_used[int(desc)] = true
            ctx.code.enc.JccRelax(Cast[masm_x64.Cond](Trunc[u8](ins.imm)), ctx.exit_labels[int(desc)])
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .Poll {
            slow := ctx.code.enc.NewLabel()
            resume := ctx.code.enc.NewLabel()
            // CT11.7 + moving-GC safepoint poll: check `cx.native_limit` and combined `cx.collect_due | cx.interrupt`.
            ctx.code.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxNativeLimit)))
            ctx.code.enc.JccRelax(masm_x64.Cond.B, slow)
            ctx.code.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.R11, masm_x64.Width.W8, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxCollectDue)))
            ctx.code.enc.AluRM(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R11, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxInterrupt)))
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow)
            ctx.code.enc.Bind(resume)
            ctx.need_sentinel = true
            ctx.polls.Push(PipePollStub(slow: slow, resume: resume, inst: ii)) else { fail helios_ir.LimitError() }
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .CheckShape {
            try PipeEmitCheckShape(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .Barrier {
            try PipeEmitBarrier(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .AllocInline {
            try PipeEmitAllocInline(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .CallJs {
            try PipeEmitCallJs(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .CallFast {
            try PipeEmitCallFast(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .CallStub {
            try PipeEmitCallStub(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .CallShim {
            try PipeEmitCallShim(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .IntDivMod {
            try PipeEmitIntDivMod(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .IntClzBase {
            try PipeEmitIntClzBase(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .SelectMacro {
            try PipeEmitSelectMacro(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .FloatMacro {
            try PipeEmitFloatMacro(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .BoxMacro {
            try PipeEmitBoxMacro(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .TagMacro {
            try PipeEmitTagMacro(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .CheckGuard {
            try PipeEmitCheckGuard(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .GlobalMacro {
            try PipeEmitGlobalMacro(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .AtomicMacro {
            try PipeEmitAtomicMacro(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .MemMacro {
            try PipeEmitMemMacro(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .VecMacro {
            try PipeEmitVecMacro(ctx, ii)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        _ { fail helios_ir.UnsupportedError() }
    }
}

PipeEmitCheckShape(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    desc := ctx.exits.DescriptorOf(ii)
    if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() || ins.node == helios_ir.NoNode || int(ins.node) >= ctx.g.NodeCount() || ctx.g.Op(ins.node) != helios_ir.Op.CheckShape {
        fail layout.CompileError.Verify()
    }
    shapes := ctx.g.ExtraRun(ins.imm)
    if shapes.Len() == 0 || ctx.f.Operands(ii).Len() < 1 {
        fail layout.CompileError.Verify()
    }
    obj_loc := ctx.al.OperandLoc(ctx.f, ii, 0)
    if obj_loc.kind != helios_ir.LocKind.Gpr || helios_ir.PinnedRegs().HasGpr(obj_loc.Gpr()) {
        fail layout.CompileError.Internal()
    }
    r_obj := PipeMasmGpr(obj_loc.Gpr())
    ctx.code.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.R11, masm_x64.Mem.Indexed(masm_x64.Gpr.R14, r_obj, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
    var miss_lbl := ctx.exit_labels[int(desc)]
    if ctx.has_exit_save {
        ctx.shape_exit_used[int(desc)] = true
        miss_lbl = ctx.shape_exit_labels[int(desc)]
    } else {
        ctx.exit_used[int(desc)] = true
    }
    if shapes.Len() == 1 {
        ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R11, Trunc[i32](shapes[0]))
        ctx.code.enc.JccRelax(masm_x64.Cond.Ne, miss_lbl)
    } else {
        shape_ok := ctx.code.enc.NewLabel()
        for si in 0..(shapes.Len() - 1) {
            ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R11, Trunc[i32](shapes[si]))
            ctx.code.enc.JccRelax(masm_x64.Cond.E, shape_ok)
        }
        ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R11, Trunc[i32](shapes[shapes.Len() - 1]))
        ctx.code.enc.JccRelax(masm_x64.Cond.Ne, miss_lbl)
        ctx.code.enc.Bind(shape_ok)
    }
}

PipeEmitExitTails(ctx: mut PipeEmitCtx): layout.CompileError!(exit_ret: masm_x64.Label, resume_ret: masm_x64.Label, any_exit: bool, has_resume_ret: bool) {
    var any_plain := false
    for u in ctx.exit_used {
        if u {
            any_plain = true
            break
        }
    }
    var any_shape := false
    for u in ctx.shape_exit_used {
        if u {
            any_shape = true
            break
        }
    }
    any_exit := any_plain || any_shape
    exit_stub := ctx.code.enc.NewLabel()
    shape_exit_stub := ctx.code.enc.NewLabel()
    exit_call_shim := ctx.code.enc.NewLabel()
    var exit_ret := ctx.code.enc.NewLabel()
    var resume_ret := ctx.code.enc.NewLabel()
    var has_resume_ret := false
    if !any_exit {
        return (exit_ret: exit_ret, resume_ret: resume_ret, any_exit: false, has_resume_ret: false)
    }
    for ei in 0..ctx.exit_labels.Len() {
        if ctx.exit_used[ei] {
            ctx.code.enc.Bind(ctx.exit_labels[ei])
            ctx.code.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.R11, Trunc[i32](ei))
            ctx.code.enc.JmpRelax(exit_stub)
        }
        if ctx.has_exit_save && ctx.shape_exit_used[ei] {
            ctx.code.enc.Bind(ctx.shape_exit_labels[ei])
            r11_slot_disp := ctx.save_off + ExitSaveR11Off
            ctx.code.enc.MovMR(masm_x64.Width.W32, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](r11_slot_disp)), masm_x64.Gpr.R11)
            ctx.code.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.R11, Trunc[i32](ei))
            ctx.code.enc.JmpRelax(shape_exit_stub)
        }
    }
    if ctx.has_exit_save {
        w64 := masm_x64.Width.W64
        w32 := masm_x64.Width.W32
        rbp := masm_x64.Gpr.Rbp
        if any_plain {
            ctx.code.enc.Bind(exit_stub)
            PipeEmitExitSaves(mut ctx.code.enc, ctx.save_off, false)
            if any_shape {
                ctx.code.enc.JmpRelax(exit_call_shim)
            }
        }
        if any_shape {
            ctx.code.enc.Bind(shape_exit_stub)
            PipeEmitExitSaves(mut ctx.code.enc, ctx.save_off, true)
            ctx.code.enc.AluRI(masm_x64.AluOp.Or, w32, masm_x64.Gpr.R11, Trunc[i32](ExitShapeSavedFlag))
        }
        ctx.code.enc.Bind(exit_call_shim)
        if ctx.uses_ymm {
            ctx.code.enc.Vzeroupper()
        }
        ctx.code.enc.Lea(w64, masm_x64.Gpr.Rdx, masm_x64.Mem.Plus(rbp, Trunc[i32](ctx.save_off)))
        ctx.code.enc.MovRR(w32, masm_x64.Gpr.R8, masm_x64.Gpr.R11)
        exit_ret = try PipeEmitShimCall(ctx.opts.abi, &ctx.frame, mut ctx.code, masm.ShimId.Exit, none)
        ctx.code.enc.TestRR(w64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
        ctx.code.enc.JccRelax(masm_x64.Cond.Ne, ctx.frame.Exit())
        resume_done := ctx.code.enc.NewLabel()
        resume_ret = try PipeEmitShimCall(ctx.opts.abi, &ctx.frame, mut ctx.code, masm.ShimId.ResumeBaseline, some(resume_done))
        has_resume_ret = true
        ctx.code.enc.Bind(resume_done)
        ctx.code.enc.StepM(masm_x64.StepOp.Inc, w32, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxJsDepth)))
        ctx.code.enc.JmpRelax(ctx.frame.Exit())
    } else {
        ctx.code.enc.Bind(exit_stub)
        if ctx.uses_ymm {
            ctx.code.enc.Vzeroupper()
        }
        exit_ret = try PipeEmitShimCall(ctx.opts.abi, &ctx.frame, mut ctx.code, masm.ShimId.Exit, none)
        ctx.code.enc.JmpRelax(ctx.frame.Exit())
    }
    return (exit_ret: exit_ret, resume_ret: resume_ret, any_exit: true, has_resume_ret: has_resume_ret)
}

PipeFinalizeEncoded(
    a: &Arena,
    ctx: &PipeEmitCtx,
    opts: CompilePipelineOptions,
    cold_unwind: ?masm.FrameColdUnwind,
    cold_returns: [3]int,
    validate_ret: masm_x64.Label,
    exit_ret: masm_x64.Label,
    resume_ret: masm_x64.Label,
    any_exit: bool,
    has_resume_ret: bool,
): layout.CompileError!PipeEncoded from a {
    code_len := ctx.code.enc.CodeLen()
    raw_bytes := ctx.code.enc.Bytes()
    var out_bytes := a.Slice[u8](raw_bytes.Len()) else { fail helios_ir.LimitError() }
    (mut out_bytes[..]).CopyFrom(raw_bytes)

    raw_relocs := ctx.code.enc.Relocs()
    var out_relocs := a.Slice[masm_x64.Reloc](raw_relocs.Len()) else { fail helios_ir.LimitError() }
    (mut out_relocs[..]).CopyFrom(raw_relocs)

    empty_slots: [0]helios_ir.MachMapSlot = []
    var smap := try SmapBuild.New(a)
    var validate_off := 0
    if opts.default_entry && opts.dep_entry {
        validate_off = ctx.code.enc.LabelOffset(validate_ret) else { fail layout.CompileError.Internal() }
        try smap.Add(a, Trunc[u32](validate_off), empty_slots[..])
    }
    if opts.default_entry {
        for pc in cold_returns {
            try smap.Add(a, Trunc[u32](pc), empty_slots[..])
        }
    }
    for s in ctx.smap_sites.Items() {
        pc := ctx.code.enc.LabelOffset(s.label) else { fail layout.CompileError.Internal() }
        slots := if ctx.al.HasStackMap(s.inst) { ctx.al.StackMap(s.inst) } else { empty_slots[..] }
        try smap.Add(a, Trunc[u32](pc), slots)
    }
    var exit_off := 0
    var resume_off := 0
    if any_exit {
        exit_off = ctx.code.enc.LabelOffset(exit_ret) else { fail layout.CompileError.Internal() }
        try smap.Add(a, Trunc[u32](exit_off), empty_slots[..])
        if has_resume_ret {
            resume_off = ctx.code.enc.LabelOffset(resume_ret) else { fail layout.CompileError.Internal() }
            try smap.Add(a, Trunc[u32](resume_off), empty_slots[..])
        }
    }
    smap_words := try smap.Finish(a)

    raw_exits := ctx.exits.Bytes()
    var out_exits := a.Slice[u8](raw_exits.Len()) else { fail helios_ir.LimitError() }
    (mut out_exits[..]).CopyFrom(raw_exits)

    return PipeEncoded(
        bytes: out_bytes[..],
        code_len: code_len,
        relocs: out_relocs[..],
        exit_bytes: out_exits[..],
        exit_count: ctx.exits.Count(),
        smap_words: smap_words,
        frame_unwind: ctx.frame.Win64Unwind(),
        cold_unwind: cold_unwind,
        cold_returns: cold_returns,
        validate_return: validate_off,
        exit_return: exit_off,
        resume_return: resume_off,
        exit_save_offset: ctx.save_off,
    )
}

// ---- Public Pipeline Entry Points ----
