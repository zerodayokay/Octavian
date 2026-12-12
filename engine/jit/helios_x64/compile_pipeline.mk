// End-to-end Helios x86-64 compilation pipeline (design/12-jit.md 3, 5, 6, 8.3; `O12B`):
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
import oct_platform.vm
import verify_rel

/// Bit 31 set in the exit shim's descriptor argument when a `Shape` guard's A-22 exit-stub check already found
/// the failing shape is agent-local to a different agent and must record nothing in the site's ledger (12 5.9).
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

/// Fast inline direct-call hint for a monomorphic pure-scalar WebAssembly Exported Function call site (`W1L`).
export struct PipeWasmCallFast {
    export ins_pc: u32
    export next_pc: u32
    export target_inst_id: u32
    export target_func_idx: u32
    export wasm_fn_index: u32
    export wasm_shape_id: u32
    export inst_shape_id: u32
    export inst_addr: u64
    export func_slot_addr: u64
    export dropped_addr: u64
    export native_calls_addr: u64
    export fast_calls_addr: u64
    export off_stack_limit: i32
    export off_trap_code: i32
    export param_count: u8
    export param_types: [4]u8
    export ret_type: u8
}

const PipeNoWasmCalls: [0]PipeWasmCallFast = []

/// Extended compilation options adding Spectre bounds-check index masking (`07 12.2`, `L8-06`)
/// and per-cluster data-cage offset masking (`02 C9`, `[B-1]`).
export struct CompilePipelineSpectreOptions {
    export base: CompilePipelineOptions
    export spectre_index_mask: bool
    export data_cage_mask: u64
}

/// Default Spectre & data-cage compilation options (`spectre_index_mask: false`, `data_cage_mask: vm.CompactDataMask`).
export CompilePipelineSpectreOptions.Default(mode: helios.PipelineMode, abi: helios_ir.Abi, code_index: u32): CompilePipelineSpectreOptions {
    return CompilePipelineSpectreOptions(
        base: CompilePipelineOptions.Default(mode, abi, code_index),
        spectre_index_mask: false,
        data_cage_mask: vm.CompactDataMask,
    )
}

/// Returns the effective non-zero data-cage mask (`vm.CompactDataMask` when unset; `[B-1]`).
export CompilePipelineSpectreOptions.EffectiveDataCageMask(&self): u64 {
    return if self.data_cage_mask != 0 { self.data_cage_mask } else { vm.CompactDataMask }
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

// FrameState-only `BoxInt32`/`BoxIndex` sunk out of its hot block into per-exit cold rematerialization stubs (`W4A`).
struct PipeLazyBox {
    box_inst: u32
    a_vreg: helios_ir.Vreg
    d_vreg: helios_ir.Vreg
    d_loc: helios_ir.Location
    tag_hi: u64
}

struct PipeLazyExitItem {
    a_loc: helios_ir.Location
    d_loc: helios_ir.Location
    tag_hi: u64
}

struct PipeLazyExitStub {
    label: masm_x64.Label
    target: masm_x64.Label
    is_shape: bool
    items_at: int
    items_len: int
}

// Cold overflow-restore stub for `PipeTryEmitCheckedInPlace` (`W4A`): restores original 32-bit `d_gpr` via exact
// two's-complement inverse (`sub`/`add`) before jumping to `target`, eliminating `r11` clobber on the hot path.
struct PipeCheckedFixup {
    label: masm_x64.Label
    target: masm_x64.Label
    d_gpr: masm_x64.Gpr
    inv_op: masm_x64.AluOp
    is_imm: bool
    is_neg: bool
    imm: i32
    b_loc: helios_ir.Location
}

// Mutable emission context shared across `compile_pipeline.mk` and `compile_macros*.mk`.
view struct PipeEmitCtx {
    g: &helios_ir.Graph
    f: &helios_ir.MachFunc
    al: &helios_ir.MachAlloc
    opts: CompilePipelineOptions
    const_realm_id: u32
    mega_table_guarded: bool
    bytecode_sites: []BytecodeSite
    wasm_calls: []PipeWasmCallFast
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
    prop_slows: List[PipePropSlow]
    str_slows: List[PipeStringConcatSlow]
    wasm_slows: List[PipeWasmDirectSlow]
    polls: List[PipePollStub]
    tramps: List[PipeTrampoline]
    lazy_boxes: []PipeLazyBox
    inst_lazy_box: []int
    lazy_exit_stubs: List[PipeLazyExitStub]
    lazy_exit_items: List[PipeLazyExitItem]
    checked_fixups: List[PipeCheckedFixup]
    // 1-slot block-local `r11` `ElemBase` cache (`r14 + elems*8 + (ElemsStart << scale) + ElemsHeaderBytes`).
    // Strictly invalidated at every block entry, safepoint, call, barrier, write, move clobber, or non-whitelisted op.
    // When `elem_base_gpr == Gpr.R11`, the cached store pointer lives in stack slot `elem_base_slot` (zero desync
    // with `PipeTryElemBaseMem`, which rejects `s_gpr == R11` and overwrites `elem_base_gpr` with a non-`R11` GPR).
    elem_base_valid: bool
    elem_base_gpr: masm_x64.Gpr
    elem_base_slot: i32
    elem_base_scale: u8
}

// Emits selected machine code, macros, exit snippets, poll/barrier/alloc/call slow paths, and stack-map table.
CompileEmitIsel(a: &Arena, g: &helios_ir.Graph, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, opts: CompilePipelineOptions): layout.CompileError!PipeEncoded from a {
    return try CompileEmitIselWithRealm(a, g, f, al, opts, &NoBytecodeSites, 0)
}

CompileEmitIselWithRealm(a: &Arena, g: &helios_ir.Graph, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, opts: CompilePipelineOptions, bytecode_sites: []BytecodeSite, const_realm_id: u32): layout.CompileError!PipeEncoded from a {
    return try CompileEmitIselWithWasm(a, g, f, al, opts, bytecode_sites, const_realm_id, &PipeNoWasmCalls)
}

CompileEmitIselWithWasm(a: &Arena, g: &helios_ir.Graph, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, opts: CompilePipelineOptions, bytecode_sites: []BytecodeSite, const_realm_id: u32, wasm_calls: []PipeWasmCallFast): layout.CompileError!PipeEncoded from a {
    try verify_rel.VerifyAlloc(f, al, a)
    try verify_rel.VerifyJ27(f, al)
    exits := try helios.ExitEncode(g, f, al, a)
    scan := try PipeScanFunc(g, f, opts.features)
    lazy := try PipeAnalyzeLazyBoxes(a, f, al, &exits)
    // Soundness (`W4A`): embed `const_realm_id` into `LoadPropMega` / `MegaGet` ONLY when the prologue guards
    // `[[r15 + CxRealm] + RealmIndex] == const_realm_id` + `CxMegaPropTable != 0` (`default_entry && dep_entry`),
    // or in direct non-default-entry graph compiles (`!default_entry`) where callers explicitly supply a test realm id.
    eff_realm_id := if const_realm_id != 0 && (!opts.default_entry || opts.dep_entry) { const_realm_id } else { u32(0) }
    mega_table_guarded := eff_realm_id != 0 && opts.default_entry && opts.dep_entry && scan.uses_const_realm

    has_exit_save := exits.Count() > 0 && opts.default_entry
    save_off := if has_exit_save { layout.HeliosClosure - int(al.FrameSlots()) * layout.FrameWordBytes - helios.ExitSaveAreaBytes } else { 0 }
    js_call_off := layout.HeliosClosure - int(al.FrameSlots()) * layout.FrameWordBytes - (if has_exit_save { helios.ExitSaveAreaBytes } else { 0 }) - scan.js_call_words * layout.FrameWordBytes

    var code := masm.HeliosFrameCode(a, opts.features)
    var frame := if opts.osr_entry { masm.Frame.NewHeliosOsr() } else { masm.Frame.New(layout.FrameKindHelios) }
    frame.SetAbi(PipeShimAbi(opts.abi))
    frame_size := PipeFrameSize(al, has_exit_save, scan.js_call_words, scan.needs_aux || lazy.needs_aux, scan.uses_ymm)
    dep_slow := code.enc.NewLabel()
    dep_homes := code.enc.NewLabel()
    dep_detour := code.enc.NewLabel()
    var validate_ret := code.enc.NewLabel()
    if opts.default_entry {
        frame.PrologueHeliosDefault(mut code, opts.code_index, frame_size)
        if opts.dep_entry {
            if mega_table_guarded {
                // Prologue cross-realm & mega-table guard (`W4A`): guarantees `[[r15 + CxRealm] + RealmIndex] == eff_realm_id`
                // and `Cx.mega_prop_table != 0` across the entire activation, eliminating per-iteration realm chases in `LoadPropMega`.
                code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxRealm)))
                code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Mem.Plus(masm_x64.Gpr.Rax, Trunc[i32](layout.RealmIndex)), Trunc[i32](eff_realm_id))
                code.enc.JccRelax(masm_x64.Cond.Ne, dep_detour)
                code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxMegaPropTable)), 0)
                code.enc.JccRelax(masm_x64.Cond.E, dep_detour)
            }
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
        const_realm_id: eff_realm_id,
        mega_table_guarded: mega_table_guarded,
        bytecode_sites: bytecode_sites,
        wasm_calls: wasm_calls,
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
        prop_slows: List[PipePropSlow].New(a),
        str_slows: List[PipeStringConcatSlow].New(a),
        wasm_slows: List[PipeWasmDirectSlow].New(a),
        polls: List[PipePollStub].New(a),
        tramps: List[PipeTrampoline].New(a),
        lazy_boxes: lazy.boxes,
        inst_lazy_box: lazy.inst_map,
        lazy_exit_stubs: List[PipeLazyExitStub].New(a),
        lazy_exit_items: List[PipeLazyExitItem].New(a),
        checked_fixups: List[PipeCheckedFixup].New(a),
        elem_base_valid: false,
        elem_base_gpr: masm_x64.Gpr.Rax,
        elem_base_slot: 0,
        elem_base_scale: 0,
    )

    var carry_base := false
    for bi in 0..nb {
        b := Trunc[u32](bi)
        ctx.code.enc.Bind(block_labels[bi])
        ctx.elem_base_valid = carry_base
        carry_base = false
        blk := f.BlockAt(b)
        var rbx_live := bi == 0 && opts.default_entry
        var k := 0
        for k < int(blk.ninsts) {
            ii := blk.insts_at + Trunc[u32](k)
            if rbx_live && PipeMovesWriteRbx(al, helios_ir.PointBefore(ii)) {
                rbx_live = false
            }
            if ctx.elem_base_valid && PipeMovesInvalidateElemBase(al, helios_ir.PointBefore(ii), ctx.elem_base_gpr, ctx.elem_base_slot) {
                ctx.elem_base_valid = false
            }
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointBefore(ii))
            // Sunk FrameState-only `BoxInt32`/`BoxIndex` (`W4A`): zero hot-path instructions, rematerialized only in cold exit trampolines.
            if ctx.inst_lazy_box[int(ii)] >= 0 {
                if rbx_live && PipeMovesWriteRbx(al, helios_ir.PointAfter(ii)) {
                    rbx_live = false
                }
                if ctx.elem_base_valid && PipeMovesInvalidateElemBase(al, helios_ir.PointAfter(ii), ctx.elem_base_gpr, ctx.elem_base_slot) {
                    ctx.elem_base_valid = false
                }
                try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
                k += 1
                continue
            }
            // 3-op `IndexClamp` peephole (`xor d32, d32; cmp a, b; cmovb d, a`): eliminates `r11` clobber and `mov d, a`.
            if try PipeTryEmitIndexClamp3Op(mut ctx, blk, k, ii) {
                end_ii := ii + 2
                if rbx_live && (PipeInstClobbersRbx(f, al, end_ii) || PipeMovesWriteRbx(al, helios_ir.PointAfter(end_ii))) {
                    rbx_live = false
                }
                if ctx.elem_base_valid && PipeMovesInvalidateElemBase(al, helios_ir.PointAfter(end_ii), ctx.elem_base_gpr, ctx.elem_base_slot) {
                    ctx.elem_base_valid = false
                }
                try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(end_ii))
                k += 3
                continue
            }
            if k + 1 < int(blk.ninsts) && PipeCanPairProps(&ctx, ii) {
                try PipeEmitLoadPropPoly(mut ctx, ii, true)
                next := ii + 1
                if rbx_live && (PipeInstClobbersRbx(f, al, ii) || PipeInstClobbersRbx(f, al, next) ||
                    PipeMovesWriteRbx(al, helios_ir.PointAfter(ii)) || PipeMovesWriteRbx(al, helios_ir.PointBefore(next)) ||
                    PipeMovesWriteRbx(al, helios_ir.PointAfter(next))) {
                    rbx_live = false
                }
                if ctx.elem_base_valid && (ctx.elem_base_gpr == PipeMasmGpr(al.OperandLoc(f, next, 1).Gpr()) ||
                    PipeMovesInvalidateElemBase(al, helios_ir.PointAfter(ii), ctx.elem_base_gpr, ctx.elem_base_slot) ||
                    PipeMovesInvalidateElemBase(al, helios_ir.PointBefore(next), ctx.elem_base_gpr, ctx.elem_base_slot) ||
                    PipeMovesInvalidateElemBase(al, helios_ir.PointAfter(next), ctx.elem_base_gpr, ctx.elem_base_slot)) {
                    ctx.elem_base_valid = false
                }
                try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(next))
                k += 2
                continue
            }
            // 4-op `LoadElement(CellAny)` peephole (`W3A`): fuses `IselElemIndex` + `LoadCage64` onto the block-local
            // `r11` `ElemBase` cache (`scale = 3`) without altering `IselRun`'s `MachFunc` shape for `MmaskCheck`.
            if try PipeTryEmitCellAnyLoadElemBase(mut ctx, blk, k, ii) {
                end_ii := ii + 3
                if rbx_live && (PipeInstClobbersRbx(f, al, end_ii) || PipeMovesWriteRbx(al, helios_ir.PointAfter(end_ii))) {
                    rbx_live = false
                }
                if ctx.elem_base_valid && PipeMovesInvalidateElemBase(al, helios_ir.PointAfter(end_ii), ctx.elem_base_gpr, ctx.elem_base_slot) {
                    ctx.elem_base_valid = false
                }
                try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(end_ii))
                k += 4
                continue
            }
            // 3-op `CheckedTarget` in-place peephole (`W4A`): turns `mov r11d, d; add/sub r11d, b/imm; jo exit; mov d, r11d`
            // into in-place `add/sub d32, b/imm; jo fixup_stub` with exact cold two's-complement restore, eliminating
            // 2 hot moves AND preserving the block-local `r11` `ElemBase` cache into `StoreElement`!
            if try PipeTryEmitCheckedInPlace(mut ctx, blk, k, ii) {
                end_ii := ii + 2
                if rbx_live && (PipeInstClobbersRbx(f, al, end_ii) || PipeMovesWriteRbx(al, helios_ir.PointAfter(end_ii))) {
                    rbx_live = false
                }
                if ctx.elem_base_valid && PipeMovesInvalidateElemBase(al, helios_ir.PointAfter(end_ii), ctx.elem_base_gpr, ctx.elem_base_slot) {
                    ctx.elem_base_valid = false
                }
                try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(end_ii))
                k += 3
                continue
            }
            // Branch directly on the operands when the predicate dies here.
            if try PipeTryEmitGuard3Op(mut ctx, blk, k, ii) {
                end_ii := ii + 2
                if rbx_live && (PipeInstClobbersRbx(f, al, ii) || PipeInstClobbersRbx(f, al, end_ii) || PipeMovesWriteRbx(al, helios_ir.PointAfter(end_ii))) {
                    rbx_live = false
                }
                if ctx.elem_base_valid && PipeMovesInvalidateElemBase(al, helios_ir.PointAfter(end_ii), ctx.elem_base_gpr, ctx.elem_base_slot) {
                    ctx.elem_base_valid = false
                }
                try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(end_ii))
                k += 3
                continue
            }
            // Direct GPR `BoxInt32`/`BoxIndex` peephole (`W3A`): writes `d_gpr` directly without touching `r11`
            // so `ElemBase` survives `BoxIndex` inside `KindPackedRef32` / `LoadPropPoly` loops.
            if PipeTryEmitBoxGprDirect(mut ctx, ii) {
                if rbx_live && (PipeInstClobbersRbx(f, al, ii) || PipeMovesWriteRbx(al, helios_ir.PointAfter(ii))) {
                    rbx_live = false
                }
                if ctx.elem_base_valid && PipeMovesInvalidateElemBase(al, helios_ir.PointAfter(ii), ctx.elem_base_gpr, ctx.elem_base_slot) {
                    ctx.elem_base_valid = false
                }
                try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
                k += 1
                continue
            }
            // Slot-backed `LoadElement` `ElemBase` peephole (`W3A`): caches `r11` `ElemBase` even when the array's
            // `elems` store pointer was spilled to a stack slot (`[rbp - disp]`), eliminating 2 store-forwarding stalls
            // per load and reusing `[r11 + idx*scale]` across all unrolled copies.
            if try PipeTryEmitSlotElemLoadElemBase(mut ctx, ii) {
                if rbx_live && (PipeInstClobbersRbx(f, al, ii) || PipeMovesWriteRbx(al, helios_ir.PointAfter(ii))) {
                    rbx_live = false
                }
                if ctx.elem_base_valid && PipeMovesInvalidateElemBase(al, helios_ir.PointAfter(ii), ctx.elem_base_gpr, ctx.elem_base_slot) {
                    ctx.elem_base_valid = false
                }
                try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
                k += 1
                continue
            }
            ins := f.InstAt(ii)
            info := MopInfoOfTag(ins.op) else { fail layout.CompileError.Internal() }
            if !(info.terminator || info.call || info.macro) {
                var is_param_load := false
                if opts.default_entry && ins.op == u16(MopX64.Nop) &&
                    ins.node != helios_ir.NoNode && int(ins.node) < g.NodeCount() {
                    nop_op := g.Op(ins.node)
                    if nop_op == helios_ir.Op.Param {
                        is_param_load = true
                        try PipeEmitParamLoad(mut ctx.code.enc, f, al, ii, g.NodeAt(ins.node).imm, rbx_live)
                    } else if nop_op == helios_ir.Op.OsrValue {
                        is_param_load = true
                        try PipeEmitOsrValueLoad(mut ctx.code.enc, f, al, ii, g.NodeAt(ins.node).imm, rbx_live)
                    } else {
                        try IselEncode(mut ctx.code.enc, f, ii)
                    }
                } else {
                    try IselEncode(mut ctx.code.enc, f, ii)
                }
                if ctx.elem_base_valid && (is_param_load || !PipeInstPreservesElemBase(f, ii, info.op, ctx.elem_base_gpr, ctx.elem_base_slot)) {
                    ctx.elem_base_valid = false
                }
                if rbx_live && (PipeInstClobbersRbx(f, al, ii) || PipeMovesWriteRbx(al, helios_ir.PointAfter(ii))) {
                    rbx_live = false
                }
                if ctx.elem_base_valid && PipeMovesInvalidateElemBase(al, helios_ir.PointAfter(ii), ctx.elem_base_gpr, ctx.elem_base_slot) {
                    ctx.elem_base_valid = false
                }
                try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
                k += 1
                continue
            }
            // Inlining can leave a block boundary between successive reads.
            // A sole fallthrough with no register moves emits no instructions.
            // Reuse R11 only along this edge, never across a join or backedge.
            if ctx.elem_base_valid && info.op == MopX64.Jmp && k + 1 == int(blk.ninsts) &&
                blk.nsuccs == 1 && bi + 1 < nb && al.EdgeMoves(blk.succs_at).Len() == 0 {
                to := f.EdgeAt(blk.succs_at).to
                carry_base = int(to) == bi + 1 && f.BlockAt(to).npreds == 1
            }
            if info.op != MopX64.MemMacro && info.op != MopX64.ExitIf && info.op != MopX64.Exit && info.op != MopX64.LoadPropPoly && info.op != MopX64.LoadPropMega {
                ctx.elem_base_valid = false
            }
            try PipeEmitMacroOrTerm(mut ctx, bi, nb, blk, ii, info.op, block_labels[..])
            if ctx.elem_base_valid && PipeMovesInvalidateElemBase(al, helios_ir.PointAfter(ii), ctx.elem_base_gpr, ctx.elem_base_slot) {
                ctx.elem_base_valid = false
            }
            if rbx_live && (PipeInstClobbersRbx(f, al, ii) || PipeMovesWriteRbx(al, helios_ir.PointAfter(ii))) {
                rbx_live = false
            }
            k += 1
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
    for pi_s in 0..ctx.prop_slows.Len() {
        p_s := ctx.prop_slows[pi_s]
        PipeEmitPropSlow(mut ctx, &p_s)
    }
    for si_s in 0..ctx.str_slows.Len() {
        s_s := ctx.str_slows[si_s]
        try PipeEmitStringConcatSlow(mut ctx, &s_s)
    }
    for wi_s in 0..ctx.wasm_slows.Len() {
        w_s := ctx.wasm_slows[wi_s]
        try PipeEmitWasmDirectSlow(mut ctx, &w_s)
    }
    for js in ctx.js_slows.Items() {
        push_ret := ctx.frame.EmitJsPushSlowRet(mut ctx.code, &js.slow)
        ctx.smap_sites.Push(PipeSmapSite(label: push_ret, inst: js.inst)) else { fail helios_ir.LimitError() }
    }
    for ci_s in 0..ctx.checked_fixups.Len() {
        c_s := ctx.checked_fixups[ci_s]
        PipeEmitCheckedFixup(mut ctx, &c_s)
    }
    for li_s in 0..ctx.lazy_exit_stubs.Len() {
        l_s := ctx.lazy_exit_stubs[li_s]
        PipeEmitLazyExitStub(mut ctx, &l_s)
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
        validate_ret = try PipeEmitShimCall(opts.abi, &ctx.frame, mut ctx.code, masm.ShimId.Validate, none)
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

// True when any parallel move at `p` writes `elems_gpr` (or `elem_slot` when `elems_gpr == R11`) or may touch scratch `r11`.
PipeMovesInvalidateElemBase(al: &helios_ir.MachAlloc, p: helios_ir.MachPoint, elems_gpr: masm_x64.Gpr, elem_slot: i32): bool {
    is_slot := elems_gpr == masm_x64.Gpr.R11
    for m in al.MovesAt(p) {
        if m.dst.kind == helios_ir.LocKind.Gpr {
            dg := PipeMasmGpr(m.dst.Gpr())
            if dg == masm_x64.Gpr.R11 || (!is_slot && dg == elems_gpr) {
                return true
            }
        }
        if is_slot && m.dst.kind == helios_ir.LocKind.Slot && m.dst.at == elem_slot {
            return true
        }
        if m.src.kind == helios_ir.LocKind.Gpr && m.src.Gpr() == helios_ir.Gpr.R11 {
            return true
        }
        if m.dst.kind == helios_ir.LocKind.Slot && m.src.kind != helios_ir.LocKind.Gpr && m.src.kind != helios_ir.LocKind.Xmm {
            return true
        }
        if m.dst.kind == helios_ir.LocKind.Xmm && m.src.kind == helios_ir.LocKind.Const {
            return true
        }
    }
    return false
}

// Conservative whitelist of straight-line `IselEncode` ops proven not to clobber `r11`, not to write `elems_gpr`
// (or `elem_slot` when `elems_gpr == R11`), and not to mutate memory (preserving J26 / B-9 soundness for `ElemBase`).
PipeInstPreservesElemBase(f: &helios_ir.MachFunc, ii: u32, op: MopX64, elems_gpr: masm_x64.Gpr, elem_slot: i32): bool {
    ins := f.InstAt(ii)
    if !ins.clobbers.IsEmpty() {
        return false
    }
    is_slot := elems_gpr == masm_x64.Gpr.R11
    ops := f.Operands(ii)
    for o in ops {
        if o.loc.kind == helios_ir.LocKind.Gpr {
            g := PipeMasmGpr(o.loc.Gpr())
            if g == masm_x64.Gpr.R11 {
                return false
            }
            if !is_slot && o.kind != helios_ir.OperandKind.Use && g == elems_gpr {
                return false
            }
        } else if is_slot && o.loc.kind == helios_ir.LocKind.Slot && o.kind != helios_ir.OperandKind.Use && o.loc.at == elem_slot {
            return false
        }
    }
    return match op {
        .Nop | .Mov32 | .Mov64 | .Mov32I | .Mov64I | .Movsxd | .Movzx8 | .Movzx16 | .Movsx8 | .Movsx16 |
            .Add32 | .Add64 | .Add32I | .Add64I | .Sub32I | .Sub64I |
            .And32 | .And64 | .And32I | .And64I | .Or32 | .Or64 | .Or32I | .Or64I |
            .Xor32 | .Xor64 | .Xor32I | .Xor64I | .Imul32 | .Imul64 | .Imul32I | .Imul64I |
            .Neg32 | .Neg64 | .Not32 | .Not64 | .Lea32 | .Lea64 | .DecodeCage |
            .Shl32I | .Shl64I | .Shr32I | .Shr64I | .Sar32I | .Sar64I | .Rol32I | .Rol64I | .Ror32I | .Ror64I |
            .Cmp32 | .Cmp64 | .Cmp32I | .Cmp64I | .Test32 | .Test64 | .Test32I | .Test64I |
            .Cmov32 | .Cmov64 | .Setcc |
            .LoadCage32 | .LoadCage64 | .Load32 | .Load64 | .Load8Zx | .Load16Zx | .Load32Sx | .LoadCx32 | .LoadCx64 |
            .Movsd | .Addsd | .Subsd | .Mulsd | .Divsd | .Sqrtsd | .Ucomisd | .Cvtsi2sd32 | .Cvtsi2sd64 | .Cvttsd2si32 {
            true
        }
        .Sub32 | .Sub64 {
            ops.Len() == 3 && !ops[2].loc.Same(ops[0].loc)
        }
        _ { false }
    }
}

// Peephole for `IselIndexClamp`'s 3-instruction sequence (`Mov32I r11, 0; Cmp a, b/imm; CmovAe d, a, r11`) when
// `d` is a GPR distinct from `a` and `b`: emits 3-op `xor d32, d32; cmp a, b/imm; cmovb d, a` with ZERO `r11`
// clobber, keeping the block-local `r11` `ElemBase` cache alive across unrolled element accesses.
PipeTryEmitIndexClamp3Op(ctx: mut PipeEmitCtx, blk: &helios_ir.MachBlock, k: int, ii: u32): layout.CompileError!bool {
    if k + 2 >= int(blk.ninsts) {
        return false
    }
    f := ctx.f
    al := ctx.al
    ins0 := f.InstAt(ii)
    if ins0.op != u16(MopX64.Mov32I) || ins0.imm != 0 || ins0.node == helios_ir.NoNode ||
        int(ins0.node) >= ctx.g.NodeCount() || ctx.g.Op(ins0.node) != helios_ir.Op.IndexClamp {
        return false
    }
    ins1 := f.InstAt(ii + 1)
    ins2 := f.InstAt(ii + 2)
    if ins1.node != ins0.node || ins2.node != ins0.node {
        return false
    }
    if al.MovesAt(helios_ir.PointAfter(ii)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii + 1)).Len() != 0 ||
        al.MovesAt(helios_ir.PointAfter(ii + 1)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii + 2)).Len() != 0 {
        return false
    }
    ops0 := f.Operands(ii)
    ops1 := f.Operands(ii + 1)
    ops2 := f.Operands(ii + 2)
    if ops0.Len() != 1 || ops0[0].loc.kind != helios_ir.LocKind.Gpr || ops0[0].loc.Gpr() != helios_ir.Gpr.R11 {
        return false
    }
    if ops2.Len() != 3 || ins2.imm != u64(u8(masm_x64.Cond.Ae)) {
        return false
    }
    var wide := false
    if ins2.op == u16(MopX64.Cmov64) {
        wide = true
    } else if ins2.op != u16(MopX64.Cmov32) {
        return false
    }
    d_loc := ops2[0].loc
    a_loc := ops2[1].loc
    z_loc := ops2[2].loc
    if d_loc.kind != helios_ir.LocKind.Gpr || a_loc.kind != helios_ir.LocKind.Gpr ||
        z_loc.kind != helios_ir.LocKind.Gpr || z_loc.Gpr() != helios_ir.Gpr.R11 ||
        d_loc.Gpr() == helios_ir.Gpr.R11 ||
        IselBadLocation(d_loc) || IselBadLocation(a_loc) {
        return false
    }
    var is_imm := false
    var b_loc := helios_ir.Location.None()
    if wide && ins1.op == u16(MopX64.Cmp64) && ops1.Len() == 2 {
        b_loc = ops1[1].loc
    } else if !wide && ins1.op == u16(MopX64.Cmp32) && ops1.Len() == 2 {
        b_loc = ops1[1].loc
    } else if wide && ins1.op == u16(MopX64.Cmp64I) && ops1.Len() == 1 {
        is_imm = true
    } else if !wide && ins1.op == u16(MopX64.Cmp32I) && ops1.Len() == 1 {
        is_imm = true
    } else {
        return false
    }
    if !ops1[0].loc.Same(a_loc) {
        return false
    }
    if !is_imm {
        if (b_loc.kind != helios_ir.LocKind.Gpr && b_loc.kind != helios_ir.LocKind.Slot) ||
            IselBadLocation(b_loc) {
            return false
        }
    }
    e := mut ctx.code.enc
    d_gpr := PipeMasmGpr(d_loc.Gpr())
    a_gpr := PipeMasmGpr(a_loc.Gpr())
    w := IselW(wide)
    disjoint := !d_loc.Same(a_loc) && (is_imm || !d_loc.Same(b_loc))
    if disjoint {
        // 3-op branch-free clamp with zero `r11` clobber and zero memory read: `xor d32, d32; cmp a, b; cmovb d, a`.
        e.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, d_gpr, d_gpr)
        if is_imm {
            e.AluRI(masm_x64.AluOp.Cmp, w, a_gpr, Trunc[i32](ins1.imm))
        } else if b_loc.kind == helios_ir.LocKind.Slot {
            e.AluRM(masm_x64.AluOp.Cmp, w, a_gpr, IselSlotMem(b_loc))
        } else {
            e.AluRR(masm_x64.AluOp.Cmp, w, a_gpr, PipeMasmGpr(b_loc.Gpr()))
        }
        e.CmovRR(masm_x64.Cond.B, w, d_gpr, a_gpr)
    } else {
        // In-place (`d == a` or `d == b`) branch-free clamp with zero `r11` clobber (`W4A`):
        // prefer a provably dead GPR zero (`xor z32, z32; cmp a, b; [mov d, a]; cmovae d, z` — 0-cycle zero, zero L1 load!)
        // falling back to `[rip + 0]` only when all registers are live.
        b_avoid := if !is_imm && b_loc.kind == helios_ir.LocKind.Gpr { PipeMasmGpr(b_loc.Gpr()) } else { masm_x64.Gpr.R11 }
        elem_avoid := if ctx.elem_base_valid { ctx.elem_base_gpr } else { masm_x64.Gpr.R11 }
        if z_gpr := PipeFindDeadGprSpan(f, al, ctx.lazy_boxes, ii, ii + 2, d_gpr, a_gpr, b_avoid, elem_avoid) {
            e.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, z_gpr, z_gpr)
            if is_imm {
                e.AluRI(masm_x64.AluOp.Cmp, w, a_gpr, Trunc[i32](ins1.imm))
            } else if b_loc.kind == helios_ir.LocKind.Slot {
                e.AluRM(masm_x64.AluOp.Cmp, w, a_gpr, IselSlotMem(b_loc))
            } else {
                e.AluRR(masm_x64.AluOp.Cmp, w, a_gpr, PipeMasmGpr(b_loc.Gpr()))
            }
            if !d_loc.Same(a_loc) {
                e.MovRR(w, d_gpr, a_gpr)
            }
            e.CmovRR(masm_x64.Cond.Ae, w, d_gpr, z_gpr)
        } else {
            if is_imm {
                e.AluRI(masm_x64.AluOp.Cmp, w, a_gpr, Trunc[i32](ins1.imm))
            } else if b_loc.kind == helios_ir.LocKind.Slot {
                e.AluRM(masm_x64.AluOp.Cmp, w, a_gpr, IselSlotMem(b_loc))
            } else {
                e.AluRR(masm_x64.AluOp.Cmp, w, a_gpr, PipeMasmGpr(b_loc.Gpr()))
            }
            if !d_loc.Same(a_loc) {
                e.MovRR(w, d_gpr, a_gpr)
            }
            zk := e.Const64(0)
            e.CmovRM(masm_x64.Cond.Ae, w, d_gpr, masm_x64.Mem.Rip(zk))
        }
    }
    if ctx.elem_base_valid && d_gpr == ctx.elem_base_gpr {
        ctx.elem_base_valid = false
    }
    return true
}

// Peephole for `IselLoadElement(CellAny)`'s 4-instruction sequence (`LoadCage32(ElemsStart) -> Add32/Add32I ->
// Add64(s) -> LoadCage64(ElemsHeaderBytes)`): fuses it onto the block-local `r11` `ElemBase` cache (`scale = 3`),
// yielding a single `mov d, [r11 + i*8]` / `mov d, [r11 + disp]` on cache hits while leaving `IselRun`'s
// `MachFunc` untouched for `MmaskCheck` (`W3A`).
PipeTryEmitCellAnyLoadElemBase(ctx: mut PipeEmitCtx, blk: &helios_ir.MachBlock, k: int, ii: u32): layout.CompileError!bool {
    if k + 3 >= int(blk.ninsts) {
        return false
    }
    f := ctx.f
    al := ctx.al
    ins0 := f.InstAt(ii)
    if ins0.op != u16(MopX64.LoadCage32) || ins0.imm != Cast[u64](layout.ElemsStart) ||
        ins0.node == helios_ir.NoNode || int(ins0.node) >= ctx.g.NodeCount() ||
        ctx.g.Op(ins0.node) != helios_ir.Op.LoadElement {
        return false
    }
    ins1 := f.InstAt(ii + 1)
    ins2 := f.InstAt(ii + 2)
    ins3 := f.InstAt(ii + 3)
    if ins1.node != ins0.node || ins2.node != ins0.node || ins3.node != ins0.node {
        return false
    }
    if al.MovesAt(helios_ir.PointAfter(ii)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii + 1)).Len() != 0 ||
        al.MovesAt(helios_ir.PointAfter(ii + 1)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii + 2)).Len() != 0 ||
        al.MovesAt(helios_ir.PointAfter(ii + 2)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii + 3)).Len() != 0 {
        return false
    }
    ops0 := f.Operands(ii)
    ops1 := f.Operands(ii + 1)
    ops2 := f.Operands(ii + 2)
    ops3 := f.Operands(ii + 3)
    if ops0.Len() != 2 || ops0[0].loc.kind != helios_ir.LocKind.Gpr || ops0[0].loc.Gpr() != helios_ir.Gpr.R11 {
        return false
    }
    s_loc := ops0[1].loc
    if s_loc.kind != helios_ir.LocKind.Gpr || s_loc.Gpr() == helios_ir.Gpr.R11 || IselBadLocation(s_loc) {
        return false
    }
    var is_imm := false
    var iv: u64 = 0
    var i_loc := helios_ir.Location.None()
    if ins1.op == u16(MopX64.Add32I) && ops1.Len() == 2 {
        if ops1[0].loc.kind != helios_ir.LocKind.Gpr || ops1[0].loc.Gpr() != helios_ir.Gpr.R11 ||
            ops1[1].loc.kind != helios_ir.LocKind.Gpr || ops1[1].loc.Gpr() != helios_ir.Gpr.R11 {
            return false
        }
        is_imm = true
        iv = u64(Trunc[u32](ins1.imm))
        if (iv << 3) > 0x7FFF_FFFF {
            return false
        }
    } else if ins1.op == u16(MopX64.Add32) && ops1.Len() == 3 {
        if ops1[0].loc.kind != helios_ir.LocKind.Gpr || ops1[0].loc.Gpr() != helios_ir.Gpr.R11 ||
            ops1[1].loc.kind != helios_ir.LocKind.Gpr || ops1[1].loc.Gpr() != helios_ir.Gpr.R11 {
            return false
        }
        i_loc = ops1[2].loc
        if i_loc.kind != helios_ir.LocKind.Gpr || i_loc.Gpr() == helios_ir.Gpr.R11 || IselBadLocation(i_loc) {
            return false
        }
    } else {
        return false
    }
    if ins2.op != u16(MopX64.Add64) || ops2.Len() != 3 ||
        ops2[0].loc.kind != helios_ir.LocKind.Gpr || ops2[0].loc.Gpr() != helios_ir.Gpr.R11 ||
        ops2[1].loc.kind != helios_ir.LocKind.Gpr || ops2[1].loc.Gpr() != helios_ir.Gpr.R11 ||
        !ops2[2].loc.Same(s_loc) {
        return false
    }
    if ins3.op != u16(MopX64.LoadCage64) || ins3.imm != Cast[u64](layout.ElemsHeaderBytes) || ops3.Len() != 2 ||
        ops3[1].loc.kind != helios_ir.LocKind.Gpr || ops3[1].loc.Gpr() != helios_ir.Gpr.R11 {
        return false
    }
    d_loc := ops3[0].loc
    if d_loc.kind != helios_ir.LocKind.Gpr || d_loc.Gpr() == helios_ir.Gpr.R11 || IselBadLocation(d_loc) {
        return false
    }
    s_gpr := PipeMasmGpr(s_loc.Gpr())
    d_gpr := PipeMasmGpr(d_loc.Gpr())
    r11 := masm_x64.Gpr.R11
    var mem := masm_x64.Mem.At(r11)
    if is_imm {
        if !(ctx.elem_base_valid && ctx.elem_base_gpr == s_gpr && ctx.elem_base_scale == 3) {
            e := mut ctx.code.enc
            r14 := masm_x64.Gpr.R14
            e.MovRM(masm_x64.Width.W32, r11, masm_x64.Mem.Indexed(r14, s_gpr, masm_x64.Scale.S8, Trunc[i32](layout.ElemsStart)))
            e.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, r11, 3)
            e.Lea(masm_x64.Width.W64, r11, masm_x64.Mem.Indexed(r11, s_gpr, masm_x64.Scale.S8, IselNoDisp))
            e.Lea(masm_x64.Width.W64, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S1, Trunc[i32](layout.ElemsHeaderBytes)))
            ctx.elem_base_valid = true
            ctx.elem_base_gpr = s_gpr
            ctx.elem_base_scale = 3
        }
        byte_off := Trunc[i32](iv << 3)
        mem = masm_x64.Mem.Plus(r11, byte_off)
    } else {
        cm := try PipeTryElemBaseMem(ctx, s_loc, i_loc, 3) else { return false }
        mem = cm
    }
    ctx.code.enc.MovRM(masm_x64.Width.W64, d_gpr, mem)
    if ctx.elem_base_valid && d_gpr == ctx.elem_base_gpr {
        ctx.elem_base_valid = false
    }
    return true
}

// Peephole for `IselSel.CheckedTarget` (`Add32I/Sub32I/Add32/Sub32/Neg32` into `r11` + `ExitIf(Cond.O)` +
// `Mov32(d, r11)` when `d` is a non-`r11` GPR matching the `Rep.Int32` LHS operand; `W4A`): emits the checked
// arithmetic directly in-place on `d_gpr` (`add/sub/neg d32, ...; jo fixup_lbl`) and restores exact original
// `d_gpr` in a cold out-of-line fixup stub (`sub/add d32, ...; jmp exit_lbl`). Eliminates 2 hot moves AND
// never clobbers `r11`, preserving the block-local `ElemBase` cache across `Int32AddChecked` into `StoreElement`.
PipeTryEmitCheckedInPlace(ctx: mut PipeEmitCtx, blk: &helios_ir.MachBlock, k: int, ii: u32): layout.CompileError!bool {
    if k + 2 >= int(blk.ninsts) {
        return false
    }
    f := ctx.f
    al := ctx.al
    ins0 := f.InstAt(ii)
    ins1 := f.InstAt(ii + 1)
    ins2 := f.InstAt(ii + 2)
    if ins0.node == helios_ir.NoNode || ins1.node != ins0.node || ins2.node != ins0.node {
        return false
    }
    if ins1.op != u16(MopX64.ExitIf) || ins1.imm != u64(u8(masm_x64.Cond.O)) || ins2.op != u16(MopX64.Mov32) {
        return false
    }
    if al.MovesAt(helios_ir.PointAfter(ii)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii + 1)).Len() != 0 ||
        al.MovesAt(helios_ir.PointAfter(ii + 1)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii + 2)).Len() != 0 {
        return false
    }
    ops0 := f.Operands(ii)
    ops2 := f.Operands(ii + 2)
    if ops2.Len() != 2 || ops2[0].kind != helios_ir.OperandKind.Def || ops2[1].kind != helios_ir.OperandKind.Use {
        return false
    }
    d_loc := ops2[0].loc
    tmp_loc := ops2[1].loc
    if d_loc.kind != helios_ir.LocKind.Gpr || d_loc.Gpr() == helios_ir.Gpr.R11 || IselBadLocation(d_loc) ||
        tmp_loc.kind != helios_ir.LocKind.Gpr || tmp_loc.Gpr() != helios_ir.Gpr.R11 {
        return false
    }
    if ops0.Len() < 2 || !ops0[0].loc.Same(tmp_loc) {
        return false
    }
    var alu_op := masm_x64.AluOp.Add
    var inv_op := masm_x64.AluOp.Sub
    var is_imm := false
    var is_neg := false
    var imm32: i32 = 0
    var b_loc := helios_ir.Location.None()
    var a_vreg := helios_ir.NoVreg
    if ins0.op == u16(MopX64.Add32I) && ops0.Len() == 2 && ops0[1].loc.Same(d_loc) {
        alu_op = masm_x64.AluOp.Add
        inv_op = masm_x64.AluOp.Sub
        is_imm = true
        imm32 = Trunc[i32](ins0.imm)
        a_vreg = ops0[1].vreg
    } else if ins0.op == u16(MopX64.Sub32I) && ops0.Len() == 2 && ops0[1].loc.Same(d_loc) {
        alu_op = masm_x64.AluOp.Sub
        inv_op = masm_x64.AluOp.Add
        is_imm = true
        imm32 = Trunc[i32](ins0.imm)
        a_vreg = ops0[1].vreg
    } else if ins0.op == u16(MopX64.Add32) && ops0.Len() == 3 {
        alu_op = masm_x64.AluOp.Add
        inv_op = masm_x64.AluOp.Sub
        if ops0[1].loc.Same(d_loc) {
            a_vreg = ops0[1].vreg
            b_loc = ops0[2].loc
        } else if ops0[2].loc.Same(d_loc) {
            a_vreg = ops0[2].vreg
            b_loc = ops0[1].loc
        } else {
            return false
        }
        if b_loc.Same(d_loc) || IselBadLocation(b_loc) ||
            (b_loc.kind != helios_ir.LocKind.Gpr && b_loc.kind != helios_ir.LocKind.Slot) ||
            (b_loc.kind == helios_ir.LocKind.Gpr && b_loc.Gpr() == helios_ir.Gpr.R11) {
            return false
        }
    } else if ins0.op == u16(MopX64.Sub32) && ops0.Len() == 3 && ops0[1].loc.Same(d_loc) {
        alu_op = masm_x64.AluOp.Sub
        inv_op = masm_x64.AluOp.Add
        a_vreg = ops0[1].vreg
        b_loc = ops0[2].loc
        if b_loc.Same(d_loc) || IselBadLocation(b_loc) ||
            (b_loc.kind != helios_ir.LocKind.Gpr && b_loc.kind != helios_ir.LocKind.Slot) ||
            (b_loc.kind == helios_ir.LocKind.Gpr && b_loc.Gpr() == helios_ir.Gpr.R11) {
            return false
        }
    } else if ins0.op == u16(MopX64.Neg32) && ops0.Len() == 2 && ops0[1].loc.Same(d_loc) {
        is_neg = true
        a_vreg = ops0[1].vreg
    } else {
        return false
    }
    if a_vreg == helios_ir.NoVreg || f.VregAt(a_vreg).rep != helios_ir.Rep.Int32 {
        return false
    }
    exit_target := try PipeExitLabelFor(ctx, ii + 1, false)
    d_gpr := PipeMasmGpr(d_loc.Gpr())
    w32 := masm_x64.Width.W32
    e := mut ctx.code.enc
    if is_neg {
        e.UnaryR(masm_x64.UnOp.Neg, w32, d_gpr)
        // `Neg32` overflows ONLY on `INT32_MIN` (`0x8000_0000`), whose negation is `0x8000_0000` itself!
        e.JccRelax(masm_x64.Cond.O, exit_target)
    } else {
        fixup_lbl := e.NewLabel()
        if is_imm {
            e.AluRI(alu_op, w32, d_gpr, imm32)
        } else if b_loc.kind == helios_ir.LocKind.Slot {
            e.AluRM(alu_op, w32, d_gpr, PipeSlotMem(b_loc.at))
        } else {
            e.AluRR(alu_op, w32, d_gpr, PipeMasmGpr(b_loc.Gpr()))
        }
        e.JccRelax(masm_x64.Cond.O, fixup_lbl)
        ctx.checked_fixups.Push(PipeCheckedFixup(
            label: fixup_lbl,
            target: exit_target,
            d_gpr: d_gpr,
            inv_op: inv_op,
            is_imm: is_imm,
            is_neg: false,
            imm: imm32,
            b_loc: b_loc,
        )) else { fail helios_ir.LimitError() }
    }
    if ctx.elem_base_valid && d_gpr == ctx.elem_base_gpr {
        ctx.elem_base_valid = false
    }
    return true
}

PipeEmitCheckedFixup(ctx: mut PipeEmitCtx, s: &PipeCheckedFixup) {
    e := mut ctx.code.enc
    w32 := masm_x64.Width.W32
    e.Bind(s.label)
    if !s.is_neg {
        if s.is_imm {
            e.AluRI(s.inv_op, w32, s.d_gpr, s.imm)
        } else if s.b_loc.kind == helios_ir.LocKind.Slot {
            e.AluRM(s.inv_op, w32, s.d_gpr, PipeSlotMem(s.b_loc.at))
        } else {
            e.AluRR(s.inv_op, w32, s.d_gpr, PipeMasmGpr(s.b_loc.Gpr()))
        }
    }
    e.JmpRelax(s.target)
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
            exit_lbl := try PipeExitLabelFor(ctx, ii, false)
            ctx.code.enc.JmpRelax(exit_lbl)
        }
        .ExitIf {
            if ins.imm > 15 {
                fail layout.CompileError.Verify()
            }
            exit_lbl := try PipeExitLabelFor(ctx, ii, false)
            ctx.code.enc.JccRelax(Cast[masm_x64.Cond](Trunc[u8](ins.imm)), exit_lbl)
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
        .LoadPropPoly {
            try PipeEmitLoadPropPoly(ctx, ii, false)
            try PipeEmitMovesAt(mut ctx.code.enc, f, al, helios_ir.PointAfter(ii))
        }
        .LoadPropMega {
            try PipeEmitLoadPropMega(ctx, ii)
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
            if !(try PipeTryEmitStringConcatCall(ctx, ii)) {
                try PipeEmitCallShim(ctx, ii)
            }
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
    miss_lbl := try PipeExitLabelFor(ctx, ii, true)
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
        // Exit(cx, save_area, r11 descriptor): r11 is never an argument register, so the order is free.
        ctx.code.enc.Lea(w64, PipeAbiArgReg(ctx.opts.abi, 1), masm_x64.Mem.Plus(rbp, Trunc[i32](ctx.save_off)))
        ctx.code.enc.MovRR(w32, PipeAbiArgReg(ctx.opts.abi, 2), masm_x64.Gpr.R11)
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
        try smap.Add(a, Trunc[u32](validate_off), &empty_slots)
    }
    if opts.default_entry {
        for pc in cold_returns {
            try smap.Add(a, Trunc[u32](pc), &empty_slots)
        }
    }
    for s in ctx.smap_sites.Items() {
        pc := ctx.code.enc.LabelOffset(s.label) else { fail layout.CompileError.Internal() }
        slots := if ctx.al.HasStackMap(s.inst) { ctx.al.StackMap(s.inst) } else { &empty_slots }
        try smap.Add(a, Trunc[u32](pc), slots)
    }
    var exit_off := 0
    var resume_off := 0
    if any_exit {
        exit_off = ctx.code.enc.LabelOffset(exit_ret) else { fail layout.CompileError.Internal() }
        try smap.Add(a, Trunc[u32](exit_off), &empty_slots)
        if has_resume_ret {
            resume_off = ctx.code.enc.LabelOffset(resume_ret) else { fail layout.CompileError.Internal() }
            try smap.Add(a, Trunc[u32](resume_off), &empty_slots)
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
