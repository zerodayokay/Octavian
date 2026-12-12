// Why: Provides the in-agent Glint Tier 1 baseline JIT compile interface and compile result contract.
// What: `GlintEmitter`, `GlintLookup`, `GlintCompileInput`, `GlintPcPair`, `GlintCode`, `GlintCompileOptions`, `GlintDriverOpcode`, `CompileGlint`, `CompileGlintFull`, `CompileGlintWithOptions`, `CompileGlintChecking`, `CompileGlintCheckingWithOptions`, `CompileGlintSingletons`, `CompileGlintSingletonsWithOptions`, and `DrvCompileGlint`.
// How: Decodes verified Lumen bytecode once in linear order into `masm.Glint`, lowers driver-owned control/call ops and generated semantic emitters, appends exception handler trampolines, prologue slow paths, and optional OSR loop entries, then finalizes into `GlintCode`.

import glint_gen
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_object.string
import oct_platform.cpu
import masm

/// One Spectrum-generated emitter. Operands have been decoded from verified Lumen before the call.
export type GlintEmitter = fn(mut masm.Glint, masm.Operands)

/// Find the emitter for an opcode, or return none when this compile cannot emit it.
export type GlintLookup = fn(ops.Op): ?GlintEmitter

/// The per-function inputs for an in-agent compile. The indices name entries in the requesting cluster.
export struct GlintCompileInput {
    /// Trusted function-table index used for this function's budget entry.
    export function_index: u32
    /// Provisional code-object index in the frame descriptor, relocated at install.
    export code_object_index: u32
    /// Code-record table id for the IC-table pointer, resolved by Abs64Record at install.
    export ic_table: u32
    /// The requesting cluster's feature set, sampled once for the cluster.
    export features: cpu.FeatureSet
    /// Number of extra native scratch slots, fixed for the whole function.
    export scratch_slots: u16
}

/// One bytecode boundary and its offset in the finalized machine code.
export struct GlintPcPair {
    export bytecode_pc: u32
    export code_pc: u32
}

/// An arena-backed compile result. The installer owns resolving external relocations and publishing code.
export view struct GlintCode {
    /// Finalized bytes, with internal labels resolved and the code object's constant pool appended.
    export bytes: []u8
    /// End of the native instructions, before the alignment padding and constant pool.
    export native_end: int
    /// Instruction ends recorded while emitting the fixed native entry prefix.
    export win64_prologue: masm.FrameUnwind
    /// Final cold-tail boundaries, requested for the restricted first install and live installs.
    export win64_cold: ?masm.FrameColdUnwind
    /// Optional OSR entry offset from `bytes[0]` when the function has >= 1 `Op.Loop`.
    export osr_entry_offset: ?int
    /// Optional Win64 unwind ends for the OSR entry stub when `osr_entry_offset` is present.
    export osr_unwind: ?masm.FrameUnwind
    /// External relocation sites and their symbolic arguments.
    export relocs: []masm.Reloc
    /// Pc pairs in increasing bytecode order, also for boundaries that share a machine-code pc.
    export pc_pairs: []GlintPcPair
    /// Bytes the shared prologue reserves below the descriptor, including outgoing shadow space.
    export frame_size: int
    /// Number of feedback IC sites in this compile.
    export ic_site_count: u32
    /// Glint keeps every scanned value in a Lumen cell, so its native stack maps are empty.
    export stack_maps: []u32
    /// The cluster feature set used for encoding.
    export features: cpu.FeatureSet
    /// Script constant words recorded in checking mode for install verification.
    export script_constants: []u64
    /// Whether Spectre bounds-check index masking was enabled during compilation.
    export spectre_index_mask: bool
    /// Recorded Spectre index-mask emission sites in machine-code order (for `--dump=code`).
    export spectre_mask_sites: []masm.SpectreMaskSite
}

/// Optional Glint compiler settings.
export struct GlintCompileOptions {
    /// Emit `pow2_ceil(cap) - 1` index masking after elements and typed-array bounds checks (default false).
    export spectre_index_mask: bool
    /// C ABI of the shim calls the code makes: the live tier passes its host's.
    export abi: masm.ShimAbi
    /// All native entries to this code save the full ABI register set.
    export full_entry: bool
}

/// Default Glint compiler options (`spectre_index_mask: false`, Win64 shims as the witnesses use).
export GlintCompileOptions.Default(): GlintCompileOptions {
    return GlintCompileOptions(spectre_index_mask: false, abi: masm.ShimAbi.Win64, full_entry: false)
}

/// Opcodes owned by the driver and its default JS call lowering.
/// The generated dispatch coverage check exempts exactly these operations.
export GlintDriverOpcode(op: ops.Op): bool {
    return match op {
        .Jmp | .Return | .Call | .CallUndefThis | .CallSpread | .New | .NewSpread | .SuperCall | .SuperCallSpread { true }
        _ { false }
    }
}

/// Compiles the already-verified record in the requesting agent.
/// `emitters` resolves generated semantic operations; `calls` resolves the driver's call forms.
/// A missing emitter is Unsupported. A size limit or exhausted compile arena is Limit.
export CompileGlint(
    a: &Arena, record: &lumen.CodeRecord, input: &GlintCompileInput, emitters: GlintLookup, calls: ?GlintLookup,
): layout.CompileError!GlintCode from a {
    return try DrvCompileGlint(a, record, input, emitters, calls, false, false, false, false, GlintCompileOptions.Default(), none)
}

IsGlintSyncKind(kind: lumen.FunctionKind): bool {
    return match kind {
        .Normal | .Arrow | .Method | .Getter | .Setter | .BaseCtor | .DerivedCtor | .FieldInit | .StaticBlock | .Script | .Eval { true }
        _ { false }
    }
}

/// Monomorphic Ray feedback narrows the call sites that need an own-key
/// probe. The machine code must still guard the actual callee and key.
export struct OwnCall {
    /// Call feedback slot in this code record.
    export slot: u32
    /// Verified native function index.
    export index: u32
    /// The object is the method receiver instead of argument zero.
    export method: bool
}

/// Constants from the cluster installing this code. None of the borrows
/// escape compilation. The generated code uses only relocatable indices.
export plain view struct GlintLiveConstants {
    /// Validates pinned public atom literals.
    export cells: string.Cells
    /// Canonical property atom for length.
    export length_atom: u32
    /// Verified native function index, or zero when unavailable.
    export char_code_at: u32
    /// Observed calls to registered own-key methods.
    export own_calls: []OwnCall
}

/// Compiles the already-verified record with full Tier 1 baseline coverage, inline constants, exception handlers,
/// Win64 cold unwind, and OSR loop-entry support.
export CompileGlintFull(
    a: &Arena, record: &lumen.CodeRecord, input: &GlintCompileInput, options: GlintCompileOptions, live: ?GlintLiveConstants,
): layout.CompileError!GlintCode from a {
    if !IsGlintSyncKind(record.kind) || record.suspends.Len() != 0 {
        fail DrvUnsupported()
    }
    var full_in := *input
    if full_in.scratch_slots < 2 {
        full_in.scratch_slots = 2
    }
    return try DrvCompileGlint(
        a, record, &full_in, glint_gen.LookupGlintEmitter, some(DefaultGlintCallLookup),
        false, true, true, true, options, live,
    )
}

/// Compiles the already-verified record with explicit `GlintCompileOptions` (e.g. Spectre index masking).
export CompileGlintWithOptions(
    a: &Arena, record: &lumen.CodeRecord, input: &GlintCompileInput, emitters: GlintLookup, calls: ?GlintLookup,
    options: GlintCompileOptions,
): layout.CompileError!GlintCode from a {
    return try DrvCompileGlint(a, record, input, emitters, calls, false, false, false, false, options, none)
}

/// Compiles in checking mode, retaining plain four- and eight-byte script immediates for install checks.
export CompileGlintChecking(
    a: &Arena, record: &lumen.CodeRecord, input: &GlintCompileInput, emitters: GlintLookup, calls: ?GlintLookup,
): layout.CompileError!GlintCode from a {
    return try DrvCompileGlint(a, record, input, emitters, calls, true, false, false, false, GlintCompileOptions.Default(), none)
}

/// Compiles in checking mode with explicit `GlintCompileOptions`.
export CompileGlintCheckingWithOptions(
    a: &Arena, record: &lumen.CodeRecord, input: &GlintCompileInput, emitters: GlintLookup, calls: ?GlintLookup,
    options: GlintCompileOptions,
): layout.CompileError!GlintCode from a {
    return try DrvCompileGlint(a, record, input, emitters, calls, true, false, false, false, options, none)
}

/// Compiles the first-install artifact using the generated singleton emitters and no dynamic call lowering.
export CompileGlintSingletons(a: &Arena, record: &lumen.CodeRecord, input: &GlintCompileInput): layout.CompileError!GlintCode from a {
    return try DrvCompileGlint(a, record, input, glint_gen.LookupGlintEmitter, none, true, true, false, false, GlintCompileOptions.Default(), none)
}

/// Compiles the first-install artifact with explicit `GlintCompileOptions`.
export CompileGlintSingletonsWithOptions(
    a: &Arena, record: &lumen.CodeRecord, input: &GlintCompileInput, options: GlintCompileOptions,
): layout.CompileError!GlintCode from a {
    return try DrvCompileGlint(a, record, input, glint_gen.LookupGlintEmitter, none, true, true, false, false, options, none)
}

DrvCompileGlint(
    a: &Arena, record: &lumen.CodeRecord, input: &GlintCompileInput, emitters: GlintLookup, calls: ?GlintLookup,
    record_constants: bool, record_cold: bool, emit_osr: bool, inline_consts: bool, options: GlintCompileOptions, live: ?GlintLiveConstants,
): layout.CompileError!GlintCode from a {
    bc := record.code.Items()
    if bc.Len() > DrvBytecodeLimit {
        fail DrvLimit()
    }
    if bc.Len() == 0 || input.function_index > layout.DescriptorIndexMask || input.code_object_index > layout.DescriptorIndexMask {
        fail layout.CompileError.Verify()
    }

    g := a.Put(masm.Glint.NewFor(a, input.features)) else { fail DrvLimit() }
    g.SetSpectreIndexMask(options.spectre_index_mask)
    g.SetAbi(options.abi)
    if record_constants {
        g.RecordGlintScriptConstants()
    }
    labels := try DrvLabels(a, g, bc)
    tramps := try DrvBuildHandlers(a, g, record.handlers.Items(), labels.Items())
    frame_size := masm.GlintFrameSize(input.scratch_slots)
    g.Prologue(input.code_object_index, frame_size)
    paths := g.EmitGlintPrologueBody(input.function_index, input.ic_table, record.param_count, record.reg_count)
    try DrvEmissionError(g.Failure())

    var pc: u32 = 0
    var method_cell: i32 = 0
    for int(pc) < bc.Len() {
        label := labels.Items()[int(pc)] else { fail layout.CompileError.Verify() }
        g.Bind(label)
        instr := lumen.DecodeInstruction(bc, pc) else { fail layout.CompileError.Verify() }
        sentinel := DrvSentinelFor(pc, record.handlers.Items(), tramps.Items(), g.Exit())
        var operands := try DrvOperands(&instr, labels.Items(), sentinel)
        operands.fn_index = input.function_index
        operands.capture_count = record.captures.Len()
        operands.full_entry = options.full_entry
        if constants := live {
            method_cell = DrvStringHints(record, instr.op, mut operands, &constants, method_cell)
            if instr.op == ops.Op.Call || instr.op == ops.Op.CallUndefThis {
                DrvOwnHint(instr.op, mut operands, constants.own_calls)
            }
        }
        try DrvEmit(a, g, record, input, &instr, operands, labels.Items(), emitters, calls, inline_consts, live)
        pc += instr.len
    }

    for tr in tramps.Items() {
        g.EmitHandlerTrampoline(tr.stub_label, tr.target_label)
    }
    g.EmitDeferred()
    g.EmitGlintPrologueSlow(&paths, record.param_count, record.reg_count)
    var cold_sites: ?masm.FrameColdSites = none
    if record_cold {
        cold_sites = g.TailWithColdUnwind()
    } else {
        g.Tail()
    }

    var osr_lbl: ?masm.Label = none
    var osr_uw: ?masm.FrameUnwind = none
    if emit_osr {
        (pcs: loop_pcs, lbls: loop_lbls) := try DrvCollectLoopTargets(a, bc, labels.Items())
        if loop_pcs.Len() > 0 {
            osr := g.EmitGlintOsrEntry(input.code_object_index, frame_size, input.ic_table, loop_pcs.Items(), loop_lbls.Items())
            osr_lbl = some(osr.label)
            osr_uw = some(osr.unwind)
        }
    }

    g.Finish() else {
        try DrvEmissionError(g.Failure())
        fail layout.CompileError.Internal()
    }

    var cold: ?masm.FrameColdUnwind = none
    if sites := cold_sites {
        cold = g.Win64ColdUnwind(&sites)
    }
    var osr_off: ?int = none
    if lbl := osr_lbl {
        off := g.LabelOffset(lbl) else { fail layout.CompileError.Internal() }
        osr_off = some(off)
    }
    pairs := try DrvPcPairs(a, &*g, labels.Items())
    empty_maps := a.Slice[u32](0) else { fail DrvLimit() }
    return GlintCode(
        bytes: g.Bytes(),
        native_end: g.CodeLen(),
        win64_prologue: g.Win64Unwind(),
        win64_cold: cold,
        osr_entry_offset: osr_off,
        osr_unwind: osr_uw,
        relocs: g.Relocs(),
        pc_pairs: pairs.Done()[..],
        frame_size: frame_size,
        ic_site_count: Trunc[u32](record.slots.Len()),
        stack_maps: empty_maps[..],
        features: input.features,
        script_constants: g.GlintScriptConstants(),
        spectre_index_mask: options.spectre_index_mask,
        spectre_mask_sites: g.SpectreMaskSites(),
    )
}
