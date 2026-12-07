// Tier 1 `Glint-Wasm` single-pass Liftoff baseline compiler core:
// virtual operand stack (`VStack`), ref-counted GPR/XMM register cache, frame layout,
// `FrameKindWasm = 6` prologue/epilogue, trap handlers, and single-pass compilation driver.

import layout
import masm
import masm_x64
import oct_front.wasm

// Maximum native Wasm stack frame allowed per function (16 MiB, G1 panic-free safety cap).
const MaxWasmFrameBytes: i32 = 16 * 1024 * 1024

// Default initial spill-slot reservation (covers >99.9% of Wasm functions in 1 single pass).
const InitialSpillSlots: i32 = 32

// Fixed size of one canonical virtual-stack spill slot (16 bytes, aligned for `v128`).
const SpillSlotBytes: i32 = 16

// Frame alignment constants matching `masm/frame.mk` (16-byte aligned `rsp` after `[rbp - 8]` descriptor).
const WasmFrameAlign: i32 = 16
const WasmFrameResidue: i32 = 8

// Storage kind of a single virtual operand stack entry.
enum VLocKind: u8 {
    Gpr
    Xmm
    I32Const
    I64Const
    Local
    Spill
}

// One entry on the Liftoff virtual operand stack.
struct VSlot {
    val_type: wasm.ValType
    kind: VLocKind
    gpr: masm_x64.Gpr
    xmm: masm_x64.Xmm
    imm: i64
    local_idx: u32
}

// Structured control-flow block on the Liftoff control stack.
struct CtrlBlock {
    // 0x00 for function root, else OpBlock / OpLoop / OpIf.
    opcode: u8
    block_type: wasm.BlockType
    // VStack height at block entry (excluding block params, so params occupy height..height+param_count).
    height: int
    param_count: int
    result_count: int
    // Branch target label (`loop_header` for loop; `end_label` for block/if/root).
    branch_label: masm_x64.Label
    // End label bound at matching `end`.
    end_label: masm_x64.Label
    // False-branch target label for `if` (bound at `else` or `end`).
    else_label: masm_x64.Label
    has_else: bool
    // True if the block itself was entered while execution was already unreachable.
    outer_unreachable: bool
    // True if current execution inside this block is unreachable.
    unreachable: bool
    // True if any reachable `br`/`br_if`/`br_table` targeted `end_label`.
    has_branch_to_end: bool
}

// Deferred trap-site record resolved to final byte offsets after `Enc.Finish` (relaxation-safe).
struct PendingTrapSite {
    fault_label: masm_x64.Label
    handler_label: masm_x64.Label
    kind: u8
}

// Deferred out-of-line tier-up slow path emitted after body for one Liftoff `OpLoop` header.
struct LoopTierUpStub {
    slow_label: masm_x64.Label
    resume_label: masm_x64.Label
}

// Single-pass `Glint-Wasm` compiler context for one Wasm function.
view struct Liftoff {
    a: &Arena
    m: &wasm.WasmModule
    code: masm_x64.Asm
    opts: CompileOptions
    defined_func_idx: u32
    func_idx: u32
    // Local variable types (params followed by declared locals) and rbp-relative offsets (negative).
    local_types: List[wasm.ValType]
    local_offs: List[i32]
    // Number of function parameters and caller stack overflow parameter slots.
    num_params: int
    caller_overflow_slots: u32
    // Frame geometry (all rbp-relative).
    spill_base_off: i32
    reserved_spill_slots: i32
    reserved_outgoing_bytes: i32
    frame_bytes: i32
    // Observed peaks during the pass (triggers one retry only if > reserved).
    peak_spill_slots: i32
    peak_outgoing_bytes: i32
    // Virtual operand stack and control stack.
    vstack: List[VSlot]
    ctrls: List[CtrlBlock]
    // Register allocation ref counts and temporary instruction pins.
    gpr_ref: [16]u16
    xmm_ref: [16]u16
    gpr_pin: u16
    xmm_pin: u16
    // Pending hardware trap sites (guarded linear memory accesses).
    trap_sites: List[PendingTrapSite]
    // Shared function labels.
    ret_label: masm_x64.Label
    trap_exit_label: masm_x64.Label
    trap_oob_label: masm_x64.Label
    trap_unreach_label: masm_x64.Label
    trap_div_zero_label: masm_x64.Label
    trap_int_ovf_label: masm_x64.Label
    trap_inv_conv_label: masm_x64.Label
    trap_ind_type_label: masm_x64.Label
    trap_ind_null_label: masm_x64.Label
    trap_stack_ovf_label: masm_x64.Label
    trap_table_oob_label: masm_x64.Label
    // Tracks which trap thunks were referenced so unused thunks cost 0 bytes.
    used_traps: u16
    // True whenever any path branches to `trap_exit_label` directly or via trap thunks/sites.
    uses_trap_exit: bool
    // Tier-up slow path labels (bound after body if `opts.emit_tier_budget`).
    tier_up_label: masm_x64.Label
    body_start_label: masm_x64.Label
    loop_tier_ups: List[LoopTierUpStub]
    // Sticky error during emission.
    err: ?WasmCompileError
}

// --- Error Constructors ---

OomErr(): WasmCompileError {
    return WasmCompileError(kind: WasmCompileErrorKind.OutOfMemory, message: "out of memory")
}

// --- Top-Level Single-Pass Liftoff Driver ---

CompileLiftoffImpl(
    a: &Arena,
    m: &wasm.WasmModule,
    defined_func_idx: u32,
    opts: CompileOptions,
): WasmCompileError!CompiledWasmFunc from a {
    def_i := Cast[int](defined_func_idx)
    if def_i < 0 || def_i >= m.codes.Len() || def_i >= m.func_type_indices.Len() {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "defined function index out of bounds")
    }
    type_idx := m.func_type_indices[def_i]
    if Cast[int](type_idx) >= m.types.Len() {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "function type index out of bounds")
    }
    // Pass 1 with compact default reservation (succeeds in 1 pass for >99.9% of functions).
    var est_spills := InitialSpillSlots
    var est_outgoing := MinCallOutgoingBytes
    for attempt in 0..2 {
        res := try CompileLiftoffPass(a, m, defined_func_idx, opts, est_spills, est_outgoing)
        if !res.needs_retry {
            return res.compiled
        }
        if attempt == 1 {
            fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "frame size failed to converge")
        }
        est_spills = res.peak_spills
        est_outgoing = res.peak_outgoing
    }
    fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "unreachable liftoff pass")
}

struct LiftoffPassResult {
    needs_retry: bool
    peak_spills: i32
    peak_outgoing: i32
    compiled: CompiledWasmFunc
}

CompileLiftoffPass(
    a: &Arena,
    m: &wasm.WasmModule,
    defined_func_idx: u32,
    opts: CompileOptions,
    est_spills: i32,
    est_outgoing: i32,
): WasmCompileError!LiftoffPassResult from a {
    def_i := Cast[int](defined_func_idx)
    type_idx := m.func_type_indices[def_i]
    ft := &m.types[Cast[int](type_idx)]
    body := &m.codes[def_i]
    func_idx := m.num_imported_funcs +% defined_func_idx

    // Compute local types and aligned rbp-relative local home offsets.
    var local_types := List[wasm.ValType].New(a)
    var local_offs := List[i32].New(a)
    var cur_off: i32 = OffFrameLocalsStart
    for vt in ft.params.Items() {
        local_types.Push(vt) else { fail OomErr() }
        step := if vt == wasm.ValType.V128 { i32(16) } else { i32(8) }
        if step == 16 && ((-cur_off) % 16 != 0) {
            cur_off -= 8
        }
        cur_off -= step
        local_offs.Push(cur_off) else { fail OomErr() }
    }
    for run in body.locals.Items() {
        for _ in 0..Cast[int](run.count) {
            local_types.Push(run.val_type) else { fail OomErr() }
            step := if run.val_type == wasm.ValType.V128 { i32(16) } else { i32(8) }
            if step == 16 && ((-cur_off) % 16 != 0) {
                cur_off -= 8
            }
            cur_off -= step
            local_offs.Push(cur_off) else { fail OomErr() }
        }
    }
    // Align spill_base_off to 16 bytes so every 16-byte spill slot is 16-byte aligned.
    if (-cur_off) % 16 != 0 {
        cur_off -= 8
    }
    spill_base_off := cur_off

    // Compute total frame_bytes below `[rbp - 8]`:
    // locals + scratch = (-spill_base_off) - 8 (since `[rbp - 8]` is already pushed by descriptor).
    // Plus est_spills * 16 + est_outgoing, rounded up to 8 mod 16 so body rsp is 16-byte aligned!
    var raw_frame: i64 = i64(-spill_base_off) - 8 + i64(est_spills) * i64(SpillSlotBytes) + i64(est_outgoing)
    if raw_frame < 8 {
        raw_frame = 8
    }
    // Round up so raw_frame % 16 == 8 (`rbp - 8 - frame_bytes` is 0 mod 16).
    rem := raw_frame % 16
    if rem < 8 {
        raw_frame += 8 - rem
    } else if rem > 8 {
        raw_frame += 24 - rem
    }
    if raw_frame > i64(MaxWasmFrameBytes) {
        fail WasmCompileError(kind: WasmCompileErrorKind.FrameTooLarge, message: "wasm stack frame exceeds 16 MiB limit")
    }
    frame_bytes := Trunc[i32](raw_frame)

    abi := ComputeFuncAbi(a, ft.params.Items(), ft.results.Items()) else { fail OomErr() }

    var code := masm_x64.Asm.NewFor(a, opts.features)
    ret_lbl := code.enc.NewLabel()
    trap_exit_lbl := code.enc.NewLabel()
    trap_oob_lbl := code.enc.NewLabel()
    trap_unreach_lbl := code.enc.NewLabel()
    trap_div_zero_lbl := code.enc.NewLabel()
    trap_int_ovf_lbl := code.enc.NewLabel()
    trap_inv_conv_lbl := code.enc.NewLabel()
    trap_ind_type_lbl := code.enc.NewLabel()
    trap_ind_null_lbl := code.enc.NewLabel()
    trap_stack_ovf_lbl := code.enc.NewLabel()
    trap_table_oob_lbl := code.enc.NewLabel()
    tier_up_lbl := code.enc.NewLabel()
    body_start_lbl := code.enc.NewLabel()

    var st := Liftoff(
        a: a,
        m: m,
        code: code,
        opts: opts,
        defined_func_idx: defined_func_idx,
        func_idx: func_idx,
        local_types: local_types,
        local_offs: local_offs,
        num_params: ft.params.Len(),
        caller_overflow_slots: abi.param_overflow_slots,
        spill_base_off: spill_base_off,
        reserved_spill_slots: est_spills,
        reserved_outgoing_bytes: est_outgoing,
        frame_bytes: frame_bytes,
        peak_spill_slots: 0,
        peak_outgoing_bytes: MinCallOutgoingBytes,
        vstack: List[VSlot].New(a),
        ctrls: List[CtrlBlock].New(a),
        gpr_ref: [0; 16],
        xmm_ref: [0; 16],
        gpr_pin: 0,
        xmm_pin: 0,
        trap_sites: List[PendingTrapSite].New(a),
        ret_label: ret_lbl,
        trap_exit_label: trap_exit_lbl,
        trap_oob_label: trap_oob_lbl,
        trap_unreach_label: trap_unreach_lbl,
        trap_div_zero_label: trap_div_zero_lbl,
        trap_int_ovf_label: trap_int_ovf_lbl,
        trap_inv_conv_label: trap_inv_conv_lbl,
        trap_ind_type_label: trap_ind_type_lbl,
        trap_ind_null_label: trap_ind_null_lbl,
        trap_stack_ovf_label: trap_stack_ovf_lbl,
        trap_table_oob_label: trap_table_oob_lbl,
        used_traps: 0,
        uses_trap_exit: false,
        tier_up_label: tier_up_lbl,
        body_start_label: body_start_lbl,
        loop_tier_ups: List[LoopTierUpStub].New(a),
        err: none,
    )

    // 1. Emit `FrameKindWasm` prologue, stack check, param homes, zero locals, tier budget.
    try st.EmitPrologue(&abi)

    // 2. Push function root control block and single-pass compile body.
    root_end := st.code.enc.NewLabel()
    root_blk := CtrlBlock(
        opcode: 0x00,
        block_type: wasm.BlockType.TypeIdx(idx: type_idx),
        height: 0,
        param_count: 0,
        result_count: ft.results.Len(),
        branch_label: root_end,
        end_label: root_end,
        else_label: masm_x64.Label(id: 0),
        has_else: false,
        outer_unreachable: false,
        unreachable: false,
        has_branch_to_end: false,
    )
    st.ctrls.Push(root_blk) else { fail OomErr() }

    var reader := wasm.BinaryReader.New(body.code.Items(), body.body_offset)
    try st.EmitBody(mut reader, &abi)
    if e := st.err {
        fail e
    }

    // Check if frame reservation was exceeded; if so, retry once with exact peak sizes.
    if st.peak_spill_slots > st.reserved_spill_slots || st.peak_outgoing_bytes > st.reserved_outgoing_bytes {
        next_spills := if st.peak_spill_slots > st.reserved_spill_slots { st.peak_spill_slots } else { st.reserved_spill_slots }
        next_out := if st.peak_outgoing_bytes > st.reserved_outgoing_bytes {
            // Round outgoing call bytes up to 16-byte boundary.
            ((st.peak_outgoing_bytes + 15) / 16) * 16
        } else {
            st.reserved_outgoing_bytes
        }
        var empty_code := List[u8].New(a)
        var empty_traps := List[TrapSiteOffset].New(a)
        var empty_relocs := List[masm_x64.Reloc].New(a)
        empty := CompiledWasmFunc(
            code: empty_code.Done()[..],
            code_len: 0,
            trap_sites: empty_traps.Done()[..],
            frame_bytes: 0,
            func_idx: func_idx,
            tier: WasmTier.Liftoff,
            relocs: empty_relocs.Done()[..],
        )
        return LiftoffPassResult(needs_retry: true, peak_spills: next_spills, peak_outgoing: next_out, compiled: empty)
    }

    // 3. Emit shared epilogue, tier-up slow path, and referenced trap thunks.
    try st.EmitEpilogueAndTraps(&abi)

    // 4. Finalize `masm_x64` code buffer, resolve trap-site labels, and copy owned outputs into `a`.
    st.code.enc.Finish() else {
        fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "masm_x64 Finish failed")
    }
    compiled := try st.ExtractCompiled(a)
    return LiftoffPassResult(needs_retry: false, peak_spills: st.peak_spill_slots, peak_outgoing: st.peak_outgoing_bytes, compiled: compiled)
}

// Extracts finalized code bytes, resolved trap sites, and relocations into arena `a`.
Liftoff.ExtractCompiled(&self, a: &Arena): WasmCompileError!CompiledWasmFunc from a {
    raw_bytes := self.code.enc.Bytes()
    var out_code := List[u8].New(a)
    out_code.Resize(raw_bytes.Len(), 0) else { fail OomErr() }
    (mut out_code.ItemsMut()).CopyFrom(raw_bytes)

    raw_relocs := self.code.enc.Relocs()
    var out_relocs := List[masm_x64.Reloc].New(a)
    for r in raw_relocs {
        out_relocs.Push(r) else { fail OomErr() }
    }

    var out_traps := List[TrapSiteOffset].New(a)
    for pt in self.trap_sites.Items() {
        f_off := self.code.enc.LabelOffset(pt.fault_label) else {
            fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "unbound trap fault label")
        }
        h_off := self.code.enc.LabelOffset(pt.handler_label) else {
            fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "unbound trap handler label")
        }
        out_traps.Push(TrapSiteOffset(
            fault_off: Trunc[u32](f_off),
            handler_off: Trunc[u32](h_off),
            kind: pt.kind,
        )) else { fail OomErr() }
    }

    return CompiledWasmFunc(
        code: out_code.Done()[..],
        code_len: Trunc[u32](self.code.enc.CodeLen()),
        trap_sites: out_traps.Done()[..],
        frame_bytes: Trunc[u32](self.frame_bytes),
        func_idx: self.func_idx,
        tier: WasmTier.Liftoff,
        relocs: out_relocs.Done()[..],
    )
}

// --- Prologue, Epilogue, Tier-Up & Trap Thunks ---

Liftoff.EmitPrologue(mut self, abi: &FuncAbi): WasmCompileError!void {
    desc := masm.Descriptor(layout.FrameKindWasm, self.opts.code_index & layout.DescriptorIndexMask) else {
        fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "invalid FrameKindWasm descriptor")
    }
    // 1. Standard Octavian FrameKindWasm header: `[rbp + 8] = ret_pc`, `[rbp + 0] = caller_rbp`, `[rbp - 8] = desc`.
    self.code.enc.PushR(masm_x64.Gpr.Rbp)
    self.code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rbp, masm_x64.Gpr.Rsp)
    self.code.enc.PushImm32(masm_x64.RelocKind.Imm32CodeObject, Trunc[i32](desc))

    // 2. Optional native stack-overflow check against `[r12 + OffVmStackLimit]` BEFORE probing/allocating
    // (0 = disabled). Checks `rsp < stack_limit + frame_bytes` so giant frames trap cleanly before touching OS guard pages.
    if self.opts.emit_stack_check {
        skip_stk := self.code.enc.NewLabel()
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmStackLimit))
        self.code.enc.TestRR(masm_x64.Width.W64, RegScratch, RegScratch)
        self.code.enc.Jcc(masm_x64.Cond.E, skip_stk)
        self.code.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, RegScratch, self.frame_bytes)
        self.code.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsp, RegScratch)
        self.code.enc.Jcc(masm_x64.Cond.B, self.UseTrap(TrapStackOverflow))
        self.code.enc.Bind(skip_stk)
    }

    // 3. Windows 4 KiB guard-page probe loop when frame_bytes > 4096 (J17).
    if self.frame_bytes > WasmProbePageBytes {
        probe := self.code.enc.NewLabel()
        self.code.enc.MovRI(masm_x64.Width.W64, RegScratch, -WasmProbePageBytes)
        self.code.enc.Bind(probe)
        self.code.enc.TestMR(masm_x64.Width.W32, MemIdx(masm_x64.Gpr.Rsp, RegScratch, masm_x64.Scale.S1, OffZero), RegScratch)
        self.code.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, RegScratch, WasmProbePageBytes)
        last := self.frame_bytes - (self.frame_bytes % WasmProbePageBytes)
        self.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, RegScratch, -last)
        self.code.enc.Jcc(masm_x64.Cond.Ge, probe)
        neg_fb := -self.frame_bytes
        self.code.enc.Lea(masm_x64.Width.W64, RegScratch, MemOff(masm_x64.Gpr.Rsp, neg_fb))
        self.code.enc.TestMR(masm_x64.Width.W32, masm_x64.Mem.At(RegScratch), RegScratch)
    }

    // 4. Allocate fixed frame (leaves `rsp` 16-byte aligned for the entire body!).
    self.code.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rsp, self.frame_bytes)

    // 5. Store incoming Wasm parameters from direct Wasm register/overflow ABI into local home slots.
    for i in 0..abi.params.Len() {
        p := abi.params[i]
        dst_off := self.local_offs[i]
        dst := MemOff(RegFp, dst_off)
        match p.kind {
            .Gpr {
                if p.val_type == wasm.ValType.I32 {
                    self.code.enc.MovMR(masm_x64.Width.W32, dst, p.gpr)
                } else {
                    self.code.enc.MovMR(masm_x64.Width.W64, dst, p.gpr)
                }
            }
            .Xmm {
                match p.val_type {
                    .F32 { self.code.enc.SseStore(masm_x64.VecMove.Movss, dst, p.xmm) }
                    .F64 { self.code.enc.SseStore(masm_x64.VecMove.Movsd, dst, p.xmm) }
                    _ { self.code.enc.SseStore(masm_x64.VecMove.Movdqa, dst, p.xmm) }
                }
            }
            .Overflow {
                src_off := OffCallerOverflowBase + Trunc[i32](p.overflow_idx) * WasmArgSlotBytes
                src := MemOff(RegFp, src_off)
                if p.val_type == wasm.ValType.V128 {
                    self.code.enc.SseLoad(masm_x64.VecMove.Movdqu, XmmScratch, src)
                    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, dst, XmmScratch)
                } else {
                    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, src)
                    self.code.enc.MovMR(masm_x64.Width.W64, dst, RegScratch)
                }
            }
        }
    }

    // 6. Zero-initialize all non-parameter locals.
    total_locals := self.local_types.Len()
    if total_locals > self.num_params {
        self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, RegScratch, RegScratch)
        var zeroed_xmm := false
        for i in self.num_params..total_locals {
            vt := self.local_types[i]
            dst := MemOff(RegFp, self.local_offs[i])
            if vt == wasm.ValType.V128 {
                if !zeroed_xmm {
                    self.code.enc.SseRR(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch)
                    zeroed_xmm = true
                }
                self.code.enc.SseStore(masm_x64.VecMove.Movdqa, dst, XmmScratch)
            } else {
                self.code.enc.MovMR(masm_x64.Width.W64, dst, RegScratch)
            }
        }
    }

    // 7. Optional per-function tier-up budget countdown (after params are homed, so 0 live regs need saving!).
    if self.opts.emit_tier_budget {
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmTierBudgets))
        self.code.enc.TestRR(masm_x64.Width.W64, RegScratch, RegScratch)
        self.code.enc.Jcc(masm_x64.Cond.E, self.body_start_label)
        budget_off := Trunc[i32](self.defined_func_idx) * 4
        self.code.enc.AluMI(masm_x64.AluOp.Sub, masm_x64.Width.W32, MemOff(RegScratch, budget_off), 1)
        self.code.enc.Jcc(masm_x64.Cond.Le, self.tier_up_label)
    }
    self.code.enc.Bind(self.body_start_label)
}

Liftoff.EmitEpilogueAndTraps(mut self, abi: &FuncAbi): WasmCompileError!void {
    _ = abi
    // Normal return epilogue (return registers and any ret_buf overflow slots already populated).
    self.code.enc.Bind(self.ret_label)
    self.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.At(RegFp))
    self.code.enc.PopR(RegFp)
    self.code.enc.Ret()

    // Out-of-line tier-up helper calls (prologue + loop-backedge headers; preserve `r12`/`r13`, reload `rbx`
    // only when linear memory exists so memory-free O2 callers can keep callee-saved values in `rbx`,
    // and resume cleanly — at both prologue and loop headers 0 VStack GPRs/XMMs are live!).
    if self.opts.emit_tier_budget {
        self.code.enc.Bind(self.tier_up_label)
        // Call `helpers.tier_up(ctx: r12, defined_func_idx: u32)`.
        self.EmitHelperCall2Imm(OffHelperTierUp, Cast[i64](self.defined_func_idx))
        if self.m.TotalMemories() > 0 {
            self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))
        }
        self.code.enc.Jmp(self.body_start_label)

        for i in 0..self.loop_tier_ups.Len() {
            lt := self.loop_tier_ups[i]
            self.code.enc.Bind(lt.slow_label)
            self.EmitHelperCall2Imm(OffHelperTierUp, Cast[i64](self.defined_func_idx))
            if self.m.TotalMemories() > 0 {
                self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))
            }
            self.code.enc.Jmp(lt.resume_label)
        }
    }

    // Shared trap exit: receives non-zero `TrapKind` in `eax` (either from a thunk or hardware `fault.Filter`).
    if self.uses_trap_exit || self.used_traps != 0 || self.trap_sites.Len() > 0 {
        self.EmitTrapThunk(TrapOutOfBounds, self.trap_oob_label)
        self.EmitTrapThunk(TrapUnreachable, self.trap_unreach_label)
        self.EmitTrapThunk(TrapIntDivByZero, self.trap_div_zero_label)
        self.EmitTrapThunk(TrapIntOverflow, self.trap_int_ovf_label)
        self.EmitTrapThunk(TrapInvalidConversion, self.trap_inv_conv_label)
        self.EmitTrapThunk(TrapIndirectCallTypeMismatch, self.trap_ind_type_label)
        self.EmitTrapThunk(TrapIndirectCallNull, self.trap_ind_null_label)
        self.EmitTrapThunk(TrapStackOverflow, self.trap_stack_ovf_label)
        self.EmitTrapThunk(TrapTableOutOfBounds, self.trap_table_oob_label)

        self.code.enc.Bind(self.trap_exit_label)
        // Zero-extend `eax` into `rax` and publish to `[r12 + OffVmTrapCode]`.
        self.code.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), masm_x64.Gpr.Rax)
        self.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.At(RegFp))
        self.code.enc.PopR(RegFp)
        self.code.enc.Ret()
    }
}

Liftoff.EmitTrapThunk(mut self, kind: u8, lbl: masm_x64.Label) {
    bit := u16(1) << u16(kind)
    if (self.used_traps & bit) == 0 {
        return
    }
    self.code.enc.Bind(lbl)
    self.code.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, i32(kind))
    self.code.enc.Jmp(self.trap_exit_label)
}

// Marks `kind` as referenced and returns its trap-thunk label.
Liftoff.UseTrap(mut self, kind: u8): masm_x64.Label {
    self.uses_trap_exit = true
    self.used_traps = self.used_traps | (u16(1) << u16(kind))
    return match kind {
        TrapOutOfBounds { self.trap_oob_label }
        TrapUnreachable { self.trap_unreach_label }
        TrapIntDivByZero { self.trap_div_zero_label }
        TrapIntOverflow { self.trap_int_ovf_label }
        TrapInvalidConversion { self.trap_inv_conv_label }
        TrapIndirectCallTypeMismatch { self.trap_ind_type_label }
        TrapIndirectCallNull { self.trap_ind_null_label }
        TrapStackOverflow { self.trap_stack_ovf_label }
        TrapTableOutOfBounds { self.trap_table_oob_label }
        _ { self.trap_unreach_label }
    }
}

// Binds a label immediately before a trapping load/store instruction and records a hardware trap site
// redirecting directly to `trap_exit_label` (since `fault.Filter` sets `rax = kind`!).
Liftoff.RecordHardwareTrap(mut self, kind: u8): WasmCompileError!void {
    self.uses_trap_exit = true
    fault_lbl := self.code.enc.NewLabel()
    self.code.enc.Bind(fault_lbl)
    self.trap_sites.Push(PendingTrapSite(
        fault_label: fault_lbl,
        handler_label: self.trap_exit_label,
        kind: kind,
    )) else { fail OomErr() }
}
