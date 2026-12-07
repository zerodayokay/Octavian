// Specialized x86-64 JS<->Wasm and Host<->Wasm trampolines for BOTH Win64 and SysV ABIs:
//   1. `EmitWasmEntryStub`: Universal C-ABI `(ctx, target_pc, arg_buf) -> trap_code` entry stub
//      supporting arbitrary arity, mixed scalar/FP/v128 params, stack-spilled overflow args, and multi-value returns.
//   2. `EmitWasmImportBridge`: Direct Wasm-ABI -> C-ABI `helpers.call_import` bridge for imported JS/host functions.
//   3. `EmitFastJsToWasmWrapper`: Zero-overhead specialized JS->Wasm wrapper for hot 0..4 scalar (`i32`/`f32`/`f64`)
//      functions boxing/unboxing Octavian NaN-boxed `word.Value` directly into Wasm registers.

import layout
import masm
import masm_x64
import oct_front.wasm
import oct_heap.word

// --- Named Frame Save Offsets for Entry / Fast Wrapper Stubs (J4 `jit-disp` clean) ---

// Win64 entry-stub fixed save area (`240` bytes, 16-byte aligned below `[rbp]`).
const StubWin64SaveRbx: i32 = -8
const StubWin64SaveRdi: i32 = -16
const StubWin64SaveRsi: i32 = -24
const StubWin64SaveR12: i32 = -32
const StubWin64SaveR13: i32 = -40
const StubWin64SaveR14: i32 = -48
const StubWin64SaveR15: i32 = -56
const StubWin64ArgBuf: i32 = -64
const StubWin64TargetPc: i32 = -72
const StubWin64Xmm6Base: i32 = -96
const StubWin64FixedBytes: i32 = 240

// SysV entry-stub fixed save area (`64` bytes, 16-byte aligned below `[rbp]`).
const StubSysVSaveRbx: i32 = -8
const StubSysVSaveR12: i32 = -16
const StubSysVSaveR13: i32 = -24
const StubSysVSaveR14: i32 = -32
const StubSysVSaveR15: i32 = -40
const StubSysVArgBuf: i32 = -48
const StubSysVTargetPc: i32 = -56
const StubSysVFixedBytes: i32 = 64

// Import-bridge fixed frame bytes below `[rbp - 8]` descriptor (`40` bytes -> total `48` bytes = 16-byte aligned,
// leaving `[rsp + 0..32)` as Win64 shadow space!).
const ImportBridgeFrameBytes: i32 = 40

// --- Callee-Saved Register Save / Restore Helpers ---

EmitStubSaveCalleeRegs(e: mut masm_x64.Enc, win64: bool) {
    if win64 {
        e.MovMR(masm_x64.Width.W64, MemOff(RegFp, StubWin64SaveRbx), masm_x64.Gpr.Rbx)
        e.MovMR(masm_x64.Width.W64, MemOff(RegFp, StubWin64SaveRdi), masm_x64.Gpr.Rdi)
        e.MovMR(masm_x64.Width.W64, MemOff(RegFp, StubWin64SaveRsi), masm_x64.Gpr.Rsi)
        e.MovMR(masm_x64.Width.W64, MemOff(RegFp, StubWin64SaveR12), masm_x64.Gpr.R12)
        e.MovMR(masm_x64.Width.W64, MemOff(RegFp, StubWin64SaveR13), masm_x64.Gpr.R13)
        e.MovMR(masm_x64.Width.W64, MemOff(RegFp, StubWin64SaveR14), masm_x64.Gpr.R14)
        e.MovMR(masm_x64.Width.W64, MemOff(RegFp, StubWin64SaveR15), masm_x64.Gpr.R15)
        xmms := [
            masm_x64.Xmm.X6, masm_x64.Xmm.X7, masm_x64.Xmm.X8, masm_x64.Xmm.X9, masm_x64.Xmm.X10,
            masm_x64.Xmm.X11, masm_x64.Xmm.X12, masm_x64.Xmm.X13, masm_x64.Xmm.X14, masm_x64.Xmm.X15,
        ]
        for i in 0..xmms.Len() {
            off := StubWin64Xmm6Base - Trunc[i32](i) * WasmArgSlotBytes
            e.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, off), xmms[i])
        }
        return
    }
    e.MovMR(masm_x64.Width.W64, MemOff(RegFp, StubSysVSaveRbx), masm_x64.Gpr.Rbx)
    e.MovMR(masm_x64.Width.W64, MemOff(RegFp, StubSysVSaveR12), masm_x64.Gpr.R12)
    e.MovMR(masm_x64.Width.W64, MemOff(RegFp, StubSysVSaveR13), masm_x64.Gpr.R13)
    e.MovMR(masm_x64.Width.W64, MemOff(RegFp, StubSysVSaveR14), masm_x64.Gpr.R14)
    e.MovMR(masm_x64.Width.W64, MemOff(RegFp, StubSysVSaveR15), masm_x64.Gpr.R15)
}

EmitStubRestoreCalleeRegs(e: mut masm_x64.Enc, win64: bool) {
    if win64 {
        xmms := [
            masm_x64.Xmm.X6, masm_x64.Xmm.X7, masm_x64.Xmm.X8, masm_x64.Xmm.X9, masm_x64.Xmm.X10,
            masm_x64.Xmm.X11, masm_x64.Xmm.X12, masm_x64.Xmm.X13, masm_x64.Xmm.X14, masm_x64.Xmm.X15,
        ]
        for i in 0..xmms.Len() {
            off := StubWin64Xmm6Base - Trunc[i32](i) * WasmArgSlotBytes
            e.SseLoad(masm_x64.VecMove.Movdqa, xmms[i], MemOff(RegFp, off))
        }
        e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R15, MemOff(RegFp, StubWin64SaveR15))
        e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R14, MemOff(RegFp, StubWin64SaveR14))
        e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R13, MemOff(RegFp, StubWin64SaveR13))
        e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R12, MemOff(RegFp, StubWin64SaveR12))
        e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rsi, MemOff(RegFp, StubWin64SaveRsi))
        e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rdi, MemOff(RegFp, StubWin64SaveRdi))
        e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rbx, MemOff(RegFp, StubWin64SaveRbx))
        return
    }
    e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R15, MemOff(RegFp, StubSysVSaveR15))
    e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R14, MemOff(RegFp, StubSysVSaveR14))
    e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R13, MemOff(RegFp, StubSysVSaveR13))
    e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R12, MemOff(RegFp, StubSysVSaveR12))
    e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rbx, MemOff(RegFp, StubSysVSaveRbx))
}

FinalizeStub(a: &Arena, code: mut masm_x64.Asm, frame_bytes: u32, func_idx: u32): WasmCompileError!CompiledWasmFunc from a {
    code.enc.Finish() else {
        fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "masm_x64 Finish failed in trampoline")
    }
    raw_bytes := code.enc.Bytes()
    var out_code := List[u8].New(a)
    out_code.Resize(raw_bytes.Len(), 0) else { fail OomErr() }
    (mut out_code.ItemsMut()).CopyFrom(raw_bytes)

    raw_relocs := code.enc.Relocs()
    var out_relocs := List[masm_x64.Reloc].New(a)
    for r in raw_relocs {
        out_relocs.Push(r) else { fail OomErr() }
    }
    var empty_traps := List[TrapSiteOffset].New(a)
    return CompiledWasmFunc(
        code: out_code.Done()[..],
        code_len: Trunc[u32](code.enc.CodeLen()),
        trap_sites: empty_traps.Done()[..],
        frame_bytes: frame_bytes,
        func_idx: func_idx,
        tier: WasmTier.Liftoff,
        relocs: out_relocs.Done()[..],
    )
}

// --- 1. Universal C-ABI -> Wasm Entry Trampoline ---

/// Emits a universal C-ABI entry stub `(ctx: *WasmVmCtx, target_pc: u64, arg_buf: *WasmArgSlot) -> trap_code: u64`
/// for function signature `ft` on Windows x64 or Linux SysV. Unpacks all flat 16-byte `arg_buf` slots into
/// the frozen direct Wasm register/stack ABI, calls `target_pc`, packs all return values back into `arg_buf`,
/// and returns `0` on success or the non-zero `TrapKind` code on trap.
export EmitWasmEntryStub(
    a: &Arena,
    ft: &wasm.FuncType,
    opts: StubOptions,
): WasmCompileError!CompiledWasmFunc from a {
    win64 := opts.target_os == TargetOs.Windows
    abi := ComputeFuncAbi(a, ft.params.Items(), ft.results.Items()) else { fail OomErr() }

    fixed_bytes := if win64 { StubWin64FixedBytes } else { StubSysVFixedBytes }
    ovf_bytes := Trunc[i32](abi.param_overflow_slots) * WasmArgSlotBytes
    total_frame := fixed_bytes + ovf_bytes
    if total_frame > MaxWasmFrameBytes {
        fail WasmCompileError(kind: WasmCompileErrorKind.FrameTooLarge, message: "entry stub frame exceeds limit")
    }

    var code := masm_x64.Asm.NewFor(a, opts.features)
    // 1. Standard C-ABI frame setup (`rbp` is 16-byte aligned).
    code.enc.PushR(RegFp)
    code.enc.MovRR(masm_x64.Width.W64, RegFp, masm_x64.Gpr.Rsp)
    if total_frame > WasmProbePageBytes {
        probe := code.enc.NewLabel()
        code.enc.MovRI(masm_x64.Width.W64, RegScratch, -WasmProbePageBytes)
        code.enc.Bind(probe)
        code.enc.TestMR(masm_x64.Width.W32, MemIdx(masm_x64.Gpr.Rsp, RegScratch, masm_x64.Scale.S1, OffZero), RegScratch)
        code.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, RegScratch, WasmProbePageBytes)
        last := total_frame - (total_frame % WasmProbePageBytes)
        code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, RegScratch, -last)
        code.enc.Jcc(masm_x64.Cond.Ge, probe)
        neg_tf := -total_frame
        code.enc.Lea(masm_x64.Width.W64, RegScratch, MemOff(masm_x64.Gpr.Rsp, neg_tf))
        code.enc.TestMR(masm_x64.Width.W32, masm_x64.Mem.At(RegScratch), RegScratch)
    }
    code.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rsp, total_frame)
    EmitStubSaveCalleeRegs(mut code.enc, win64)

    // 2. Capture C-ABI arguments `(ctx, target_pc, arg_buf)` before loading Wasm param registers.
    arg_ctx := if win64 { masm_x64.Gpr.Rcx } else { masm_x64.Gpr.Rdi }
    arg_pc := if win64 { masm_x64.Gpr.Rdx } else { masm_x64.Gpr.Rsi }
    arg_buf := if win64 { masm_x64.Gpr.R8 } else { masm_x64.Gpr.Rdx }
    off_arg_buf := if win64 { StubWin64ArgBuf } else { StubSysVArgBuf }
    off_target_pc := if win64 { StubWin64TargetPc } else { StubSysVTargetPc }

    code.enc.MovRR(masm_x64.Width.W64, RegVmCtx, arg_ctx)
    code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off_target_pc), arg_pc)
    code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off_arg_buf), arg_buf)
    // `r10` holds `arg_buf` during argument unpacking (`r10` is disjoint from all Wasm param regs!).
    code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R10, arg_buf)

    // Clear `[r12 + OffVmTrapCode] = 0` and cache `rbx = [r12 + OffVmMem0Base]`.
    code.enc.MovMI(masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)
    code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))

    // 3. Unpack `arg_buf[0..params.Len()]` into Wasm stack overflow slots and Wasm param registers.
    for i in 0..abi.params.Len() {
        p := abi.params[i]
        src_off := Trunc[i32](i) * WasmArgSlotBytes
        src := MemOff(masm_x64.Gpr.R10, src_off)
        match p.kind {
            .Overflow {
                dst_off := Trunc[i32](p.overflow_idx) * WasmArgSlotBytes
                dst := MemOff(masm_x64.Gpr.Rsp, dst_off)
                code.enc.SseLoad(masm_x64.VecMove.Movdqu, XmmScratch, src)
                code.enc.SseStore(masm_x64.VecMove.Movdqu, dst, XmmScratch)
            }
            .Gpr {
                w := if p.val_type == wasm.ValType.I32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
                code.enc.MovRM(w, p.gpr, src)
            }
            .Xmm {
                match p.val_type {
                    .F32 { code.enc.SseLoad(masm_x64.VecMove.Movss, p.xmm, src) }
                    .F64 { code.enc.SseLoad(masm_x64.VecMove.Movsd, p.xmm, src) }
                    _ { code.enc.SseLoad(masm_x64.VecMove.Movdqu, p.xmm, src) }
                }
            }
        }
    }

    // 4. Invoke the target Wasm function via `r11`.
    code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegFp, off_target_pc))
    code.CallR(RegScratch)

    // 5. Check `[r12 + OffVmTrapCode]` (on the returning `r12` to catch top-level cross-instance tail-call traps!).
    trapped := code.enc.NewLabel()
    epilogue := code.enc.NewLabel()
    code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)
    code.enc.Jcc(masm_x64.Cond.Ne, trapped)

    // 6. Normal return: pack all Wasm return values back into `arg_buf[0..results.Len()]`.
    if abi.results.Len() > 0 {
        code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, MemOff(RegFp, off_arg_buf))
        if abi.result_overflow_slots > 0 {
            code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmRetBuf))
        }
        for i in 0..abi.results.Len() {
            rl := abi.results[i]
            dst_off := Trunc[i32](i) * WasmArgSlotBytes
            dst_hi := dst_off + OffValHi
            dst := MemOff(masm_x64.Gpr.R10, dst_off)
            match rl.kind {
                .Gpr {
                    if rl.val_type == wasm.ValType.I32 {
                        code.enc.MovRR(masm_x64.Width.W32, rl.gpr, rl.gpr)
                    }
                    code.enc.MovMR(masm_x64.Width.W64, dst, rl.gpr)
                    code.enc.MovMI(masm_x64.Width.W64, MemOff(masm_x64.Gpr.R10, dst_hi), 0)
                }
                .Xmm {
                    match rl.val_type {
                        .F32 {
                            code.enc.MovMI(masm_x64.Width.W64, dst, 0)
                            code.enc.SseStore(masm_x64.VecMove.Movss, dst, rl.xmm)
                            code.enc.MovMI(masm_x64.Width.W64, MemOff(masm_x64.Gpr.R10, dst_hi), 0)
                        }
                        .F64 {
                            code.enc.SseStore(masm_x64.VecMove.Movsd, dst, rl.xmm)
                            code.enc.MovMI(masm_x64.Width.W64, MemOff(masm_x64.Gpr.R10, dst_hi), 0)
                        }
                        _ {
                            code.enc.SseStore(masm_x64.VecMove.Movdqu, dst, rl.xmm)
                        }
                    }
                }
                .Overflow {
                    ovf_off := Trunc[i32](rl.overflow_idx) * WasmArgSlotBytes
                    code.enc.SseLoad(masm_x64.VecMove.Movdqu, XmmScratch, MemOff(RegScratch, ovf_off))
                    code.enc.SseStore(masm_x64.VecMove.Movdqu, dst, XmmScratch)
                }
            }
        }
    }
    code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
    code.enc.Jmp(epilogue)

    // Trap path: return non-zero `trap_code` in `rax` and clear `[r12 + OffVmTrapCode]`.
    code.enc.Bind(trapped)
    code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, MemOff(RegVmCtx, OffVmTrapCode))
    code.enc.MovMI(masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)

    // 7. Restore callee-saved registers and return to C-ABI caller.
    code.enc.Bind(epilogue)
    EmitStubRestoreCalleeRegs(mut code.enc, win64)
    code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.At(RegFp))
    code.enc.PopR(RegFp)
    code.enc.Ret()

    return try FinalizeStub(a, mut code, Trunc[u32](total_frame), 0)
}

// --- 2. Wasm -> JS/Host Import Bridge ---

/// Emits a compiled Wasm-to-host import bridge for imported function `import_idx` with signature `ft`.
/// Entered using the frozen direct Wasm-to-Wasm register/stack ABI, packs all arguments into `[r12 + OffVmRetBuf]`,
/// invokes C-ABI `[r12 + OffVmHelpersPtr + OffHelperCallImport](ctx, import_idx, ret_buf, ret_buf)`, reloads
/// `rbx = [r12 + OffVmMem0Base]`, and unpacks return values into Wasm return registers on non-trap exit.
export EmitWasmImportBridge(
    a: &Arena,
    ft: &wasm.FuncType,
    import_idx: u32,
    opts: StubOptions,
): WasmCompileError!CompiledWasmFunc from a {
    win64 := opts.target_os == TargetOs.Windows
    abi := ComputeFuncAbi(a, ft.params.Items(), ft.results.Items()) else { fail OomErr() }
    desc := masm.Descriptor(layout.FrameKindWasm, opts.code_index & layout.DescriptorIndexMask) else {
        fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "invalid FrameKindWasm descriptor in import bridge")
    }

    var code := masm_x64.Asm.NewFor(a, opts.features)
    // 1. Establish FrameKindWasm frame (`[rbp - 8] = desc`, `sub rsp, 40` -> 16B aligned + 32B Win64 shadow space).
    code.enc.PushR(RegFp)
    code.enc.MovRR(masm_x64.Width.W64, RegFp, masm_x64.Gpr.Rsp)
    code.enc.PushImm32(masm_x64.RelocKind.Imm32CodeObject, Trunc[i32](desc))
    code.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rsp, ImportBridgeFrameBytes)

    // 2. Pack all incoming Wasm parameters into `[r12 + OffVmRetBuf]` (using `r10`, disjoint from Wasm param regs!).
    code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, MemOff(RegVmCtx, OffVmRetBuf))
    for i in 0..abi.params.Len() {
        p := abi.params[i]
        dst_off := Trunc[i32](i) * WasmArgSlotBytes
        dst_hi := dst_off + OffValHi
        dst := MemOff(masm_x64.Gpr.R10, dst_off)
        match p.kind {
            .Gpr {
                if p.val_type == wasm.ValType.I32 {
                    code.enc.MovRR(masm_x64.Width.W32, RegScratch, p.gpr)
                    code.enc.MovMR(masm_x64.Width.W64, dst, RegScratch)
                } else {
                    code.enc.MovMR(masm_x64.Width.W64, dst, p.gpr)
                }
                code.enc.MovMI(masm_x64.Width.W64, MemOff(masm_x64.Gpr.R10, dst_hi), 0)
            }
            .Xmm {
                match p.val_type {
                    .F32 {
                        code.enc.MovMI(masm_x64.Width.W64, dst, 0)
                        code.enc.SseStore(masm_x64.VecMove.Movss, dst, p.xmm)
                        code.enc.MovMI(masm_x64.Width.W64, MemOff(masm_x64.Gpr.R10, dst_hi), 0)
                    }
                    .F64 {
                        code.enc.SseStore(masm_x64.VecMove.Movsd, dst, p.xmm)
                        code.enc.MovMI(masm_x64.Width.W64, MemOff(masm_x64.Gpr.R10, dst_hi), 0)
                    }
                    _ {
                        code.enc.SseStore(masm_x64.VecMove.Movdqu, dst, p.xmm)
                    }
                }
            }
            .Overflow {
                src_off := OffCallerOverflowBase + Trunc[i32](p.overflow_idx) * WasmArgSlotBytes
                code.enc.SseLoad(masm_x64.VecMove.Movdqu, XmmScratch, MemOff(RegFp, src_off))
                code.enc.SseStore(masm_x64.VecMove.Movdqu, dst, XmmScratch)
            }
        }
    }

    // 3. Call C-ABI `helpers.call_import(ctx: r12, import_idx: u32, arg_buf: r10, ret_buf: r10)`.
    if win64 {
        code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegVmCtx)
        code.enc.MovImm64(masm_x64.Gpr.Rdx, Cast[i64](import_idx))
        code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Gpr.R10)
        code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.R10)
    } else {
        code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegVmCtx)
        code.enc.MovImm64(masm_x64.Gpr.Rsi, Cast[i64](import_idx))
        code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.R10)
        code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R10)
    }
    code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmHelpersPtr))
    code.CallM(MemOff(RegScratch, OffHelperCallImport))

    // 4. Reload `rbx = [r12 + OffVmMem0Base]` and skip return unpack if `[r12 + OffVmTrapCode] != 0`.
    code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))
    epilogue := code.enc.NewLabel()
    code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)
    code.enc.Jcc(masm_x64.Cond.Ne, epilogue)

    // 5. Unpack results from `[r12 + OffVmRetBuf]` into Wasm return registers FIRST, then compact overflow results in place.
    if abi.results.Len() > 0 {
        code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, MemOff(RegVmCtx, OffVmRetBuf))
        // Load all register returns directly into Wasm return registers (`rax, rdx, rcx, rsi`, `xmm0..xmm3`) BEFORE
        // compacting overflow results into `ret_buf[0..]`, so `ret_buf[0..]` is never overwritten before it is read!
        for i in 0..abi.results.Len() {
            rl := abi.results[i]
            src_off := Trunc[i32](i) * WasmArgSlotBytes
            src := MemOff(masm_x64.Gpr.R10, src_off)
            match rl.kind {
                .Gpr {
                    w := if rl.val_type == wasm.ValType.I32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
                    code.enc.MovRM(w, rl.gpr, src)
                }
                .Xmm {
                    match rl.val_type {
                        .F32 { code.enc.SseLoad(masm_x64.VecMove.Movss, rl.xmm, src) }
                        .F64 { code.enc.SseLoad(masm_x64.VecMove.Movsd, rl.xmm, src) }
                        _ { code.enc.SseLoad(masm_x64.VecMove.Movdqu, rl.xmm, src) }
                    }
                }
                .Overflow {}
            }
        }
        // Compact overflow results in ascending order (`rl.overflow_idx <= i`, so never clobbers unread overflow slots;
        // uses `r10` and `XmmScratch = xmm15`, both disjoint from all Wasm return registers).
        for i in 0..abi.results.Len() {
            rl := abi.results[i]
            if rl.kind != AbiLocKind.Overflow {
                continue
            }
            src_off := Trunc[i32](i) * WasmArgSlotBytes
            dst_off := Trunc[i32](rl.overflow_idx) * WasmArgSlotBytes
            if src_off != dst_off {
                code.enc.SseLoad(masm_x64.VecMove.Movdqu, XmmScratch, MemOff(masm_x64.Gpr.R10, src_off))
                code.enc.SseStore(masm_x64.VecMove.Movdqu, MemOff(masm_x64.Gpr.R10, dst_off), XmmScratch)
            }
        }
    }

    code.enc.Bind(epilogue)
    code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.At(RegFp))
    code.enc.PopR(RegFp)
    code.enc.Ret()

    return try FinalizeStub(a, mut code, Trunc[u32](ImportBridgeFrameBytes), import_idx)
}

// --- 3. Specialized Zero-Overhead Fast JS -> Wasm Wrapper (0..4 Scalar Args, 0..1 Scalar Result) ---

/// Returns true iff `ft` is eligible for `EmitFastJsToWasmWrapper` (0..4 `i32`/`f32`/`f64` params, 0..1 `i32`/`f32`/`f64` result).
export IsFastJsWrapperEligible(ft: &wasm.FuncType): bool {
    if ft.params.Len() > 4 || ft.results.Len() > 1 {
        return false
    }
    for vt in ft.params.Items() {
        if vt != wasm.ValType.I32 && vt != wasm.ValType.F32 && vt != wasm.ValType.F64 {
            return false
        }
    }
    for vt in ft.results.Items() {
        if vt != wasm.ValType.I32 && vt != wasm.ValType.F32 && vt != wasm.ValType.F64 {
            return false
        }
    }
    return true
}

/// Emits a specialized fast JS-to-Wasm wrapper for hot 0..4 scalar (`i32`/`f32`/`f64`) signatures.
/// C-ABI signature: `fn(ctx: *WasmVmCtx, target_pc: u64, argc: u64, argv: *word.Value) -> word.Value`.
/// Directly unboxes NaN-boxed `Int32`/`Float64` JS arguments into Wasm registers, invokes `target_pc`,
/// and NaN-boxes the scalar return value (`word.Undefined` for void, `word.Exc` on Wasm trap,
/// `word.Fallback` if `argc < params.Len()` or any argument requires full JS `ToInt32`/`ToNumber` coercion).
export EmitFastJsToWasmWrapper(
    a: &Arena,
    ft: &wasm.FuncType,
    opts: StubOptions,
): WasmCompileError!CompiledWasmFunc from a {
    if !IsFastJsWrapperEligible(ft) {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "signature not eligible for fast JS wrapper")
    }
    win64 := opts.target_os == TargetOs.Windows
    abi := ComputeFuncAbi(a, ft.params.Items(), ft.results.Items()) else { fail OomErr() }
    total_frame := if win64 { StubWin64FixedBytes } else { StubSysVFixedBytes }

    var code := masm_x64.Asm.NewFor(a, opts.features)
    code.enc.PushR(RegFp)
    code.enc.MovRR(masm_x64.Width.W64, RegFp, masm_x64.Gpr.Rsp)
    code.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rsp, total_frame)
    EmitStubSaveCalleeRegs(mut code.enc, win64)

    // C-ABI incoming args: `(ctx, target_pc, argc, argv)`.
    arg_ctx := if win64 { masm_x64.Gpr.Rcx } else { masm_x64.Gpr.Rdi }
    arg_pc := if win64 { masm_x64.Gpr.Rdx } else { masm_x64.Gpr.Rsi }
    arg_argc := if win64 { masm_x64.Gpr.R8 } else { masm_x64.Gpr.Rdx }
    arg_argv := if win64 { masm_x64.Gpr.R9 } else { masm_x64.Gpr.Rcx }
    off_saved_ctx := if win64 { StubWin64ArgBuf } else { StubSysVArgBuf }
    off_target_pc := if win64 { StubWin64TargetPc } else { StubSysVTargetPc }

    fallback := code.enc.NewLabel()
    trapped := code.enc.NewLabel()
    epilogue := code.enc.NewLabel()

    // Move `ctx -> r12`, save original `ctx` and `target_pc`, move `argv -> r10`, check `argc >= params.Len()`.
    code.enc.MovRR(masm_x64.Width.W64, RegVmCtx, arg_ctx)
    code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off_saved_ctx), arg_ctx)
    code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off_target_pc), arg_pc)
    if abi.params.Len() > 0 {
        code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, arg_argc, Trunc[i32](abi.params.Len()))
        code.enc.Jcc(masm_x64.Cond.B, fallback)
        code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R10, arg_argv)
    }

    // Unbox each NaN-boxed `word.Value` directly into its frozen Wasm param register (`rax` is free scratch!).
    for i in 0..abi.params.Len() {
        p := abi.params[i]
        arg_off := Trunc[i32](i) * 8
        code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, MemOff(masm_x64.Gpr.R10, arg_off))
        if p.val_type == wasm.ValType.I32 {
            // Fast path: check upper 32 bits == `word.HiInt32` (`0xFFF9_0000`).
            code.enc.MovRR(masm_x64.Width.W64, RegScratch, masm_x64.Gpr.Rax)
            code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, RegScratch, 32)
            code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, RegScratch, Trunc[i32](word.HiInt32))
            code.enc.Jcc(masm_x64.Cond.Ne, fallback)
            code.enc.MovRR(masm_x64.Width.W32, p.gpr, masm_x64.Gpr.Rax)
        } else {
            // Fast path for `f32`/`f64`: accept both boxed Double (`< word.DoubleLimit`) and boxed Int32!
            is_int := code.enc.NewLabel()
            unboxed := code.enc.NewLabel()
            code.enc.MovImm64(RegScratch, Trunc[i64](word.DoubleLimit))
            code.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, RegScratch)
            code.enc.Jcc(masm_x64.Cond.Ae, is_int)
            code.enc.MovdXR(masm_x64.Width.W64, p.xmm, masm_x64.Gpr.Rax)
            if p.val_type == wasm.ValType.F32 {
                code.enc.SseRR(masm_x64.VecOp.Cvtsd2ss, p.xmm, p.xmm)
            }
            code.enc.Jmp(unboxed)

            code.enc.Bind(is_int)
            code.enc.MovRR(masm_x64.Width.W64, RegScratch, masm_x64.Gpr.Rax)
            code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, RegScratch, 32)
            code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, RegScratch, Trunc[i32](word.HiInt32))
            code.enc.Jcc(masm_x64.Cond.Ne, fallback)
            code.enc.SseRR(masm_x64.VecOp.Xorpd, p.xmm, p.xmm)
            if p.val_type == wasm.ValType.F32 {
                code.enc.Cvtsi2ss(masm_x64.Width.W32, p.xmm, masm_x64.Gpr.Rax)
            } else {
                code.enc.Cvtsi2sdXR(masm_x64.Width.W32, p.xmm, masm_x64.Gpr.Rax)
            }
            code.enc.Bind(unboxed)
        }
    }

    // Clear trap_code, load mem0_base, call target Wasm function.
    code.enc.MovMI(masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)
    code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))
    code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegFp, off_target_pc))
    code.CallR(RegScratch)

    // Check trap on returning `r12`.
    code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)
    code.enc.Jcc(masm_x64.Cond.Ne, trapped)

    // Box scalar return value into NaN-boxed `word.Value` (`rax`).
    if abi.results.Len() == 0 {
        code.enc.MovImm64(masm_x64.Gpr.Rax, Trunc[i64](word.Undefined))
    } else {
        rv := abi.results[0].val_type
        if rv == wasm.ValType.I32 {
            code.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
            code.enc.MovImm64(RegScratch, Trunc[i64](word.DoubleLimit))
            code.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W64, masm_x64.Gpr.Rax, RegScratch)
        } else {
            if rv == wasm.ValType.F32 {
                code.enc.SseRR(masm_x64.VecOp.Cvtss2sd, masm_x64.Xmm.X0, masm_x64.Xmm.X0)
            }
            // V1 NaN canonicalization: any NaN boxes to `word.CanonicalNaN`.
            is_nan := code.enc.NewLabel()
            code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, masm_x64.Xmm.X0, masm_x64.Xmm.X0)
            code.enc.Jcc(masm_x64.Cond.P, is_nan)
            code.enc.MovdRX(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Xmm.X0)
            code.enc.Jmp(epilogue)
            code.enc.Bind(is_nan)
            code.enc.MovImm64(masm_x64.Gpr.Rax, Trunc[i64](word.CanonicalNaN))
        }
    }
    code.enc.Jmp(epilogue)

    code.enc.Bind(trapped)
    // Forward trap code from returning `r12` (handles cross-instance tail-call traps!) to original `ctx.trap_code`.
    code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmTrapCode))
    code.enc.MovMI(masm_x64.Width.W64, MemOff(RegVmCtx, OffVmTrapCode), 0)
    code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, MemOff(RegFp, off_saved_ctx))
    code.enc.MovMR(masm_x64.Width.W64, MemOff(masm_x64.Gpr.R10, OffVmTrapCode), RegScratch)
    code.enc.MovImm64(masm_x64.Gpr.Rax, Trunc[i64](word.Exc))
    code.enc.Jmp(epilogue)

    code.enc.Bind(fallback)
    code.enc.MovImm64(masm_x64.Gpr.Rax, Trunc[i64](word.Fallback))

    code.enc.Bind(epilogue)
    EmitStubRestoreCalleeRegs(mut code.enc, win64)
    code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.At(RegFp))
    code.enc.PopR(RegFp)
    code.enc.Ret()

    return try FinalizeStub(a, mut code, Trunc[u32](total_frame), 0)
}
