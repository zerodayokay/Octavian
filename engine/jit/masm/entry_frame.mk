// Why: Entering compiled JS code from Mk requires a trampoline stub that saves callee-saved registers, links an `EntryRecord` and `NativeMarker`, activates `cx`, and restores state on return.
// What: `EntryUnwind`, `Frame.EntryRoute`, `Frame.EntryRouteWin64Unwind`, and `Frame.EntryRouteGprOnlyWin64Unwind`.
// How: Allocates a fixed stack frame (`EntryRecord` plus optional `xmm6..xmm15` saves), publishes `NativeMarker` and `EntryRecord` links before calling the compiled entry, and restores registers and links on value, `EXC`, or `TERM`.

import layout
import oct_heap.word
import masm_x64

/// Win64 unwind operation ends for the entry stub, relative to the entry.
export struct EntryUnwind {
    /// The bytes subtracted from rsp for the fixed allocation.
    export stack_bytes: int
    /// Offset just after the instruction subtracting the fixed allocation.
    export allocation: int
    /// Ends of the GPR saves, in layout order rbx, rbp, rdi, rsi, r12 through r15. Zero for a register the
    /// ABI does not save (rdi and rsi under SysV, whose record holds only rbx, rbp and r12 through r15).
    export gpr: [8]int
    /// Ends of the ten XMM saves, in layout order xmm6 through xmm15.
    export xmm: [10]int
    /// Offset of the single call's return PC, relative to the entry.
    export call_return: int
}

/// Emits the C-to-JIT entry route under Win64 or SysV. The stub's ABI is (cx, env, code address, Lumen frame offset).
/// The caller reserved the native marker immediately below the Lumen frame.
/// It has an entry record in place of the JS descriptor/depth prologue. Entry is held until platform first-use gates.
export Frame.EntryRoute(code: mut masm_x64.Asm, win64: bool) {
    _ = EntryRouteUnwind(code, win64, true)
}

/// Emits the Win64 entry route and returns the operation offsets for its unwind record.
export Frame.EntryRouteWin64Unwind(code: mut masm_x64.Asm): EntryUnwind {
    return EntryRouteUnwind(code, true, true)
}

/// Emits the SysV entry route and returns the operation offsets for its `.eh_frame` FDE.
/// SysV has no callee-saved XMM, so the one route serves both the full (Helios) and GPR-only (Glint) slots.
export Frame.EntryRouteSysVUnwind(code: mut masm_x64.Asm): EntryUnwind {
    return EntryRouteUnwind(code, false, false)
}

/// Emits the lightweight GPR-only Win64 entry route for targets that do not clobber `xmm6..xmm15` (such as Glint),
/// omitting the 320-byte XMM save/restore traffic while preserving the identical 56-byte `EntryRecord` prefix.
export Frame.EntryRouteGprOnlyWin64Unwind(code: mut masm_x64.Asm): EntryUnwind {
    return EntryRouteUnwind(code, true, false)
}

EntryRouteUnwind(code: mut masm_x64.Asm, win64: bool, save_xmm: bool): EntryUnwind {
    var e := mut code.enc
    start := e.Offset()
    record_base := if win64 { ShimShadowBytes } else { 0 }
    record_bytes := if win64 {
        if save_xmm { layout.EntryWin64Bytes } else { layout.EntryWin64Xmm6 }
    } else {
        layout.EntrySysVBytes
    }
    // Incoming rsp is 8 mod 16. The adjustment aligns the record, the call and (when save_xmm) the Win64 XMM saves.
    reserve := record_base + record_bytes + FrameResidue
    e.AluRI(AluOp.Sub, Width.W64, Gpr.Rsp, Trunc[i32](reserve))
    allocation := e.Offset() - start
    gpr := EntryGprs(e, win64, record_base, false, start)
    var xmm: [10]int = [0; 10]
    if win64 && save_xmm {
        xmm = EntryXmms(e, record_base, false, start)
    }
    // Win64 unwind ends the prologue at the last save. Rbp is the generated frame-chain terminator;
    // the platform unwinder uses rsp and the save slots for this fixed-sized allocation.
    // Argument 0 and 1 carry the two addresses derived from the live mut Env.
    c := if win64 { Gpr.Rcx } else { Gpr.Rdi }
    env := if win64 { Gpr.Rdx } else { Gpr.Rsi }
    target := if win64 { Gpr.R8 } else { Gpr.Rdx }
    fp := if win64 { Gpr.R9 } else { Gpr.Rcx }
    e.MovRR(Width.W64, Gpr.R15, c)
    e.MovRM(Width.W64, Gpr.R14, EntryMem(Gpr.R15, layout.CxCageBase))
    e.MovRM(Width.W64, Gpr.Rbx, EntryMem(Gpr.R15, layout.CxVmBase))
    e.AluRR(AluOp.Add, Width.W64, Gpr.Rbx, fp)
    e.Lea(Width.W64, Gpr.Rbp, EntryMem(Gpr.Rsp, record_base))
    e.MovMR(Width.W64, EntryMem(Gpr.Rbp, layout.EntryStartRbp), Gpr.Rbp)
    e.MovMR(Width.W64, EntryMem(Gpr.Rbp, layout.EntryEnv), env)
    EntryMove(e, layout.CxVmSp, layout.EntryCallerVmSp, false)
    EntryMove(e, layout.CxEntryTop, layout.EntryPrevEntryTop, false)
    EntryMove(e, layout.CxExitFp, layout.EntryPrevExitFp, false)
    EntryMove(e, layout.CxExitPc, layout.EntryPrevExitPc, false)
    EntryMove(e, layout.CxRealm, layout.EntryCallerRealm, false)
    // The target may safepoint in its prologue. Pair the marker and record before publishing the record link.
    e.MovMR(Width.W64, EntryMem(Gpr.Rbx, layout.NativeMarkerReturnFromLumen), Gpr.Rbp)
    e.MovMR(Width.W64, EntryMem(Gpr.R15, layout.CxEntryTop), Gpr.Rbp)

    code.CallR(target)

    // Every compiled exit preserves r15 (the live Cx) and returns to the call with rsp restored.
    // Read the record from rsp so the saved rbp can be restored independently of the callee.
    e = mut code.enc
    call_return := e.Offset() - start
    slow := e.NewLabel()
    tail := e.NewLabel()
    e.AluRI(AluOp.Cmp, Width.W64, Gpr.Rax, Trunc[i32](word.Exc))
    e.JccRelax(Cond.Ae, slow)
    e.Bind(tail)
    EntryMove(e, layout.CxExitFp, record_base + layout.EntryPrevExitFp, true)
    EntryMove(e, layout.CxExitPc, record_base + layout.EntryPrevExitPc, true)
    EntryMove(e, layout.CxEntryTop, record_base + layout.EntryPrevEntryTop, true)
    if win64 && save_xmm {
        _ = EntryXmms(e, record_base, true, start)
    }
    _ = EntryGprs(e, win64, record_base, true, start)
    // Win64 epilogue scanning starts at this add, after the fixed-slot register restores.
    e.AluRI(AluOp.Add, Width.W64, Gpr.Rsp, Trunc[i32](reserve))
    e.Ret()

    e.Bind(slow)
    EntryMove(e, layout.CxVmSp, record_base + layout.EntryCallerVmSp, true)
    EntryMove(e, layout.CxRealm, record_base + layout.EntryCallerRealm, true)
    e.JmpRelax(tail)
    return EntryUnwind(stack_bytes: reserve, allocation: allocation, gpr: gpr, xmm: xmm, call_return: call_return)
}

EntryMem(r: Gpr, disp: int): Mem {
    return Mem.Plus(r, Trunc[i32](disp))
}

// Copy one link word between the record and the active Cx, keeping all ABI arguments and rax intact.
EntryMove(e: mut masm_x64.Enc, cx_off: int, record_off: int, restore: bool) {
    c := EntryMem(Gpr.R15, cx_off)
    base := if restore { Gpr.Rsp } else { Gpr.Rbp }
    r := EntryMem(base, record_off)
    (src, dst) := if restore { (src: r, dst: c) } else { (src: c, dst: r) }
    e.MovRM(Width.W64, Gpr.R11, src)
    e.MovMR(Width.W64, dst, Gpr.R11)
}

EntryGprs(e: mut masm_x64.Enc, win64: bool, base: int, restore: bool, start: int): [8]int {
    if win64 {
        return [
            EntryGpr(e, base + layout.EntryWin64Rbx, Gpr.Rbx, restore) - start,
            EntryGpr(e, base + layout.EntryWin64Rbp, Gpr.Rbp, restore) - start,
            EntryGpr(e, base + layout.EntryWin64Rdi, Gpr.Rdi, restore) - start,
            EntryGpr(e, base + layout.EntryWin64Rsi, Gpr.Rsi, restore) - start,
            EntryGpr(e, base + layout.EntryWin64R12, Gpr.R12, restore) - start,
            EntryGpr(e, base + layout.EntryWin64R13, Gpr.R13, restore) - start,
            EntryGpr(e, base + layout.EntryWin64R14, Gpr.R14, restore) - start,
            EntryGpr(e, base + layout.EntryWin64R15, Gpr.R15, restore) - start,
        ]
    }
    rbx := EntryGpr(e, base + layout.EntrySysVRbx, Gpr.Rbx, restore) - start
    rbp := EntryGpr(e, base + layout.EntrySysVRbp, Gpr.Rbp, restore) - start
    r12 := EntryGpr(e, base + layout.EntrySysVR12, Gpr.R12, restore) - start
    r13 := EntryGpr(e, base + layout.EntrySysVR13, Gpr.R13, restore) - start
    r14 := EntryGpr(e, base + layout.EntrySysVR14, Gpr.R14, restore) - start
    r15 := EntryGpr(e, base + layout.EntrySysVR15, Gpr.R15, restore) - start
    // rdi and rsi are caller-saved under SysV and have no record slot.
    return [rbx, rbp, 0, 0, r12, r13, r14, r15]
}

EntryGpr(e: mut masm_x64.Enc, offset: int, r: Gpr, restore: bool): int {
    m := EntryMem(Gpr.Rsp, offset)
    if restore {
        e.MovRM(Width.W64, r, m)
    } else {
        e.MovMR(Width.W64, m, r)
    }
    return e.Offset()
}

EntryXmms(e: mut masm_x64.Enc, base: int, restore: bool, start: int): [10]int {
    regs := [masm_x64.Xmm.X6, masm_x64.Xmm.X7, masm_x64.Xmm.X8, masm_x64.Xmm.X9, masm_x64.Xmm.X10, masm_x64.Xmm.X11,
        masm_x64.Xmm.X12, masm_x64.Xmm.X13, masm_x64.Xmm.X14, masm_x64.Xmm.X15]
    var ends: [10]int = [0; 10]
    for i in 0..regs.Len() {
        m := EntryMem(Gpr.Rsp, base + layout.EntryWin64Xmm6 + i * layout.EntryXmmBytes)
        if restore {
            e.SseLoad(masm_x64.VecMove.Movdqa, regs[i], m)
        } else {
            e.SseStore(masm_x64.VecMove.Movdqa, m, regs[i])
        }
        ends[i] = e.Offset() - start
    }
    return ends
}
