// Cycle-safe parallel move resolver (`o2_pmove.mk`) for Helios-Wasm O2:
// resolves arbitrary register-to-register, register-to-spill, spill-to-register, and spill-to-spill
// permutations and cycles (including 16-byte aligned `V128` moves) with ZERO clobbers!
// Pure GPR cycles break in `RegScratch` (`r11`); pure XMM cycles break in `XmmScratch` (`xmm15`);
// cycles touching memory break in `[rbp + OffO2ScratchE]` (8B) or `[rbp + OffO2ScratchD]` (16B).
// 100% pure safe Mk (zero unsafe).

import masm_x64
import oct_platform.cpu
import wasm_ir

/// Storage class of one source or destination operand in a `ParallelMove`.
export enum MoveLocKind: u8 {
    /// General-purpose register (`gpr`).
    Gpr
    /// XMM register (`xmm`).
    Xmm
    /// 8-byte memory slot `[gpr + off]` (scalar `I32`/`I64`/`F32`/`F64`/`Ref`).
    Mem8
    /// 16-byte aligned memory slot `[gpr + off]` (`V128`, accessed with `Movdqa`/`Vmovdqa`).
    Mem16
    /// 16-byte unaligned memory slot `[gpr + off]` (`V128` in caller overflow or `ret_buf`, `Movdqu`/`Vmovdqu`).
    Mem16U
}

/// One concrete location participating in a parallel move.
export struct MoveLoc {
    /// Storage kind.
    export kind: MoveLocKind
    /// Register (for `Gpr`) or base register (for `Mem8`/`Mem16`/`Mem16U`).
    export gpr: masm_x64.Gpr
    /// XMM register (for `Xmm`).
    export xmm: masm_x64.Xmm
    /// Signed byte displacement from `gpr` (for memory operands).
    export off: i32
}

/// One directed copy `dst <- src` of type `ty` inside a simultaneous parallel-move set.
export struct ParallelMove {
    /// Source location.
    export src: MoveLoc
    /// Destination location (all destinations in one `EmitParallelMoves` call must be distinct).
    export dst: MoveLoc
    /// Value type governing move width (`I32`, `I64`, `F32`, `F64`, `V128`, `Ref`).
    export ty: wasm_ir.IrType
}

/// Constructs a GPR `MoveLoc`.
export MoveLoc.OfGpr(r: masm_x64.Gpr): MoveLoc {
    return MoveLoc(kind: MoveLocKind.Gpr, gpr: r, xmm: masm_x64.Xmm.X0, off: 0)
}

/// Constructs an XMM `MoveLoc`.
export MoveLoc.OfXmm(x: masm_x64.Xmm): MoveLoc {
    return MoveLoc(kind: MoveLocKind.Xmm, gpr: masm_x64.Gpr.Rax, xmm: x, off: 0)
}

/// Constructs an 8-byte memory `MoveLoc` at `[base + off]`.
export MoveLoc.OfMem8(base: masm_x64.Gpr, off: i32): MoveLoc {
    return MoveLoc(kind: MoveLocKind.Mem8, gpr: base, xmm: masm_x64.Xmm.X0, off: off)
}

/// Constructs a 16-byte aligned memory `MoveLoc` at `[base + off]`.
export MoveLoc.OfMem16(base: masm_x64.Gpr, off: i32): MoveLoc {
    return MoveLoc(kind: MoveLocKind.Mem16, gpr: base, xmm: masm_x64.Xmm.X0, off: off)
}

/// Constructs a 16-byte unaligned memory `MoveLoc` at `[base + off]`.
export MoveLoc.OfMem16U(base: masm_x64.Gpr, off: i32): MoveLoc {
    return MoveLoc(kind: MoveLocKind.Mem16U, gpr: base, xmm: masm_x64.Xmm.X0, off: off)
}

/// Converts an `O2ValLoc` into a `MoveLoc`, returning `none` if `loc.kind` is `None` or `ImmFolded`.
export ValLocToMoveLoc(loc: O2ValLoc): ?MoveLoc {
    return match loc.kind {
        .None | .ImmFolded { none }
        .Gpr { some(MoveLoc.OfGpr(loc.gpr)) }
        .PinnedMem0Base { some(MoveLoc.OfGpr(RegMem0Base)) }
        .Xmm { some(MoveLoc.OfXmm(loc.xmm)) }
        .Spill8 { some(MoveLoc.OfMem8(RegFp, loc.rbp_off)) }
        .Spill16 { some(MoveLoc.OfMem16(RegFp, loc.rbp_off)) }
    }
}

/// Returns true iff `a` and `b` denote the same physical register or memory home.
export MoveLocsAlias(a: MoveLoc, b: MoveLoc): bool {
    if a.kind == MoveLocKind.Gpr || b.kind == MoveLocKind.Gpr {
        return a.kind == MoveLocKind.Gpr && b.kind == MoveLocKind.Gpr && a.gpr == b.gpr
    }
    if a.kind == MoveLocKind.Xmm || b.kind == MoveLocKind.Xmm {
        return a.kind == MoveLocKind.Xmm && b.kind == MoveLocKind.Xmm && a.xmm == b.xmm
    }
    return a.gpr == b.gpr && a.off == b.off
}

// Returns true iff `loc` is a memory location.
MoveLocIsMem(loc: MoveLoc): bool {
    return loc.kind == MoveLocKind.Mem8 || loc.kind == MoveLocKind.Mem16 || loc.kind == MoveLocKind.Mem16U
}

// Returns true iff any active move in `pending` reads from `loc`.
IsSrcInPending(pending: []ParallelMove, loc: MoveLoc): bool {
    for i in 0..pending.Len() {
        if MoveLocsAlias(pending[i].src, loc) {
            return true
        }
    }
    return false
}

// Returns true iff the cycle reachable from `pending[start_i]` involves any memory operand.
CycleInvolvesMem(pending: []ParallelMove, start_i: int): bool {
    var cur := start_i
    for _ in 0..pending.Len() {
        m := pending[cur]
        if MoveLocIsMem(m.src) || MoveLocIsMem(m.dst) {
            return true
        }
        var next := -1
        for j in 0..pending.Len() {
            if MoveLocsAlias(pending[j].src, m.dst) {
                next = j
                break
            }
        }
        if next < 0 || next == start_i {
            break
        }
        cur = next
    }
    return false
}

// Emits a single vector load using VEX (`vmov*`) on AVX or legacy SSE (`mov*`) otherwise.
EmitPMoveVecLoad(enc: mut masm_x64.Enc, use_avx: bool, mv: masm_x64.VecMove, dst: masm_x64.Xmm, m: masm_x64.Mem) {
    if use_avx {
        enc.VexLoad(mv, masm_x64.VecLen.L128, dst, m)
    } else {
        enc.SseLoad(mv, dst, m)
    }
}

// Emits a single vector store using VEX (`vmov*`) on AVX or legacy SSE (`mov*`) otherwise.
EmitPMoveVecStore(enc: mut masm_x64.Enc, use_avx: bool, mv: masm_x64.VecMove, m: masm_x64.Mem, src: masm_x64.Xmm) {
    if use_avx {
        enc.VexStore(mv, masm_x64.VecLen.L128, m, src)
    } else {
        enc.SseStore(mv, m, src)
    }
}

// Emits a single vector register copy using VEX (`vmovaps`) on AVX or legacy SSE (`movaps`) otherwise.
EmitPMoveVecCopy(enc: mut masm_x64.Enc, use_avx: bool, dst: masm_x64.Xmm, src: masm_x64.Xmm) {
    if dst == src {
        return
    }
    if use_avx {
        enc.VexMov(masm_x64.VecMove.Movaps, masm_x64.VecLen.L128, dst, src)
    } else {
        enc.SseMov(masm_x64.VecMove.Movaps, dst, src)
    }
}

// Selects the exact `VecMove` kind for a memory load/store of FP/V128 type `ty` at `loc`.
PMoveVecMemKind(loc: MoveLoc, ty: wasm_ir.IrType): masm_x64.VecMove {
    if ty == wasm_ir.IrType.F32 {
        return masm_x64.VecMove.Movss
    }
    if ty == wasm_ir.IrType.F64 {
        return masm_x64.VecMove.Movsd
    }
    return if loc.kind == MoveLocKind.Mem16 { masm_x64.VecMove.Movdqa } else { masm_x64.VecMove.Movdqu }
}

/// Emits one scalar or vector copy `dst <- src` using only `RegScratch` (`r11`) and `XmmScratch` (`xmm15`).
export EmitOneMove(
    enc: mut masm_x64.Enc,
    features: cpu.FeatureSet,
    src: MoveLoc,
    dst: MoveLoc,
    ty: wasm_ir.IrType,
) {
    if MoveLocsAlias(src, dst) {
        return
    }
    use_avx := features.Has(cpu.Feature.Avx)
    if O2IsXmmType(ty) {
        if src.kind == MoveLocKind.Xmm && dst.kind == MoveLocKind.Xmm {
            EmitPMoveVecCopy(enc, use_avx, dst.xmm, src.xmm)
            return
        }
        if src.kind == MoveLocKind.Xmm {
            EmitPMoveVecStore(enc, use_avx, PMoveVecMemKind(dst, ty), MemOff(dst.gpr, dst.off), src.xmm)
            return
        }
        if dst.kind == MoveLocKind.Xmm {
            EmitPMoveVecLoad(enc, use_avx, PMoveVecMemKind(src, ty), dst.xmm, MemOff(src.gpr, src.off))
            return
        }
        // Memory-to-memory FP/V128 copy via `XmmScratch`.
        EmitPMoveVecLoad(enc, use_avx, PMoveVecMemKind(src, ty), XmmScratch, MemOff(src.gpr, src.off))
        EmitPMoveVecStore(enc, use_avx, PMoveVecMemKind(dst, ty), MemOff(dst.gpr, dst.off), XmmScratch)
        return
    }

    w := if ty == wasm_ir.IrType.I32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
    if src.kind == MoveLocKind.Gpr && dst.kind == MoveLocKind.Gpr {
        enc.MovRR(w, dst.gpr, src.gpr)
        return
    }
    if src.kind == MoveLocKind.Gpr {
        enc.MovMR(w, MemOff(dst.gpr, dst.off), src.gpr)
        return
    }
    if dst.kind == MoveLocKind.Gpr {
        enc.MovRM(w, dst.gpr, MemOff(src.gpr, src.off))
        return
    }
    // Memory-to-memory GPR-class copy via `RegScratch`.
    enc.MovRM(w, RegScratch, MemOff(src.gpr, src.off))
    enc.MovMR(w, MemOff(dst.gpr, dst.off), RegScratch)
}

/// Resolves and emits an arbitrary set of simultaneous `ParallelMove`s (`dst <- src`) in `enc`,
/// handling arbitrary register/memory permutations and cycles without clobbering any live source!
export EmitParallelMoves(
    a: &Arena,
    enc: mut masm_x64.Enc,
    features: cpu.FeatureSet,
    moves: []ParallelMove,
): WasmCompileError!void {
    if moves.Len() == 0 {
        return
    }
    var pending := List[ParallelMove].New(a)
    for m in moves {
        if !MoveLocsAlias(m.src, m.dst) {
            pending.Push(m) else { fail OomErr() }
        }
    }
    for pending.Len() > 0 {
        // 1. Drain any ready move whose `dst` is not currently read by any other pending move.
        var ready := -1
        for i in 0..pending.Len() {
            if !IsSrcInPending(pending.Items(), pending[i].dst) {
                ready = i
                break
            }
        }
        if ready >= 0 {
            m := pending[ready]
            EmitOneMove(enc, features, m.src, m.dst, m.ty)
            last := pending.Len() - 1
            pending[ready] = pending[last]
            _ = pending.Pop()
            continue
        }

        // 2. Every remaining pending move is part of a cycle. Pick `pending[0]` and break its cycle!
        // Pure register cycles break in `RegScratch`/`XmmScratch` (zero stack traffic!);
        // cycles involving any memory operand break in `[rbp + OffO2ScratchE]` (8B) / `[rbp + OffO2ScratchD]` (16B)
        // so subsequent `Mem -> Mem` copies in the cycle never clobber the cycle-breaker value!
        first := pending[0]
        use_mem_breaker := CycleInvolvesMem(pending.Items(), 0)
        breaker := if O2IsXmmType(first.ty) {
            if use_mem_breaker {
                if first.ty == wasm_ir.IrType.V128 {
                    MoveLoc.OfMem16(RegFp, OffO2ScratchD)
                } else {
                    MoveLoc.OfMem8(RegFp, OffO2ScratchD)
                }
            } else {
                MoveLoc.OfXmm(XmmScratch)
            }
        } else {
            if use_mem_breaker {
                MoveLoc.OfMem8(RegFp, OffO2ScratchE)
            } else {
                MoveLoc.OfGpr(RegScratch)
            }
        }

        // Save `first.src` into `breaker`, then rewrite all pending moves reading `first.src` to read `breaker`.
        saved_src := first.src
        EmitOneMove(enc, features, saved_src, breaker, first.ty)
        for i in 0..pending.Len() {
            if MoveLocsAlias(pending[i].src, saved_src) {
                pending[i].src = breaker
            }
        }
    }
}
