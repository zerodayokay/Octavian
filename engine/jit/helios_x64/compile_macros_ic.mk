// Why: Lower megamorphic property stubs, direct generic-op PC resolution, and inline 32-byte nursery rope concatenation on x64.
// What: Helios x64 macro emitters for megamorphic property IC stubs, static non-ref barrier elision, and inline nursery rope allocation.
// How: Emits Win64 inline nursery bump-pointer rope creation with bounds, stress, and depth guards falling back to the runtime helper.

// Helios x86-64 fast-path IC/string/static-type macro helpers (`O12B`):
//   - `PipeIsStaticNonRef`: static non-reference proof for write-barrier & `StoreGlobal` tag-check elision
//   - `PipeResolveInsPc`: compile-time `next_pc -> ins_pc` lookup eliminating O(N) `FindGenericOpInst`
//   - `PipeEmitMegaGetStub` / `PipeEmitMegaSetStub`: O(1) direct megamorphic property cache leaf dispatch
//   - `PipeEmitStringConcatFast`: inline 32-byte nursery rope bump-pointer allocation + empty-string identity

import helios_ir
import layout
import masm_x64
import oct_heap.barrier
import oct_heap.halo
import oct_heap.word
import oct_object.string
import oct_object.tuning

const PipeRopeMinBytes: i32 = Trunc[i32](tuning.RopeMinBytes)
const PipeMaxRopeDepth: i32 = i32(tuning.MaxRopeDepth)
const PipeStringMaxUnits: i32 = Trunc[i32](tuning.StringMaxUnits)
const PipeFormThin: i32 = Trunc[i32](string.FormThin)
const PipeFormRope: i32 = Trunc[i32](string.FormRope)
const PipeFlagUtf8: i32 = i32(string.FlagUtf8)
const PipeFlagAsciiUtf8: i32 = i32(string.FlagAscii | string.FlagUtf8)
const PipeFixedStrBytes: i32 = Trunc[i32](string.FixedCellBytes)

// True when IR node `v` is statically guaranteed NOT to hold a JS heap reference (`Object`/`String`/`Symbol`/`BigInt`).
// Allows write barriers and `StoreGlobal` to skip dynamic tag tests and generational remembered-set paths safely.
PipeIsStaticNonRefDepth(g: &helios_ir.Graph, v: helios_ir.NodeId, depth: int): bool {
    if v == helios_ir.NoNode || int(v) >= g.NodeCount() || g.IsDead(v) {
        return false
    }
    return match g.Op(v) {
        .BoxInt32 | .BoxUint32 | .BoxFloat64 | .BoxBit |
            .ConstInt32 | .ConstUint32 | .ConstFloat64 | .ConstWord64 { true }
        .ConstTagged { !word.IsReference(g.NodeAt(v).imm) }
        .Copy {
            if depth > 0 && g.InputCount(v) >= 1 {
                PipeIsStaticNonRefDepth(g, g.Input(v, 0), depth - 1)
            } else {
                false
            }
        }
        .Phi {
            if depth <= 0 {
                false
            } else {
                nin := g.InputCount(v)
                if nin == 0 {
                    false
                } else {
                    var all := true
                    for i in 0..nin {
                        if !PipeIsStaticNonRefDepth(g, g.Input(v, i), depth - 1) {
                            all = false
                            break
                        }
                    }
                    all
                }
            }
        }
        _ { false }
    }
}

PipeIsStaticNonRef(g: &helios_ir.Graph, v: helios_ir.NodeId): bool {
    return PipeIsStaticNonRefDepth(g, v, 1)
}

// Resolves `fs_off` (either `next_pc` or `ins_pc`) to `ins_pc | 0x8000_0000` at compile time when present in
// `ctx.global_sets`, so `HeliosLeafGenericOp` decodes directly in O(1) without scanning from PC 0.
PipeResolveInsPc(ctx: &PipeEmitCtx, op32: u32, fs_off: u32): u32 {
    var fallback_pc: u32 = fs_off
    for gs in ctx.global_sets {
        if (op32 == 0xFFFF_FFFF || gs.op_code == op32) && (fs_off == gs.next_pc || fs_off == gs.ins_pc) {
            if fs_off == gs.next_pc {
                return gs.ins_pc | 0x8000_0000
            }
            fallback_pc = gs.ins_pc | 0x8000_0000
        }
    }
    return fallback_pc
}

// Emits a direct Win64/SysV call to `HeliosClusterMegaGet(cx, recv, key_atom)` for a megamorphic `GetNamed` `CallStub`.
PipeEmitMegaGetStub(ctx: mut PipeEmitCtx, ii: u32, key_atom: u32): layout.CompileError!void {
    abi := ctx.opts.abi
    f := ctx.f
    al := ctx.al
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r15 := masm_x64.Gpr.R15
    ret := ctx.code.enc.NewLabel()
    // Load `recv` into arg1 BEFORE writing arg0 (`rcx`/`rdi`) in case `recv` was allocated in arg0!
    try PipeLoadGpr(mut ctx.code.enc, f, PipeAbiArgReg(abi, 1), al.OperandLoc(f, ii, 0), w64)
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(w64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(w64, PipeAbiArgReg(abi, 0), r15)
    ctx.code.enc.MovRI(w32, PipeAbiArgReg(abi, 2), Trunc[i32](key_atom))
    slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterMegaGet)
    ctx.code.CallM(masm_x64.Mem.Rip(slot))
    ctx.code.enc.Bind(ret)
    ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
    ctx.need_sentinel = true
    ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
    PipeEmitPostCallDepCheck(ctx, ii)
}

// Emits a direct Win64/SysV call to `HeliosClusterMegaSet(cx, recv, val, key_atom_and_strict)` for a megamorphic `SetNamed` `CallStub`.
PipeEmitMegaSetStub(ctx: mut PipeEmitCtx, ii: u32, key_atom: u32, strict: bool): layout.CompileError!void {
    abi := ctx.opts.abi
    f := ctx.f
    al := ctx.al
    w64 := masm_x64.Width.W64
    r15 := masm_x64.Gpr.R15
    try PipeEmitStoreWordToSlot(mut ctx.code.enc, f, al.OperandLoc(f, ii, 0), ctx.js_call_off)
    try PipeEmitStoreWordToSlot(mut ctx.code.enc, f, al.OperandLoc(f, ii, 1), ctx.js_call_off + layout.FrameWordBytes)
    ret := ctx.code.enc.NewLabel()
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(w64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(w64, PipeAbiArgReg(abi, 0), r15)
    ctx.code.enc.MovRM(w64, PipeAbiArgReg(abi, 1), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
    ctx.code.enc.MovRM(w64, PipeAbiArgReg(abi, 2), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off + layout.FrameWordBytes)))
    packed_key: u64 = (if strict { u64(1) << 32 } else { 0 }) | u64(key_atom)
    ctx.code.enc.MovImm64(PipeAbiArgReg(abi, 3), Trunc[i64](packed_key))
    slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterMegaSet)
    ctx.code.CallM(masm_x64.Mem.Rip(slot))
    ctx.code.enc.Bind(ret)
    ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
    ctx.need_sentinel = true
    ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
    PipeEmitPostCallDepCheck(ctx, ii)
}

// Inline 32-byte nursery rope fast path for `CallRuntime("StringConcat")` on Win64 (`arg1 = rdx = a_idx`,
// `arg2 = r8 = b_idx`). Preserves `rdx`/`r8` completely on every branch to `slow_rt` so the fallback call to
// `HeliosClusterCallRuntime` receives exact untouched operands. Returns tagged String word in `rax` and jumps to `done_rt`.
PipeEmitStringConcatFast(ctx: mut PipeEmitCtx, slow_rt: masm_x64.Label, done_rt: masm_x64.Label) {
    if ctx.opts.abi != helios_ir.Abi.Win64 {
        return
    }
    e := mut ctx.code.enc
    w8 := masm_x64.Width.W8
    w16 := masm_x64.Width.W16
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    rdx := masm_x64.Gpr.Rdx
    r8 := masm_x64.Gpr.R8
    r9 := masm_x64.Gpr.R9
    r10 := masm_x64.Gpr.R10
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15

    // Zero-extend u32 string cage indices before scaled addressing `[r14 + idx*8 + ...]`.
    e.MovRR(w32, rdx, rdx)
    e.MovRR(w32, r8, r8)

    // Bail under GC/barrier stress or pending nursery collection (`CxCollectDue != 0`).
    stress_mask := Trunc[i32](barrier.StressBarrierSlow | halo.StressGcEveryAlloc | halo.StressGcEveryN | halo.StressNurseryEverySafepoint)
    e.TestMI(w32, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxStress)), stress_mask)
    e.JccRelax(masm_x64.Cond.Ne, slow_rt)
    e.AluMI(masm_x64.AluOp.Cmp, w8, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxCollectDue)), 0)
    e.JccRelax(masm_x64.Cond.Ne, slow_rt)

    // Reject thin forwarding cells (rare; handled by `StrHeap.Concat` via `Unthin`).
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, rdx, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)), PipeFormThin)
    e.JccRelax(masm_x64.Cond.E, slow_rt)
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, r8, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)), PipeFormThin)
    e.JccRelax(masm_x64.Cond.E, slow_rt)

    // Fast empty-string identity (`"" + b -> b`, `a + "" -> a`) + T10 `StringMaxUnits` check (`r10 = ua + ub`).
    ret_b := e.NewLabel()
    ret_a := e.NewLabel()
    e.MovRM(w32, rax, masm_x64.Mem.Indexed(r14, rdx, masm_x64.Scale.S8, Trunc[i32](layout.StrUnits)))
    e.TestRR(w32, rax, rax)
    e.JccRelax(masm_x64.Cond.E, ret_b)
    e.MovRM(w32, rcx, masm_x64.Mem.Indexed(r14, r8, masm_x64.Scale.S8, Trunc[i32](layout.StrUnits)))
    e.TestRR(w32, rcx, rcx)
    e.JccRelax(masm_x64.Cond.E, ret_a)
    e.AluRR(masm_x64.AluOp.Add, w64, rax, rcx)
    e.AluRI(masm_x64.AluOp.Cmp, w64, rax, PipeStringMaxUnits)
    e.JccRelax(masm_x64.Cond.A, slow_rt)
    e.MovRR(w64, r10, rax)

    // Require both sides valid UTF-8 (`FlagUtf8`) so `SeamPair` is guaranteed false; `r11 = (fa & fb) & (Ascii|Utf8)`.
    e.MovzxRM(w32, r11, w8, masm_x64.Mem.Indexed(r14, rdx, masm_x64.Scale.S8, Trunc[i32](layout.ObjAux8)))
    e.MovzxRM(w32, rcx, w8, masm_x64.Mem.Indexed(r14, r8, masm_x64.Scale.S8, Trunc[i32](layout.ObjAux8)))
    e.AluRR(masm_x64.AluOp.And, w32, r11, rcx)
    e.AluRI(masm_x64.AluOp.And, w32, r11, PipeFlagAsciiUtf8)
    e.TestRI(w32, r11, PipeFlagUtf8)
    e.JccRelax(masm_x64.Cond.E, slow_rt)

    // T11: require total `bytes >= RopeMinBytes (32)` (`rax = ba + bb`); shorter concats copy into flat string via slow path.
    e.MovRM(w32, rax, masm_x64.Mem.Indexed(r14, rdx, masm_x64.Scale.S8, Trunc[i32](layout.StrByteLen)))
    e.MovRM(w32, rcx, masm_x64.Mem.Indexed(r14, r8, masm_x64.Scale.S8, Trunc[i32](layout.StrByteLen)))
    e.AluRR(masm_x64.AluOp.Add, w64, rax, rcx)
    e.AluRI(masm_x64.AluOp.Cmp, w64, rax, PipeRopeMinBytes)
    e.JccRelax(masm_x64.Cond.B, slow_rt)

    // T11 depth bound: require `da < MaxRopeDepth && db < MaxRopeDepth`; compute `depth = max(da, db) + 1`.
    e.MovzxRM(w32, rcx, w16, masm_x64.Mem.Indexed(r14, rdx, masm_x64.Scale.S8, Trunc[i32](layout.ObjAux16)))
    e.AluRI(masm_x64.AluOp.Cmp, w32, rcx, PipeMaxRopeDepth)
    e.JccRelax(masm_x64.Cond.Ae, slow_rt)
    e.MovzxRM(w32, r9, w16, masm_x64.Mem.Indexed(r14, r8, masm_x64.Scale.S8, Trunc[i32](layout.ObjAux16)))
    e.AluRI(masm_x64.AluOp.Cmp, w32, r9, PipeMaxRopeDepth)
    e.JccRelax(masm_x64.Cond.Ae, slow_rt)
    e.AluRR(masm_x64.AluOp.Cmp, w32, rcx, r9)
    e.CmovRR(masm_x64.Cond.B, w32, rcx, r9)
    e.StepR(masm_x64.StepOp.Inc, w32, rcx)

    // Pack header word 0 (`FormRope | (flags << 32) | (0 << 40) | (depth << 48)`) into `r11`.
    e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, 32)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w64, rcx, 48)
    e.AluRR(masm_x64.AluOp.Or, w64, r11, rcx)
    e.MovRI(w32, rcx, PipeFormRope)
    e.AluRR(masm_x64.AluOp.Or, w64, r11, rcx)

    // Nursery bump allocation: `top != 0 && top + FixedCellBytes (32) <= limit`.
    e.MovRM(w64, r9, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocTop)))
    e.TestRR(w64, r9, r9)
    e.JccRelax(masm_x64.Cond.E, slow_rt)
    e.Lea(w64, rcx, masm_x64.Mem.Plus(r9, PipeFixedStrBytes))
    e.AluRM(masm_x64.AluOp.Cmp, w64, rcx, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocLimit)))
    e.JccRelax(masm_x64.Cond.A, slow_rt)
    e.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocTop)), rcx)

    // Stamp all 4 qwords of the 32-byte `FormRope` cell (`ObjGc = 0`, `OffHash = 0`, `OffWord3Hi = 0`).
    e.MovMR(w64, masm_x64.Mem.At(r9), r11)
    e.MovMR(w64, masm_x64.Mem.Plus(r9, Trunc[i32](layout.StrUnits)), r10)
    e.MovMR(w32, masm_x64.Mem.Plus(r9, Trunc[i32](layout.StrByteLen)), rax)
    e.MovMR(w32, masm_x64.Mem.Plus(r9, Trunc[i32](layout.StrRef)), rdx)
    e.MovMR(w64, masm_x64.Mem.Plus(r9, Trunc[i32](layout.StrData)), r8)

    // Return tagged String word `word.EncodeStringUnchecked((r9 - r14) >> 3)` in `rax`.
    e.AluRR(masm_x64.AluOp.Sub, w64, r9, r14)
    e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r9, 3)
    k_str := e.Const64(u64(word.TagString) << 48)
    e.MovRM(w64, rax, masm_x64.Mem.Rip(k_str))
    e.AluRR(masm_x64.AluOp.Or, w64, rax, r9)
    e.JmpRelax(done_rt)

    e.Bind(ret_b)
    e.MovRM(w64, rax, masm_x64.Mem.Rip(k_str))
    e.AluRR(masm_x64.AluOp.Or, w64, rax, r8)
    e.JmpRelax(done_rt)

    e.Bind(ret_a)
    e.MovRM(w64, rax, masm_x64.Mem.Rip(k_str))
    e.AluRR(masm_x64.AluOp.Or, w64, rax, rdx)
    e.JmpRelax(done_rt)
}
