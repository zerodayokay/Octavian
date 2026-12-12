// Helios x86-64 fast-path IC/string/static-type macro helpers (`O12B`):
//   - `PipeIsStaticNonRef`: static non-reference proof for write-barrier & `StoreGlobal` tag-check elision
//   - `PipeResolveInsPc`: compile-time `next_pc -> ins_pc` lookup eliminating O(N) `FindGenericOpInst`
//   - `PipeEmitMegaGetStub` / `PipeEmitMegaSetStub`: O(1) direct megamorphic property cache leaf dispatch
//   - `PipeEmitStringConcatFast`: inline 32-byte nursery rope bump-pointer allocation + empty-string identity

import helios_ir
import layout
import masm_x64
import oct_front.spectrum.sem
import oct_heap.barrier
import oct_heap.halo
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.string
import oct_object.tuning

// Out-of-line cold slow path for `CallRuntime("StringConcat")` (`W4A`): keeps the hot `ASCII FormRope + ASCII FormFlat`
// bump-pointer path straight-line with ZERO taken jumps while emitting `general_path` (short 32B/40B `FormFlat`,
// `general_rope`, empty identity) and the `HeliosClusterCallRuntime` fallback + `SentinelTest` + `PostCallDepCheck` out-of-line.
struct PipeStringConcatSlow {
    general_path: masm_x64.Label
    ret_a: masm_x64.Label
    slow_rt: masm_x64.Label
    done_rt: masm_x64.Label
    inst: u32
    rt_imm: u64
}

const PipeRopeMinBytes: i32 = Trunc[i32](tuning.RopeMinBytes)
const PipeMaxRopeDepth: i32 = i32(tuning.MaxRopeDepth)
const PipeStringMaxUnits: i32 = Trunc[i32](tuning.StringMaxUnits)
const PipeFormFlat: i32 = Trunc[i32](string.FormFlat)
const PipeFormThin: i32 = Trunc[i32](string.FormThin)
const PipeFormRope: i32 = Trunc[i32](string.FormRope)
const PipeFlagUtf8: i32 = i32(string.FlagUtf8)
const PipeFlagAsciiUtf8: i32 = i32(string.FlagAscii | string.FlagUtf8)
const PipeFixedStrBytes: i32 = Trunc[i32](string.FixedCellBytes)
const PipeFlatCell40Bytes: i32 = Trunc[i32](string.FixedCellBytes + 8)
// 64-bit header word 0 templates (`shape_id` [0..31], `aux8` [32..39], `gc` [40..47], `depth` [48..63]) and String tag.
const PipeStrRopeAsciiWord0: u64 = u64(string.FormRope) | (u64(string.FlagAscii | string.FlagUtf8) << 32)
const PipeStrFlatAsciiWord0: u64 = u64(string.FormFlat) | (u64(string.FlagAscii | string.FlagUtf8) << 32)
const PipeStrTagHi: u64 = u64(word.TagString) << 48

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
    done := ctx.code.enc.NewLabel()
    // Load `recv` into arg1 BEFORE writing arg0 (`rcx`/`rdi`) in case `recv` was allocated in arg0!
    try PipeLoadGpr(mut ctx.code.enc, f, PipeAbiArgReg(abi, 1), al.OperandLoc(f, ii, 0), w64)
    PipeEmitMegaGetFastProbe(ctx, PipeAbiArgReg(abi, 1), key_atom, done)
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
    ctx.code.enc.Bind(done)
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

// True when `Rep.Index32` IR node `n` is guaranteed by x86-64 32-bit write zero-extension to already hold zero in bits 32..63.
PipeIdxAlreadyZeroExt(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) || g.RepOf(n) != helios_ir.Rep.Index32 {
        return false
    }
    return match g.Op(n) {
        .UnboxIndex | .LoadField | .LoadElement | .ConstIndex32 |
            .AllocObject | .AllocArray | .AllocCell | .AllocArguments { true }
        _ { false }
    }
}

// Emits the hot inline `ASCII FormRope + ASCII FormFlat` fast path for `CallRuntime("StringConcat")`. The operand
// indexes arrive in `ra`/`rb`, the runtime call's arguments 1 and 2 (`ShimArgGpr(abi, 1..2)`: Win64 `rdx`/`r8`, SysV
// `rsi`/`rdx`), disjoint from the scratch `rax`, `rcx`, `r9`, `r10`, `r11`. Falls straight through with ZERO taken
// jumps on hit (tagged String result in `rax`), branching out-of-line to `general_path` / `ret_a` / `slow_rt` with
// `ra`/`rb` (and `r10`/`r11` on `general_path`) completely intact (`W4A`).
PipeEmitStringConcatHot(
    e: mut masm_x64.Enc,
    ra: masm_x64.Gpr,
    rb: masm_x64.Gpr,
    need_zext_a: bool,
    need_zext_b: bool,
    general_path: masm_x64.Label,
    ret_a: masm_x64.Label,
    slow_rt: masm_x64.Label,
) {
    w8 := masm_x64.Width.W8
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    r9 := masm_x64.Gpr.R9
    r10 := masm_x64.Gpr.R10
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15

    if need_zext_a {
        e.MovRR(w32, ra, ra)
    }
    if need_zext_b {
        e.MovRR(w32, rb, rb)
    }

    // Bail under GC/barrier stress or pending nursery collection (`CxCollectDue != 0`).
    stress_mask := Trunc[i32](barrier.StressBarrierSlow | halo.StressGcEveryAlloc | halo.StressGcEveryN | halo.StressNurseryEverySafepoint)
    e.TestMI(w32, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxStress)), stress_mask)
    e.JccRelax(masm_x64.Cond.Ne, slow_rt)
    e.AluMI(masm_x64.AluOp.Cmp, w8, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxCollectDue)), 0)
    e.JccRelax(masm_x64.Cond.Ne, slow_rt)

    // Fused 64-bit header loads (`word0 = form[0..31] | aux8[32..39] | gc[40..47] | depth[48..63]`).
    e.MovRM(w64, r10, masm_x64.Mem.Indexed(r14, ra, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
    e.MovRM(w64, r11, masm_x64.Mem.Indexed(r14, rb, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))

    // Single-branch combined form + `FlagAscii|FlagUtf8` check (`W4A`):
    // `FormFlat + 1 == FormRope` and `FlagAscii|FlagUtf8 == 0x3` (bits 32..33), so `shl rax, 30` checks bits 0..33
    // of both headers simultaneously while ignoring extra aux8 bits, gc bits (40..47), and depth bits (48..63).
    if PipeFormFlat + 1 == PipeFormRope && PipeFlagAsciiUtf8 == 3 {
        form_delta: i32 = PipeFormFlat - PipeFormRope
        e.MovImm64(rax, Trunc[i64](PipeStrRopeAsciiWord0))
        e.Lea(w64, rcx, masm_x64.Mem.Plus(rax, form_delta))
        e.AluRR(masm_x64.AluOp.Xor, w64, rax, r10)
        e.AluRR(masm_x64.AluOp.Xor, w64, rcx, r11)
        e.AluRR(masm_x64.AluOp.Or, w64, rax, rcx)
        e.ShiftRI(masm_x64.ShiftOp.Shl, w64, rax, 30)
        e.JccRelax(masm_x64.Cond.Ne, general_path)
    } else {
        e.AluRI(masm_x64.AluOp.Cmp, w32, r10, PipeFormRope)
        e.JccRelax(masm_x64.Cond.Ne, general_path)
        e.AluRI(masm_x64.AluOp.Cmp, w32, r11, PipeFormFlat)
        e.JccRelax(masm_x64.Cond.Ne, general_path)
        e.MovRR(w64, rax, r10)
        e.AluRR(masm_x64.AluOp.And, w64, rax, r11)
        e.ShiftRI(masm_x64.ShiftOp.Shr, w64, rax, 32)
        e.AluRI(masm_x64.AluOp.And, w32, rax, PipeFlagAsciiUtf8)
        e.AluRI(masm_x64.AluOp.Cmp, w32, rax, PipeFlagAsciiUtf8)
        e.JccRelax(masm_x64.Cond.Ne, general_path)
    }

    e.MovRM(w32, rcx, masm_x64.Mem.Indexed(r14, rb, masm_x64.Scale.S8, Trunc[i32](layout.StrUnits)))
    e.TestRR(w32, rcx, rcx)
    e.JccRelax(masm_x64.Cond.E, ret_a)
    e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r10, 48)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r10, PipeMaxRopeDepth)
    e.JccRelax(masm_x64.Cond.Ae, slow_rt)
    e.MovRM(w32, rax, masm_x64.Mem.Indexed(r14, ra, masm_x64.Scale.S8, Trunc[i32](layout.StrUnits)))
    e.AluRR(masm_x64.AluOp.Add, w64, rax, rcx)
    e.AluRI(masm_x64.AluOp.Cmp, w64, rax, PipeStringMaxUnits)
    e.JccRelax(masm_x64.Cond.A, slow_rt)

    // Single-check nursery bump: `alloc_top == 0 => alloc_limit == 0`, so `top + 32 > limit` catches closed/empty cursor too.
    e.MovRM(w64, r9, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocTop)))
    e.Lea(w64, rcx, masm_x64.Mem.Plus(r9, PipeFixedStrBytes))
    e.AluRM(masm_x64.AluOp.Cmp, w64, rcx, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocLimit)))
    e.JccRelax(masm_x64.Cond.A, slow_rt)
    e.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocTop)), rcx)

    // Stamp the new ASCII `FormRope` cell (`gc = 0`, `aux8 = FlagAscii|FlagUtf8`, `depth = da + 1`, `hash = 0`, `word3_hi = 0`).
    e.StepR(masm_x64.StepOp.Inc, w32, r10)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r10, 48)
    e.MovImm64(r11, Trunc[i64](PipeStrRopeAsciiWord0))
    e.AluRR(masm_x64.AluOp.Or, w64, r10, r11)
    e.MovMR(w64, masm_x64.Mem.At(r9), r10)
    e.MovMR(w64, masm_x64.Mem.Plus(r9, Trunc[i32](layout.StrUnits)), rax)
    e.MovMR(w32, masm_x64.Mem.Plus(r9, Trunc[i32](layout.StrByteLen)), rax)
    e.MovMR(w32, masm_x64.Mem.Plus(r9, Trunc[i32](layout.StrRef)), ra)
    e.MovMR(w64, masm_x64.Mem.Plus(r9, Trunc[i32](layout.StrData)), rb)

    // Inline tagged String encode into `rax` (falls straight through on out-of-line slow-path emission!).
    e.AluRR(masm_x64.AluOp.Sub, w64, r9, r14)
    e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r9, 3)
    e.MovImm64(rax, Trunc[i64](PipeStrTagHi))
    e.AluRR(masm_x64.AluOp.Or, w64, rax, r9)
}

// Emits the cold `general_path` (empty identity, 32B/40B `FormFlat`, `general_rope`, `encode_ret`, `ret_b`, `ret_a`).
PipeEmitStringConcatColdBody(
    e: mut masm_x64.Enc,
    ra: masm_x64.Gpr,
    rb: masm_x64.Gpr,
    general_path: masm_x64.Label,
    ret_a: masm_x64.Label,
    slow_rt: masm_x64.Label,
    done_rt: masm_x64.Label,
) {
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    r9 := masm_x64.Gpr.R9
    r10 := masm_x64.Gpr.R10
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15

    general_rope := e.NewLabel()
    flat_40 := e.NewLabel()
    flat40_a_done := e.NewLabel()
    flat40_b_mid := e.NewLabel()
    flat40_b_hi := e.NewLabel()
    flat40_b_store8 := e.NewLabel()
    flat40_done := e.NewLabel()
    encode_ret := e.NewLabel()
    ret_b := e.NewLabel()

    // ---- General path: any non-thin UTF-8 pair (short flat+flat, long flat+flat, slice, rope+rope, non-ASCII, empty) ----
    // Reuses `r10` (LHS `word0`) and `r11` (RHS `word0`) untouched from the hot prologue.
    e.Bind(general_path)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r10, PipeFormThin)
    e.JccRelax(masm_x64.Cond.E, slow_rt)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r11, PipeFormThin)
    e.JccRelax(masm_x64.Cond.E, slow_rt)

    // Fast empty-string identity (`"" + b -> b`, `a + "" -> a`) BEFORE UTF-8/depth checks.
    e.MovRM(w32, rax, masm_x64.Mem.Indexed(r14, ra, masm_x64.Scale.S8, Trunc[i32](layout.StrUnits)))
    e.TestRR(w32, rax, rax)
    e.JccRelax(masm_x64.Cond.E, ret_b)
    e.MovRM(w32, rcx, masm_x64.Mem.Indexed(r14, rb, masm_x64.Scale.S8, Trunc[i32](layout.StrUnits)))
    e.TestRR(w32, rcx, rcx)
    e.JccRelax(masm_x64.Cond.E, ret_a)
    e.MovRR(w32, r9, rax)
    e.AluRR(masm_x64.AluOp.Add, w64, rax, rcx)
    e.AluRI(masm_x64.AluOp.Cmp, w64, rax, PipeStringMaxUnits)
    e.JccRelax(masm_x64.Cond.A, slow_rt)

    // Compute combined flags `(fa & fb) & (Ascii|Utf8)` from `r10`/`r11` and require `FlagUtf8`.
    e.MovRR(w64, rcx, r10)
    e.AluRR(masm_x64.AluOp.And, w64, rcx, r11)
    e.ShiftRI(masm_x64.ShiftOp.Shr, w64, rcx, 32)
    e.AluRI(masm_x64.AluOp.And, w32, rcx, PipeFlagAsciiUtf8)
    e.TestRI(w32, rcx, PipeFlagUtf8)
    e.JccRelax(masm_x64.Cond.E, slow_rt)

    // ---- Inline short `ASCII FormFlat + ASCII FormFlat` nursery bump (`2 <= total <= RopeMinBytes - 1 = 12`) ----
    // Cell size matches `string.FlatCellSize(total)`: 32 bytes for `total <= 8`, 40 bytes for `9 <= total <= 12`.
    e.AluRI(masm_x64.AluOp.Cmp, w64, rax, PipeRopeMinBytes)
    e.JccRelax(masm_x64.Cond.Ae, general_rope)
    e.AluRI(masm_x64.AluOp.Cmp, w32, rcx, PipeFlagAsciiUtf8)
    e.JccRelax(masm_x64.Cond.Ne, general_rope)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r10, PipeFormFlat)
    e.JccRelax(masm_x64.Cond.Ne, general_rope)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r11, PipeFormFlat)
    e.JccRelax(masm_x64.Cond.Ne, general_rope)

    // `rax = total (2..12)`, `r9 = len_a (1..11)`, `ra = a_idx`, `rb = b_idx` (both untouched before commit).
    e.MovRI(w32, r10, PipeFixedStrBytes)
    e.MovRI(w32, r11, PipeFlatCell40Bytes)
    e.AluRI(masm_x64.AluOp.Cmp, w32, rax, 8)
    e.CmovRR(masm_x64.Cond.A, w32, r10, r11)
    e.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocTop)))
    e.Lea(w64, rcx, masm_x64.Mem.Indexed(r11, r10, masm_x64.Scale.S1, IselNoDisp))
    e.AluRM(masm_x64.AluOp.Cmp, w64, rcx, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocLimit)))
    e.JccRelax(masm_x64.Cond.A, slow_rt)
    e.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocTop)), rcx)

    // Commit point passed: stamp header words 0..2 (`FormFlat`, `FlagAscii|FlagUtf8`, `gc=0`, `depth=0`, `hash=0`, `ref=0`).
    e.MovImm64(rcx, Trunc[i64](PipeStrFlatAsciiWord0))
    e.MovMR(w64, masm_x64.Mem.At(r11), rcx)
    e.MovMR(w64, masm_x64.Mem.Plus(r11, Trunc[i32](layout.StrUnits)), rax)
    e.MovMR(w64, masm_x64.Mem.Plus(r11, Trunc[i32](layout.StrByteLen)), rax)
    e.AluRI(masm_x64.AluOp.Cmp, w32, rax, 8)
    e.JccRelax(masm_x64.Cond.A, flat_40)

    // 32-byte `FormFlat` (`2 <= total <= 8`, `1 <= len_a <= 7`, `1 <= len_b <= 7`): single masked 64-bit word merge.
    // Both input `FormFlat` cells are `>= 32` bytes so `[cell + StrData .. +31]` is always in-bounds; high bytes are
    // shifted out (`(64 - len*8) & 63 == 64 - len*8` for `1 <= len <= 7`) so zero-padding is exact.
    e.MovRM(w64, r10, masm_x64.Mem.Indexed(r14, ra, masm_x64.Scale.S8, Trunc[i32](layout.StrData)))
    e.MovRM(w64, ra, masm_x64.Mem.Indexed(r14, rb, masm_x64.Scale.S8, Trunc[i32](layout.StrData)))
    e.MovRR(w32, rcx, r9)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w32, rcx, 3)
    e.UnaryR(masm_x64.UnOp.Neg, w32, rcx)
    e.ShiftRCl(masm_x64.ShiftOp.Shl, w64, r10)
    e.ShiftRCl(masm_x64.ShiftOp.Shr, w64, r10)
    e.MovRR(w32, rcx, rax)
    e.AluRR(masm_x64.AluOp.Sub, w32, rcx, r9)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w32, rcx, 3)
    e.UnaryR(masm_x64.UnOp.Neg, w32, rcx)
    e.ShiftRCl(masm_x64.ShiftOp.Shl, w64, ra)
    e.ShiftRCl(masm_x64.ShiftOp.Shr, w64, ra)
    e.MovRR(w32, rcx, r9)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w32, rcx, 3)
    e.ShiftRCl(masm_x64.ShiftOp.Shl, w64, ra)
    e.AluRR(masm_x64.AluOp.Or, w64, r10, ra)
    e.MovMR(w64, masm_x64.Mem.Plus(r11, Trunc[i32](layout.StrData)), r10)
    e.MovRR(w64, r9, r11)
    e.JmpRelax(encode_ret)

    // 40-byte `FormFlat` (`9 <= total <= 12`, `1 <= len_a <= 11`, `1 <= len_b <= 11`): loop-free word copy.
    // Every load stays within `FlatCellSize(len_a/b)` (`>= 32B`, `40B` when `len >= 9`) and every store stays strictly
    // inside `[r11 + 24..39]` with zeroed padding `[r11 + 24 + total .. 39]`.
    e.Bind(flat_40)
    e.AluRR(masm_x64.AluOp.Sub, w32, rax, r9)
    e.AluRR(masm_x64.AluOp.Xor, w32, rcx, rcx)
    e.MovMR(w64, masm_x64.Mem.Plus(r11, Trunc[i32](layout.StrData + layout.CellHeaderBytes)), rcx)
    e.Lea(w64, ra, masm_x64.Mem.Indexed(r14, ra, masm_x64.Scale.S8, Trunc[i32](layout.StrData)))
    e.MovRM(w64, r10, masm_x64.Mem.At(ra))
    e.MovMR(w64, masm_x64.Mem.Plus(r11, Trunc[i32](layout.StrData)), r10)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r9, 8)
    e.JccRelax(masm_x64.Cond.Be, flat40_a_done)
    e.MovRM(w32, r10, masm_x64.Mem.Plus(ra, Trunc[i32](layout.CellHeaderBytes)))
    e.MovMR(w32, masm_x64.Mem.Plus(r11, Trunc[i32](layout.StrData + layout.CellHeaderBytes)), r10)
    e.Bind(flat40_a_done)
    e.Lea(w64, rb, masm_x64.Mem.Indexed(r14, rb, masm_x64.Scale.S8, Trunc[i32](layout.StrData)))
    e.Lea(w64, ra, masm_x64.Mem.Indexed(r11, r9, masm_x64.Scale.S1, Trunc[i32](layout.StrData)))
    // Dispatch on `len_b` (`rax` in `1..11`): `<= 3` (4B store, `dst_b <= +35`), `4..8` (8B store, `dst_b <= +32`),
    // `9..11` (8B + 4B store, `dst_b <= +27` and `b.size == 40`).
    e.AluRI(masm_x64.AluOp.Cmp, w32, rax, 3)
    e.JccRelax(masm_x64.Cond.A, flat40_b_mid)
    e.MovRM(w32, r10, masm_x64.Mem.At(rb))
    e.MovRR(w32, rcx, rax)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w32, rcx, 3)
    e.UnaryR(masm_x64.UnOp.Neg, w32, rcx)
    e.ShiftRCl(masm_x64.ShiftOp.Shl, w32, r10)
    e.ShiftRCl(masm_x64.ShiftOp.Shr, w32, r10)
    e.MovMR(w32, masm_x64.Mem.At(ra), r10)
    e.JmpRelax(flat40_done)
    e.Bind(flat40_b_mid)
    e.AluRI(masm_x64.AluOp.Cmp, w32, rax, 8)
    e.JccRelax(masm_x64.Cond.A, flat40_b_hi)
    e.MovRM(w64, r10, masm_x64.Mem.At(rb))
    e.JccRelax(masm_x64.Cond.E, flat40_b_store8)
    e.MovRR(w32, rcx, rax)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w32, rcx, 3)
    e.UnaryR(masm_x64.UnOp.Neg, w32, rcx)
    e.ShiftRCl(masm_x64.ShiftOp.Shl, w64, r10)
    e.ShiftRCl(masm_x64.ShiftOp.Shr, w64, r10)
    e.Bind(flat40_b_store8)
    e.MovMR(w64, masm_x64.Mem.At(ra), r10)
    e.JmpRelax(flat40_done)
    e.Bind(flat40_b_hi)
    e.MovRM(w64, r10, masm_x64.Mem.At(rb))
    e.MovMR(w64, masm_x64.Mem.At(ra), r10)
    e.MovRM(w32, r10, masm_x64.Mem.Plus(rb, Trunc[i32](layout.CellHeaderBytes)))
    e.AluRI(masm_x64.AluOp.Sub, w32, rax, 8)
    e.MovRR(w32, rcx, rax)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w32, rcx, 3)
    e.UnaryR(masm_x64.UnOp.Neg, w32, rcx)
    e.ShiftRCl(masm_x64.ShiftOp.Shl, w32, r10)
    e.ShiftRCl(masm_x64.ShiftOp.Shr, w32, r10)
    e.MovMR(w32, masm_x64.Mem.Plus(ra, Trunc[i32](layout.CellHeaderBytes)), r10)
    e.Bind(flat40_done)
    e.MovRR(w64, r9, r11)
    e.JmpRelax(encode_ret)

    // ---- General rope path (long flat+flat, slice, rope+rope, non-ASCII UTF-8) ----
    e.Bind(general_rope)
    // Compute `depth = max(da, db) + 1` from upper 16 bits of `r10`/`r11` and check `< MaxRopeDepth`.
    e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r10, 48)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r10, PipeMaxRopeDepth)
    e.JccRelax(masm_x64.Cond.Ae, slow_rt)
    e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 48)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r11, PipeMaxRopeDepth)
    e.JccRelax(masm_x64.Cond.Ae, slow_rt)
    e.AluRR(masm_x64.AluOp.Cmp, w32, r10, r11)
    e.CmovRR(masm_x64.Cond.B, w32, r10, r11)
    e.StepR(masm_x64.StepOp.Inc, w32, r10)

    // Pack new `word0` (`FormRope | (flags << 32) | (depth << 48)`) into `r11`; move `total_units` into `r10`.
    e.MovRI(w32, r11, PipeFormRope)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w64, rcx, 32)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r10, 48)
    e.AluRR(masm_x64.AluOp.Or, w64, r11, rcx)
    e.AluRR(masm_x64.AluOp.Or, w64, r11, r10)
    e.MovRR(w64, r10, rax)

    // T11: require total `bytes >= RopeMinBytes` (`rax = ba + bb`); shorter non-ASCII/slice concats use slow path.
    e.MovRM(w32, rax, masm_x64.Mem.Indexed(r14, ra, masm_x64.Scale.S8, Trunc[i32](layout.StrByteLen)))
    e.MovRM(w32, rcx, masm_x64.Mem.Indexed(r14, rb, masm_x64.Scale.S8, Trunc[i32](layout.StrByteLen)))
    e.AluRR(masm_x64.AluOp.Add, w64, rax, rcx)
    e.AluRI(masm_x64.AluOp.Cmp, w64, rax, PipeRopeMinBytes)
    e.JccRelax(masm_x64.Cond.B, slow_rt)

    // Single-check nursery bump: `alloc_top == 0 => alloc_limit == 0`.
    e.MovRM(w64, r9, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocTop)))
    e.Lea(w64, rcx, masm_x64.Mem.Plus(r9, PipeFixedStrBytes))
    e.AluRM(masm_x64.AluOp.Cmp, w64, rcx, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocLimit)))
    e.JccRelax(masm_x64.Cond.A, slow_rt)
    e.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocTop)), rcx)

    // Stamp the 32-byte `FormRope` cell (`ObjGc = 0`, `OffHash = 0`, `OffWord3Hi = 0`).
    e.MovMR(w64, masm_x64.Mem.At(r9), r11)
    e.MovMR(w64, masm_x64.Mem.Plus(r9, Trunc[i32](layout.StrUnits)), r10)
    e.MovMR(w32, masm_x64.Mem.Plus(r9, Trunc[i32](layout.StrByteLen)), rax)
    e.MovMR(w32, masm_x64.Mem.Plus(r9, Trunc[i32](layout.StrRef)), ra)
    e.MovMR(w64, masm_x64.Mem.Plus(r9, Trunc[i32](layout.StrData)), rb)

    // Return tagged String word `word.EncodeStringUnchecked((r9 - r14) >> 3)` in `rax`.
    e.Bind(encode_ret)
    e.AluRR(masm_x64.AluOp.Sub, w64, r9, r14)
    e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r9, 3)
    e.MovImm64(rax, Trunc[i64](PipeStrTagHi))
    e.AluRR(masm_x64.AluOp.Or, w64, rax, r9)
    e.JmpRelax(done_rt)

    e.Bind(ret_b)
    e.MovImm64(rax, Trunc[i64](PipeStrTagHi))
    e.AluRR(masm_x64.AluOp.Or, w64, rax, rb)
    e.JmpRelax(done_rt)

    e.Bind(ret_a)
    e.MovImm64(rax, Trunc[i64](PipeStrTagHi))
    e.AluRR(masm_x64.AluOp.Or, w64, rax, ra)
    e.JmpRelax(done_rt)
}

// Legacy inline wrapper retained for `compile_macros.mk`'s `PipeEmitCallShim` fallback path.
PipeEmitStringConcatFast(ctx: mut PipeEmitCtx, slow_rt: masm_x64.Label, done_rt: masm_x64.Label) {
    abi := ctx.opts.abi
    e := mut ctx.code.enc
    general_path := e.NewLabel()
    ret_a := e.NewLabel()
    ra := PipeAbiArgReg(abi, 1)
    rb := PipeAbiArgReg(abi, 2)
    PipeEmitStringConcatHot(e, ra, rb, true, true, general_path, ret_a, slow_rt)
    e.JmpRelax(done_rt)
    PipeEmitStringConcatColdBody(e, ra, rb, general_path, ret_a, slow_rt, done_rt)
}

// Out-of-line `CallRuntime("StringConcat")` fast-path emitter (`W4A`): emits ONLY the straight-line
// `ASCII FormRope + ASCII FormFlat` fast path inline (ZERO taken jumps on hit!), and queues `general_path`,
// `ret_a`, and the full `HeliosClusterCallRuntime` fallback + `SentinelTest` + `PostCallDepCheck` into `ctx.str_slows`.
PipeTryEmitStringConcatCall(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!bool {
    ins := ctx.f.InstAt(ii)
    if ins.node == helios_ir.NoNode || int(ins.node) >= ctx.g.NodeCount() ||
        ctx.g.Op(ins.node) != helios_ir.Op.CallRuntime || ctx.g.InputCount(ins.node) != 2 {
        return false
    }
    if Cast[int](ins.imm) >= sem.RtEffects.Len() || sem.RtEffects[Cast[int](ins.imm)].name != "StringConcat" {
        return false
    }
    need_zext_a := !PipeIdxAlreadyZeroExt(ctx.g, ctx.g.Input(ins.node, 0))
    need_zext_b := !PipeIdxAlreadyZeroExt(ctx.g, ctx.g.Input(ins.node, 1))
    general_path := ctx.code.enc.NewLabel()
    ret_a := ctx.code.enc.NewLabel()
    slow_rt := ctx.code.enc.NewLabel()
    done_rt := ctx.code.enc.NewLabel()
    PipeEmitStringConcatHot(mut ctx.code.enc, PipeAbiArgReg(ctx.opts.abi, 1), PipeAbiArgReg(ctx.opts.abi, 2),
        need_zext_a, need_zext_b, general_path, ret_a, slow_rt)
    ctx.code.enc.Bind(done_rt)
    ctx.str_slows.Push(PipeStringConcatSlow(
        general_path: general_path,
        ret_a: ret_a,
        slow_rt: slow_rt,
        done_rt: done_rt,
        inst: ii,
        rt_imm: ins.imm,
    )) else { fail helios_ir.LimitError() }
    return true
}

// Emits the queued out-of-line cold paths (`general_path` + `slow_rt` runtime call + `SentinelTest` + `PostCallDepCheck`)
// for one `CallRuntime("StringConcat")` site (`W4A`).
PipeEmitStringConcatSlow(ctx: mut PipeEmitCtx, s: &PipeStringConcatSlow): layout.CompileError!void {
    PipeEmitStringConcatColdBody(mut ctx.code.enc, PipeAbiArgReg(ctx.opts.abi, 1), PipeAbiArgReg(ctx.opts.abi, 2),
        s.general_path, s.ret_a, s.slow_rt, s.done_rt)
    ctx.code.enc.Bind(s.slow_rt)
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    ctx.need_sentinel = true
    ret := ctx.code.enc.NewLabel()
    abi := ctx.opts.abi
    ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
    ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
    ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 3), Trunc[i32](s.rt_imm))
    slot_rt := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterCallRuntime)
    ctx.code.CallM(masm_x64.Mem.Rip(slot_rt))
    ctx.code.enc.Bind(ret)
    ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: s.inst)) else { fail helios_ir.LimitError() }
    ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
    PipeEmitPostCallDepCheck(ctx, s.inst)
    ctx.code.enc.JmpRelax(s.done_rt)
}

// ---- Direct Inline Pure-Scalar WebAssembly Exported Function Fast Call (`W1L`) ----

const HeliosWasmFnIndexDisp: i32 = Trunc[i32](closure.OffFunctionIndex)
const HeliosWasmCaptureCountDisp: i32 = Trunc[i32](closure.OffCaptureCount)
const HeliosWasmCap0Disp: i32 = Trunc[i32](closure.OffFirstCapture)
const HeliosWasmCap1Disp: i32 = Trunc[i32](closure.OffFirstCapture +% u64(layout.FrameWordBytes))
const HeliosWasmHandleDisp: i32 = Trunc[i32](cell.OffWasmHandle)
const HeliosWasmTrapFlag: u32 = 0x8000_0000

const PipeWasmParamGprs: [4]masm_x64.Gpr = [
    masm_x64.Gpr.Rdi,
    masm_x64.Gpr.Rsi,
    masm_x64.Gpr.Rdx,
    masm_x64.Gpr.Rcx,
]

const PipeWasmParamXmms: [4]masm_x64.Xmm = [
    masm_x64.Xmm.X0,
    masm_x64.Xmm.X1,
    masm_x64.Xmm.X2,
    masm_x64.Xmm.X3,
]

struct PipeWasmDirectSlow {
    slow_shim: masm_x64.Label
    trap_shim: masm_x64.Label
    done: masm_x64.Label
    inst: u32
    argc: u32
}

// Resolves a matching monomorphic pure-scalar `PipeWasmCallFast` hint for `CallFast(LowHostWasmDirect)` at `ii`.
// Strictly rejects nested inlined frame states (`parent != NoFrameState`) so outer PCs never alias inner callees.
PipeLookupWasmCallHint(ctx: &PipeEmitCtx, ii: u32, argc: int): ?PipeWasmCallFast {
    if ctx.wasm_calls.Len() == 0 {
        return none
    }
    ins := ctx.f.InstAt(ii)
    if ins.state == helios_ir.NoFrameState {
        return none
    }
    fs := ctx.g.FrameStateAt(ins.state)
    if fs.parent != helios_ir.NoFrameState {
        return none
    }
    fs_off := fs.offset
    var fallback: ?PipeWasmCallFast = none
    for wc in ctx.wasm_calls {
        if wc.inst_addr == 0 || wc.func_slot_addr == 0 || wc.dropped_addr == 0 ||
            wc.wasm_fn_index == 0 || wc.wasm_shape_id == 0 || wc.inst_shape_id == 0 || wc.target_inst_id == 0 ||
            int(wc.param_count) > 4 || argc < int(wc.param_count) {
            continue
        }
        if fs_off == wc.next_pc {
            return some(wc)
        }
        if fs_off == wc.ins_pc {
            fallback = some(wc)
        }
    }
    return fallback
}

// Emits a direct WebAssembly Exported Function call (`CallFast(LowHostWasmDirect)`, `W1L`):
//   - Always stages `[callee, this, arg0..arg_{argc-1}]` at `[rbp + js_call_off]` so fallback needs zero re-staging.
//   - When a verified monomorphic pure-scalar `PipeWasmCallFast` hint matches on Win64 (`argc >= param_count`),
//     emits a zero-trampoline straight-line inline call directly to `[func_slot_addr]` (automatically picking up
//     Liftoff -> Helios-Wasm O2 tier-up!) with zero taken branches on hit and out-of-line `slow_shim`/`trap_shim`.
//   - Otherwise emits a single C-ABI leaf call to `HeliosClusterWasmDirect(cx, stage_ptr, argc)`.
PipeEmitWasmDirectCall(ctx: mut PipeEmitCtx, ii: u32, nins: int): layout.CompileError!void {
    f := ctx.f
    al := ctx.al
    abi := ctx.opts.abi
    argc := nins - 2
    for k in 0..nins {
        slot_off := ctx.js_call_off + k * layout.FrameWordBytes
        try PipeEmitStoreWordToSlot(mut ctx.code.enc, f, al.OperandLoc(f, ii, k), slot_off)
    }
    ctx.need_sentinel = true
    hint_opt := PipeLookupWasmCallHint(&*ctx, ii, argc)
    h := hint_opt else {
        // `PipeEmitCallFast` already emitted `Vzeroupper()` when `ctx.uses_ymm`.
        ret := ctx.code.enc.NewLabel()
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
        ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
        ctx.code.enc.Lea(masm_x64.Width.W64, PipeAbiArgReg(abi, 1), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 2), Trunc[i32](argc))
        slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterWasmDirect)
        ctx.code.CallM(masm_x64.Mem.Rip(slot))
        ctx.code.enc.Bind(ret)
        ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
        ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
        PipeEmitPostCallDepCheck(ctx, ii)
        return
    }

    w8 := masm_x64.Width.W8
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    rdx := masm_x64.Gpr.Rdx
    rbx := masm_x64.Gpr.Rbx
    r10 := masm_x64.Gpr.R10
    r11 := masm_x64.Gpr.R11
    r12 := masm_x64.Gpr.R12
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15
    rbp := masm_x64.Gpr.Rbp

    slow_shim := ctx.code.enc.NewLabel()
    trap_shim := ctx.code.enc.NewLabel()
    done := ctx.code.enc.NewLabel()

    // 1. Moving-GC-safe callee guard: verify non-zero Object, exact Exported Wasm Function shape,
    //    `capture_count == 2`, `cap1 == BoxInt32(target_func_idx)`, and `cap0` is the matching
    //    `InstanceWasmInstance` with `OffWasmHandle == target_inst_id`.
    ctx.code.enc.MovRM(w64, rax, masm_x64.Mem.Plus(rbp, Trunc[i32](ctx.js_call_off)))
    ctx.code.enc.MovRR(w64, rcx, rax)
    ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, w64, rcx, 32)
    ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w32, rcx, Trunc[i32](word.HiObject))
    ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_shim)
    ctx.code.enc.MovRR(w32, rcx, rax)
    ctx.code.enc.TestRR(w32, rcx, rcx)
    ctx.code.enc.JccRelax(masm_x64.Cond.E, slow_shim)
    ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, rcx, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)), Trunc[i32](h.wasm_shape_id))
    ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_shim)
    ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, rcx, masm_x64.Scale.S8, HeliosWasmFnIndexDisp), Trunc[i32](h.wasm_fn_index))
    ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_shim)
    ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, rcx, masm_x64.Scale.S8, HeliosWasmCaptureCountDisp), 2)
    ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_shim)
    want_cap1 := word.BoxInt32(Trunc[i32](h.target_func_idx))
    ctx.code.enc.MovImm64(rdx, Trunc[i64](want_cap1))
    ctx.code.enc.AluRM(masm_x64.AluOp.Cmp, w64, rdx, masm_x64.Mem.Indexed(r14, rcx, masm_x64.Scale.S8, HeliosWasmCap1Disp))
    ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_shim)
    ctx.code.enc.MovRM(w64, rax, masm_x64.Mem.Indexed(r14, rcx, masm_x64.Scale.S8, HeliosWasmCap0Disp))
    ctx.code.enc.MovRR(w64, rdx, rax)
    ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, w64, rdx, 32)
    ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w32, rdx, Trunc[i32](word.HiObject))
    ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_shim)
    ctx.code.enc.MovRR(w32, rdx, rax)
    ctx.code.enc.TestRR(w32, rdx, rdx)
    ctx.code.enc.JccRelax(masm_x64.Cond.E, slow_shim)
    ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, rdx, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)), Trunc[i32](h.inst_shape_id))
    ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_shim)
    ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, rdx, masm_x64.Scale.S8, HeliosWasmHandleDisp), Trunc[i32](h.target_inst_id))
    ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_shim)

    // 2. Verify module is still live (`dropped == 0`), `stack_limit` matches `Cx.stack_limit`, and load live `target_pc`
    //    from `inst.func_table[func_idx]` into `r10` (never a Wasm param GPR).
    ctx.code.enc.MovImm64(r11, Trunc[i64](h.dropped_addr))
    ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, w8, masm_x64.Mem.At(r11), 0)
    ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_shim)
    ctx.code.enc.MovImm64(r12, Trunc[i64](h.inst_addr))
    ctx.code.enc.MovRM(w64, r11, masm_x64.Mem.Plus(r12, h.off_stack_limit))
    ctx.code.enc.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxStackLimit)))
    ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_shim)
    ctx.code.enc.MovImm64(r10, Trunc[i64](h.func_slot_addr))
    ctx.code.enc.MovRM(w64, r10, masm_x64.Mem.At(r10))
    ctx.code.enc.TestRR(w64, r10, r10)
    ctx.code.enc.JccRelax(masm_x64.Cond.E, slow_shim)

    // 3. Unbox `0..4` scalar parameters directly into frozen Wasm ABI parameter registers
    //    (`PipeEmitCallFast` already emitted `Vzeroupper()` when `ctx.uses_ymm`).
    var gpr_i := 0
    var xmm_i := 0
    for p in 0..int(h.param_count) {
        arg_off := ctx.js_call_off + (2 + p) * layout.FrameWordBytes
        ctx.code.enc.MovRM(w64, rax, masm_x64.Mem.Plus(rbp, Trunc[i32](arg_off)))
        pt := h.param_types[p]
        if pt == PipeWasmValI32 {
            ctx.code.enc.MovRR(w64, r11, rax)
            ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 32)
            ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](word.HiInt32))
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_shim)
            ctx.code.enc.MovRR(w32, PipeWasmParamGprs[gpr_i], rax)
            gpr_i += 1
        } else {
            px := PipeWasmParamXmms[xmm_i]
            is_int := ctx.code.enc.NewLabel()
            unboxed := ctx.code.enc.NewLabel()
            ctx.code.enc.MovImm64(r11, Trunc[i64](word.DoubleLimit))
            ctx.code.enc.AluRR(masm_x64.AluOp.Cmp, w64, rax, r11)
            ctx.code.enc.JccRelax(masm_x64.Cond.Ae, is_int)
            ctx.code.enc.MovdXR(w64, px, rax)
            if pt == PipeWasmValF32 {
                ctx.code.enc.SseRR(masm_x64.VecOp.Cvtsd2ss, px, px)
            }
            ctx.code.enc.JmpRelax(unboxed)
            ctx.code.enc.Bind(is_int)
            ctx.code.enc.MovRR(w64, r11, rax)
            ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 32)
            ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](word.HiInt32))
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_shim)
            ctx.code.enc.SseRR(masm_x64.VecOp.Xorpd, px, px)
            if pt == PipeWasmValF32 {
                ctx.code.enc.Cvtsi2ss(w32, px, rax)
            } else {
                ctx.code.enc.Cvtsi2sdXR(w32, px, rax)
            }
            ctx.code.enc.Bind(unboxed)
            xmm_i += 1
        }
    }

    // 4. Clear `trap_code`, zero `rbx` (`RegMem0Base`, pure module has 0 memories), and call `target_pc` directly!
    //    Sound: `is_pure_fast == true` guarantees 0 memories/tables/globals/imports -> 0 Halo GC / 0 JS re-entry.
    ctx.code.enc.MovMI(w64, masm_x64.Mem.Plus(r12, h.off_trap_code), 0)
    ctx.code.enc.AluRR(masm_x64.AluOp.Xor, w32, rbx, rbx)
    ctx.code.CallR(r10)

    // 5. Check Wasm trap; if trapped, route to out-of-line `trap_shim` to throw exact `WebAssembly.RuntimeError`.
    ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, w64, masm_x64.Mem.Plus(r12, h.off_trap_code), 0)
    ctx.code.enc.JccRelax(masm_x64.Cond.Ne, trap_shim)

    // 6. Box scalar return value into NaN-boxed `word.Value` in `rax`.
    if h.ret_type == PipeWasmValVoid {
        ctx.code.enc.MovImm64(rax, Trunc[i64](word.Undefined))
    } else if h.ret_type == PipeWasmValI32 {
        ctx.code.enc.MovRR(w32, rax, rax)
        ctx.code.enc.MovImm64(r11, Trunc[i64](word.DoubleLimit))
        ctx.code.enc.AluRR(masm_x64.AluOp.Or, w64, rax, r11)
    } else {
        if h.ret_type == PipeWasmValF32 {
            ctx.code.enc.SseRR(masm_x64.VecOp.Cvtss2sd, masm_x64.Xmm.X0, masm_x64.Xmm.X0)
        }
        is_nan := ctx.code.enc.NewLabel()
        boxed_fp := ctx.code.enc.NewLabel()
        ctx.code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, masm_x64.Xmm.X0, masm_x64.Xmm.X0)
        ctx.code.enc.JccRelax(masm_x64.Cond.P, is_nan)
        ctx.code.enc.MovdRX(w64, rax, masm_x64.Xmm.X0)
        ctx.code.enc.JmpRelax(boxed_fp)
        ctx.code.enc.Bind(is_nan)
        ctx.code.enc.MovImm64(rax, Trunc[i64](word.CanonicalNaN))
        ctx.code.enc.Bind(boxed_fp)
    }

    // 7. Non-RMW relaxed telemetry bump (`native_calls` & `fast_wrapper_calls`, avoiding ~18-cycle `lock xadd`).
    if h.native_calls_addr != 0 {
        ctx.code.enc.MovImm64(r11, Trunc[i64](h.native_calls_addr))
        ctx.code.enc.AluMI(masm_x64.AluOp.Add, w64, masm_x64.Mem.At(r11), 1)
    }
    if h.fast_calls_addr != 0 {
        ctx.code.enc.MovImm64(r11, Trunc[i64](h.fast_calls_addr))
        ctx.code.enc.AluMI(masm_x64.AluOp.Add, w64, masm_x64.Mem.At(r11), 1)
    }

    ctx.code.enc.Bind(done)
    ctx.wasm_slows.Push(PipeWasmDirectSlow(
        slow_shim: slow_shim,
        trap_shim: trap_shim,
        done: done,
        inst: ii,
        argc: Trunc[u32](argc),
    )) else { fail helios_ir.LimitError() }
}

// Emits the out-of-line `slow_shim` (polymorphic/coercion/stateful/miss) and `trap_shim` (Wasm trap throw)
// paths for one inline `PipeEmitWasmDirectCall` site (`W1L`), each with exact `CxExitFp`/`CxExitPc` + `StackMap`.
PipeEmitWasmDirectSlow(ctx: mut PipeEmitCtx, w: &PipeWasmDirectSlow): layout.CompileError!void {
    abi := ctx.opts.abi
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r15 := masm_x64.Gpr.R15

    ctx.code.enc.Bind(w.slow_shim)
    slow_ret := ctx.code.enc.NewLabel()
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(w64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(slow_ret))
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(w64, PipeAbiArgReg(abi, 0), r15)
    ctx.code.enc.Lea(w64, PipeAbiArgReg(abi, 1), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
    ctx.code.enc.MovRI(w32, PipeAbiArgReg(abi, 2), Trunc[i32](w.argc))
    slot_s := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterWasmDirect)
    ctx.code.CallM(masm_x64.Mem.Rip(slot_s))
    ctx.code.enc.Bind(slow_ret)
    ctx.smap_sites.Push(PipeSmapSite(label: slow_ret, inst: w.inst)) else { fail helios_ir.LimitError() }
    ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
    PipeEmitPostCallDepCheck(ctx, w.inst)
    ctx.code.enc.JmpRelax(w.done)

    ctx.code.enc.Bind(w.trap_shim)
    trap_ret := ctx.code.enc.NewLabel()
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(w64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(trap_ret))
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(w64, PipeAbiArgReg(abi, 0), r15)
    ctx.code.enc.MovRR(w64, PipeAbiArgReg(abi, 1), masm_x64.Gpr.R12)
    ctx.code.enc.MovRI(w32, PipeAbiArgReg(abi, 2), Trunc[i32](HeliosWasmTrapFlag))
    slot_t := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterWasmDirect)
    ctx.code.CallM(masm_x64.Mem.Rip(slot_t))
    ctx.code.enc.Bind(trap_ret)
    ctx.smap_sites.Push(PipeSmapSite(label: trap_ret, inst: w.inst)) else { fail helios_ir.LimitError() }
    ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
    PipeEmitPostCallDepCheck(ctx, w.inst)
    ctx.code.enc.JmpRelax(w.done)
}
