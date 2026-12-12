// Helios x86-64 runtime, allocation, write-barrier, and call macro expansions (`O12B`, design/12-jit.md 3.8, 5.6, 5.7, 5.13):
//   - `MopX64.Barrier` (`CT6.2` inline SATB + generational write barrier + `02 BR4` `StoreInit` fast path)
//   - `MopX64.AllocInline` (inline bump-pointer nursery allocation + out-of-line `ShimId.AllocSlow` with `StackMap`)
//   - `MopX64.CallFast` (direct `CodeRel32` JS-to-JS call + `LowHostEntryBit` fast host call with `StackMap`)
//   - `MopX64.CallStub` (direct call to compiled `icc` native IC stub with `StackMap` + `IcInterpret` fallback)
//   - `MopX64.CallShim` (`CallGeneric` with exact `(op, pc)` & `CallRuntime` argument marshaling + `StackMap`)
//   - `MopX64.CallJs` (default-form `CallJs` + `ConstructJs` with `StackMap`)

import helios
import helios_ir
import layout
import masm
import masm_x64
import oct_exec.ic
import oct_front.spectrum.sem
import oct_heap.barrier
import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
import oct_front.spectrum.ops
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import std.mem

/// Cluster-table relocation id: data-cage base address (`Abs64Cluster`).
export const HeliosClusterDataCage: u32 = 1
/// Cluster-table relocation id: IEEE-754 `f64` remainder leaf helper (`Abs64Cluster`).
export const HeliosClusterF64Mod: u32 = 2
/// Cluster-table relocation id: IEEE-754 `f64` power leaf helper (`Abs64Cluster`).
export const HeliosClusterF64Pow: u32 = 3
/// Cluster-table relocation id: `typeof` string atom helper (`Abs64Cluster`).
export const HeliosClusterTypeOf: u32 = 4
/// Cluster-table relocation id: string UTF-16 code-unit helper (`Abs64Cluster`).
export const HeliosClusterStrCodeUnit: u32 = 5
/// Cluster-table relocation id: compiled `icc` native IC stub pointer table (`Abs64Cluster`).
export const HeliosClusterIcStubs: u32 = 6
/// Cluster-table relocation id: fast host-function direct entry table (`Abs64Cluster`).
export const HeliosClusterHostFastTable: u32 = 7
/// Cluster-table relocation id: `ConstructJs` leaf helper (`Abs64Cluster`).
export const HeliosClusterConstructJs: u32 = 8
/// Cluster-table relocation id: global-cell store helper with VC7 invalidation (`Abs64Cluster`).
export const HeliosClusterStoreGlobalRef: u32 = 9
/// Cluster-table relocation id: generic Spectrum op fallback helper (`Abs64Cluster`).
export const HeliosClusterGenericOp: u32 = 10
/// Cluster-table relocation id: general `CallJs` slow-path helper (`BoundFunction`/`Proxy`/non-closure; `O16`).
export const HeliosClusterCallJs: u32 = 11
/// Cluster-table relocation id: Spectrum `CallRuntime` helper (`StringConcat`/`StringEq`/`BigInt*`; `O16`).
export const HeliosClusterCallRuntime: u32 = 12
/// Cluster-table relocation id: O(1) megamorphic `GetNamed` cache leaf helper (`Abs64Cluster`).
export const HeliosClusterMegaGet: u32 = 13
/// Cluster-table relocation id: O(1) megamorphic `SetNamed` cache leaf helper (`Abs64Cluster`).
export const HeliosClusterMegaSet: u32 = 14
/// Cluster-table relocation id: direct 3-arg `RegExp.prototype.{exec,test}` C-ABI leaf helper (`Abs64Cluster`).
export const HeliosClusterRegExpDirect: u32 = 15
/// Cluster-table relocation id: direct WebAssembly Exported Function / fallback C-ABI leaf helper (`Abs64Cluster`, `W1L`).
export const HeliosClusterWasmDirect: u32 = 16
/// Cluster-table relocation id: direct `Op.CreateClosure` leaf helper (`Abs64Cluster`).
export const HeliosClusterCreateClosure: u32 = 17
/// Cluster-table relocation id: live module-binding read leaf helper (`Abs64Cluster`).
export const HeliosClusterLdModuleVar: u32 = 18
/// Cluster-table relocation id: direct 3-arg builtin (`Array.prototype.push`, `String`) C-ABI leaf.
export const HeliosClusterBuiltinDirect: u32 = 19

/// `PipeWasmCallFast` scalar type tag: void (return only).
export const PipeWasmValVoid: u8 = 0
/// `PipeWasmCallFast` scalar type tag: Wasm `i32`.
export const PipeWasmValI32: u8 = 1
/// `PipeWasmCallFast` scalar type tag: Wasm `f32`.
export const PipeWasmValF32: u8 = 2
/// `PipeWasmCallFast` scalar type tag: Wasm `f64`.
export const PipeWasmValF64: u8 = 3

const HeliosShapeInstTypeDisp: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("instance_type"))
const HeliosShapeSlotShift: u8 = 6
const HeliosShapeIndexMask: i32 = 0x00FF_FFFF
const HeliosInstanceFunction: i32 = Trunc[i32](cell.InstanceFunction)
const HeliosCallableDirectRange: i32 = Trunc[i32](cell.InstanceMethodFunction - cell.InstanceFunction)
const HeliosClosureRealmDisp: i32 = Trunc[i32](closure.OffFunctionRealm)

/// `ShimId.AllocSlow` allocation kind tag: ordinary object cell.
export const HeliosAllocKindObject: u32 = 0
/// `ShimId.AllocSlow` allocation kind tag: closure capture cell.
export const HeliosAllocKindCell: u32 = 1
/// `ShimId.AllocSlow` allocation kind tag: dense array with initialized lattice backing store.
export const HeliosAllocKindArray: u32 = 2
/// `ShimId.AllocSlow` allocation kind tag: arguments object.
export const HeliosAllocKindArguments: u32 = 3

// Tracks an out-of-line write-barrier slow path queued for a `MopX64.Barrier` site.
struct PipeBarrierSlow {
    mark: masm_x64.Label
    incoming: masm_x64.Label
    remember: masm_x64.Label
    done: masm_x64.Label
    inst: u32
    imm: u64
    has_idx: bool
    is_init: bool
    ref32: bool
    skip_remember: bool
}

// Tracks an out-of-line `ShimId.AllocSlow` path queued for a `MopX64.AllocInline` site.
struct PipeAllocSlow {
    slow: masm_x64.Label
    done: masm_x64.Label
    inst: u32
    op: helios_ir.Op
    imm: u64
}

// True when the previous value in `StoreField(obj, _, off)` is provably a non-reference (so SATB logging is a
// no-op, CT6.2 / BR4): either `obj` was freshly allocated by `AllocObject` in the same block (all inline slots
// initialized to `word.Undefined`) or the immediately preceding write to `(obj, off)` in the same block stored a
// statically non-reference primitive, with zero intervening safepoints, calls, allocations, or aliasing writes.
PipeSlotPrevIsNonRef(g: &helios_ir.Graph, store_n: helios_ir.NodeId): bool {
    if store_n == helios_ir.NoNode || int(store_n) >= g.NodeCount() || g.IsDead(store_n) {
        return false
    }
    if g.Op(store_n) != helios_ir.Op.StoreField || g.InputCount(store_n) < 2 {
        return false
    }
    obj := g.Input(store_n, 0)
    off := g.NodeAt(store_n).imm
    var cur := g.Prev(store_n)
    var steps := 0
    for cur != helios_ir.NoNode && steps < 64 {
        steps += 1
        nd := g.NodeAt(cur)
        if cur == obj && nd.op == helios_ir.Op.AllocObject {
            return true
        }
        if nd.op == helios_ir.Op.StoreField && g.InputCount(cur) >= 2 && g.Input(cur, 0) == obj && nd.imm == off {
            return PipeIsStaticNonRef(g, g.Input(cur, 1))
        }
        if g.IsSafepoint(cur) || nd.effect == helios_ir.Effect.Call || nd.effect == helios_ir.Effect.Alloc {
            return false
        }
        if nd.effect == helios_ir.Effect.Write {
            if nd.op == helios_ir.Op.StoreField && nd.imm != off {
                cur = g.Prev(cur)
                continue
            }
            if nd.op == helios_ir.Op.StoreGlobal {
                cur = g.Prev(cur)
                continue
            }
            return false
        }
        cur = g.Prev(cur)
    }
    return false
}

// ---- Barrier (CT6.2 SATB + Generational Nursery Barrier + BR4 StoreInit) ----

PipeEmitBarrier(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    ops := ctx.f.Operands(ii)
    if ops.Len() < 2 {
        fail layout.CompileError.Internal()
    }
    has_idx := ops.Len() >= 3
    is_init := ins.node != helios_ir.NoNode && int(ins.node) < ctx.g.NodeCount() && (ctx.g.NodeAt(ins.node).flags & helios_ir.StoreInit) != 0
    ref32 := ctx.f.VregAt(ops[1].vreg).rep == helios_ir.Rep.Index32
    val_in_idx := if has_idx { 2 } else { 1 }
    skip_remember := !ref32 && ins.node != helios_ir.NoNode && int(ins.node) < ctx.g.NodeCount() &&
        ctx.g.InputCount(ins.node) > val_in_idx && PipeIsStaticNonRef(ctx.g, ctx.g.Input(ins.node, val_in_idx))
    skip_satb := is_init || (skip_remember && !has_idx && ins.node != helios_ir.NoNode &&
        int(ins.node) < ctx.g.NodeCount() && PipeSlotPrevIsNonRef(ctx.g, ins.node))
    if skip_remember && skip_satb {
        // Statically primitive store into a provably non-ref slot: neither SATB nor generational barrier applies.
        return
    }
    obj_loc := ctx.al.OperandLoc(ctx.f, ii, 0)
    val_loc := ctx.al.OperandLoc(ctx.f, ii, 1)

    e := mut ctx.code.enc
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15

    mark := e.NewLabel()
    incoming := e.NewLabel()
    remember := e.NewLabel()
    done := e.NewLabel()

    // Step 1: SATB marking check (skipped when `skip_satb` proves the overwritten slot holds no prior heap ref).
    if !skip_satb {
        e.TestMI(masm_x64.Width.W8, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxBarrierState)), Trunc[i32](barrier.BarrierStateMarkingMask))
        e.JccRelax(masm_x64.Cond.Ne, mark)
    }
    e.Bind(incoming)

    if !skip_remember {
        // Step 2: test whether the stored value is a heap reference.
        if ref32 {
            try PipeLoadGpr(e, ctx.f, r11, val_loc, w32)
            e.TestRR(w32, r11, r11)
            e.JccRelax(masm_x64.Cond.E, done)
        } else {
            try PipeLoadGpr(e, ctx.f, r11, val_loc, w64)
            e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 48)
            e.AluRI(masm_x64.AluOp.Sub, w32, r11, Trunc[i32](word.RefBase >> 48))
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32]((word.RefSpan >> 48) - 1))
            e.JccRelax(masm_x64.Cond.A, done)
        }

        // Step 3: generational barrier flag test on receiver cell (`ObjGc & GcBarrier`).
        try PipeLoadGpr(e, ctx.f, r11, obj_loc, w32)
        e.TestMI(masm_x64.Width.W8, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ObjGc)), i32(cage.GcBarrier))
        e.JccRelax(masm_x64.Cond.Ne, remember)
        e.Bind(done)
    }

    ctx.bar_slows.Push(PipeBarrierSlow(
        mark: mark,
        incoming: incoming,
        remember: remember,
        done: done,
        inst: ii,
        imm: ins.imm,
        has_idx: has_idx,
        is_init: skip_satb,
        ref32: ref32,
        skip_remember: skip_remember,
    )) else { fail helios_ir.LimitError() }
}

// Computes the barrier's field byte offset into `r11`: `disp` for `StoreField`, or
// `ElemsHeaderBytes + (((start + idx) mod 2^32) << scale)` for `StoreElement`.
PipeEmitBarrierFieldOff(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, b: &PipeBarrierSlow): layout.CompileError!void {
    disp := MopDispOffset(b.imm)
    if !b.has_idx {
        e.MovRI(masm_x64.Width.W32, masm_x64.Gpr.R11, disp)
        return
    }
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    obj_loc := al.OperandLoc(f, b.inst, 0)
    idx_loc := al.OperandLoc(f, b.inst, 2)
    scale := MopDispScale(b.imm)
    try PipeLoadGpr(e, f, r11, obj_loc, w32)
    e.MovRM(w32, r11, masm_x64.Mem.Indexed(masm_x64.Gpr.R14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ElemsStart)))
    match idx_loc.kind {
        .Gpr { e.AluRR(masm_x64.AluOp.Add, w32, r11, PipeMasmGpr(idx_loc.Gpr())) }
        .Slot { e.AluRM(masm_x64.AluOp.Add, w32, r11, PipeSlotMem(idx_loc.at)) }
        .Const { e.AluRI(masm_x64.AluOp.Add, w32, r11, Trunc[i32](f.ConstAt(Trunc[u32](idx_loc.at)).bits)) }
        _ { fail layout.CompileError.Internal() }
    }
    e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, scale)
    e.AluRI(masm_x64.AluOp.Add, w64, r11, disp)
}

// Emits a `ShimId.BarrierSlow(cx, obj, bytes=0, val_idx, off_flags)` call preserving all volatile registers.
PipeEmitBarrierSlowCall(ctx: mut PipeEmitCtx, b: &PipeBarrierSlow, flush: bool): layout.CompileError!void {
    abi := ctx.opts.abi
    f := ctx.f
    al := ctx.al
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    obj_loc := al.OperandLoc(f, b.inst, 0)
    val_loc := al.OperandLoc(f, b.inst, 1)
    ref32 := b.ref32

    // Stage obj -> Tmp0, val -> Tmp1, off_flags -> Tmp2 BEFORE saving volatile regs!
    try PipeLoadGpr(mut ctx.code.enc, f, r11, obj_loc, w32)
    ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), r11)
    if flush {
        ctx.code.enc.MovMI(w64, PipeRspMem(PipeAuxTmp1Off), 0)
    } else {
        try PipeLoadGpr(mut ctx.code.enc, f, r11, val_loc, w32)
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp1Off), r11)
    }
    try PipeEmitBarrierFieldOff(mut ctx.code.enc, f, al, b)
    var extra_flags: u64 = 0
    if ref32 {
        extra_flags |= barrier.BarrierFlagRef32
    }
    if flush {
        extra_flags |= barrier.BarrierFlagFlush
    }
    if extra_flags != 0 {
        k := ctx.code.enc.Const64(extra_flags)
        ctx.code.enc.AluRM(masm_x64.AluOp.Or, w64, r11, masm_x64.Mem.Rip(k))
    }
    ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp2Off), r11)

    PipeSaveVolatileRegs(mut ctx.code.enc, abi, ctx.uses_ymm, false, false)
    if abi == helios_ir.Abi.Win64 {
        // Win64: rcx=cx (loaded by CallShim), rdx=obj, r8=bytes(0 -> resolved by EntBarrierIn), r9=val, [rsp+32]=off_flags.
        ctx.code.enc.MovRM(w32, masm_x64.Gpr.Rdx, PipeRspMem(PipeAuxTmp0Off))
        ctx.code.enc.AluRR(masm_x64.AluOp.Xor, w32, masm_x64.Gpr.R8, masm_x64.Gpr.R8)
        ctx.code.enc.MovRM(w32, masm_x64.Gpr.R9, PipeRspMem(PipeAuxTmp1Off))
        ctx.code.enc.MovRM(w64, r11, PipeRspMem(PipeAuxTmp2Off))
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxArg5Off), r11)
    } else {
        // SysV: rdi=cx (loaded by PipeEmitShimCall), rsi=obj, rdx=0, rcx=val, r8=off_flags.
        ctx.code.enc.MovRM(w32, masm_x64.Gpr.Rsi, PipeRspMem(PipeAuxTmp0Off))
        ctx.code.enc.AluRR(masm_x64.AluOp.Xor, w32, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rdx)
        ctx.code.enc.MovRM(w32, masm_x64.Gpr.Rcx, PipeRspMem(PipeAuxTmp1Off))
        ctx.code.enc.MovRM(w64, masm_x64.Gpr.R8, PipeRspMem(PipeAuxTmp2Off))
    }
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    ret := try PipeEmitShimCall(abi, &ctx.frame, mut ctx.code, masm.ShimId.BarrierSlow, none)
    ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: b.inst)) else { fail helios_ir.LimitError() }
    PipeSaveVolatileRegs(mut ctx.code.enc, abi, ctx.uses_ymm, true, false)
}

// Emits out-of-line SATB + generational slow paths for `b`.
PipeEmitBarrierSlow(ctx: mut PipeEmitCtx, b: &PipeBarrierSlow): layout.CompileError!void {
    f := ctx.f
    al := ctx.al
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15
    is_init := b.is_init
    ref32 := b.ref32

    if !is_init {
        // CT6.2 SATB old-value load & inline append (flush via BarrierSlow if full).
        ctx.code.enc.Bind(b.mark)
        try PipeEmitBarrierFieldOff(mut ctx.code.enc, f, al, b)
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), r11)
        try PipeLoadGpr(mut ctx.code.enc, f, r11, al.OperandLoc(f, b.inst, 0), w32)
        ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, 3)
        ctx.code.enc.AluRM(masm_x64.AluOp.Add, w64, r11, PipeRspMem(PipeAuxTmp0Off))
        if ref32 {
            ctx.code.enc.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S1, IselNoDisp))
        } else {
            ctx.code.enc.MovRM(w64, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S1, IselNoDisp))
            ctx.code.enc.MovMR(w32, PipeRspMem(PipeAuxOldIdxOff), r11)
            ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 48)
            ctx.code.enc.AluRI(masm_x64.AluOp.Sub, w32, r11, Trunc[i32](word.RefBase >> 48))
            ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32]((word.RefSpan >> 48) - 1))
            ctx.code.enc.JccRelax(masm_x64.Cond.A, b.incoming)
            ctx.code.enc.MovRM(w32, r11, PipeRspMem(PipeAuxOldIdxOff))
        }
        ctx.code.enc.TestRR(w32, r11, r11)
        ctx.code.enc.JccRelax(masm_x64.Cond.E, b.incoming)
        ctx.code.enc.MovMR(w32, PipeRspMem(PipeAuxOldIdxOff), r11)

        // Append `old_idx` at `[cx.satb_cursor]` if `cursor < limit`, else flush first.
        satb_full := ctx.code.enc.NewLabel()
        satb_append := ctx.code.enc.NewLabel()
        ctx.code.enc.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxSatbCursor)))
        ctx.code.enc.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxSatbLimit)))
        ctx.code.enc.JccRelax(masm_x64.Cond.Ae, satb_full)

        ctx.code.enc.Bind(satb_append)
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRM(w32, masm_x64.Gpr.Rax, PipeRspMem(PipeAuxOldIdxOff))
        ctx.code.enc.MovMR(w32, masm_x64.Mem.At(r11), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRM(w64, masm_x64.Gpr.Rax, PipeRspMem(PipeAuxTmp0Off))
        ctx.code.enc.AluRI(masm_x64.AluOp.Add, w64, r11, Trunc[i32](layout.ValueHighHalf))
        ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxSatbCursor)), r11)
        ctx.code.enc.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxSatbLimit)))
        ctx.code.enc.JccRelax(masm_x64.Cond.B, b.incoming)
        // Filled the buffer: flush cleanly and resume.
        try PipeEmitBarrierSlowCall(ctx, b, true)
        ctx.code.enc.JmpRelax(b.incoming)

        ctx.code.enc.Bind(satb_full)
        try PipeEmitBarrierSlowCall(ctx, b, true)
        ctx.code.enc.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxSatbCursor)))
        ctx.code.enc.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxSatbLimit)))
        ctx.code.enc.JccRelax(masm_x64.Cond.B, satb_append)
        ctx.code.enc.JmpRelax(b.incoming)
    }

    if !b.skip_remember {
        // Generational / evacuation / backstop slow path.
        ctx.code.enc.Bind(b.remember)
        try PipeEmitBarrierSlowCall(ctx, b, false)
        ctx.code.enc.JmpRelax(b.done)
    }
}

// ---- AllocInline (inline bump-pointer nursery allocation + out-of-line AllocSlow with StackMap) ----

PipeEmitAllocInline(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    if ins.node == helios_ir.NoNode || int(ins.node) >= ctx.g.NodeCount() {
        fail layout.CompileError.Internal()
    }
    op := ctx.g.Op(ins.node)
    nins := ctx.g.InputCount(ins.node)
    d_loc := ctx.al.OperandLoc(ctx.f, ii, nins)
    e := mut ctx.code.enc
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15

    slow := e.NewLabel()
    done := e.NewLabel()
    ctx.need_sentinel = true

    match op {
        .AllocObject {
            // Fast inline nursery bump (`MachLift` clobbers `ShimCallClobbers`: rax, rcx, rdx, r8, r9, r10 free!).
            shape_id := Trunc[u32](ins.imm)
            // Bits 32..39 optionally carry compile-time `total_words = u8(inline_cap + internal_words)` (1..=255,
            // ordinary objects with `internal_words == 0`); `0` falls back to dynamic `CxShapeTable` lookup.
            const_words := int(Trunc[u32]((ins.imm >> 32) & 0xFF))
            if const_words == 0 {
                e.MovRM(w64, masm_x64.Gpr.Rdx, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxShapeTable)))
                e.MovRI(w32, masm_x64.Gpr.Rcx, Trunc[i32](shape_id & 0x00FF_FFFF))
                e.ShiftRI(masm_x64.ShiftOp.Shl, w64, masm_x64.Gpr.Rcx, ShapeRecShift)
                e.AluRR(masm_x64.AluOp.Add, w64, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rcx)
                e.MovzxRM(w32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Plus(masm_x64.Gpr.Rdx, ShapeRecInlineCapOff))
                e.MovzxRM(w32, masm_x64.Gpr.Rcx, masm_x64.Width.W8, masm_x64.Mem.Plus(masm_x64.Gpr.Rdx, ShapeRecInternalWordsOff))
                e.AluRR(masm_x64.AluOp.Add, w32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rcx)
            }

            // Bump check: bail to slow path under GC/barrier stress, pending collection, or when `top == 0 || top + size > limit`.
            stress_mask := Trunc[i32](barrier.StressBarrierSlow | halo.StressGcEveryAlloc | halo.StressGcEveryN | halo.StressNurseryEverySafepoint)
            e.TestMI(w32, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxStress)), stress_mask)
            e.JccRelax(masm_x64.Cond.Ne, slow)
            e.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxCollectDue)), 0)
            e.JccRelax(masm_x64.Cond.Ne, slow)
            e.MovRM(w64, masm_x64.Gpr.R9, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocTop)))
            e.TestRR(w64, masm_x64.Gpr.R9, masm_x64.Gpr.R9)
            e.JccRelax(masm_x64.Cond.E, slow)
            if const_words != 0 {
                alloc_bytes := layout.ObjectHeaderBytes + const_words * layout.FrameWordBytes
                e.Lea(w64, masm_x64.Gpr.R10, masm_x64.Mem.Plus(masm_x64.Gpr.R9, Trunc[i32](alloc_bytes)))
            } else {
                e.Lea(w64, masm_x64.Gpr.R10, masm_x64.Mem.Indexed(masm_x64.Gpr.R9, masm_x64.Gpr.Rax, masm_x64.Scale.S8, Trunc[i32](layout.ObjectHeaderBytes)))
            }
            e.AluRM(masm_x64.AluOp.Cmp, w64, masm_x64.Gpr.R10, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocLimit)))
            e.JccRelax(masm_x64.Cond.A, slow)
            e.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocTop)), masm_x64.Gpr.R10)

            // Stamp header word 0 (`shape_id | (KindPackedInt32 << 32)`), word 1 (`0`), and `undefined` payload words.
            w0 := u64(shape_id) | (u64(elements.KindPackedInt32) << 32)
            e.MovImm64(masm_x64.Gpr.Rcx, Trunc[i64](w0))
            e.MovMR(w64, masm_x64.Mem.At(masm_x64.Gpr.R9), masm_x64.Gpr.Rcx)
            e.AluRR(masm_x64.AluOp.Xor, w32, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx)
            e.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R9, Trunc[i32](layout.ObjElements)), masm_x64.Gpr.Rcx)
            e.MovImm64(masm_x64.Gpr.Rcx, Trunc[i64](word.Undefined))
            if const_words != 0 {
                if const_words <= 16 {
                    // Straight-line unrolled `undefined` initialization: zero `CxShapeTable` loads, zero fill branches!
                    for k in 0..const_words {
                        e.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R9, Trunc[i32](layout.ObjectHeaderBytes + k * layout.FrameWordBytes)), masm_x64.Gpr.Rcx)
                    }
                } else {
                    const_fill_loop := e.NewLabel()
                    e.MovRI(w32, masm_x64.Gpr.Rax, Trunc[i32](const_words))
                    e.Lea(w64, masm_x64.Gpr.Rdx, masm_x64.Mem.Plus(masm_x64.Gpr.R9, Trunc[i32](layout.ObjectHeaderBytes)))
                    e.Bind(const_fill_loop)
                    e.MovMR(w64, masm_x64.Mem.At(masm_x64.Gpr.Rdx), masm_x64.Gpr.Rcx)
                    e.AluRI(masm_x64.AluOp.Add, w64, masm_x64.Gpr.Rdx, Trunc[i32](layout.FrameWordBytes))
                    e.StepR(masm_x64.StepOp.Dec, w32, masm_x64.Gpr.Rax)
                    e.JccRelax(masm_x64.Cond.Ne, const_fill_loop)
                }
            } else {
                fill_done := e.NewLabel()
                fill_other := e.NewLabel()
                fill_loop_prep := e.NewLabel()
                fill_loop := e.NewLabel()
                // Fast unrolled path for the default 4-inline-slot object shape (zero loop overhead).
                e.AluRI(masm_x64.AluOp.Cmp, w32, masm_x64.Gpr.Rax, 4)
                e.JccRelax(masm_x64.Cond.Ne, fill_other)
                for k in 0..4 {
                    e.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R9, Trunc[i32](layout.ObjectHeaderBytes + k * layout.FrameWordBytes)), masm_x64.Gpr.Rcx)
                }
                e.JmpRelax(fill_done)
                e.Bind(fill_other)
                e.TestRR(w32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
                e.JccRelax(masm_x64.Cond.E, fill_done)
                e.AluRI(masm_x64.AluOp.Cmp, w32, masm_x64.Gpr.Rax, 4)
                e.JccRelax(masm_x64.Cond.A, fill_loop_prep)
                fill_2 := e.NewLabel()
                fill_1 := e.NewLabel()
                e.AluRI(masm_x64.AluOp.Cmp, w32, masm_x64.Gpr.Rax, 2)
                e.JccRelax(masm_x64.Cond.B, fill_1)
                e.JccRelax(masm_x64.Cond.E, fill_2)
                e.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R9, Trunc[i32](layout.ObjectHeaderBytes + layout.FrameWordBytes + layout.FrameWordBytes)), masm_x64.Gpr.Rcx)
                e.Bind(fill_2)
                e.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R9, Trunc[i32](layout.ObjectHeaderBytes + layout.FrameWordBytes)), masm_x64.Gpr.Rcx)
                e.Bind(fill_1)
                e.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R9, Trunc[i32](layout.ObjectHeaderBytes)), masm_x64.Gpr.Rcx)
                e.JmpRelax(fill_done)
                e.Bind(fill_loop_prep)
                e.Lea(w64, masm_x64.Gpr.Rdx, masm_x64.Mem.Plus(masm_x64.Gpr.R9, Trunc[i32](layout.ObjectHeaderBytes)))
                e.Bind(fill_loop)
                e.MovMR(w64, masm_x64.Mem.At(masm_x64.Gpr.Rdx), masm_x64.Gpr.Rcx)
                e.AluRI(masm_x64.AluOp.Add, w64, masm_x64.Gpr.Rdx, Trunc[i32](layout.FrameWordBytes))
                e.StepR(masm_x64.StepOp.Dec, w32, masm_x64.Gpr.Rax)
                e.JccRelax(masm_x64.Cond.Ne, fill_loop)
                e.Bind(fill_done)
            }

            // Convert `r9` address to cage index `(r9 - r14) >> 3`.
            e.AluRR(masm_x64.AluOp.Sub, w64, masm_x64.Gpr.R9, r14)
            e.ShiftRI(masm_x64.ShiftOp.Shr, w64, masm_x64.Gpr.R9, 3)
            try PipeStoreGpr(e, d_loc, masm_x64.Gpr.R9, w32)
            e.Bind(done)
        }
        .AllocCell {
            // Fast inline 16-byte nursery bump for closure capture cell (`closure.CellLayout`).
            stress_mask := Trunc[i32](barrier.StressBarrierSlow | halo.StressGcEveryAlloc | halo.StressGcEveryN | halo.StressNurseryEverySafepoint)
            e.TestMI(w32, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxStress)), stress_mask)
            e.JccRelax(masm_x64.Cond.Ne, slow)
            e.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxCollectDue)), 0)
            e.JccRelax(masm_x64.Cond.Ne, slow)
            e.MovRM(w64, masm_x64.Gpr.R9, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocTop)))
            e.TestRR(w64, masm_x64.Gpr.R9, masm_x64.Gpr.R9)
            e.JccRelax(masm_x64.Cond.E, slow)
            e.Lea(w64, masm_x64.Gpr.R10, masm_x64.Mem.Plus(masm_x64.Gpr.R9, Trunc[i32](closure.CellBytes)))
            e.AluRM(masm_x64.AluOp.Cmp, w64, masm_x64.Gpr.R10, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocLimit)))
            e.JccRelax(masm_x64.Cond.A, slow)
            e.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAllocTop)), masm_x64.Gpr.R10)
            e.MovImm64(masm_x64.Gpr.Rcx, Trunc[i64](u64(closure.CellLayout)))
            e.MovMR(w64, masm_x64.Mem.At(masm_x64.Gpr.R9), masm_x64.Gpr.Rcx)
            // Fast path is guaranteed freshly allocated in nursery (`ObjGc == 0`): raw initializing store is sound ([B-9]).
            init_loc := ctx.al.OperandLoc(ctx.f, ii, 0)
            try PipeLoadGpr(e, ctx.f, masm_x64.Gpr.Rcx, init_loc, w64)
            e.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R9, Trunc[i32](layout.CaptureCellValue)), masm_x64.Gpr.Rcx)
            e.AluRR(masm_x64.AluOp.Sub, w64, masm_x64.Gpr.R9, r14)
            e.ShiftRI(masm_x64.ShiftOp.Shr, w64, masm_x64.Gpr.R9, 3)
            try PipeStoreGpr(e, d_loc, masm_x64.Gpr.R9, w32)
            e.Bind(done)
        }
        .AllocArray | .AllocArguments {
            // Route to out-of-line `ShimId.AllocSlow` with real `StackMap`.
            e.JmpRelax(slow)
            e.Bind(done)
        }
        _ { fail layout.CompileError.Internal() }
    }

    ctx.alloc_slows.Push(PipeAllocSlow(
        slow: slow,
        done: done,
        inst: ii,
        op: op,
        imm: ins.imm,
    )) else { fail helios_ir.LimitError() }
}

PipeEmitAllocSlow(ctx: mut PipeEmitCtx, al_s: &PipeAllocSlow): layout.CompileError!void {
    abi := ctx.opts.abi
    f := ctx.f
    al := ctx.al
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    nins := ctx.g.InputCount(ctx.f.InstAt(al_s.inst).node)
    d_loc := al.OperandLoc(f, al_s.inst, nins)

    ctx.code.enc.Bind(al_s.slow)
    a1 := PipeAbiArgReg(abi, 1)
    a2 := PipeAbiArgReg(abi, 2)
    a3 := PipeAbiArgReg(abi, 3)
    match al_s.op {
        .AllocObject {
            ctx.code.enc.MovRI(w32, a1, Trunc[i32](HeliosAllocKindObject))
            ctx.code.enc.MovRI(w32, a2, Trunc[i32](al_s.imm))
            ctx.code.enc.AluRR(masm_x64.AluOp.Xor, w32, a3, a3)
        }
        .AllocCell {
            ctx.code.enc.MovRI(w32, a1, Trunc[i32](HeliosAllocKindCell))
            ctx.code.enc.AluRR(masm_x64.AluOp.Xor, w32, a2, a2)
            ctx.code.enc.AluRR(masm_x64.AluOp.Xor, w32, a3, a3)
        }
        .AllocArray {
            // Input 0 is `len` (Int32).
            try PipeLoadGpr(mut ctx.code.enc, f, a3, al.OperandLoc(f, al_s.inst, 0), w32)
            ctx.code.enc.MovRI(w32, a1, Trunc[i32](HeliosAllocKindArray))
            ctx.code.enc.MovRI(w32, a2, Trunc[i32](al_s.imm))
        }
        .AllocArguments {
            for k in 0..nins {
                slot_off := ctx.js_call_off + k * layout.FrameWordBytes
                try PipeEmitStoreWordToSlot(mut ctx.code.enc, f, al.OperandLoc(f, al_s.inst, k), slot_off)
            }
            ctx.code.enc.MovRI(w32, a1, Trunc[i32](HeliosAllocKindArguments))
            ctx.code.enc.MovRI(w32, a2, Trunc[i32](nins))
            ctx.code.enc.Lea(w64, a3, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
        }
        _ { fail layout.CompileError.Internal() }
    }
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    ret := try PipeEmitShimCall(abi, &ctx.frame, mut ctx.code, masm.ShimId.AllocSlow, some(ctx.sentinel_exit))
    ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: al_s.inst)) else { fail helios_ir.LimitError() }
    if al_s.op == helios_ir.Op.AllocCell {
        // `[B-9]`: `AllocSlow` may return an old-space cell (`ObjGc & GcBarrier != 0`); write the GC-relocated
        // `init_val` AND invoke non-collecting `BarrierSlow` when storing a reference into a barriered cell!
        r11 := masm_x64.Gpr.R11
        r14 := masm_x64.Gpr.R14
        ctx.code.enc.MovMR(w32, PipeRspMem(PipeAuxTmp0Off), masm_x64.Gpr.Rax)
        init_loc := al.OperandLoc(f, al_s.inst, 0)
        try PipeLoadGpr(mut ctx.code.enc, f, masm_x64.Gpr.Rcx, init_loc, w64)
        ctx.code.enc.MovRM(w32, r11, PipeRspMem(PipeAuxTmp0Off))
        ctx.code.enc.MovMR(w64, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.CaptureCellValue)), masm_x64.Gpr.Rcx)
        no_bar := ctx.code.enc.NewLabel()
        ctx.code.enc.TestMI(masm_x64.Width.W8, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ObjGc)), i32(cage.GcBarrier))
        ctx.code.enc.JccRelax(masm_x64.Cond.E, no_bar)
        ctx.code.enc.MovRR(w64, r11, masm_x64.Gpr.Rcx)
        ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 48)
        ctx.code.enc.AluRI(masm_x64.AluOp.Sub, w32, r11, Trunc[i32](word.RefBase >> 48))
        ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32]((word.RefSpan >> 48) - 1))
        ctx.code.enc.JccRelax(masm_x64.Cond.A, no_bar)
        ctx.code.enc.MovRR(w32, r11, masm_x64.Gpr.Rcx)
        ctx.code.enc.TestRR(w32, r11, r11)
        ctx.code.enc.JccRelax(masm_x64.Cond.E, no_bar)
        ctx.code.enc.MovMR(w32, PipeRspMem(PipeAuxTmp1Off), r11)
        if abi == helios_ir.Abi.Win64 {
            ctx.code.enc.MovRM(w32, masm_x64.Gpr.Rdx, PipeRspMem(PipeAuxTmp0Off))
            ctx.code.enc.MovRI(w32, masm_x64.Gpr.R8, Trunc[i32](closure.CellBytes))
            ctx.code.enc.MovRM(w32, masm_x64.Gpr.R9, PipeRspMem(PipeAuxTmp1Off))
            ctx.code.enc.MovImm64(r11, Trunc[i64](layout.CaptureCellValue))
            ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxArg5Off), r11)
        } else {
            ctx.code.enc.MovRM(w32, masm_x64.Gpr.Rsi, PipeRspMem(PipeAuxTmp0Off))
            ctx.code.enc.MovRI(w32, masm_x64.Gpr.Rdx, Trunc[i32](closure.CellBytes))
            ctx.code.enc.MovRM(w32, masm_x64.Gpr.Rcx, PipeRspMem(PipeAuxTmp1Off))
            ctx.code.enc.MovImm64(masm_x64.Gpr.R8, Trunc[i64](layout.CaptureCellValue))
        }
        if ctx.uses_ymm {
            ctx.code.enc.Vzeroupper()
        }
        bar_ret := try PipeEmitShimCall(abi, &ctx.frame, mut ctx.code, masm.ShimId.BarrierSlow, none)
        ctx.smap_sites.Push(PipeSmapSite(label: bar_ret, inst: al_s.inst)) else { fail helios_ir.LimitError() }
        ctx.code.enc.Bind(no_bar)
        ctx.code.enc.MovRM(w32, masm_x64.Gpr.Rax, PipeRspMem(PipeAuxTmp0Off))
    }
    try PipeStoreGpr(mut ctx.code.enc, d_loc, masm_x64.Gpr.Rax, w32)
    ctx.code.enc.JmpRelax(al_s.done)
}

// CT4.7 / 12-jit.md 3.8: after any call in a dependency-guarded Helios frame, verify our `DepEntry` byte is
// still `DepValid` (using scratch `r11`, preserving call return value in `rax`) and take the lazy exit if invalidated.
PipeEmitPostCallDepCheck(ctx: mut PipeEmitCtx, ii: u32) {
    if !ctx.opts.dep_entry || !ctx.has_exit_save {
        return
    }
    desc := ctx.exits.DescriptorOf(ii)
    if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() {
        return
    }
    ctx.exit_used[int(desc)] = true
    ctx.frame.DependencyTest(mut ctx.code, ctx.opts.code_index, masm_x64.Gpr.R11, ctx.exit_labels[int(desc)])
}

// Cycle-safe parallel move of 3 64-bit call arguments into C-ABI registers `PipeAbiArgReg(abi, 1..3)`.
// Uses scratch `r11` (never an ABI arg register on Win64 or SysV) to break any register cycle; emits 0 moves
// when `mach_lift` has already placed all 3 operands in their target registers.
PipeEmitDirectCallArgs3(
    e: mut masm_x64.Enc,
    f: &helios_ir.MachFunc,
    abi: helios_ir.Abi,
    locs: [3]helios_ir.Location,
): layout.CompileError!void {
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    dst: [3]masm_x64.Gpr = [PipeAbiArgReg(abi, 1), PipeAbiArgReg(abi, 2), PipeAbiArgReg(abi, 3)]
    var src_is_gpr: [3]bool = [false, false, false]
    var src_gpr: [3]masm_x64.Gpr = [r11, r11, r11]
    var done: [3]bool = [false, false, false]

    for i in 0..3 {
        if locs[i].kind == helios_ir.LocKind.Gpr {
            g := PipeMasmGpr(locs[i].Gpr())
            if g == dst[i] {
                done[i] = true
            } else {
                src_is_gpr[i] = true
                src_gpr[i] = g
            }
        }
    }

    for _ in 0..6 {
        var moved := false
        for i in 0..3 {
            if done[i] || !src_is_gpr[i] {
                continue
            }
            var clobbers_pending := false
            for j in 0..3 {
                if !done[j] && src_is_gpr[j] && src_gpr[j] == dst[i] {
                    clobbers_pending = true
                    break
                }
            }
            if !clobbers_pending {
                e.MovRR(w64, dst[i], src_gpr[i])
                done[i] = true
                moved = true
                break
            }
        }
        if moved {
            continue
        }
        var broke_cycle := false
        for i in 0..3 {
            if !done[i] && src_is_gpr[i] {
                saved := src_gpr[i]
                e.MovRR(w64, r11, saved)
                for j in 0..3 {
                    if !done[j] && src_is_gpr[j] && src_gpr[j] == saved {
                        src_gpr[j] = r11
                    }
                }
                broke_cycle = true
                break
            }
        }
        if !broke_cycle {
            break
        }
    }

    for i in 0..3 {
        if !done[i] {
            try PipeLoadGpr(e, f, dst[i], locs[i], w64)
        }
    }
}

// ---- CallFast (LowHostEntryBit fast host call with StackMap; non-host JS CallFast fails closed per [N-Promote-1]) ----

PipeEmitCallFast(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    if ins.node == helios_ir.NoNode || int(ins.node) >= ctx.g.NodeCount() {
        fail layout.CompileError.Internal()
    }
    f := ctx.f
    al := ctx.al
    nins := ctx.g.InputCount(ins.node)
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    if !helios.LowIsHostEntry(ins.imm) {
        // `[N-Promote-1]`: Helios fast-entry prologues (`FastArgGpr`) are not yet emitted; fail closed so enabling
        // `js_fast` cannot silently jump into a default-entry prologue with mismatched calling convention.
        fail helios_ir.UnsupportedError()
    }
    // Bound host `fast_ok` call (06 B1/B3): direct 3-arg RegExp leaf passes `(cx, callee, this, arg0)` in
    // C-ABI registers with zero stack staging (`W3B`); other host fast calls stage `(callee, this, args...)`.
    host_idx := Trunc[u32](ins.imm & ~helios.LowHostEntryBit)
    abi := ctx.opts.abi
    ret := ctx.code.enc.NewLabel()
    if PipeDirectLeafId(host_idx) != 0 && nins == 3 {
        locs: [3]helios_ir.Location = [al.OperandLoc(f, ii, 0), al.OperandLoc(f, ii, 1), al.OperandLoc(f, ii, 2)]
        try PipeEmitDirectCallArgs3(mut ctx.code.enc, f, abi, locs)
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
        ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
        leaf_id := PipeDirectLeafId(host_idx)
        rx_slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, leaf_id)
        ctx.code.CallM(masm_x64.Mem.Rip(rx_slot))
    } else if host_idx == helios.LowHostWasmDirect && nins >= 2 && nins <= 6 {
        try PipeEmitWasmDirectCall(ctx, ii, nins)
        return
    } else if (host_idx & helios.LowHostCreateClosureBit) != 0 && nins >= 2 {
        child_fn := host_idx & helios.LowHostCreateClosureFnMask
        ncap := nins - 2
        for k in 0..ncap {
            slot_off := ctx.js_call_off + k * layout.FrameWordBytes
            try PipeEmitStoreWordToSlot(mut ctx.code.enc, f, al.OperandLoc(f, ii, k + 2), slot_off)
        }
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
        ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 1), Trunc[i32](child_fn))
        ctx.code.enc.Lea(masm_x64.Width.W64, PipeAbiArgReg(abi, 2), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 3), Trunc[i32](ncap))
        cc_slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterCreateClosure)
        ctx.code.CallM(masm_x64.Mem.Rip(cc_slot))
    } else {
        if PipeIsBuiltinLeaf(host_idx) {
            // The builtin shim id with another input count names no host-table entry: fail closed.
            fail layout.CompileError.Internal()
        }
        for k in 0..nins {
            slot_off := ctx.js_call_off + k * layout.FrameWordBytes
            try PipeEmitStoreWordToSlot(mut ctx.code.enc, f, al.OperandLoc(f, ii, k), slot_off)
        }
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
        ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 1), Trunc[i32](host_idx))
        ctx.code.enc.Lea(masm_x64.Width.W64, PipeAbiArgReg(abi, 2), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 3), Trunc[i32](nins))
        tbl := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterHostFastTable)
        ctx.code.CallM(masm_x64.Mem.Rip(tbl))
    }
    ctx.code.enc.Bind(ret)
    if (ctx.g.NodeAt(ins.node).flags & helios_ir.CallMayCollect) != 0 {
        ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
    }
    // Unconditionally test `rax` for `word.Exc`/`word.Term` on every `CallFast` leaf so even `may_throw == false`
    // host fast entries never leak raw sentinel bits on rope-flatten OOM, scratch OOM, `EntInternal`, or termination (`B-2`).
    ctx.need_sentinel = true
    ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
    PipeEmitPostCallDepCheck(ctx, ii)
}

// ---- CallStub (safe Spectrum generic-op dispatch with exact GC rooting and StackMap, [B-8]) ----

PipeEmitCallStub(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    f := ctx.f
    al := ctx.al
    abi := ctx.opts.abi
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    nins := ctx.g.InputCount(ins.node)
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    // Fast O(1) megamorphic property cache leaf dispatch (`O12B`, bit 7 in high word set by `LowRayProp`).
    hi_stub := Trunc[u32](ins.imm >> 32)
    if (hi_stub & 0x80) != 0 {
        key_atom := Trunc[u32](ins.imm & 0xFFFF_FFFF)
        kind := Trunc[u8](hi_stub & 0x3F)
        if kind == ic.StubKindGet && nins == 1 && key_atom != 0 {
            try PipeEmitMegaGetStub(ctx, ii, key_atom)
            return
        }
        if kind == ic.StubKindSet && nins == 2 && key_atom != 0 {
            try PipeEmitMegaSetStub(ctx, ii, key_atom, (hi_stub & 0x40) != 0)
            return
        }
    }
    // `[B-8]`: stage IR inputs cleanly and invoke `HeliosClusterGenericOp(cx, (0xFFFF_FFFF<<32)|fs_off, stage_ptr, nins)`
    // with real `smap_words` and sentinel handling (eliminating OOB stub-table reads and mismatched `icc` ABI).
    for k in 0..nins {
        slot_off := ctx.js_call_off + k * layout.FrameWordBytes
        try PipeEmitStoreWordToSlot(mut ctx.code.enc, f, al.OperandLoc(f, ii, k), slot_off)
    }
    var pc: u32 = 0
    if ins.state != helios_ir.NoFrameState {
        pc = ctx.g.FrameStateAt(ins.state).offset
    }
    resolved_pc := PipeResolveInsPc(&*ctx, 0xFFFF_FFFF, pc)
    packed_fb := (u64(0xFFFF_FFFF) << 32) | u64(resolved_pc)
    ret_fb := ctx.code.enc.NewLabel()
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(w64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret_fb))
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(w64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
    ctx.code.enc.MovImm64(PipeAbiArgReg(abi, 1), Trunc[i64](packed_fb))
    ctx.code.enc.Lea(w64, PipeAbiArgReg(abi, 2), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
    ctx.code.enc.MovRI(w32, PipeAbiArgReg(abi, 3), Trunc[i32](nins))
    slot_fb := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterGenericOp)
    ctx.code.CallM(masm_x64.Mem.Rip(slot_fb))
    ctx.code.enc.Bind(ret_fb)
    ctx.smap_sites.Push(PipeSmapSite(label: ret_fb, inst: ii)) else { fail helios_ir.LimitError() }
    ctx.need_sentinel = true
    ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
    PipeEmitPostCallDepCheck(ctx, ii)
}

// The module-binding slot of the `LdModuleVar` that `PipeResolveInsPc` resolves `fs_off` to, recorded at tier-up
//; none when the site was not recorded, which keeps the generic leaf.
PipeModuleVarSite(ctx: &PipeEmitCtx, op32: u32, fs_off: u32): ?PipeGlobalSetFast {
    resolved := PipeResolveInsPc(ctx, op32, fs_off)
    if (resolved & 0x8000_0000) == 0 {
        return none
    }
    for gs in ctx.global_sets {
        if gs.op_code == op32 && (gs.ins_pc | 0x8000_0000) == resolved && gs.slot != 0xFFFF_FFFF {
            return some(gs)
        }
    }
    return none
}

// a live module-binding read calls `HeliosClusterLdModuleVar(cx, (slot << 32) | resolved_pc)`, which
// returns an initialized binding's value directly and hands a miss or TDZ hole to the generic op at `resolved_pc`
// (which owns the throw): no frame staging, bytecode decode or `args_only` promotion on the hot path. The exit
// frame, stack map site, sentinel test and post-call dependency check are those of the generic call it replaces; a
// stack map site that cannot be recorded fails the compile like every other call site's.
PipeEmitLdModuleVar(ctx: mut PipeEmitCtx, ii: u32, mv_slot: u32, resolved_pc: u32): layout.CompileError!void {
    abi := ctx.opts.abi
    w64 := masm_x64.Width.W64
    ctx.need_sentinel = true
    ret := ctx.code.enc.NewLabel()
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(w64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(w64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
    ctx.code.enc.MovImm64(PipeAbiArgReg(abi, 1), Trunc[i64]((u64(mv_slot) << 32) | u64(resolved_pc)))
    slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterLdModuleVar)
    ctx.code.CallM(masm_x64.Mem.Rip(slot))
    ctx.code.enc.Bind(ret)
    ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
    ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
    PipeEmitPostCallDepCheck(ctx, ii)
}

// ---- CallShim (`CallGeneric` & `CallRuntime` argument marshaling + `StackMap`) ----

PipeEmitCallShim(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    f := ctx.f
    al := ctx.al
    abi := ctx.opts.abi
    nins := ctx.g.InputCount(ins.node)
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    if ctx.g.Op(ins.node) == helios_ir.Op.CallGeneric {
        // Stage ALL explicit IR inputs of `CallGeneric` into `[rbp + js_call_off + k*8]` so `HeliosLeafGenericOp`
        // materializes them into `lumen_fp`, executes Spectrum op at exact PC, and returns dest word in `rax`!
        for k in 0..nins {
            slot_off := ctx.js_call_off + k * layout.FrameWordBytes
            try PipeEmitStoreWordToSlot(mut ctx.code.enc, f, al.OperandLoc(f, ii, k), slot_off)
        }
        var fs_off: u32 = 0
        if ins.state != helios_ir.NoFrameState {
            fs_off = ctx.g.FrameStateAt(ins.state).offset
        }
        op32 := Trunc[u32](ins.imm)
        if nins == 0 && op32 == u32(ops.OpCode(ops.Op.LdModuleVar)) {
            if mv := PipeModuleVarSite(&*ctx, op32, fs_off) {
                if mv.has_fold {
                    // an initialized module-owned `const` primitive never changes again (no throw, no
                    // safepoint, no allocation), so its read is the constant word itself, left in `rax` as the call's
                    // result would be.
                    ctx.code.enc.MovImm64(masm_x64.Gpr.Rax, Trunc[i64](mv.fold))
                    return
                }
                try PipeEmitLdModuleVar(ctx, ii, mv.slot, PipeResolveInsPc(&*ctx, op32, fs_off))
                return
            }
        }
        // `[B-11]` + `O12B`: fast path for non-configurable, writable, non-accessor `Mutable` `SetGlobal` sites:
        // inline store for non-ref values when not marking, and direct `HeliosClusterStoreGlobalRef` for heap refs
        // or active marking (skipping `HeliosClusterGenericOp` / `args_only` promotion / bytecode re-decode!).
        var fast_gs: ?PipeGlobalSetFast = none
        if nins == 1 {
            for gs in ctx.global_sets {
                if gs.slot != 0xFFFF_FFFF && gs.op_code == op32 && (fs_off == gs.next_pc || fs_off == gs.ins_pc) {
                    fast_gs = some(gs)
                    break
                }
            }
        }
        slow_gen := ctx.code.enc.NewLabel()
        done_gen := ctx.code.enc.NewLabel()
        if gs := fast_gs {
            w32 := masm_x64.Width.W32
            w64 := masm_x64.Width.W64
            r11 := masm_x64.Gpr.R11
            rax := masm_x64.Gpr.Rax
            r15 := masm_x64.Gpr.R15
            is_scope := (u64(gs.slot) & helios_ir.GlobalScopeSlotBit) != 0
            raw_slot := u64(gs.slot) & ~helios_ir.GlobalScopeSlotBit
            byte_off := raw_slot *% Cast[u64](GlobalCellStride)
            tbl_off := if is_scope { layout.RealmScriptScope } else { layout.RealmGlobalDict }
            ref_store := ctx.code.enc.NewLabel()
            ctx.code.enc.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxRealm)))
            ctx.code.enc.MovImm64(rax, Trunc[i64](gs.realm_addr))
            ctx.code.enc.AluRR(masm_x64.AluOp.Cmp, w64, r11, rax)
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_gen)
            ctx.code.enc.MovRM(w64, r11, masm_x64.Mem.Plus(r11, Trunc[i32](tbl_off)))
            ctx.code.enc.TestRR(w64, r11, r11)
            ctx.code.enc.JccRelax(masm_x64.Cond.E, slow_gen)
            if byte_off != 0 {
                if byte_off <= 0x7FFF_FFFF {
                    ctx.code.enc.AluRI(masm_x64.AluOp.Add, w64, r11, Trunc[i32](byte_off))
                } else {
                    k_off := ctx.code.enc.Const64(byte_off)
                    ctx.code.enc.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Rip(k_off))
                }
            }
            ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r11, GlobalKeyOff), Trunc[i32](gs.key_atom))
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_gen)
            ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Plus(r11, GlobalDeletedOff), 0)
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_gen)
            ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Plus(r11, GlobalStateOff), GlobalStateMutable)
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_gen)
            ctx.code.enc.MovzxRM(w32, rax, masm_x64.Width.W8, masm_x64.Mem.Plus(r11, GlobalAttrsOff))
            ctx.code.enc.AluRI(masm_x64.AluOp.And, w32, rax, GlobalAttrWritableOrAccessor)
            ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w32, rax, GlobalAttrWritable)
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_gen)
            // Cell verified valid/writable/Mutable: check marking & heap-ref tag.
            ctx.code.enc.TestMI(masm_x64.Width.W8, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxBarrierState)), Trunc[i32](barrier.BarrierStateMarkingMask))
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, ref_store)
            ctx.code.enc.MovRM(w64, rax, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
            ctx.code.enc.MovRR(w64, masm_x64.Gpr.Rcx, rax)
            ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, w64, masm_x64.Gpr.Rcx, 48)
            ctx.code.enc.AluRI(masm_x64.AluOp.Sub, w32, masm_x64.Gpr.Rcx, Trunc[i32](word.RefBase >> 48))
            ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w32, masm_x64.Gpr.Rcx, Trunc[i32]((word.RefSpan >> 48) - 1))
            ctx.code.enc.JccRelax(masm_x64.Cond.Be, ref_store)
            ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(r11, GlobalValOff), rax)
            ctx.code.enc.MovImm64(rax, Trunc[i64](word.Undefined))
            ctx.code.enc.JmpRelax(done_gen)
            // Direct non-allocating ref/SATB store helper (preserves `trusted_rem` + SATB with zero generic overhead).
            ctx.code.enc.Bind(ref_store)
            ctx.code.enc.MovRR(w64, PipeAbiArgReg(abi, 0), r15)
            ctx.code.enc.MovRI(w32, PipeAbiArgReg(abi, 1), Trunc[i32](gs.slot))
            ctx.code.enc.MovRM(w64, PipeAbiArgReg(abi, 2), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
            slot_ref := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterStoreGlobalRef)
            ctx.code.CallM(masm_x64.Mem.Rip(slot_ref))
            ctx.code.enc.MovImm64(rax, Trunc[i64](word.Undefined))
            ctx.code.enc.JmpRelax(done_gen)
            ctx.code.enc.Bind(slow_gen)
        }
        resolved_off := PipeResolveInsPc(&*ctx, op32, fs_off)
        packed := (u64(op32) << 32) | u64(resolved_off)
        ctx.need_sentinel = true
        ret := ctx.code.enc.NewLabel()
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
        ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
        ctx.code.enc.MovImm64(PipeAbiArgReg(abi, 1), Trunc[i64](packed))
        ctx.code.enc.Lea(masm_x64.Width.W64, PipeAbiArgReg(abi, 2), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 3), Trunc[i32](nins))
        slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterGenericOp)
        ctx.code.CallM(masm_x64.Mem.Rip(slot))
        ctx.code.enc.Bind(ret)
        ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
        ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
        PipeEmitPostCallDepCheck(ctx, ii)
        if fast_gs.IsSome() {
            ctx.code.enc.Bind(done_gen)
        }
        return
    }
    // `CallRuntime`: `OsrRtValidate` invokes `ShimId.Validate` directly (no sentinel exit: `OsrBuildDepTest`
    // tests `TagTest(Sentinel)` on `rax`); all Spectrum `sem.RtEffects` helpers (`StringConcat`, `StringEq`,
    // `StringNe`, `StringCompare`, `BigInt*`) invoke `HeliosClusterCallRuntime(cx, arg0, arg1, rt_idx)` with
    // `arg0`/`arg1` already placed in `ShimArgGpr(abi, 1..2)` by `mach_lift` (`O16`).
    if ins.imm == helios.OsrRtValidate {
        ret := try PipeEmitShimCall(abi, &ctx.frame, mut ctx.code, masm.ShimId.Validate, none)
        ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
        PipeEmitPostCallDepCheck(ctx, ii)
        return
    }
    if nins < 1 {
        r1 := PipeAbiArgReg(abi, 1)
        ctx.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, r1, r1)
    }
    if nins < 2 {
        r2 := PipeAbiArgReg(abi, 2)
        ctx.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, r2, r2)
    }
    is_str_concat := nins == 2 &&
        Cast[int](ins.imm) < sem.RtEffects.Len() && sem.RtEffects[Cast[int](ins.imm)].name == "StringConcat"
    slow_rt := ctx.code.enc.NewLabel()
    done_rt := ctx.code.enc.NewLabel()
    if is_str_concat {
        PipeEmitStringConcatFast(ctx, slow_rt, done_rt)
        ctx.code.enc.Bind(slow_rt)
    }
    ctx.need_sentinel = true
    ret := ctx.code.enc.NewLabel()
    ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
    ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
    ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 3), Trunc[i32](ins.imm))
    slot_rt := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterCallRuntime)
    ctx.code.CallM(masm_x64.Mem.Rip(slot_rt))
    ctx.code.enc.Bind(ret)
    ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
    ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
    PipeEmitPostCallDepCheck(ctx, ii)
    if is_str_concat {
        ctx.code.enc.Bind(done_rt)
    }
}

// ---- CallJs & ConstructJs ----

PipeEmitCallJs(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    if ins.node == helios_ir.NoNode || int(ins.node) >= ctx.g.NodeCount() {
        fail layout.CompileError.Internal()
    }
    op := ctx.g.Op(ins.node)
    if op != helios_ir.Op.CallJs && op != helios_ir.Op.ConstructJs {
        fail layout.CompileError.Internal()
    }
    ninputs := ctx.g.InputCount(ins.node)
    argc := ninputs - 2
    if argc < 0 || argc > masm.JsCallMaxArgs || ctx.f.Operands(ii).Len() < ninputs {
        fail layout.CompileError.Verify()
    }
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    for oi in 0..ninputs {
        slot_off := ctx.js_call_off + (oi + 1) * layout.FrameWordBytes
        try PipeEmitStoreWordToSlot(mut ctx.code.enc, ctx.f, ctx.al.OperandLoc(ctx.f, ii, oi), slot_off)
    }
    ctx.need_sentinel = true
    if op == helios_ir.Op.ConstructJs {
        // `HeliosClusterConstructJs(cx, stage_ptr, argc)` stages `(callee, new_target, args...)` with full exit record + StackMap!
        abi := ctx.opts.abi
        ret := ctx.code.enc.NewLabel()
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
        ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
        ctx.code.enc.Lea(masm_x64.Width.W64, PipeAbiArgReg(abi, 1), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off + layout.FrameWordBytes)))
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 2), Trunc[i32](argc))
        slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterConstructJs)
        ctx.code.CallM(masm_x64.Mem.Rip(slot))
        ctx.code.enc.Bind(ret)
        ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
        ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
        PipeEmitPostCallDepCheck(ctx, ii)
        return
    }
    callee_off := ctx.js_call_off + layout.FrameWordBytes
    this_off := callee_off + layout.FrameWordBytes
    args_off := this_off + layout.FrameWordBytes

    // Inline callee guard (`O16`): fast-path `CallJs` ONLY for non-zero same-realm Object cells whose
    // `instance_type` is in `[InstanceFunction..InstanceMethodFunction]` (3..5), excluding `BoundFunction`,
    // `Proxy`, `ClassConstructor`, `Generator`/`Async`, cross-realm closures, and non-callables.
    slow_call := ctx.code.enc.NewLabel()
    done_call := ctx.code.enc.NewLabel()
    same_realm_ok := ctx.code.enc.NewLabel()
    ctx.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](callee_off)))
    ctx.code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R10)
    ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rax, 32)
    ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](word.HiObject))
    ctx.code.enc.Jcc(masm_x64.Cond.Ne, slow_call)
    ctx.code.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R10)
    ctx.code.enc.TestRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
    ctx.code.enc.Jcc(masm_x64.Cond.E, slow_call)
    ctx.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxShapeTable)))
    ctx.code.enc.TestRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx)
    ctx.code.enc.Jcc(masm_x64.Cond.E, slow_call)
    ctx.code.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Mem.Indexed(masm_x64.Gpr.R14, masm_x64.Gpr.Rax, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
    ctx.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rdx, HeliosShapeIndexMask)
    ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, masm_x64.Gpr.Rdx, HeliosShapeSlotShift)
    ctx.code.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Width.W16, masm_x64.Mem.Indexed(masm_x64.Gpr.Rcx, masm_x64.Gpr.Rdx, masm_x64.Scale.S1, HeliosShapeInstTypeDisp))
    ctx.code.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W32, masm_x64.Gpr.Rdx, HeliosInstanceFunction)
    ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rdx, HeliosCallableDirectRange)
    ctx.code.enc.Jcc(masm_x64.Cond.A, slow_call)
    ctx.code.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Mem.Indexed(masm_x64.Gpr.R14, masm_x64.Gpr.Rax, masm_x64.Scale.S8, HeliosClosureRealmDisp))
    ctx.code.enc.TestRR(masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rdx)
    ctx.code.enc.JccShort(masm_x64.Cond.E, same_realm_ok)
    ctx.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxRealm)))
    ctx.code.enc.TestRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx)
    ctx.code.enc.Jcc(masm_x64.Cond.E, slow_call)
    ctx.code.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Mem.Plus(masm_x64.Gpr.Rcx, Trunc[i32](layout.RealmIndex)))
    ctx.code.enc.Jcc(masm_x64.Cond.Ne, slow_call)
    ctx.code.enc.Bind(same_realm_ok)
    ctx.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxCodeTable)))
    ctx.code.enc.TestRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx)
    ctx.code.enc.Jcc(masm_x64.Cond.E, slow_call)

    jc := masm.JsCall(
        callee: masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](callee_off)),
        this: masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](this_off)),
        args: masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](args_off)),
        argc: argc,
        new_target: none,
        return_state: masm_x64.Gpr.Rbp,
        save: masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)),
        sentinel: ctx.sentinel_exit,
    )
    site := ctx.frame.CallJs(mut ctx.code, &jc)
    ctx.smap_sites.Push(PipeSmapSite(label: site.ret, inst: ii)) else { fail helios_ir.LimitError() }
    ctx.js_slows.Push(PipeJsSlow(slow: site.slow, inst: ii)) else { fail helios_ir.LimitError() }
    ctx.code.enc.Jmp(done_call)

    // Slow path: route BoundFunction / Proxy / ClassConstructor / Generator / Async / cross-realm / non-callable via `runtime.Call`.
    ctx.code.enc.Bind(slow_call)
    abi := ctx.opts.abi
    slow_ret := ctx.code.enc.NewLabel()
    ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(slow_ret))
    ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
    ctx.code.enc.Lea(masm_x64.Width.W64, PipeAbiArgReg(abi, 1), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](callee_off)))
    ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 2), Trunc[i32](argc))
    slot_c := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterCallJs)
    ctx.code.CallM(masm_x64.Mem.Rip(slot_c))
    ctx.code.enc.Bind(slow_ret)
    ctx.smap_sites.Push(PipeSmapSite(label: slow_ret, inst: ii)) else { fail helios_ir.LimitError() }
    ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
    ctx.code.enc.Bind(done_call)
    PipeEmitPostCallDepCheck(ctx, ii)
}
