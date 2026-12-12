// Why: Allocations and writes must preserve the generational and concurrent GC invariants.
// What: Helios x86-64 nursery allocation, write barriers and shared runtime layout constants.
// How: Emit the common case inline and record slow calls with precise stack maps.

import helios_ir
import layout
import masm
import masm_x64
import oct_heap.barrier
import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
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
