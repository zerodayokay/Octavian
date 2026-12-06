// Why: Lowers `Atomics` intrinsics on shared integer TypedArrays and `SharedStruct` fields into guarded `Op.Atomic` Helios IR nodes.
// What: `HeliosIsSharedAtomicWrite`, `HeliosSharedAtomicValInput`, and internal `LowAtomicsCall`, `LowEmitAtomicsIsLockFree`, `LowEmitAtomicsTypedArray`, and `LowEmitAtomicsSharedStruct`.
// How: Emits all receiver/shape/element/detachment/key/value-shareability guards before any effect, computes shared data-cage or struct field addresses with adjacent `Index32ToWord64` + `CageMask` (zero intervening safepoints), and returns the coerced input value for `Atomics.store` per ECMA-262 25.4.12.

import helios_ir
import layout
import oct_exec.builtins.typedarray
import oct_front.lumen
import oct_front.spectrum.defs.builtins
import oct_front.spectrum.ops
import oct_object.elements
import oct_object.exotic

// Lowers `CallIntrinsic d, i, args` when `i` or live `AtomicsFeedback` identifies a supported `Atomics` operation.
// Returns true when lowered; false leaves the instruction on `CallGeneric`.
LowAtomicsCall[S: LowSource, V: ValidityCells](src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.op != ops.Op.CallIntrinsic || ins.operand_count != 3 {
        return false
    }
    intr_val := ins.operands[1].val
    if intr_val < 0 {
        return false
    }
    intr_op := builtins.AtomicsOpFromIntrinsic(Trunc[u32](intr_val))
    // Atomics.isLockFree(size) needs no receiver feedback at all!
    if op := intr_op {
        if op == builtins.AtomicsOp.IsLockFree {
            return try LowEmitAtomicsIsLockFree(b, g, cells, ins)
        }
    }
    info := src.AtomicsFeedback(b.FnIndex(), b.Pc()) else { return false }
    if op := intr_op {
        if op != info.op {
            return false
        }
    }
    if info.op == builtins.AtomicsOp.IsLockFree {
        return try LowEmitAtomicsIsLockFree(b, g, cells, ins)
    }
    spec := builtins.AtomicsSpecOf(info.op)
    if !spec.is_typed_array_inline {
        return false
    }
    run := ins.operands[2]
    if run.count < u32(spec.ir_inputs) {
        return false
    }
    if info.is_shared_struct {
        return try LowEmitAtomicsSharedStruct(src, b, g, cells, ins, &info, &spec)
    }
    return try LowEmitAtomicsTypedArray(src, b, g, cells, ins, &info, &spec)
}

// `Atomics.isLockFree(n)` on Int32: true iff `n == 1 || n == 2 || n == 4 || n == 8` on x86-64.
LowEmitAtomicsIsLockFree[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    run := ins.operands[2]
    if run.count < 1 || b.SiteHolds(helios_ir.CheckKind.Int32) {
        return false
    }
    arg := try b.Reg(int(run.val))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, arg, u64(u8(helios_ir.TagKind.Int32)))
    blk := b.Block()
    n := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [arg][..])
    c1 := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    c2 := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 2, helios_ir.NoInputs)
    c4 := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 4, helios_ir.NoInputs)
    c8 := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 8, helios_ir.NoInputs)
    e1 := try g.Add(blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [n, c1][..])
    e2 := try g.Add(blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [n, c2][..])
    e4 := try g.Add(blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [n, c4][..])
    e8 := try g.Add(blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [n, c8][..])
    o12 := try g.Add(blk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [e1, e2][..])
    o48 := try g.Add(blk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [e4, e8][..])
    ok := try g.Add(blk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [o12, o48][..])
    boxed := try g.Add(blk, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [ok][..])
    try b.SetReg(int(ins.operands[0].val), boxed)
    return true
}

// Lowers `Atomics.{load, store, add, sub, and, or, xor, exchange, compareExchange}` on a `SharedArrayBuffer`-backed
// integer TypedArray.
LowEmitAtomicsTypedArray[S: LowSource, V: ValidityCells](src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr, info: &LowAtomicsInfo, spec: &builtins.AtomicsSpec): layout.CompileError!bool {
    if info.shape_id == 0 || src.ShapeKind(info.shape_id) != LowShapeKind.TypedArray {
        return false
    }
    if info.buf_shape_id == 0 || !src.IsSharedArrayBufferShape(info.buf_shape_id) {
        return false
    }
    if builtins.AtomicsTypedWidth(info.elem_kind).IsNone() || builtins.IsBigIntTypedKind(info.elem_kind) {
        return false
    }
    if b.SiteHolds(helios_ir.CheckKind.Object) || b.SiteHolds(helios_ir.CheckKind.Int32) ||
        b.SiteHolds(helios_ir.CheckKind.Shape) || b.SiteHolds(helios_ir.CheckKind.ElementsKind) ||
        b.SiteHolds(helios_ir.CheckKind.NotDetached) || b.SiteHolds(helios_ir.CheckKind.Bounds) ||
        b.SiteHolds(helios_ir.CheckKind.CaseMiss) {
        return false
    }
    run := ins.operands[2]
    ta_val := try b.Reg(int(run.val))
    idx_val := try b.Reg(int(run.val) + 1)

    // Guard all arguments BEFORE emitting any memory access or `Op.Atomic`.
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, ta_val, u64(u8(helios_ir.TagKind.Object)))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, idx_val, u64(u8(helios_ir.TagKind.Int32)))

    var v0_tagged := helios_ir.NoNode
    var val0 := helios_ir.NoNode
    var val1 := helios_ir.NoNode
    if spec.ir_inputs >= 3 {
        v0 := try b.Reg(int(run.val) + 2)
        v0_tagged = v0
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, v0, u64(u8(helios_ir.TagKind.Int32)))
        val0 = try g.Add(b.Block(), helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [v0][..])
    }
    if spec.ir_inputs >= 4 {
        v1 := try b.Reg(int(run.val) + 3)
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, v1, u64(u8(helios_ir.TagKind.Int32)))
        val1 = try g.Add(b.Block(), helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [v1][..])
    }

    var blk := b.Block()
    ta := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [ta_val][..])
    idx := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [idx_val][..])
    sh_extra := try g.AddExtra([info.shape_id][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, ta, sh_extra)
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.ElementsKind, helios_ir.Op.CheckElementsKind, ta, u64(info.elem_kind))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.NotDetached, helios_ir.Op.CheckNotDetached, ta, 0)
    // Guard `OffTaBuffer` is the expected `SharedArrayBuffer` and `SharedStore` and compute real data-cage base.
    db := LowDataBufferInfo(buf_shape_id: info.buf_shape_id, store_idx: info.store_idx, data_offset: info.data_offset)
    base_off := try LowEmitSabBase(b, g, cells, ta, db)
    blk = b.Block()
    len_w := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Word64, typedarray.OffTaArrayLength, [ta][..])
    try g.SetLocs(len_w, helios_ir.LocSet.BufferState())
    max_u32 := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0xFFFF_FFFF, helios_ir.NoInputs)
    in_u32 := try g.Add(blk, helios_ir.Op.Word64Le, helios_ir.Rep.Bit, [len_w, max_u32][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, in_u32, 0)
    blk = b.Block()
    len_i := try g.Add(blk, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [len_w][..])
    len_u := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [len_i][..])
    try LowEmitCheck2(b, g, cells, helios_ir.CheckKind.Bounds, helios_ir.Op.CheckBounds, idx, len_u)
    blk = b.Block()
    masked_idx := try LowMaskWordIdx(&*b, g, blk, idx, len_w)

    is_u32 := info.elem_kind == elements.KindTypedUint32
    out_rep := if is_u32 { helios_ir.Rep.Uint32 } else { helios_ir.Rep.Int32 }
    imm := builtins.PackAtomicImm(info.op, info.elem_kind, info.result_unused)
    var ins_buf: [4]helios_ir.NodeId = [base_off, masked_idx, val0, val1]
    at := try g.AddImm(blk, helios_ir.Op.Atomic, out_rep, imm, ins_buf[0..int(spec.ir_inputs)])
    try g.SetLocs(at, helios_ir.LocSet.TypedArrays())
    if info.op == builtins.AtomicsOp.Load {
        try g.SetFlags(at, helios_ir.LoadSharedMem)
    }
    if info.op == builtins.AtomicsOp.Store {
        // ECMA-262 25.4.12 Atomics.store returns the coerced integer value passed in (`v0_tagged`),
        // NOT the truncated/unsigned slot value (e.g. Uint32Array `-1` returns `-1`).
        try b.SetReg(int(ins.operands[0].val), v0_tagged)
        return true
    }
    boxed := if is_u32 {
        try g.Add(blk, helios_ir.Op.BoxUint32, helios_ir.Rep.Tagged, [at][..])
    } else {
        try g.Add(blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [at][..])
    }
    try b.SetReg(int(ins.operands[0].val), boxed)
    return true
}

// Lowers `Atomics.{load, store, exchange, compareExchange}` on a `SharedStruct` field.
LowEmitAtomicsSharedStruct[S: LowSource, V: ValidityCells](src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr, info: &LowAtomicsInfo, spec: &builtins.AtomicsSpec): layout.CompileError!bool {
    if !spec.supports_shared_struct || info.shape_id == 0 || info.key_public_index == 0 || src.ShapeKind(info.shape_id) != LowShapeKind.SharedStruct {
        return false
    }
    // SharedStruct JS fields begin after the 2 fixed internal words (lock word + identity hash = byte offset 32).
    if info.field_off < Trunc[u32](exotic.SharedStructFieldOffset(0)) || (info.field_off & 7) != 0 {
        return false
    }
    if b.SiteHolds(helios_ir.CheckKind.Object) || b.SiteHolds(helios_ir.CheckKind.Shape) ||
        b.SiteHolds(helios_ir.CheckKind.CaseMiss) || (b.SpectreMask() && b.SiteHolds(helios_ir.CheckKind.Bounds)) {
        return false
    }
    run := ins.operands[2]
    obj_val := try b.Reg(int(run.val))
    key_val := try b.Reg(int(run.val) + 1)
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, obj_val, u64(u8(helios_ir.TagKind.Object)))
    // Eagerly guard `key_val === BoxIndex(String, ConstIndex32(info.key_public_index))` BEFORE any effect.
    try b.AddConstRef(info.key_public_index)
    kblk := b.Block()
    k_idx := try g.AddImm(kblk, helios_ir.Op.ConstIndex32, helios_ir.Rep.Index32, u64(info.key_public_index), helios_ir.NoInputs)
    k_str := try g.AddImm(kblk, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.String)), [k_idx][..])
    k_eq := try g.Add(kblk, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [key_val, k_str][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, k_eq, 0)

    var val0 := helios_ir.NoNode
    var val1 := helios_ir.NoNode
    if spec.ir_inputs >= 3 {
        val0 = try b.Reg(int(run.val) + 2)
    }
    if spec.ir_inputs >= 4 {
        val1 = try b.Reg(int(run.val) + 3)
    }
    // A13: enforce shareability guard on the written value BEFORE Op.Atomic (replacement for CAS, val0 for Store/Exchange).
    if builtins.AtomicsOpWritesSharedStruct(info.op) {
        write_val := if info.op == builtins.AtomicsOp.CompareExchange { val1 } else { val0 }
        try LowEmitA13Guard(b, g, cells, write_val)
    }
    var blk := b.Block()
    obj := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [obj_val][..])
    sh_extra := try g.AddExtra([info.shape_id][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, sh_extra)
    blk = b.Block()
    var off_w := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, u64(info.field_off), helios_ir.NoInputs)
    cap := info.field_off +% 8
    if b.SpectreMask() {
        off_i := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(info.field_off), helios_ir.NoInputs)
        cap_u := try g.AddImm(blk, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, u64(cap), helios_ir.NoInputs)
        try LowEmitCheck2(b, g, cells, helios_ir.CheckKind.Bounds, helios_ir.Op.CheckBounds, off_i, cap_u)
        blk = b.Block()
        off_w = try LowEmitConstMaskHere(g, blk, off_w, cap)
    } else {
        cap_w := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, u64(cap), helios_ir.NoInputs)
        off_w = try g.Add(blk, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [off_w, cap_w][..])
    }
    // Emit `Index32ToWord64` + `CageMask` immediately adjacent to `Op.Atomic` with zero intervening safepoints.
    raw_base := try g.Add(blk, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, [obj][..])
    base_w := try g.AddImm(blk, helios_ir.Op.CageMask, helios_ir.Rep.Word64, 0xFFFF_FFFF, [raw_base][..])
    imm := builtins.PackAtomicImm(info.op, builtins.SharedStructAtomicKind, info.result_unused)
    var ins_buf: [4]helios_ir.NodeId = [base_w, off_w, val0, val1]
    at := try g.AddImm(blk, helios_ir.Op.Atomic, helios_ir.Rep.Tagged, imm, ins_buf[0..int(spec.ir_inputs)])
    try g.SetLocs(at, helios_ir.LocSet.Field(0, info.field_off).Union(helios_ir.LocSet.TypedArrays()))
    if builtins.AtomicsOpWritesSharedStruct(info.op) {
        try g.SetFlags(at, helios_ir.StoreBarrier | helios_ir.StoreSharedStruct)
    } else {
        try g.SetFlags(at, helios_ir.LoadSharedMem)
    }
    try b.SetReg(int(ins.operands[0].val), at)
    return true
}

/// True when `Op.Atomic` immediate `imm` represents a `SharedStruct` or `SharedArray` atomic write (`Store`,
/// `Exchange`, or `CompareExchange`) that requires a value-shareability guard.
export HeliosIsSharedAtomicWrite(imm: u64): bool {
    if !builtins.IsSharedStructAtomicImm(imm) && !builtins.IsSharedArrayAtomicImm(imm) {
        return false
    }
    u := builtins.UnpackAtomicImm(imm) else { return false }
    return builtins.AtomicsOpWritesSharedStruct(u.op)
}

/// Input index of the stored JS value on a shared-struct/shared-array `Op.Atomic` write (`3` for `CompareExchange`,
/// `2` for `Store`/`Exchange`), or `-1` when `imm` is not a shared-struct/shared-array atomic write.
export HeliosSharedAtomicValInput(imm: u64): int {
    if !builtins.IsSharedStructAtomicImm(imm) && !builtins.IsSharedArrayAtomicImm(imm) {
        return -1
    }
    u := builtins.UnpackAtomicImm(imm) else { return -1 }
    if !builtins.AtomicsOpWritesSharedStruct(u.op) {
        return -1
    }
    return if u.op == builtins.AtomicsOp.CompareExchange { 3 } else { 2 }
}
