// Tiny pure WebAssembly-IR leaf inlining directly into Helios JS O2 SSA IR:
// Translates compact single-block pure Wasm leaf functions (`<= 24` ops, 0 calls/loops/mem/table/global ops,
// params & return in `{i32, f32, f64}`) directly into Helios IR guarded by loop-hoistable target checks
// (`CheckFunction`, `CheckShape`, `LoadField` cap0/cap1/`OffWasmHandle` -> `Guard`), allowing `LoptLicm`
// to hoist every guard out of hot JS loops and `Lsra` to eliminate all call/staging overhead on both Win64 & SysV.

import helios_ir
import layout
import oct_front.lumen
import oct_heap.word
import oct_object.cell
import oct_object.closure

/// Maximum parameter count supported for inlined tiny pure Wasm leaves.
export const LowWasmInlineMaxParams: int = 4

/// Maximum instruction count supported for inlined tiny pure Wasm leaves.
export const LowWasmInlineMaxOps: int = 24

/// Maximum SSA value slots (`LowWasmInlineMaxParams + LowWasmInlineMaxOps`).
const LowWasmInlineMaxVals: int = LowWasmInlineMaxParams + LowWasmInlineMaxOps

/// Expected capture count on a WebAssembly Exported Function cell `(inst_obj, func_idx)`.
const WasmExportCaptureCount: u64 = 2

/// Shift amount for `i32.extend8_s`.
const WasmSignExt8Shift: u64 = 24

/// Shift amount for `i32.extend16_s`.
const WasmSignExt16Shift: u64 = 16

/// Compact scalar value type for inlined tiny pure Wasm leaves.
export enum LowWasmValType: u8 {
    /// Void (no return value -> JS `undefined`).
    Void
    /// 32-bit integer (`Rep.Int32`).
    I32
    /// 32-bit IEEE 754 float (carried in `Rep.Float64` with `Float64Fround` boundary rounding).
    F32
    /// 64-bit IEEE 754 float (`Rep.Float64`).
    F64
}

/// Pure, total, non-trapping Wasm leaf operations translatable 1:1 into Helios IR.
export enum LowWasmInlineOp: u8 {
    /// `i32.const` (`imm = u64(u32)`).
    ConstI32
    /// `f32.const` promoted to canonical `f64` bits in `imm`.
    ConstF32
    /// `f64.const` canonical `f64` bits in `imm`.
    ConstF64
    /// SSA identity copy (`a`).
    Copy
    /// `select` (`a = cond: i32, b = true_val, c = false_val`).
    Select
    /// `i32.add`.
    I32Add
    /// `i32.sub`.
    I32Sub
    /// `i32.mul`.
    I32Mul
    /// `i32.and`.
    I32And
    /// `i32.or`.
    I32Or
    /// `i32.xor`.
    I32Xor
    /// `i32.shl`.
    I32Shl
    /// `i32.shr_s`.
    I32ShrS
    /// `i32.shr_u`.
    I32ShrU
    /// `i32.rotl`.
    I32Rotl
    /// `i32.rotr`.
    I32Rotr
    /// `i32.clz`.
    I32Clz
    /// `i32.extend8_s`.
    I32Extend8S
    /// `i32.extend16_s`.
    I32Extend16S
    /// `i32.eqz`.
    I32Eqz
    /// `i32.eq`.
    I32Eq
    /// `i32.ne`.
    I32Ne
    /// `i32.lt_s`.
    I32LtS
    /// `i32.lt_u`.
    I32LtU
    /// `i32.gt_s`.
    I32GtS
    /// `i32.gt_u`.
    I32GtU
    /// `i32.le_s`.
    I32LeS
    /// `i32.le_u`.
    I32LeU
    /// `i32.ge_s`.
    I32GeS
    /// `i32.ge_u`.
    I32GeU
    /// `f64.add`.
    F64Add
    /// `f64.sub`.
    F64Sub
    /// `f64.mul`.
    F64Mul
    /// `f64.div`.
    F64Div
    /// `f64.neg`.
    F64Neg
    /// `f64.abs`.
    F64Abs
    /// `f64.sqrt`.
    F64Sqrt
    /// `f64.floor`.
    F64Floor
    /// `f64.ceil`.
    F64Ceil
    /// `f64.trunc`.
    F64Trunc
    /// `f64.eq`.
    F64Eq
    /// `f64.ne`.
    F64Ne
    /// `f64.lt`.
    F64Lt
    /// `f64.gt`.
    F64Gt
    /// `f64.le`.
    F64Le
    /// `f64.ge`.
    F64Ge
    /// `f64.convert_i32_s`.
    F64ConvertI32S
    /// `f64.convert_i32_u`.
    F64ConvertI32U
    /// `f64.promote_f32`.
    F64PromoteF32
    /// `f32.demote_f64`.
    F32DemoteF64
    /// `f32.neg`.
    F32Neg
    /// `f32.abs`.
    F32Abs
    /// `f32.eq`.
    F32Eq
    /// `f32.ne`.
    F32Ne
    /// `f32.lt`.
    F32Lt
    /// `f32.gt`.
    F32Gt
    /// `f32.le`.
    F32Le
    /// `f32.ge`.
    F32Ge
    /// `f32.convert_i32_s`.
    F32ConvertI32S
    /// `f32.convert_i32_u`.
    F32ConvertI32U
}

/// The exact number of SSA operands `op` reads (`a`, then `b`, then `c`); extraction rejects any Wasm-IR instruction
/// whose argument count differs (review NB-7), and `LowEmitWasmOp` refuses an instruction missing one.
export LowWasmInlineOp.Arity(self): int {
    return match self {
        .ConstI32 | .ConstF32 | .ConstF64 { 0 }
        .Copy | .I32Clz | .I32Extend8S | .I32Extend16S | .I32Eqz { 1 }
        .F64Neg | .F64Abs | .F64Sqrt | .F64Floor | .F64Ceil | .F64Trunc { 1 }
        .F64ConvertI32S | .F64ConvertI32U | .F64PromoteF32 | .F32DemoteF64 { 1 }
        .F32Neg | .F32Abs | .F32ConvertI32S | .F32ConvertI32U { 1 }
        .Select { 3 }
        .I32Add | .I32Sub | .I32Mul | .I32And | .I32Or | .I32Xor | .I32Shl | .I32ShrS | .I32ShrU { 2 }
        .I32Rotl | .I32Rotr | .I32Eq | .I32Ne | .I32LtS | .I32LtU | .I32GtS | .I32GtU { 2 }
        .I32LeS | .I32LeU | .I32GeS | .I32GeU { 2 }
        .F64Add | .F64Sub | .F64Mul | .F64Div | .F64Eq | .F64Ne | .F64Lt | .F64Gt | .F64Le | .F64Ge { 2 }
        .F32Eq | .F32Ne | .F32Lt | .F32Gt | .F32Le | .F32Ge { 2 }
    }
}

/// One SSA instruction inside a `LowWasmInlineBody`.
export struct LowWasmInlineInst {
    /// Operation kind.
    export op: LowWasmInlineOp
    /// Result value type.
    export ty: LowWasmValType
    /// First operand SSA index (`0..param_count + op_index - 1`).
    export a: u8
    /// Second operand SSA index.
    export b: u8
    /// Third operand SSA index (used by `Select`).
    export c: u8
    /// Constant payload (`ConstI32`, `ConstF32`, `ConstF64`).
    export imm: u64
}

/// Returns a zeroed empty `LowWasmInlineInst` slot.
export LowWasmInlineInst.Empty(): LowWasmInlineInst {
    return LowWasmInlineInst(op: LowWasmInlineOp.ConstI32, ty: LowWasmValType.I32, a: 0, b: 0, c: 0, imm: 0)
}

/// Compact, self-contained pure Wasm leaf body attached to `LowClusterSource` for Helios O2 inlining.
export struct LowWasmInlineBody {
    /// `NativeTable` function index of `WebAssemblyInstanceConstructor`.
    export wasm_fn_index: u32
    /// Canonical unmodified Exported Wasm Function shape id.
    export wasm_shape_id: u32
    /// Canonical unmodified `WebAssembly.Instance` shape id.
    export inst_shape_id: u32
    /// Expected native `NativeWasmInst.inst_id` stored in `cell.OffWasmHandle`.
    export target_inst_id: u32
    /// Expected module-level Wasm function index stored in export capture 1.
    export target_func_idx: u32
    /// Number of declared Wasm parameters (`0..=4`).
    export param_count: u8
    /// Parameter value types (`0..param_count`).
    export param_types: [LowWasmInlineMaxParams]LowWasmValType
    /// Return value type (`Void`, `I32`, `F32`, `F64`).
    export ret_type: LowWasmValType
    /// Number of SSA instructions (`0..=24`).
    export op_count: u8
    /// SSA value index returned when `ret_type != Void`.
    export ret_val: u8
    /// Fixed-capacity instruction stream (`0..op_count`).
    export ops: [LowWasmInlineMaxOps]LowWasmInlineInst
}

/// Per-site pure Wasm leaf inlining entry keyed by `(fn_index, pc)` on `LowClusterSource`.
export struct LowWasmInlineSite {
    /// Caller JS function index.
    export fn_index: u32
    /// Bytecode PC of the `Call` / `CallUndefThis` instruction in `fn_index`.
    export pc: u32
    /// Verified compact tiny pure Wasm leaf body.
    export body: LowWasmInlineBody
}

// Emits a single pure Wasm leaf instruction `ins` in `blk` using SSA map `vals[0..nvals]`.
LowEmitWasmOp(
    g: mut helios_ir.Graph,
    blk: helios_ir.BlockId,
    ins: &LowWasmInlineInst,
    vals: &[LowWasmInlineMaxVals]helios_ir.NodeId,
    nvals: int,
): layout.CompileError!?helios_ir.NodeId {
    va := if int(ins.a) < nvals { vals[int(ins.a)] } else { helios_ir.NoNode }
    vb := if int(ins.b) < nvals { vals[int(ins.b)] } else { helios_ir.NoNode }
    vc := if int(ins.c) < nvals { vals[int(ins.c)] } else { helios_ir.NoNode }
    // Every operand the op reads must name an already-defined SSA value (NB-7): never feed `NoNode` into the graph.
    arity := ins.op.Arity()
    if (arity >= 1 && va == helios_ir.NoNode) || (arity >= 2 && vb == helios_ir.NoNode) ||
        (arity >= 3 && vc == helios_ir.NoNode) {
        return none
    }
    return match ins.op {
        .ConstI32 { some(try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, ins.imm & 0xFFFF_FFFF, helios_ir.NoInputs)) }
        .ConstF32 | .ConstF64 { some(try g.AddImm(blk, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, ins.imm, helios_ir.NoInputs)) }
        .Copy { some(va) }
        .Select {
            z := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
            cbit := try g.Add(blk, helios_ir.Op.Int32Ne, helios_ir.Rep.Bit, &[va, z])
            rep := if ins.ty == LowWasmValType.I32 { helios_ir.Rep.Int32 } else { helios_ir.Rep.Float64 }
            some(try g.Add(blk, helios_ir.Op.Select, rep, &[cbit, vb, vc]))
        }
        .I32Add { some(try g.Add(blk, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, &[va, vb])) }
        .I32Sub { some(try g.Add(blk, helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, &[va, vb])) }
        .I32Mul { some(try g.Add(blk, helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, &[va, vb])) }
        .I32And { some(try g.Add(blk, helios_ir.Op.Int32And, helios_ir.Rep.Int32, &[va, vb])) }
        .I32Or { some(try g.Add(blk, helios_ir.Op.Int32Or, helios_ir.Rep.Int32, &[va, vb])) }
        .I32Xor { some(try g.Add(blk, helios_ir.Op.Int32Xor, helios_ir.Rep.Int32, &[va, vb])) }
        .I32Shl { some(try g.Add(blk, helios_ir.Op.Int32Shl, helios_ir.Rep.Int32, &[va, vb])) }
        .I32ShrS { some(try g.Add(blk, helios_ir.Op.Int32Sar, helios_ir.Rep.Int32, &[va, vb])) }
        .I32ShrU {
            u := try g.Add(blk, helios_ir.Op.Int32Shr, helios_ir.Rep.Uint32, &[va, vb])
            some(try g.Add(blk, helios_ir.Op.Uint32ToInt32, helios_ir.Rep.Int32, &[u]))
        }
        .I32Rotl {
            lo := try g.Add(blk, helios_ir.Op.Int32Shl, helios_ir.Rep.Int32, &[va, vb])
            neg_s := try g.Add(blk, helios_ir.Op.Int32Neg, helios_ir.Rep.Int32, &[vb])
            hi_u := try g.Add(blk, helios_ir.Op.Int32Shr, helios_ir.Rep.Uint32, &[va, neg_s])
            hi := try g.Add(blk, helios_ir.Op.Uint32ToInt32, helios_ir.Rep.Int32, &[hi_u])
            some(try g.Add(blk, helios_ir.Op.Int32Or, helios_ir.Rep.Int32, &[lo, hi]))
        }
        .I32Rotr {
            lo_u := try g.Add(blk, helios_ir.Op.Int32Shr, helios_ir.Rep.Uint32, &[va, vb])
            lo := try g.Add(blk, helios_ir.Op.Uint32ToInt32, helios_ir.Rep.Int32, &[lo_u])
            neg_s := try g.Add(blk, helios_ir.Op.Int32Neg, helios_ir.Rep.Int32, &[vb])
            hi := try g.Add(blk, helios_ir.Op.Int32Shl, helios_ir.Rep.Int32, &[va, neg_s])
            some(try g.Add(blk, helios_ir.Op.Int32Or, helios_ir.Rep.Int32, &[lo, hi]))
        }
        .I32Clz { some(try g.Add(blk, helios_ir.Op.Int32Clz, helios_ir.Rep.Int32, &[va])) }
        .I32Extend8S {
            sh := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, WasmSignExt8Shift, helios_ir.NoInputs)
            l := try g.Add(blk, helios_ir.Op.Int32Shl, helios_ir.Rep.Int32, &[va, sh])
            some(try g.Add(blk, helios_ir.Op.Int32Sar, helios_ir.Rep.Int32, &[l, sh]))
        }
        .I32Extend16S {
            sh := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, WasmSignExt16Shift, helios_ir.NoInputs)
            l := try g.Add(blk, helios_ir.Op.Int32Shl, helios_ir.Rep.Int32, &[va, sh])
            some(try g.Add(blk, helios_ir.Op.Int32Sar, helios_ir.Rep.Int32, &[l, sh]))
        }
        .I32Eqz {
            z := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
            bit := try g.Add(blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, &[va, z])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .I32Eq {
            bit := try g.Add(blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, &[va, vb])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .I32Ne {
            bit := try g.Add(blk, helios_ir.Op.Int32Ne, helios_ir.Rep.Bit, &[va, vb])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .I32LtS {
            bit := try g.Add(blk, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, &[va, vb])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .I32GtS {
            bit := try g.Add(blk, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, &[vb, va])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .I32LeS {
            bit := try g.Add(blk, helios_ir.Op.Int32Le, helios_ir.Rep.Bit, &[va, vb])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .I32GeS {
            bit := try g.Add(blk, helios_ir.Op.Int32Le, helios_ir.Rep.Bit, &[vb, va])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .I32LtU {
            ua := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[va])
            ub := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[vb])
            bit := try g.Add(blk, helios_ir.Op.Uint32Lt, helios_ir.Rep.Bit, &[ua, ub])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .I32GtU {
            ua := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[va])
            ub := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[vb])
            bit := try g.Add(blk, helios_ir.Op.Uint32Lt, helios_ir.Rep.Bit, &[ub, ua])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .I32LeU {
            ua := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[va])
            ub := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[vb])
            bit := try g.Add(blk, helios_ir.Op.Uint32Le, helios_ir.Rep.Bit, &[ua, ub])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .I32GeU {
            ua := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[va])
            ub := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[vb])
            bit := try g.Add(blk, helios_ir.Op.Uint32Le, helios_ir.Rep.Bit, &[ub, ua])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .F64Add { some(try g.Add(blk, helios_ir.Op.Float64Add, helios_ir.Rep.Float64, &[va, vb])) }
        .F64Sub { some(try g.Add(blk, helios_ir.Op.Float64Sub, helios_ir.Rep.Float64, &[va, vb])) }
        .F64Mul { some(try g.Add(blk, helios_ir.Op.Float64Mul, helios_ir.Rep.Float64, &[va, vb])) }
        .F64Div { some(try g.Add(blk, helios_ir.Op.Float64Div, helios_ir.Rep.Float64, &[va, vb])) }
        .F64Neg | .F32Neg { some(try g.Add(blk, helios_ir.Op.Float64Neg, helios_ir.Rep.Float64, &[va])) }
        .F64Abs | .F32Abs { some(try g.Add(blk, helios_ir.Op.Float64Abs, helios_ir.Rep.Float64, &[va])) }
        .F64Sqrt { some(try g.Add(blk, helios_ir.Op.Float64Sqrt, helios_ir.Rep.Float64, &[va])) }
        .F64Floor { some(try g.Add(blk, helios_ir.Op.Float64Floor, helios_ir.Rep.Float64, &[va])) }
        .F64Ceil { some(try g.Add(blk, helios_ir.Op.Float64Ceil, helios_ir.Rep.Float64, &[va])) }
        .F64Trunc { some(try g.Add(blk, helios_ir.Op.Float64Trunc, helios_ir.Rep.Float64, &[va])) }
        .F64Eq | .F32Eq {
            bit := try g.Add(blk, helios_ir.Op.Float64Eq, helios_ir.Rep.Bit, &[va, vb])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .F64Ne | .F32Ne {
            bit := try g.Add(blk, helios_ir.Op.Float64Ne, helios_ir.Rep.Bit, &[va, vb])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .F64Lt | .F32Lt {
            bit := try g.Add(blk, helios_ir.Op.Float64Lt, helios_ir.Rep.Bit, &[va, vb])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .F64Gt | .F32Gt {
            bit := try g.Add(blk, helios_ir.Op.Float64Lt, helios_ir.Rep.Bit, &[vb, va])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .F64Le | .F32Le {
            bit := try g.Add(blk, helios_ir.Op.Float64Le, helios_ir.Rep.Bit, &[va, vb])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .F64Ge | .F32Ge {
            bit := try g.Add(blk, helios_ir.Op.Float64Le, helios_ir.Rep.Bit, &[vb, va])
            some(try g.Add(blk, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, &[bit]))
        }
        .F64ConvertI32S { some(try g.Add(blk, helios_ir.Op.Int32ToFloat64, helios_ir.Rep.Float64, &[va])) }
        .F64ConvertI32U {
            u := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[va])
            some(try g.Add(blk, helios_ir.Op.Uint32ToFloat64, helios_ir.Rep.Float64, &[u]))
        }
        .F32ConvertI32S {
            f := try g.Add(blk, helios_ir.Op.Int32ToFloat64, helios_ir.Rep.Float64, &[va])
            some(try g.Add(blk, helios_ir.Op.Float64Fround, helios_ir.Rep.Float64, &[f]))
        }
        .F32ConvertI32U {
            u := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[va])
            f := try g.Add(blk, helios_ir.Op.Uint32ToFloat64, helios_ir.Rep.Float64, &[u])
            some(try g.Add(blk, helios_ir.Op.Float64Fround, helios_ir.Rep.Float64, &[f]))
        }
        .F64PromoteF32 { some(va) }
        .F32DemoteF64 { some(try g.Add(blk, helios_ir.Op.Float64Fround, helios_ir.Rep.Float64, &[va])) }
    }
}

// Lowers a monomorphic call to a verified tiny pure Wasm leaf (`body`) inline into Helios JS IR.
// Returns `false` cleanly (letting caller fall back to `CallFast(LowHostWasmDirect)`) if arity mismatches or
// any required speculation ledger bit already holds at this site.
LowEmitWasmInline[V: ValidityCells](
    b: mut Builder,
    g: mut helios_ir.Graph,
    cells: &V,
    callee: helios_ir.NodeId,
    run: &lumen.Operand,
    body: &LowWasmInlineBody,
    dest: u32,
): layout.CompileError!bool {
    pn := int(body.param_count)
    on := int(body.op_count)
    if pn > LowWasmInlineMaxParams || on > LowWasmInlineMaxOps || run.count < u32(body.param_count) {
        return false
    }
    if body.wasm_fn_index == 0 || body.wasm_shape_id == 0 || body.inst_shape_id == 0 || body.target_inst_id == 0 {
        return false
    }
    if b.SiteHolds(helios_ir.CheckKind.Function) || b.SiteHolds(helios_ir.CheckKind.Shape) ||
        b.SiteHolds(helios_ir.CheckKind.Object) {
        return false
    }
    var need_i32 := false
    var need_num := false
    for pi in 0..pn {
        pt := body.param_types[pi]
        if pt == LowWasmValType.I32 {
            need_i32 = true
        } else if pt == LowWasmValType.F32 || pt == LowWasmValType.F64 {
            need_num = true
        } else {
            return false
        }
    }
    if (need_i32 && b.SiteHolds(helios_ir.CheckKind.Int32)) || (need_num && b.SiteHolds(helios_ir.CheckKind.Number)) {
        return false
    }
    if body.ret_type != LowWasmValType.Void && int(body.ret_val) >= pn + on {
        return false
    }

    // 1. Loop-hoistable target & instance identity guards (all pure Helios IR -> Win64 + SysV + LICM!).
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, callee, u64(body.wasm_fn_index))
    callee_idx := try g.Add(b.Block(), helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[callee])
    w_sh_extra := try g.AddExtra(&[body.wasm_shape_id])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, callee_idx, w_sh_extra)

    cap_cnt := try g.AddImm(b.Block(), helios_ir.Op.LoadField, helios_ir.Rep.Int32, closure.OffCaptureCount, &[callee_idx])
    try g.SetLocs(cap_cnt, helios_ir.LocSet.Empty())
    k2 := try g.AddImm(b.Block(), helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, WasmExportCaptureCount, helios_ir.NoInputs)
    cnt_ok := try g.Add(b.Block(), helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, &[cap_cnt, k2])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.Guard, cnt_ok, 0)

    cap1 := try g.AddImm(b.Block(), helios_ir.Op.LoadField, helios_ir.Rep.Tagged, closure.CaptureOffset(1), &[callee_idx])
    try g.SetLocs(cap1, helios_ir.LocSet.Empty())
    want_cap1 := try LowWord(g, b.Block(), word.BoxInt32(Trunc[i32](body.target_func_idx)))
    cap1_ok := try g.Add(b.Block(), helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, &[cap1, want_cap1])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.Guard, cap1_ok, 0)

    cap0 := try g.AddImm(b.Block(), helios_ir.Op.LoadField, helios_ir.Rep.Tagged, closure.CaptureOffset(0), &[callee_idx])
    try g.SetLocs(cap0, helios_ir.LocSet.Empty())
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, cap0, u64(u8(helios_ir.TagKind.Object)))
    inst_idx := try g.Add(b.Block(), helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[cap0])
    i_sh_extra := try g.AddExtra(&[body.inst_shape_id])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, inst_idx, i_sh_extra)

    inst_handle := try g.AddImm(b.Block(), helios_ir.Op.LoadField, helios_ir.Rep.Word64, cell.OffWasmHandle, &[inst_idx])
    try g.SetLocs(inst_handle, helios_ir.LocSet.Field(0, Trunc[u32](cell.OffWasmHandle)))
    want_inst := try g.AddImm(b.Block(), helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, u64(body.target_inst_id), helios_ir.NoInputs)
    inst_ok := try g.Add(b.Block(), helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, &[inst_handle, want_inst])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.Guard, inst_ok, 0)

    // 2. Guard and unbox scalar JS arguments into Wasm SSA slots `0..param_count - 1`.
    var vals: [LowWasmInlineMaxVals]helios_ir.NodeId = [helios_ir.NoNode; LowWasmInlineMaxVals]
    for pi in 0..pn {
        av := try b.Reg(int(run.val) + pi)
        pt := body.param_types[pi]
        if pt == LowWasmValType.I32 {
            try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, av, u64(u8(helios_ir.TagKind.Int32)))
            vals[pi] = try g.Add(b.Block(), helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[av])
        } else {
            try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Number, helios_ir.Op.CheckTag, av, u64(u8(helios_ir.TagKind.Number)))
            fv := try g.Add(b.Block(), helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, &[av])
            vals[pi] = if pt == LowWasmValType.F32 {
                try g.Add(b.Block(), helios_ir.Op.Float64Fround, helios_ir.Rep.Float64, &[fv])
            } else {
                fv
            }
        }
    }

    // 3. Emit the pure Wasm-IR body straight into `b.Block()` with zero call overhead!
    blk := b.Block()
    var nvals := pn
    for oi in 0..on {
        res_n := try LowEmitWasmOp(g, blk, &body.ops[oi], &vals, nvals) else {
            return false
        }
        vals[nvals] = res_n
        nvals += 1
    }

    // 4. Box the scalar result into a tagged JS `word.Value` (eliminated by `Repr`/`LinFold` inside unboxed JS loops!).
    out_w := match body.ret_type {
        .Void { try LowWord(g, blk, word.Undefined) }
        .I32 { try g.Add(blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, &[vals[int(body.ret_val)]]) }
        .F32 {
            f32_n := try g.Add(blk, helios_ir.Op.Float64Fround, helios_ir.Rep.Float64, &[vals[int(body.ret_val)]])
            try g.Add(blk, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, &[f32_n])
        }
        .F64 { try g.Add(blk, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, &[vals[int(body.ret_val)]]) }
    }
    try b.SetReg(int(dest), out_w)
    return true
}
