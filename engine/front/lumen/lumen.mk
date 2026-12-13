// Why: the bytecode frontend and execution engine need shared opcode limits, function flags, error
// types, and variable-width instruction encoding.
//
// What: Layer, LumenFormatVersion, BaseOpcodeMax, QuickenOpcode*, Prefix*, MaxFrameCells,
// FunctionKind, Flag*, LumenError, OperandWidth, Operand, DecodedInstr, EncodeInstruction*, and
// DecodeInstruction.
//
// How: encodes instructions as optional Wide/ExtraWide prefix plus opcode and uniform 1-, 2-, or
// 4-byte operands, with bounds-checked decoding that fails cleanly on truncated or double-prefixed
// input.

import oct_base.bits
import oct_heap.trusted
import oct_object.realm
import oct_object.value
import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer() + trusted.Layer() + realm.Layer() + value.Layer() + ops.Layer() + sem.Layer()
}

/// Binary encoding format version for a serialized Lumen CodeRecord (03-execution.md 2.1, 2.9). Version 4
/// carries the selected super base and constructor across reentrant code
/// and records lexical eval bindings in the name table.
export const LumenFormatVersion: u32 = 4

/// Maximum base opcode byte in Lumen (0x00..0xBF).
export const BaseOpcodeMax: u8 = 0xBF

/// First quickened opcode byte in Lumen (0xC0..0xFD).
export const QuickenOpcodeMin: u8 = 0xC0

/// Last quickened opcode byte in Lumen (0xC0..0xFD).
export const QuickenOpcodeMax: u8 = 0xFD

/// Operand width prefix byte widening all operands of the next instruction to 2 bytes.
export const PrefixWide: u8 = 0xFE

/// Operand width prefix byte widening all operands of the next instruction to 4 bytes.
export const PrefixExtraWide: u8 = 0xFF

/// Per-frame cell cap (8 + A + R < MaxFrameCells, checked by LV1).
export const MaxFrameCells: int = 65_536

/// Function compilation kind stored in CodeRecord.kind.
export enum FunctionKind {
    Normal
    Arrow
    Method
    Getter
    Setter
    BaseCtor
    DerivedCtor
    Generator
    Async
    AsyncGenerator
    AsyncArrow
    FieldInit
    StaticBlock
    Script
    Module
    Eval
}

/// Converts a FunctionKind to its canonical u8 tag (0..15).
export FunctionKindToU8(kind: FunctionKind): u8 {
    return match kind {
        FunctionKind.Normal { 0 }
        FunctionKind.Arrow { 1 }
        FunctionKind.Method { 2 }
        FunctionKind.Getter { 3 }
        FunctionKind.Setter { 4 }
        FunctionKind.BaseCtor { 5 }
        FunctionKind.DerivedCtor { 6 }
        FunctionKind.Generator { 7 }
        FunctionKind.Async { 8 }
        FunctionKind.AsyncGenerator { 9 }
        FunctionKind.AsyncArrow { 10 }
        FunctionKind.FieldInit { 11 }
        FunctionKind.StaticBlock { 12 }
        FunctionKind.Script { 13 }
        FunctionKind.Module { 14 }
        FunctionKind.Eval { 15 }
    }
}

/// Decodes a canonical u8 tag (0..15) into FunctionKind, or none if out of range.
export FunctionKindFromU8(b: u8): ?FunctionKind {
    return match b {
        0 { some(FunctionKind.Normal) }
        1 { some(FunctionKind.Arrow) }
        2 { some(FunctionKind.Method) }
        3 { some(FunctionKind.Getter) }
        4 { some(FunctionKind.Setter) }
        5 { some(FunctionKind.BaseCtor) }
        6 { some(FunctionKind.DerivedCtor) }
        7 { some(FunctionKind.Generator) }
        8 { some(FunctionKind.Async) }
        9 { some(FunctionKind.AsyncGenerator) }
        10 { some(FunctionKind.AsyncArrow) }
        11 { some(FunctionKind.FieldInit) }
        12 { some(FunctionKind.StaticBlock) }
        13 { some(FunctionKind.Script) }
        14 { some(FunctionKind.Module) }
        15 { some(FunctionKind.Eval) }
        _ { none }
    }
}

/// Returns the spectrum.sem.FnKindMask bit corresponding to kind (LV8).
export FunctionKindBit(kind: FunctionKind): sem.FnKindMask {
    return sem.FnKindMask(1) << u32(FunctionKindToU8(kind))
}

/// CodeRecord flag: function executes in strict mode.
export const FlagStrict: u16 = 1 << 0

/// CodeRecord flag: function references `this` (requires CoerceThis if sloppy non-arrow).
export const FlagUsesThis: u16 = 1 << 1

/// CodeRecord flag mask: arguments object mode bits (none, mapped, unmapped).
export const FlagArgsMask: u16 = (1 << 2) | (1 << 3)

/// CodeRecord flag: function uses mapped arguments object.
export const FlagArgsMapped: u16 = 1 << 2

/// CodeRecord flag: function uses unmapped arguments object.
export const FlagArgsUnmapped: u16 = 1 << 3

/// CodeRecord flag: function contains a direct `eval` call.
export const FlagHasDirectEval: u16 = 1 << 4

/// CodeRecord flag: function uses a DynEnv chain (`with` or sloppy direct `eval`).
export const FlagUsesDynEnv: u16 = 1 << 5

/// CodeRecord flag: function requires a [[HomeObject]] for `super`.
export const FlagNeedsHomeObject: u16 = 1 << 6

/// CodeRecord flag: function has a simple parameter list.
export const FlagSimpleParams: u16 = 1 << 7

/// CodeRecord flag: TypeScript enum or namespace lowered body.
export const FlagTsEnumOrNs: u16 = 1 << 8

/// CodeRecord flag: isolated function compiled with ImportCell indirection.
export const FlagIsolated: u16 = 1 << 9

/// CodeRecord flag: function is lexically nested inside an ES module and may access module bindings and `import.meta`.
export const FlagInModule: u16 = 1 << 10

/// A direct eval or lexical SuperCall can read the enclosing new.target.
export const FlagEvalNewTarget: u16 = 1 << 11
/// Direct eval can parse a super property here.
export const FlagEvalSuperProperty: u16 = 1 << 12
/// The function environment belongs to a derived constructor.
export const FlagEvalSuperCall: u16 = 1 << 13
/// A class field initializer or static block forbids arguments, including in eval.
export const FlagFieldContext: u16 = 1 << 14
/// The final name slot identifies a derived this cell or an arrow's lexical receiver.
export const FlagLexicalThis: u16 = 1 << 15

/// Internal parameter after the dynamic environment in a derived constructor's eval.
export const EvalThisCell: u32 = 2

/// Error raised when decoding an unknown or non-base opcode byte.
export error BadOpcode
/// Error raised when two width prefix bytes appear back-to-back.
export error DoublePrefix
/// Error raised when an instruction or record ends before its operands/tables finish.
export error TruncatedInstruction
/// Error raised when an instruction's operand count or kind disagrees with OpMetaOf.
export error BadOperandCount
/// Error raised when an operand value cannot fit in the requested width or 32-bit range.
export error OperandOutOfRange
/// Error raised when a label referenced by a branch, handler, or switch table was never bound.
export error UnboundLabel
/// Error raised when BindLabel is called twice for the same label.
export error DuplicateLabel
/// Error raised when a LabelId is out of range for the CodeBuilder.
export error InvalidLabel
/// Error raised if jump relaxation exceeds its monotonic pass bound.
export error RelaxationOverflow
/// Error raised when frame cell count 8 + A + R >= MaxFrameCells (LV1).
export error FrameLimitExceeded
/// Error raised when a serialized CodeRecord header has a bad magic or unsupported version.
export error BadRecordHeader
/// Error raised when a serialized CodeRecord table has invalid or out-of-bounds metadata.
export error BadRecordTable
/// Error raised when a constant pool entry or index is malformed.
export error BadConstEntry
/// Error raised when source map entries violate non-decreasing pc or malformed varint encoding.
export error BadSourceMap

/// Unified error set for Lumen bytecode encoding, decoding, relaxation, and record handling.
export type LumenError = BadOpcode | DoublePrefix | TruncatedInstruction | BadOperandCount | OperandOutOfRange | UnboundLabel | DuplicateLabel | InvalidLabel | RelaxationOverflow | FrameLimitExceeded | BadRecordHeader | BadRecordTable | BadConstEntry | BadSourceMap | OutOfMemory

/// Operand encoding width for a Lumen instruction.
export enum OperandWidth {
    /// 1-byte operands (no prefix).
    Narrow
    /// 2-byte little-endian operands (PrefixWide = 0xFE).
    Wide
    /// 4-byte little-endian operands (PrefixExtraWide = 0xFF).
    ExtraWide
}

/// Returns the monotonic rank (0 = Narrow, 1 = Wide, 2 = ExtraWide) of w.
export OperandWidthRank(w: OperandWidth): int {
    return match w {
        OperandWidth.Narrow { 0 }
        OperandWidth.Wide { 1 }
        OperandWidth.ExtraWide { 2 }
    }
}

/// Returns the per-operand scalar width in bytes (1, 2, or 4) for w.
export OperandWidthBytes(w: OperandWidth): u32 {
    return match w {
        OperandWidth.Narrow { 1 }
        OperandWidth.Wide { 2 }
        OperandWidth.ExtraWide { 4 }
    }
}

/// Returns the wider of a and b.
export MaxOperandWidth(a: OperandWidth, b: OperandWidth): OperandWidth {
    return if OperandWidthRank(a) >= OperandWidthRank(b) { a } else { b }
}

/// Returns the minimum OperandWidth able to represent unsigned value v, or OperandOutOfRange if > u32 max.
export MinWidthUnsigned(v: i64): OperandOutOfRange!OperandWidth {
    if v < 0 || v > 0xFFFF_FFFF {
        fail OperandOutOfRange
    }
    if v <= 0xFF {
        return OperandWidth.Narrow
    }
    if v <= 0xFFFF {
        return OperandWidth.Wide
    }
    return OperandWidth.ExtraWide
}

/// Returns the minimum OperandWidth able to represent signed value v, or OperandOutOfRange if outside i32.
export MinWidthSigned(v: i64): OperandOutOfRange!OperandWidth {
    if v < -2_147_483_648 || v > 2_147_483_647 {
        fail OperandOutOfRange
    }
    if v >= -128 && v <= 127 {
        return OperandWidth.Narrow
    }
    if v >= -32_768 && v <= 32_767 {
        return OperandWidth.Wide
    }
    return OperandWidth.ExtraWide
}

/// Typed Lumen instruction operand value.
export struct Operand {
    /// Expected operand kind matching OpMetaOf(op).
    export kind: sem.OperandKind
    /// Primary payload: unsigned register/const/slot/intrinsic/capture/index,
    /// signed immediate/jump offset, or start register of a RegRun.
    export val: i64
    /// Element count for RegRun (0 for all other operand kinds).
    export count: u32
}

/// Constructs a register operand (`Reg`).
export OpReg(r: u32): Operand {
    return Operand(kind: sem.OperandKind.Reg, val: i64(r), count: 0)
}

/// Constructs a contiguous register-run operand (`RegRun`).
export OpRegRun(start_reg: u32, count: u32): Operand {
    return Operand(kind: sem.OperandKind.RegRun, val: i64(start_reg), count: count)
}

/// Constructs a signed integer immediate operand (`Imm`).
export OpImm(v: i32): Operand {
    return Operand(kind: sem.OperandKind.Imm, val: i64(v), count: 0)
}

/// Constructs a constant-pool index operand (`Const`).
export OpConst(idx: u32): Operand {
    return Operand(kind: sem.OperandKind.Const, val: i64(idx), count: 0)
}

/// Constructs a feedback-slot index operand (`Slot`).
export OpSlot(idx: u32): Operand {
    return Operand(kind: sem.OperandKind.Slot, val: i64(idx), count: 0)
}

/// Constructs a signed relative byte-offset jump operand (`Jump`).
export OpJump(rel: i32): Operand {
    return Operand(kind: sem.OperandKind.Jump, val: i64(rel), count: 0)
}

/// Constructs a realm intrinsic index operand (`Intrinsic`).
export OpIntrinsic(num: u32): Operand {
    return Operand(kind: sem.OperandKind.Intrinsic, val: i64(num), count: 0)
}

/// Constructs a closure capture-slot index operand (`Capture`).
export OpCapture(idx: u32): Operand {
    return Operand(kind: sem.OperandKind.Capture, val: i64(idx), count: 0)
}

/// Constructs a per-function table index operand (`Index`).
export OpIndex(idx: u32): Operand {
    return Operand(kind: sem.OperandKind.Index, val: i64(idx), count: 0)
}

/// Decoded instruction view returned by DecodeInstruction.
export struct DecodedInstr {
    /// Decoded Spectrum operation.
    export op: ops.Op
    /// Prefix width with which this instruction was encoded.
    export width: OperandWidth
    /// Byte offset of the instruction start (prefix byte if present, else opcode byte).
    export pc: u32
    /// Total byte length of this encoded instruction (including prefix if present).
    export len: u32
    /// Number of logical operands (0..5).
    export operand_count: u8
    /// Fixed-size array of decoded operands (valid indices 0..operand_count).
    export operands: [5]Operand
}

// Returns true iff operand kind k encodes a signed integer.
IsSignedOperandKind(k: sem.OperandKind): bool {
    return match k {
        sem.OperandKind.Imm { true }
        sem.OperandKind.Jump { true }
        _ { false }
    }
}

/// Computes the exact encoded byte length of an instruction with opcode op and width w.
export InstructionSize(op: ops.Op, width: OperandWidth): u32 {
    meta := ops.OpMetaOf(op)
    prefix_bytes: u32 = match width {
        OperandWidth.Narrow { 0 }
        OperandWidth.Wide { 1 }
        OperandWidth.ExtraWide { 1 }
    }
    unit := OperandWidthBytes(width)
    var op_bytes: u32 = 0
    cnt := Cast[int](meta.operand_count)
    for i in 0..cnt {
        k := meta.operands[i]
        if k == sem.OperandKind.RegRun {
            op_bytes += unit * 2
        } else if k != sem.OperandKind.None {
            op_bytes += unit
        }
    }
    return prefix_bytes + 1 + op_bytes
}

/// Computes the minimum OperandWidth required by op and its operands, validating kinds and ranges.
export MinInstructionWidth(op: ops.Op, operands: []Operand): LumenError!OperandWidth {
    meta := ops.OpMetaOf(op)
    want := Cast[int](meta.operand_count)
    if operands.Len() != want {
        fail BadOperandCount
    }
    var w := OperandWidth.Narrow
    for i in 0..want {
        expected_k := meta.operands[i]
        opr := operands[i]
        if opr.kind != expected_k {
            fail BadOperandCount
        }
        if expected_k == sem.OperandKind.RegRun {
            w1 := try MinWidthUnsigned(opr.val)
            w2 := try MinWidthUnsigned(i64(opr.count))
            w = MaxOperandWidth(w, MaxOperandWidth(w1, w2))
        } else if IsSignedOperandKind(expected_k) {
            ws := try MinWidthSigned(opr.val)
            w = MaxOperandWidth(w, ws)
        } else if expected_k != sem.OperandKind.None {
            wu := try MinWidthUnsigned(opr.val)
            w = MaxOperandWidth(w, wu)
        }
    }
    return w
}

// Appends an unsigned scalar value in little-endian format using `unit` (1, 2, or 4) bytes.
WriteScalarUnsigned(out: mut List[u8], v: u64, unit: u32): OutOfMemory!void {
    if unit == 1 {
        try out.Push(Trunc[u8](v))
        return
    }
    if unit == 2 {
        try out.Push(Trunc[u8](v))
        try out.Push(Trunc[u8](v >> 8))
        return
    }
    try out.Push(Trunc[u8](v))
    try out.Push(Trunc[u8](v >> 8))
    try out.Push(Trunc[u8](v >> 16))
    try out.Push(Trunc[u8](v >> 24))
}

// Appends a signed scalar value in two's-complement little-endian format using `unit` (1, 2, or 4) bytes.
WriteScalarSigned(out: mut List[u8], v: i64, unit: u32): OutOfMemory!void {
    bits_u64 := Trunc[u64](v)
    try WriteScalarUnsigned(out, bits_u64, unit)
}

/// Encodes one Lumen instruction into `out` at explicit `width`, returning its encoded byte length.
export EncodeInstructionWithWidth(
    op: ops.Op,
    operands: []Operand,
    width: OperandWidth,
    out: mut List[u8],
): LumenError!u32 {
    min_w := try MinInstructionWidth(op, operands)
    if OperandWidthRank(width) < OperandWidthRank(min_w) {
        fail OperandOutOfRange
    }
    start_len := out.Len()
    match width {
        OperandWidth.Narrow {}
        OperandWidth.Wide {
            try out.Push(PrefixWide)
        }
        OperandWidth.ExtraWide {
            try out.Push(PrefixExtraWide)
        }
    }
    try out.Push(ops.OpCode(op))
    meta := ops.OpMetaOf(op)
    unit := OperandWidthBytes(width)
    cnt := Cast[int](meta.operand_count)
    for i in 0..cnt {
        k := meta.operands[i]
        opr := operands[i]
        if k == sem.OperandKind.RegRun {
            try WriteScalarUnsigned(out, Cast[u64](opr.val), unit)
            try WriteScalarUnsigned(out, u64(opr.count), unit)
        } else if IsSignedOperandKind(k) {
            try WriteScalarSigned(out, opr.val, unit)
        } else if k != sem.OperandKind.None {
            try WriteScalarUnsigned(out, Cast[u64](opr.val), unit)
        }
    }
    return Trunc[u32](out.Len() - start_len)
}

/// Encodes one Lumen instruction into `out` using its minimum required OperandWidth.
export EncodeInstruction(op: ops.Op, operands: []Operand, out: mut List[u8]): LumenError!OperandWidth {
    w := try MinInstructionWidth(op, operands)
    _ = try EncodeInstructionWithWidth(op, operands, w, out)
    return w
}

// Reads an unsigned 1/2/4-byte little-endian integer from code[pos..pos+unit].
ReadScalarUnsigned(code: []u8, pos: int, unit: int): TruncatedInstruction!u32 {
    if pos < 0 || unit <= 0 || pos + unit > code.Len() {
        fail TruncatedInstruction
    }
    if unit == 1 {
        return u32(code[pos])
    }
    if unit == 2 {
        return u32(code[pos]) | (u32(code[pos + 1]) << 8)
    }
    return u32(code[pos]) | (u32(code[pos + 1]) << 8) | (u32(code[pos + 2]) << 16) | (u32(code[pos + 3]) << 24)
}

// Reads a sign-extended 1/2/4-byte little-endian integer from code[pos..pos+unit].
ReadScalarSigned(code: []u8, pos: int, unit: int): TruncatedInstruction!i32 {
    u := try ReadScalarUnsigned(code, pos, unit)
    if unit == 1 {
        raw_i8 := Trunc[i8](u)
        return i32(raw_i8)
    }
    if unit == 2 {
        raw_i16 := Trunc[i16](u)
        return i32(raw_i16)
    }
    return bits.U32AsI32(u)
}

/// Decodes a single instruction starting at byte offset `pc` in `code`.
/// Rejects double prefixes, unknown opcodes, and truncated operands without panicking.
export DecodeInstruction(code: []u8, pc: u32): LumenError!DecodedInstr {
    n := code.Len()
    var pos := Cast[int](pc)
    if pos < 0 || pos >= n {
        fail TruncatedInstruction
    }
    var width := OperandWidth.Narrow
    first := code[pos]
    if first == PrefixWide {
        width = OperandWidth.Wide
        pos += 1
    } else if first == PrefixExtraWide {
        width = OperandWidth.ExtraWide
        pos += 1
    }
    if pos >= n {
        fail TruncatedInstruction
    }
    op_byte := code[pos]
    if op_byte == PrefixWide || op_byte == PrefixExtraWide {
        fail DoublePrefix
    }
    op := ops.OpFromCode(op_byte) else {
        fail BadOpcode
    }
    pos += 1
    meta := ops.OpMetaOf(op)
    unit := Cast[int](OperandWidthBytes(width))
    cnt := Cast[int](meta.operand_count)
    zero_op := Operand(kind: sem.OperandKind.None, val: 0, count: 0)
    var out_ops: [5]Operand = [zero_op, zero_op, zero_op, zero_op, zero_op]
    for i in 0..cnt {
        k := meta.operands[i]
        if k == sem.OperandKind.RegRun {
            start_r := try ReadScalarUnsigned(code, pos, unit)
            pos += unit
            run_c := try ReadScalarUnsigned(code, pos, unit)
            pos += unit
            out_ops[i] = OpRegRun(start_r, run_c)
        } else if IsSignedOperandKind(k) {
            sv := try ReadScalarSigned(code, pos, unit)
            pos += unit
            out_ops[i] = Operand(kind: k, val: i64(sv), count: 0)
        } else if k != sem.OperandKind.None {
            uv := try ReadScalarUnsigned(code, pos, unit)
            pos += unit
            out_ops[i] = Operand(kind: k, val: i64(uv), count: 0)
        }
    }
    instr_len := Trunc[u32](pos - Cast[int](pc))
    return DecodedInstr(
        op: op,
        width: width,
        pc: pc,
        len: instr_len,
        operand_count: meta.operand_count,
        operands: out_ops,
    )
}
