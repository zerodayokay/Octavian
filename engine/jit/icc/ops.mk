// Why: Handles IC stub wire encoding, decoding, and static validation of step sequences without panicking.
// What: `DecodeStubOps`, `EncodeStubOps`, `IcStepOps`, `ValidateStubHeader`, `ValidateOpSequence`, and `HashTemplateKey`.
// How: Maps the 45 supported `sem.StepOp` values to single-byte wire tags, validates register/operand/param bounds and register def-use `RegTy` typing, enforces effect-before-miss ordering, and computes FNV-1a template hashes.

import oct_exec.ic
import oct_front.spectrum.sem

const FnvOffset64: u64 = 0xCBF2_9CE4_8422_2325
const FnvPrime64: u64 = 0x0100_0000_01B3

const MaxStubRegCount: u8 = 8
const MaxStubOpArgs: u8 = 4
const WireTagMask: u8 = 0xC0
const WireIndexMask: u8 = 0x3F
const WireTagReg: u8 = 0x00
const WireTagOperand: u8 = 0x40
const WireTagParam: u8 = 0x80

// Closed table of all 45 Spectrum StepOps accepted by IC template compilation.
// The index in this table is also the canonical single-byte StepOp wire tag used by EncodeStubOps/DecodeStubOps.
const IcStepOps: [45]sem.StepOp = [
    sem.StepOp.GuardInt32,
    sem.StepOp.GuardDouble,
    sem.StepOp.GuardNumber,
    sem.StepOp.GuardString,
    sem.StepOp.GuardObject,
    sem.StepOp.GuardSymbol,
    sem.StepOp.GuardBigInt,
    sem.StepOp.GuardShape,
    sem.StepOp.GuardElemsKind,
    sem.StepOp.GuardBrandRange,
    sem.StepOp.GuardInBounds,
    sem.StepOp.GuardValid,
    sem.StepOp.GuardTrue,
    sem.StepOp.GuardFalse,
    sem.StepOp.GuardNullish,
    sem.StepOp.GuardSame,
    sem.StepOp.GuardUndefined,
    sem.StepOp.GuardNull,
    sem.StepOp.GuardBool,
    sem.StepOp.LoadShape,
    sem.StepOp.LoadProtoOf,
    sem.StepOp.LoadProtoHops,
    sem.StepOp.LoadSlot,
    sem.StepOp.LoadOverflow,
    sem.StepOp.LoadElems,
    sem.StepOp.LoadLength,
    sem.StepOp.LoadElem,
    sem.StepOp.LoadCodeIndex,
    sem.StepOp.LoadMember,
    sem.StepOp.StrLen16,
    sem.StepOp.Intrinsic,
    sem.StepOp.BoxInt32,
    sem.StepOp.BoxUint32,
    sem.StepOp.Undefined,
    sem.StepOp.Null,
    sem.StepOp.TrueVal,
    sem.StepOp.FalseVal,
    sem.StepOp.MovVal,
    sem.StepOp.StoreSlot,
    sem.StepOp.StoreOverflow,
    sem.StepOp.StoreElem,
    sem.StepOp.StoreMember,
    sem.StepOp.SetShape,
    sem.StepOp.CallJs,
    sem.StepOp.ReturnVal,
]

// Maps a wire byte tag into the closed StepOp vocabulary without panicking on unknown opcodes.
StepOpFromByte(raw: u8): ?sem.StepOp {
    idx := Cast[int](raw)
    if idx < 0 || idx >= IcStepOps.Len() {
        return none
    }
    return some(IcStepOps[idx])
}

// Encodes an IC-supported StepOp into its canonical wire byte tag, or none if outside IC vocabulary.
StepOpToByte(op: sem.StepOp): ?u8 {
    for idx in 0..IcStepOps.Len() {
        if IcStepOps[idx] == op {
            return some(Trunc[u8](idx))
        }
    }
    return none
}

// Validates that stub record header fields obey stub limits without panicking.
ValidateStubHeader(rec: &ic.StubRecord): IccError!void {
    if int(rec.kind) >= ic.StubKindCount {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
    if int(rec.op_count) > ic.MaxStubOps {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
    if int(rec.param_count) > ic.MaxStubParams {
        fail IccError(kind: IccErrorKind.BadParam)
    }
    if rec.case_id != ic.CaseGeneric && rec.case_id != ic.CaseMegamorphic && rec.op_count == 0 {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
}

// Decodes one wire argument byte (0..7 reg, 0x40|idx operand, 0x80|idx param) safely.
DecodeWireArg(b: u8, param_count: u8): IccError!StubOpArg {
    tag := b & WireTagMask
    idx := b & WireIndexMask
    if tag == WireTagReg {
        if idx >= MaxStubRegCount {
            fail IccError(kind: IccErrorKind.BadRegister)
        }
        return RegArg(idx)
    }
    if tag == WireTagOperand {
        if idx >= MaxOperandInputs {
            fail IccError(kind: IccErrorKind.BadOperand)
        }
        return OperandArg(idx)
    }
    if tag == WireTagParam {
        if idx >= param_count || int(idx) >= ic.MaxStubParams {
            fail IccError(kind: IccErrorKind.BadParam)
        }
        return ParamArg(idx)
    }
    fail IccError(kind: IccErrorKind.InvalidStub)
}

// Encodes one StubOpArg to its wire byte, rejecting out-of-range indices.
EncodeWireArg(arg: StubOpArg): IccError!u8 {
    return match arg.kind {
        .Reg {
            if arg.index >= MaxStubRegCount {
                fail IccError(kind: IccErrorKind.BadRegister)
            }
            WireTagReg | arg.index
        }
        .Operand {
            if arg.index >= MaxOperandInputs {
                fail IccError(kind: IccErrorKind.BadOperand)
            }
            WireTagOperand | arg.index
        }
        .Param {
            if int(arg.index) >= ic.MaxStubParams {
                fail IccError(kind: IccErrorKind.BadParam)
            }
            WireTagParam | arg.index
        }
    }
}

/// Decodes `rec.op_count` ops from `ops_pool` starting at `rec.ops` without panicking on truncation or bad tags.
export DecodeStubOps(a: &Arena, rec: &ic.StubRecord, ops_pool: []u8): IccError!List[StubOp] from a {
    try ValidateStubHeader(rec)
    count := int(rec.op_count)
    start := Cast[int](rec.ops)
    if start < 0 || start > ops_pool.Len() {
        fail IccError(kind: IccErrorKind.BadOffset)
    }
    var out := List[StubOp].New(a)
    var pos := start
    for _ in 0..count {
        if pos + 3 > ops_pool.Len() {
            fail IccError(kind: IccErrorKind.InvalidStub)
        }
        raw_op := ops_pool[pos]
        dst := ops_pool[pos + 1]
        argc := ops_pool[pos + 2]
        pos += 3
        op := StepOpFromByte(raw_op) else {
            fail IccError(kind: IccErrorKind.UnsupportedOp)
        }
        if dst != NoStubReg && dst >= MaxStubRegCount {
            fail IccError(kind: IccErrorKind.BadRegister)
        }
        if argc > MaxStubOpArgs || pos + int(argc) > ops_pool.Len() {
            fail IccError(kind: IccErrorKind.InvalidStub)
        }
        var args: [4]StubOpArg = [RegArg(0); 4]
        for j in 0..int(argc) {
            args[j] = try DecodeWireArg(ops_pool[pos + j], rec.param_count)
        }
        pos += int(argc)
        out.Push(StubOp(op: op, dst: dst, argc: argc, args: args)) else {
            fail IccError(kind: IccErrorKind.OutOfMemory)
        }
    }
    return out
}

/// Encodes `ops` into the canonical wire byte representation without panicking.
export EncodeStubOps(a: &Arena, ops: []StubOp): IccError!List[u8] from a {
    if ops.Len() > ic.MaxStubOps {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
    var out := List[u8].New(a)
    for op in ops {
        if op.dst != NoStubReg && op.dst >= MaxStubRegCount {
            fail IccError(kind: IccErrorKind.BadRegister)
        }
        if op.argc > MaxStubOpArgs {
            fail IccError(kind: IccErrorKind.InvalidStub)
        }
        raw_op := StepOpToByte(op.op) else {
            fail IccError(kind: IccErrorKind.UnsupportedOp)
        }
        out.Push(raw_op) else { fail IccError(kind: IccErrorKind.OutOfMemory) }
        out.Push(op.dst) else { fail IccError(kind: IccErrorKind.OutOfMemory) }
        out.Push(op.argc) else { fail IccError(kind: IccErrorKind.OutOfMemory) }
        for j in 0..int(op.argc) {
            b := try EncodeWireArg(op.args[j])
            out.Push(b) else { fail IccError(kind: IccErrorKind.OutOfMemory) }
        }
    }
    return out
}

// Minimum and maximum explicit argument counts permitted for each supported IC StepOp.
OpArgBounds(op: sem.StepOp): ?[2]u8 {
    return match op {
        .Undefined | .Null | .TrueVal | .FalseVal { some([0, 0]) }
        .GuardInt32 | .GuardDouble | .GuardNumber | .GuardString | .GuardObject | .GuardSymbol | .GuardBigInt { some([1, 1]) }
        .GuardValid | .GuardTrue | .GuardFalse | .GuardNullish | .GuardUndefined | .GuardNull | .GuardBool { some([1, 1]) }
        .LoadShape | .LoadProtoOf | .LoadElems | .LoadLength | .LoadCodeIndex | .StrLen16 | .Intrinsic | .BoxInt32 | .BoxUint32 | .MovVal | .ReturnVal { some([1, 1]) }
        .GuardShape | .GuardElemsKind | .GuardInBounds | .GuardSame { some([2, 2]) }
        .LoadProtoHops | .LoadSlot | .LoadOverflow | .LoadElem | .LoadMember | .SetShape { some([2, 2]) }
        .GuardBrandRange | .StoreSlot | .StoreOverflow | .StoreElem | .StoreMember { some([3, 3]) }
        .CallJs { some([1, 3]) }
        _ { none }
    }
}

// Returns true when `op` mutates heap objects or transitions shape (for StubKind & ordering validation).
IsMutatingIcOp(op: sem.StepOp): bool {
    return match op {
        .StoreSlot | .StoreOverflow | .StoreElem | .StoreMember | .SetShape { true }
        _ { false }
    }
}

// Returns true when `op` emits a miss branch and therefore must precede any heap mutation.
CanMissIcOp(op: sem.StepOp): bool {
    if sem.IsGuardStep(op) {
        return true
    }
    return match op {
        .LoadShape | .LoadProtoOf | .LoadProtoHops | .LoadSlot | .LoadOverflow | .LoadElems | .LoadElem | .LoadCodeIndex | .LoadMember | .StrLen16 | .Intrinsic | .BoxUint32 | .StoreSlot | .StoreOverflow | .StoreElem | .StoreMember { true }
        _ { false }
    }
}

// Returns true when `kind` permits property/element mutation or shape transition steps.
KindAllowsMutation(kind: u8): bool {
    return kind == ic.StubKindSet || kind == ic.StubKindDefine || kind == ic.StubKindDelete || kind == ic.StubKindGlobal
}

enum RegTy: u8 {
    Uninit
    Param
    Value
    Int32
    Double
    Bool
    Obj
    Str
    Sym
    Big
    Elems
    Shape
    Word
}

ArgType(arg: StubOpArg, reg_tys: &[8]RegTy): RegTy {
    return match arg.kind {
        .Operand { RegTy.Value }
        .Param { RegTy.Param }
        .Reg {
            if arg.index >= MaxStubRegCount {
                return RegTy.Uninit
            }
            reg_tys[int(arg.index)]
        }
    }
}

RequireArgType(arg: StubOpArg, reg_tys: &[8]RegTy, want: RegTy): bool {
    return ArgType(arg, reg_tys) == want
}

RequireArgIsParam(arg: StubOpArg): bool {
    return arg.kind == ArgKind.Param
}

// Validates all ops, register initialization, SemType compatibility, effect ordering, terminators, and stub-kind rules.
ValidateOpSequence(kind: u8, param_count: u8, ops: []StubOp): IccError!void {
    if int(kind) >= ic.StubKindCount || int(param_count) > ic.MaxStubParams {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
    if ops.Len() == 0 || ops.Len() > ic.MaxStubOps {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
    var reg_tys: [8]RegTy = [RegTy.Uninit; 8]
    var saw_effect := false
    var saw_term := false
    for idx in 0..ops.Len() {
        op := ops[idx]
        if saw_term {
            fail IccError(kind: IccErrorKind.InvalidStub)
        }
        bounds := OpArgBounds(op.op) else {
            fail IccError(kind: IccErrorKind.UnsupportedOp)
        }
        if op.dst != NoStubReg && op.dst >= MaxStubRegCount {
            fail IccError(kind: IccErrorKind.BadRegister)
        }
        if op.argc < bounds[0] || op.argc > bounds[1] || op.argc > MaxStubOpArgs {
            fail IccError(kind: IccErrorKind.InvalidStub)
        }
        for j in 0..int(op.argc) {
            arg := op.args[j]
            if arg.kind == ArgKind.Reg && arg.index >= MaxStubRegCount {
                fail IccError(kind: IccErrorKind.BadRegister)
            } else if arg.kind == ArgKind.Operand && arg.index >= MaxOperandInputs {
                fail IccError(kind: IccErrorKind.BadOperand)
            } else if arg.kind == ArgKind.Param && (arg.index >= param_count || int(arg.index) >= ic.MaxStubParams) {
                fail IccError(kind: IccErrorKind.BadParam)
            }
        }
        if CanMissIcOp(op.op) && saw_effect {
            // Invariant: no step that can fail/miss may execute after a heap mutation.
            fail IccError(kind: IccErrorKind.InvalidStub)
        }
        if IsMutatingIcOp(op.op) {
            if !KindAllowsMutation(kind) {
                fail IccError(kind: IccErrorKind.InvalidStub)
            }
            saw_effect = true
        }
        var out_ty := RegTy.Uninit
        var ok := true
        match op.op {
            .GuardInt32 {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Value)
                out_ty = RegTy.Int32
            }
            .GuardDouble | .GuardNumber {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Value)
                out_ty = RegTy.Value
            }
            .GuardString {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Value)
                out_ty = RegTy.Str
            }
            .GuardObject {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Value)
                out_ty = RegTy.Obj
            }
            .GuardSymbol {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Value)
                out_ty = RegTy.Sym
            }
            .GuardBigInt {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Value)
                out_ty = RegTy.Big
            }
            .GuardBool {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Value)
                out_ty = RegTy.Bool
            }
            .GuardUndefined | .GuardNull | .GuardNullish {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Value)
                out_ty = RegTy.Value
            }
            .GuardTrue | .GuardFalse {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Bool)
                out_ty = RegTy.Bool
            }
            .GuardShape {
                a1 := ArgType(op.args[1], &reg_tys)
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Obj) &&
                    (a1 == RegTy.Param || a1 == RegTy.Shape || a1 == RegTy.Word)
                out_ty = RegTy.Obj
            }
            .GuardElemsKind {
                a1 := ArgType(op.args[1], &reg_tys)
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Obj) &&
                    (a1 == RegTy.Param || a1 == RegTy.Word)
                out_ty = RegTy.Obj
            }
            .GuardBrandRange {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Shape) &&
                    RequireArgIsParam(op.args[1]) &&
                    RequireArgIsParam(op.args[2])
                out_ty = RegTy.Bool
            }
            .GuardInBounds {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Int32) &&
                    RequireArgType(op.args[1], &reg_tys, RegTy.Int32)
                out_ty = RegTy.Int32
            }
            .GuardValid {
                ok = RequireArgIsParam(op.args[0]) && op.dst == NoStubReg
            }
            .GuardSame {
                a0 := ArgType(op.args[0], &reg_tys)
                if RequireArgIsParam(op.args[1]) {
                    ok = a0 == RegTy.Shape || a0 == RegTy.Word || a0 == RegTy.Int32 || a0 == RegTy.Bool
                } else {
                    a1 := ArgType(op.args[1], &reg_tys)
                    ok = a0 != RegTy.Uninit && a0 != RegTy.Param && a0 == a1
                }
                ok = ok && op.dst == NoStubReg
            }
            .LoadShape {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Obj)
                out_ty = RegTy.Shape
            }
            .LoadProtoOf {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Shape) || RequireArgIsParam(op.args[0])
                out_ty = RegTy.Obj
            }
            .LoadProtoHops {
                a0_ok := RequireArgType(op.args[0], &reg_tys, RegTy.Shape) || RequireArgIsParam(op.args[0])
                a1 := ArgType(op.args[1], &reg_tys)
                ok = a0_ok && (a1 == RegTy.Param || a1 == RegTy.Word)
                out_ty = RegTy.Obj
            }
            .LoadSlot | .LoadOverflow | .LoadMember {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Obj) && RequireArgIsParam(op.args[1])
                out_ty = RegTy.Value
            }
            .LoadElems {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Obj)
                out_ty = RegTy.Elems
            }
            .LoadLength {
                t0 := ArgType(op.args[0], &reg_tys)
                ok = t0 == RegTy.Elems || t0 == RegTy.Str
                out_ty = RegTy.Int32
            }
            .StrLen16 {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Str)
                out_ty = RegTy.Int32
            }
            .LoadElem {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Elems) &&
                    RequireArgType(op.args[1], &reg_tys, RegTy.Int32)
                out_ty = RegTy.Value
            }
            .LoadCodeIndex {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Obj)
                out_ty = RegTy.Word
            }
            .Intrinsic {
                ok = RequireArgIsParam(op.args[0])
                out_ty = RegTy.Obj
            }
            .BoxInt32 | .BoxUint32 {
                t0 := ArgType(op.args[0], &reg_tys)
                ok = t0 == RegTy.Int32 || t0 == RegTy.Word
                out_ty = RegTy.Value
            }
            .Undefined | .Null | .TrueVal | .FalseVal {
                out_ty = RegTy.Value
            }
            .MovVal {
                t0 := ArgType(op.args[0], &reg_tys)
                if t0 != RegTy.Uninit && t0 != RegTy.Param {
                    out_ty = t0
                } else {
                    ok = false
                }
            }
            .StoreSlot | .StoreOverflow | .StoreMember {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Obj) &&
                    RequireArgIsParam(op.args[1]) &&
                    RequireArgType(op.args[2], &reg_tys, RegTy.Value)
                out_ty = RegTy.Value
            }
            .StoreElem {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Elems) &&
                    RequireArgType(op.args[1], &reg_tys, RegTy.Int32) &&
                    RequireArgType(op.args[2], &reg_tys, RegTy.Value)
                out_ty = RegTy.Value
            }
            .SetShape {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Obj) && RequireArgIsParam(op.args[1])
                out_ty = RegTy.Obj
            }
            .ReturnVal {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Value) && op.dst == NoStubReg
                saw_term = true
            }
            .CallJs {
                ok = RequireArgType(op.args[0], &reg_tys, RegTy.Value) && op.dst == NoStubReg
                for k in 1..int(op.argc) {
                    tk := ArgType(op.args[k], &reg_tys)
                    if tk != RegTy.Value && tk != RegTy.Obj {
                        ok = false
                    }
                }
                saw_term = true
            }
            _ { ok = false }
        }
        if !ok {
            fail IccError(kind: IccErrorKind.InvalidStub)
        }
        if op.dst != NoStubReg {
            reg_tys[int(op.dst)] = out_ty
        }
    }
    if !saw_term {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
}

// Computes structural FNV-1a hash over `(abi, kind, wire)` for template interning.
HashTemplateKey(abi: IcAbi, kind: u8, wire: []u8): u64 {
    var h := FnvOffset64
    h = (h ^ u64(u8(abi))) *% FnvPrime64
    h = (h ^ u64(kind)) *% FnvPrime64
    for b in wire {
        h = (h ^ u64(b)) *% FnvPrime64
    }
    return h
}

BytesEqual(a: []u8, b: []u8): bool {
    if a.Len() != b.Len() {
        return false
    }
    for i in 0..a.Len() {
        if a[i] != b[i] {
            return false
        }
    }
    return true
}

CopyBytes(a: &Arena, src: []u8): OutOfMemory!List[u8] from a {
    var out := List[u8].New(a)
    for b in src {
        try out.Push(b)
    }
    return out
}

WriteLe32(dst: mut []u8, val: i32) {
    if dst.Len() < 4 {
        return
    }
    u := Trunc[u32](val)
    dst[0] = Trunc[u8](u)
    dst[1] = Trunc[u8](u >> 8)
    dst[2] = Trunc[u8](u >> 16)
    dst[3] = Trunc[u8](u >> 24)
}
