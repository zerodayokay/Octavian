// The op table (engine docs 5.2, 6.2, J30): one flat row per opcode, indexed by the opcode's tag, which every
// pass, both verifier modules, the interpreter and the text form read. The op set is closed: an op is added only by
// the coordinator, with its row here and its definition on its `Op` variant.

/// Which Helios mode builds an op (12 5.1, 6.1).
export enum Mode: u8 {
    /// Helios O1's form: the shared front end (5.3 to 5.7) builds it in both modes, and Helios O2's skeleton split
    /// (6.1 step 2) turns it into a pure part and a `Guard`, so none is left in O2 after that step.
    O1
    /// Helios O2 only (refinements, rematerialization recipes, vectors).
    O2
    /// Both modes.
    Both
}

/// What a node's immediate holds for an op.
export enum ImmUse: u8 {
    /// Nothing; the immediate is 0.
    None
    /// A value: a constant's bits, an offset, a kind, an id (the variant's line says which).
    Value
    /// A run of the graph's extra words: `(at << 32) | len` (`Graph.AddExtra`).
    Extra
}

/// One op's metadata (12 5.2's node fields; 7.1's representation and effect rows; J30's purity).
export struct OpInfo {
    /// The opcode this row describes; `OpTable[int(u16(op))].op == op`.
    export op: Op
    /// The opcode's name in the text form.
    export name: str
    /// The number of fixed leading operands.
    export fixed: u8
    /// The fixed operands' representations; slots past `fixed` are `RepSpec.None`.
    export ins: [4]RepSpec
    /// The representation of each operand past `fixed`; `RepSpec.None` for an op with exactly `fixed` operands.
    export rest: RepSpec
    /// The result's representation; `Any` is chosen per node, `None` defines no value.
    export out: RepSpec
    /// The effect class every node of the op has.
    export effect: Effect
    /// J30: the op never reads memory, never traps and never exits, so a pure node may be detached from its block
    /// and placed anywhere that dominates its uses (6.2, 6.5). Phis, terminators, parameters (the entry's values),
    /// refinements (their branch edge's facts) and frame-state-only recipes are pinned even when effect-free.
    export pure: bool
    /// Operands 0 and 1 may be swapped (6.3's hash-consing, 6.4's rules).
    export commutative: bool
    /// The modes that build the op.
    export mode: Mode
    /// What the immediate holds.
    export imm: ImmUse
    /// The op ends a block (`Jump`, `Branch`, `Switch`, `Return`, `ReturnSentinel`, `Exit`).
    export terminator: bool
}

/// True when the op takes operands past its fixed ones.
export OpInfo.Variadic(&self): bool {
    return self.rest != RepSpec.None
}

/// True when a node of the op can leave the code and so carries a frame state: a check, an exit, or a call (whose
/// frame state is its lazy exit's, CT4.7).
export OpInfo.CanExit(&self): bool {
    return self.effect == Effect.Check || self.effect == Effect.Call
}

/// True when a node of the op is a safepoint (CT3.1): an allocation, or any call (whose flags say whether it may
/// collect; `IsSafepoint` of a node reads them).
export OpInfo.MaySafepoint(&self): bool {
    return self.effect == Effect.Alloc || self.effect == Effect.Call
}

/// The row of `op`, copied out of the constant table. O(1).
export Info(op: Op): OpInfo {
    return OpTable[int(u16(op))]
}

/// The opcode whose name is `s`, or none. O(OpCount): for the text form and tests, never a pass.
export OpFromName(s: str): ?Op {
    for i in 0..OpCount {
        if OpTable[i].name == s {
            return some(OpTable[i].op)
        }
    }
    return none
}

const OpST: RepSpec = RepSpec.Tagged
const OpSI: RepSpec = RepSpec.Int32
const OpSU: RepSpec = RepSpec.Uint32
const OpSF: RepSpec = RepSpec.Float64
const OpSB: RepSpec = RepSpec.Bit
const OpSX: RepSpec = RepSpec.Index32
const OpSW: RepSpec = RepSpec.Word64
const OpSA: RepSpec = RepSpec.Addr
const OpSV: RepSpec = RepSpec.Vec
const OpSO: RepSpec = RepSpec.Out
const OpSY: RepSpec = RepSpec.Any
const OpSN: RepSpec = RepSpec.None
const OpPure: Effect = Effect.Pure
const OpRead: Effect = Effect.Read
const OpWrite: Effect = Effect.Write
const OpAlloc: Effect = Effect.Alloc
const OpCall: Effect = Effect.Call
const OpCheck: Effect = Effect.Check
const OpNoImm: ImmUse = ImmUse.None
const OpImm: ImmUse = ImmUse.Value
const OpExtra: ImmUse = ImmUse.Extra
const OpKPure: u8 = 1
const OpKComm: u8 = 2
const OpKO1: u8 = 4
const OpKO2: u8 = 8
const OpKBoth: u8 = 16
const OpKTerm: u8 = 32

// One row from its compact form; evaluated at compile time for `OpTable`.
OpRow(op: Op, name: str, ins: [4]RepSpec, fixed: u8, rest: RepSpec, out: RepSpec, effect: Effect, bits: u8, imm: ImmUse): OpInfo {
    mode := if (bits & OpKO1) != 0 { Mode.O1 } else if (bits & OpKO2) != 0 { Mode.O2 } else { Mode.Both }
    return OpInfo(
        op: op,
        name: name,
        fixed: fixed,
        ins: ins,
        rest: rest,
        out: out,
        effect: effect,
        pure: (bits & OpKPure) != 0,
        commutative: (bits & OpKComm) != 0,
        mode: mode,
        imm: imm,
        terminator: (bits & OpKTerm) != 0,
    )
}

/// The op table, indexed by `Op`'s tag.
export const OpTable: [OpCount]OpInfo = [
    OpRow(Op.ConstInt32, "ConstInt32", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpImm),
    OpRow(Op.ConstUint32, "ConstUint32", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpSU, OpPure, OpKPure | OpKBoth, OpImm),
    OpRow(Op.ConstFloat64, "ConstFloat64", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpImm),
    OpRow(Op.ConstBit, "ConstBit", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpImm),
    OpRow(Op.ConstWord64, "ConstWord64", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpSW, OpPure, OpKPure | OpKBoth, OpImm),
    OpRow(Op.ConstTagged, "ConstTagged", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpST, OpPure, OpKPure | OpKBoth, OpImm),
    OpRow(Op.ConstIndex32, "ConstIndex32", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpSX, OpPure, OpKPure | OpKBoth, OpImm),
    // A parameter is the entry's value of a frame cell or an argument register (12 5.14 step 2, 5.6): it exists only
    // at the entry, so it is not pure (J30) and stays in the entry block.
    OpRow(Op.Param, "Param", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpSY, OpPure, OpKBoth, OpImm),
    OpRow(Op.OsrValue, "OsrValue", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpST, OpRead, OpKBoth, OpImm),
    OpRow(Op.Phi, "Phi", [OpSN, OpSN, OpSN, OpSN], 0, OpSO, OpSY, OpPure, OpKBoth, OpNoImm),
    OpRow(Op.Copy, "Copy", [OpSO, OpSN, OpSN, OpSN], 1, OpSN, OpSY, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32Add, "Int32Add", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Int32Sub, "Int32Sub", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32Mul, "Int32Mul", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Int32Div, "Int32Div", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32Mod, "Int32Mod", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32Neg, "Int32Neg", [OpSI, OpSN, OpSN, OpSN], 1, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32And, "Int32And", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Int32Or, "Int32Or", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Int32Xor, "Int32Xor", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Int32Not, "Int32Not", [OpSI, OpSN, OpSN, OpSN], 1, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32Shl, "Int32Shl", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32Sar, "Int32Sar", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32Shr, "Int32Shr", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSU, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32Min, "Int32Min", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Int32Max, "Int32Max", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Int32Clz, "Int32Clz", [OpSI, OpSN, OpSN, OpSN], 1, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32AddFits, "Int32AddFits", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Int32SubFits, "Int32SubFits", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32MulFits, "Int32MulFits", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Int32NegFits, "Int32NegFits", [OpSI, OpSN, OpSN, OpSN], 1, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32MulNotMinusZero, "Int32MulNotMinusZero", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Int32DivFits, "Int32DivFits", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32DivNotMinusZero, "Int32DivNotMinusZero", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32ModFits, "Int32ModFits", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32ModNotMinusZero, "Int32ModNotMinusZero", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32Eq, "Int32Eq", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Int32Ne, "Int32Ne", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Int32Lt, "Int32Lt", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32Le, "Int32Le", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32AddChecked, "Int32AddChecked", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpCheck, OpKComm | OpKO1, OpNoImm),
    OpRow(Op.Int32SubChecked, "Int32SubChecked", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpCheck, OpKO1, OpNoImm),
    OpRow(Op.Int32MulChecked, "Int32MulChecked", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpCheck, OpKComm | OpKO1, OpNoImm),
    OpRow(Op.Int32NegChecked, "Int32NegChecked", [OpSI, OpSN, OpSN, OpSN], 1, OpSN, OpSI, OpCheck, OpKO1, OpNoImm),
    OpRow(Op.Int32DivChecked, "Int32DivChecked", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpCheck, OpKO1, OpNoImm),
    OpRow(Op.Int32ModChecked, "Int32ModChecked", [OpSI, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpCheck, OpKO1, OpNoImm),
    OpRow(Op.Uint32Eq, "Uint32Eq", [OpSU, OpSU, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Uint32Lt, "Uint32Lt", [OpSU, OpSU, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Uint32Le, "Uint32Le", [OpSU, OpSU, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Uint32FitsInt32, "Uint32FitsInt32", [OpSU, OpSN, OpSN, OpSN], 1, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Add, "Float64Add", [OpSF, OpSF, OpSN, OpSN], 2, OpSN, OpSF, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Float64Sub, "Float64Sub", [OpSF, OpSF, OpSN, OpSN], 2, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Mul, "Float64Mul", [OpSF, OpSF, OpSN, OpSN], 2, OpSN, OpSF, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Float64Div, "Float64Div", [OpSF, OpSF, OpSN, OpSN], 2, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Mod, "Float64Mod", [OpSF, OpSF, OpSN, OpSN], 2, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Pow, "Float64Pow", [OpSF, OpSF, OpSN, OpSN], 2, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Min, "Float64Min", [OpSF, OpSF, OpSN, OpSN], 2, OpSN, OpSF, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Float64Max, "Float64Max", [OpSF, OpSF, OpSN, OpSN], 2, OpSN, OpSF, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Float64Neg, "Float64Neg", [OpSF, OpSN, OpSN, OpSN], 1, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Abs, "Float64Abs", [OpSF, OpSN, OpSN, OpSN], 1, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Sqrt, "Float64Sqrt", [OpSF, OpSN, OpSN, OpSN], 1, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Floor, "Float64Floor", [OpSF, OpSN, OpSN, OpSN], 1, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Ceil, "Float64Ceil", [OpSF, OpSN, OpSN, OpSN], 1, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Trunc, "Float64Trunc", [OpSF, OpSN, OpSN, OpSN], 1, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Round, "Float64Round", [OpSF, OpSN, OpSN, OpSN], 1, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Fround, "Float64Fround", [OpSF, OpSN, OpSN, OpSN], 1, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Eq, "Float64Eq", [OpSF, OpSF, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Float64Ne, "Float64Ne", [OpSF, OpSF, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Float64Lt, "Float64Lt", [OpSF, OpSF, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64Le, "Float64Le", [OpSF, OpSF, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64IsInt32, "Float64IsInt32", [OpSF, OpSN, OpSN, OpSN], 1, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Float64IsNaN, "Float64IsNaN", [OpSF, OpSN, OpSN, OpSN], 1, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Word64Add, "Word64Add", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSW, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Word64Sub, "Word64Sub", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSW, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Word64Mul, "Word64Mul", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSW, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Word64And, "Word64And", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSW, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Word64Or, "Word64Or", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSW, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Word64Xor, "Word64Xor", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSW, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Word64Shl, "Word64Shl", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSW, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Word64Shr, "Word64Shr", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSW, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Word64Eq, "Word64Eq", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Word64Lt, "Word64Lt", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Word64Le, "Word64Le", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.BitNot, "BitNot", [OpSB, OpSN, OpSN, OpSN], 1, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.BitAnd, "BitAnd", [OpSB, OpSB, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.BitOr, "BitOr", [OpSB, OpSB, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.BitXor, "BitXor", [OpSB, OpSB, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.Select, "Select", [OpSB, OpSO, OpSO, OpSN], 3, OpSN, OpSY, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32ToFloat64, "Int32ToFloat64", [OpSI, OpSN, OpSN, OpSN], 1, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Uint32ToFloat64, "Uint32ToFloat64", [OpSU, OpSN, OpSN, OpSN], 1, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32ToUint32, "Int32ToUint32", [OpSI, OpSN, OpSN, OpSN], 1, OpSN, OpSU, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Uint32ToInt32, "Uint32ToInt32", [OpSU, OpSN, OpSN, OpSN], 1, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.TruncateFloat64ToInt32, "TruncateFloat64ToInt32", [OpSF, OpSN, OpSN, OpSN], 1, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Int32ToWord64, "Int32ToWord64", [OpSI, OpSN, OpSN, OpSN], 1, OpSN, OpSW, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Uint32ToWord64, "Uint32ToWord64", [OpSU, OpSN, OpSN, OpSN], 1, OpSN, OpSW, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Word64ToInt32, "Word64ToInt32", [OpSW, OpSN, OpSN, OpSN], 1, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Index32ToWord64, "Index32ToWord64", [OpSX, OpSN, OpSN, OpSN], 1, OpSN, OpSW, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.BitToInt32, "BitToInt32", [OpSB, OpSN, OpSN, OpSN], 1, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.BoxInt32, "BoxInt32", [OpSI, OpSN, OpSN, OpSN], 1, OpSN, OpST, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.BoxUint32, "BoxUint32", [OpSU, OpSN, OpSN, OpSN], 1, OpSN, OpST, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.BoxFloat64, "BoxFloat64", [OpSF, OpSN, OpSN, OpSN], 1, OpSN, OpST, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.BoxBit, "BoxBit", [OpSB, OpSN, OpSN, OpSN], 1, OpSN, OpST, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.BoxIndex, "BoxIndex", [OpSX, OpSN, OpSN, OpSN], 1, OpSN, OpST, OpPure, OpKPure | OpKBoth, OpImm),
    OpRow(Op.UnboxInt32, "UnboxInt32", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSI, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.UnboxFloat64, "UnboxFloat64", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSF, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.UnboxBit, "UnboxBit", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.UnboxIndex, "UnboxIndex", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSX, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.TagTest, "TagTest", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSB, OpPure, OpKPure | OpKBoth, OpImm),
    OpRow(Op.TaggedEq, "TaggedEq", [OpST, OpST, OpSN, OpSN], 2, OpSN, OpSB, OpPure, OpKPure | OpKComm | OpKBoth, OpNoImm),
    OpRow(Op.ToBoolean, "ToBoolean", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSB, OpRead, OpKBoth, OpNoImm),
    OpRow(Op.TypeOf, "TypeOf", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpST, OpRead, OpKBoth, OpNoImm),
    OpRow(Op.DecodeIndex, "DecodeIndex", [OpSX, OpSN, OpSN, OpSN], 1, OpSN, OpSA, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.DataAddr, "DataAddr", [OpSW, OpSN, OpSN, OpSN], 1, OpSN, OpSA, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.AddrAdd, "AddrAdd", [OpSA, OpSW, OpSN, OpSN], 2, OpSN, OpSA, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.CageMask, "CageMask", [OpSW, OpSN, OpSN, OpSN], 1, OpSN, OpSW, OpPure, OpKPure | OpKBoth, OpImm),
    OpRow(Op.IndexClamp, "IndexClamp", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSW, OpPure, OpKPure | OpKBoth, OpNoImm),
    OpRow(Op.Refine, "Refine", [OpSO, OpSY, OpSN, OpSN], 2, OpSN, OpSY, OpPure, OpKO2, OpImm),
    OpRow(Op.RematObject, "RematObject", [OpSN, OpSN, OpSN, OpSN], 0, OpSY, OpST, OpPure, OpKO2, OpImm),
    OpRow(Op.RematArguments, "RematArguments", [OpSN, OpSN, OpSN, OpSN], 0, OpSY, OpST, OpPure, OpKO2, OpNoImm),
    OpRow(Op.LoadField, "LoadField", [OpSX, OpSN, OpSN, OpSN], 1, OpSN, OpSY, OpRead, OpKBoth, OpImm),
    OpRow(Op.StoreField, "StoreField", [OpSX, OpSY, OpSN, OpSN], 2, OpSN, OpSN, OpWrite, OpKBoth, OpImm),
    OpRow(Op.LoadElement, "LoadElement", [OpSX, OpSI, OpSN, OpSN], 2, OpSN, OpSY, OpRead, OpKBoth, OpImm),
    OpRow(Op.StoreElement, "StoreElement", [OpSX, OpSI, OpSY, OpSN], 3, OpSN, OpSN, OpWrite, OpKBoth, OpImm),
    OpRow(Op.LoadTypedArray, "LoadTypedArray", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSY, OpRead, OpKBoth, OpImm),
    OpRow(Op.StoreTypedArray, "StoreTypedArray", [OpSW, OpSW, OpSY, OpSN], 3, OpSN, OpSN, OpWrite, OpKBoth, OpImm),
    OpRow(Op.LoadRaw, "LoadRaw", [OpSA, OpSN, OpSN, OpSN], 1, OpSN, OpSY, OpRead, OpKBoth, OpImm),
    OpRow(Op.StoreRaw, "StoreRaw", [OpSA, OpSY, OpSN, OpSN], 2, OpSN, OpSN, OpWrite, OpKBoth, OpImm),
    OpRow(Op.LoadGlobal, "LoadGlobal", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpST, OpRead, OpKBoth, OpImm),
    OpRow(Op.StoreGlobal, "StoreGlobal", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpWrite, OpKBoth, OpImm),
    OpRow(Op.LoadIntrinsic, "LoadIntrinsic", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpST, OpRead, OpKBoth, OpImm),
    OpRow(Op.LoadShapePrototype, "LoadShapePrototype", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpST, OpRead, OpKBoth, OpImm),
    OpRow(Op.StringLength, "StringLength", [OpSX, OpSN, OpSN, OpSN], 1, OpSN, OpSI, OpRead, OpKBoth, OpNoImm),
    OpRow(Op.StringCodeUnit, "StringCodeUnit", [OpSX, OpSI, OpSN, OpSN], 2, OpSN, OpSI, OpRead, OpKBoth, OpNoImm),
    OpRow(Op.Atomic, "Atomic", [OpSW, OpSW, OpSN, OpSN], 2, OpSY, OpSY, OpWrite, OpKBoth, OpImm),
    OpRow(Op.AllocObject, "AllocObject", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpSX, OpAlloc, OpKBoth, OpImm),
    OpRow(Op.AllocArray, "AllocArray", [OpSI, OpSN, OpSN, OpSN], 1, OpSN, OpSX, OpAlloc, OpKBoth, OpImm),
    OpRow(Op.AllocCell, "AllocCell", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSX, OpAlloc, OpKBoth, OpNoImm),
    OpRow(Op.AllocArguments, "AllocArguments", [OpSN, OpSN, OpSN, OpSN], 0, OpST, OpSX, OpAlloc, OpKBoth, OpNoImm),
    OpRow(Op.CallJs, "CallJs", [OpST, OpST, OpSN, OpSN], 2, OpST, OpST, OpCall, OpKBoth, OpNoImm),
    OpRow(Op.ConstructJs, "ConstructJs", [OpST, OpST, OpSN, OpSN], 2, OpST, OpST, OpCall, OpKBoth, OpNoImm),
    OpRow(Op.CallFast, "CallFast", [OpST, OpST, OpSN, OpSN], 2, OpST, OpST, OpCall, OpKBoth, OpImm),
    OpRow(Op.CallRuntime, "CallRuntime", [OpSN, OpSN, OpSN, OpSN], 0, OpSY, OpSY, OpCall, OpKBoth, OpImm),
    OpRow(Op.CallStub, "CallStub", [OpSN, OpSN, OpSN, OpSN], 0, OpSY, OpSY, OpCall, OpKBoth, OpImm),
    OpRow(Op.CallGeneric, "CallGeneric", [OpSN, OpSN, OpSN, OpSN], 0, OpSY, OpST, OpCall, OpKBoth, OpImm),
    OpRow(Op.Poll, "Poll", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpSN, OpCall, OpKBoth, OpNoImm),
    OpRow(Op.Guard, "Guard", [OpSB, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpCheck, OpKBoth, OpNoImm),
    OpRow(Op.CheckTag, "CheckTag", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpCheck, OpKBoth, OpImm),
    OpRow(Op.CheckShape, "CheckShape", [OpSX, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpCheck, OpKBoth, OpExtra),
    OpRow(Op.CheckElementsKind, "CheckElementsKind", [OpSX, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpCheck, OpKBoth, OpImm),
    OpRow(Op.CheckBounds, "CheckBounds", [OpSI, OpSU, OpSN, OpSN], 2, OpSN, OpSN, OpCheck, OpKBoth, OpNoImm),
    OpRow(Op.CheckNotHole, "CheckNotHole", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpCheck, OpKBoth, OpNoImm),
    OpRow(Op.CheckFunction, "CheckFunction", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpCheck, OpKBoth, OpImm),
    OpRow(Op.CheckSameRealm, "CheckSameRealm", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpCheck, OpKBoth, OpNoImm),
    OpRow(Op.CheckNotDetached, "CheckNotDetached", [OpSX, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpCheck, OpKBoth, OpNoImm),
    OpRow(Op.CheckBrandRange, "CheckBrandRange", [OpSX, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpCheck, OpKBoth, OpImm),
    OpRow(Op.LoadPropPoly, "LoadPropPoly", [OpSX, OpSN, OpSN, OpSN], 1, OpSN, OpST, OpCheck, OpKBoth, OpExtra),
    OpRow(Op.LoadPropMega, "LoadPropMega", [OpSX, OpSN, OpSN, OpSN], 1, OpSN, OpST, OpCheck, OpKBoth, OpImm),
    OpRow(Op.Jump, "Jump", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpSN, OpPure, OpKBoth | OpKTerm, OpNoImm),
    OpRow(Op.Branch, "Branch", [OpSB, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpPure, OpKBoth | OpKTerm, OpNoImm),
    OpRow(Op.Switch, "Switch", [OpSI, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpPure, OpKBoth | OpKTerm, OpExtra),
    OpRow(Op.Return, "Return", [OpST, OpSN, OpSN, OpSN], 1, OpSN, OpSN, OpPure, OpKBoth | OpKTerm, OpNoImm),
    OpRow(Op.ReturnSentinel, "ReturnSentinel", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpSN, OpPure, OpKBoth | OpKTerm, OpImm),
    OpRow(Op.Exit, "Exit", [OpSN, OpSN, OpSN, OpSN], 0, OpSN, OpSN, OpCheck, OpKBoth | OpKTerm, OpNoImm),
    // PROVISIONAL (coordinator ruling 2, HE0): the vector rows' operand specs and `Rep.Vec` stand until the
    // vectorizer's batch (L7-12) amends them by a decision.
    OpRow(Op.VecLoad, "VecLoad", [OpSW, OpSW, OpSN, OpSN], 2, OpSN, OpSV, OpRead, OpKO2, OpImm),
    OpRow(Op.VecStore, "VecStore", [OpSW, OpSW, OpSV, OpSN], 3, OpSN, OpSN, OpWrite, OpKO2, OpImm),
    OpRow(Op.VecSplat, "VecSplat", [OpSY, OpSN, OpSN, OpSN], 1, OpSN, OpSV, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecAdd, "VecAdd", [OpSV, OpSV, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKComm | OpKO2, OpImm),
    OpRow(Op.VecSub, "VecSub", [OpSV, OpSV, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecMul, "VecMul", [OpSV, OpSV, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKComm | OpKO2, OpImm),
    OpRow(Op.VecDiv, "VecDiv", [OpSV, OpSV, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecSqrt, "VecSqrt", [OpSV, OpSN, OpSN, OpSN], 1, OpSN, OpSV, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecAnd, "VecAnd", [OpSV, OpSV, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKComm | OpKO2, OpImm),
    OpRow(Op.VecOr, "VecOr", [OpSV, OpSV, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKComm | OpKO2, OpImm),
    OpRow(Op.VecXor, "VecXor", [OpSV, OpSV, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKComm | OpKO2, OpImm),
    OpRow(Op.VecShl, "VecShl", [OpSV, OpSI, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecSar, "VecSar", [OpSV, OpSI, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecShr, "VecShr", [OpSV, OpSI, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecMin, "VecMin", [OpSV, OpSV, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKComm | OpKO2, OpImm),
    OpRow(Op.VecMax, "VecMax", [OpSV, OpSV, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKComm | OpKO2, OpImm),
    OpRow(Op.VecCmpEq, "VecCmpEq", [OpSV, OpSV, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKComm | OpKO2, OpImm),
    OpRow(Op.VecCmpLt, "VecCmpLt", [OpSV, OpSV, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecSelect, "VecSelect", [OpSV, OpSV, OpSV, OpSN], 3, OpSN, OpSV, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecReduceAdd, "VecReduceAdd", [OpSV, OpSN, OpSN, OpSN], 1, OpSN, OpSY, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecReduceAnd, "VecReduceAnd", [OpSV, OpSN, OpSN, OpSN], 1, OpSN, OpSY, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecReduceOr, "VecReduceOr", [OpSV, OpSN, OpSN, OpSN], 1, OpSN, OpSY, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecReduceXor, "VecReduceXor", [OpSV, OpSN, OpSN, OpSN], 1, OpSN, OpSY, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecReduceMin, "VecReduceMin", [OpSV, OpSN, OpSN, OpSN], 1, OpSN, OpSY, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecReduceMax, "VecReduceMax", [OpSV, OpSN, OpSN, OpSN], 1, OpSN, OpSY, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecPackSat, "VecPackSat", [OpSV, OpSV, OpSN, OpSN], 2, OpSN, OpSV, OpPure, OpKPure | OpKO2, OpImm),
    OpRow(Op.VecConvert, "VecConvert", [OpSV, OpSN, OpSN, OpSN], 1, OpSN, OpSV, OpPure, OpKPure | OpKO2, OpImm),
]
