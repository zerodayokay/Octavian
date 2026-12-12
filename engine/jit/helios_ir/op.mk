// The opcodes of Helios IR (engine docs 5.2 to 5.9, 6.2 to 6.10). Each variant's line is its definition: the
// IR interpreter (oct_jit.helios, L7-31) and the e-graph's rules (6.4) take their meaning from it. Operands are
// listed in order; "imm" is the node's immediate, "extra" a run of the graph's extra words. Pure ops are total:
// division, modulus and failing conversions are a pure part plus a skeleton check (J30). The metadata of every op
// is the one table of op_table.mk.

/// A Helios IR opcode. The tags are contiguous from 0 and index `OpTable`.
export enum Op: u16 {
    /// imm's low 32 bits as an int32.
    ConstInt32
    /// imm's low 32 bits as a uint32.
    ConstUint32
    /// imm as the bits of a double.
    ConstFloat64
    /// imm, 0 or 1.
    ConstBit
    /// imm as a raw word.
    ConstWord64
    /// imm as a value word of one of J5's constant kinds.
    ConstTagged
    /// imm's low 32 bits as a cage index of a public cell, listed in `const_refs` (J5).
    ConstIndex32
    /// The entry value of slot imm: 0 the closure, 1 `new_target`, 2 `argc` (a Word64), 3 `this`, 4 + i argument i
    /// (12 5.14 step 2's default entry; `ParamClosure` and the constants beside it). It stands in the entry block,
    /// whose cells and registers hold the values (not pure, J30).
    Param
    /// The Lumen frame cell imm, loaded by an OSR entry (12 5.10).
    OsrValue
    /// A block parameter: one input per predecessor edge, in the block's predecessor order.
    Phi
    /// Its operand, unchanged.
    Copy
    /// a + b modulo 2^32.
    Int32Add
    /// a - b modulo 2^32.
    Int32Sub
    /// a * b modulo 2^32.
    Int32Mul
    /// a / b truncated toward zero; 0 when b is 0; a when a is -2^31 and b is -1.
    Int32Div
    /// a - b * Int32Div(a, b), the remainder with a's sign; 0 when b is 0 or when a is -2^31 and b is -1.
    Int32Mod
    /// 0 - a modulo 2^32.
    Int32Neg
    /// a and b, bitwise.
    Int32And
    /// a or b, bitwise.
    Int32Or
    /// a xor b, bitwise.
    Int32Xor
    /// The bitwise complement of a.
    Int32Not
    /// a shifted left by b & 31, modulo 2^32.
    Int32Shl
    /// a shifted right arithmetically by b & 31.
    Int32Sar
    /// a's bits as a uint32 shifted right logically by b & 31 (JavaScript's `>>>`), a uint32.
    Int32Shr
    /// The smaller of a and b, signed.
    Int32Min
    /// The larger of a and b, signed.
    Int32Max
    /// The number of leading zero bits of a (32 for 0; `Math.clz32`).
    Int32Clz
    /// 1 when a + b fits an int32.
    Int32AddFits
    /// 1 when a - b fits an int32.
    Int32SubFits
    /// 1 when a * b fits an int32.
    Int32MulFits
    /// 1 when -a fits an int32 (a is not -2^31).
    Int32NegFits
    /// 1 unless JavaScript's a * b is -0 (the product is 0 and an operand is negative).
    Int32MulNotMinusZero
    /// 1 when JavaScript's a / b is an int32: b is not 0, the remainder is 0, and not -2^31 / -1.
    Int32DivFits
    /// 1 unless JavaScript's a / b is -0 (a is 0 and b is negative).
    Int32DivNotMinusZero
    /// 1 when JavaScript's a % b is a number: b is not 0.
    Int32ModFits
    /// 1 unless JavaScript's a % b is -0 (a is negative and the remainder is 0).
    Int32ModNotMinusZero
    /// 1 when a == b.
    Int32Eq
    /// 1 when a != b.
    Int32Ne
    /// 1 when a < b, signed.
    Int32Lt
    /// 1 when a <= b, signed.
    Int32Le
    /// a + b; exits with the node's kind (NoOverflow) when it does not fit an int32.
    Int32AddChecked
    /// a - b; exits when it does not fit an int32.
    Int32SubChecked
    /// a * b; exits when it does not fit an int32 (the -0 test is a separate `Guard` on `Int32MulNotMinusZero`).
    Int32MulChecked
    /// -a; exits when a is -2^31.
    Int32NegChecked
    /// a / b; exits unless `Int32DivFits(a, b)`.
    Int32DivChecked
    /// a % b; exits unless `Int32ModFits(a, b)`.
    Int32ModChecked
    /// 1 when a == b, unsigned.
    Uint32Eq
    /// 1 when a < b, unsigned.
    Uint32Lt
    /// 1 when a <= b, unsigned.
    Uint32Le
    /// 1 when a < 2^31, so it is also an int32.
    Uint32FitsInt32
    /// a + b, IEEE round to nearest even.
    Float64Add
    /// a - b.
    Float64Sub
    /// a * b.
    Float64Mul
    /// a / b.
    Float64Div
    /// ECMA-262 Number::remainder(a, b) (6.1.6.1.6), JavaScript's `%` on numbers.
    Float64Mod
    /// ECMA-262 Number::exponentiate(a, b) (6.1.6.1.3), JavaScript's `**`.
    Float64Pow
    /// `Math.min(a, b)`: NaN when either is NaN, -0 below +0.
    Float64Min
    /// `Math.max(a, b)`: NaN when either is NaN, +0 above -0.
    Float64Max
    /// -a (the sign bit flipped).
    Float64Neg
    /// |a| (the sign bit cleared).
    Float64Abs
    /// The square root of a.
    Float64Sqrt
    /// `Math.floor(a)`.
    Float64Floor
    /// `Math.ceil(a)`.
    Float64Ceil
    /// `Math.trunc(a)`.
    Float64Trunc
    /// `Math.round(a)`: the nearest integer, halves toward +infinity, -0 kept for -0.5 <= a <= -0.
    Float64Round
    /// `Math.fround(a)`: a rounded to the nearest float, as a double.
    Float64Fround
    /// 1 when a == b (IEEE: NaN equals nothing, -0 equals +0).
    Float64Eq
    /// 1 when not a == b.
    Float64Ne
    /// 1 when a < b (0 when either is NaN).
    Float64Lt
    /// 1 when a <= b (0 when either is NaN).
    Float64Le
    /// 1 when a is an integer in [-2^31, 2^31) and not -0.
    Float64IsInt32
    /// 1 when a is NaN.
    Float64IsNaN
    /// a + b modulo 2^64.
    Word64Add
    /// a - b modulo 2^64.
    Word64Sub
    /// a * b modulo 2^64.
    Word64Mul
    /// a and b, bitwise.
    Word64And
    /// a or b, bitwise.
    Word64Or
    /// a xor b, bitwise.
    Word64Xor
    /// a shifted left by b & 63.
    Word64Shl
    /// a shifted right logically by b & 63.
    Word64Shr
    /// 1 when a == b.
    Word64Eq
    /// 1 when a < b, unsigned.
    Word64Lt
    /// 1 when a <= b, unsigned.
    Word64Le
    /// 1 - a.
    BitNot
    /// a and b.
    BitAnd
    /// a or b.
    BitOr
    /// a xor b.
    BitXor
    /// b when c is 1, else d (operands c, b, d in that order).
    Select
    /// a as a double, exactly.
    Int32ToFloat64
    /// a as a double, exactly.
    Uint32ToFloat64
    /// a's bits as a uint32.
    Int32ToUint32
    /// a's bits as an int32.
    Uint32ToInt32
    /// ECMA-262 ToInt32(a) (7.1.6): 0 for NaN and the infinities, else the integer part modulo 2^32.
    TruncateFloat64ToInt32
    /// a sign-extended to 64 bits.
    Int32ToWord64
    /// a zero-extended to 64 bits.
    Uint32ToWord64
    /// a's low 32 bits as an int32.
    Word64ToInt32
    /// a zero-extended to 64 bits.
    Index32ToWord64
    /// a (0 or 1) as an int32.
    BitToInt32
    /// The int32 value word of a (01 V4).
    BoxInt32
    /// The value word of the number a: an int32 word when a < 2^31, else a double.
    BoxUint32
    /// The double value word of a, with NaN canonicalized (J6).
    BoxFloat64
    /// `true` or `false`.
    BoxBit
    /// The reference word of cage index a with the tag of imm's `TagKind` (Object, String, Symbol or BigInt).
    BoxIndex
    /// The int32 payload of a (a's low 32 bits; meaningful behind an Int32 check).
    UnboxInt32
    /// The number a as a double (an int32 word converted); meaningful behind a Number check.
    UnboxFloat64
    /// 1 when a is `true`.
    UnboxBit
    /// The cage index of reference a (its low 32 bits).
    UnboxIndex
    /// 1 when a is of imm's `TagKind`.
    TagTest
    /// 1 when a and b are the same value word.
    TaggedEq
    /// ECMA-262 ToBoolean(a) (7.1.2); reads a string's length or a BigInt's digits.
    ToBoolean
    /// The string of ECMA-262 `typeof a` (13.5.3); reads an object's class.
    TypeOf
    /// The address of cage index a: cage_base + a * 8.
    DecodeIndex
    /// The address of data-cage offset a.
    DataAddr
    /// Address a plus byte offset b.
    AddrAdd
    /// a and imm: the Cage's mask on a data-cage offset (02 C4, J35).
    CageMask
    /// a when a < b, else 0: the clamp on an index of length b (02 C4, J35).
    IndexClamp
    /// a, known on this path to satisfy `a <imm's CmpCode> b` (6.8's refinement node).
    Refine
    /// A scalar-replaced object of shape imm with one operand per field, for frame states only (`Remat`, 6.7).
    RematObject
    /// An elided `arguments` object with one operand per argument, for frame states only (`Arguments` recipe).
    RematArguments
    /// The field at byte offset imm of object a.
    LoadField
    /// Stores b to the field at byte offset imm of object a; the flags say barrier or initializing store.
    StoreField
    /// Element b of elements store a, of elements kind imm.
    LoadElement
    /// Stores c to element b of elements store a, of elements kind imm.
    StoreElement
    /// Element b of the typed-array data at data-cage offset a, of typed elements kind imm (01 E4's 12 to 23).
    LoadTypedArray
    /// Stores c to element b of the typed-array data at a, of kind imm (NaN canonicalized, J6).
    StoreTypedArray
    /// The word at address a plus imm.
    LoadRaw
    /// Stores b at address a plus imm.
    StoreRaw
    /// The realm's global cell imm.
    LoadGlobal
    /// Stores a to the realm's global cell imm.
    StoreGlobal
    /// The realm's intrinsic imm (through `cx.realm`, CT12).
    LoadIntrinsic
    /// The live prototype word of the checked receiver shape imm (S3).
    LoadShapePrototype
    /// The length of string a, in code units.
    StringLength
    /// Code unit b of string a.
    StringCodeUnit
    /// The `Atomics` operation imm on element b of shared typed-array data a, with its value operands (12 5.15).
    Atomic
    /// A new object of shape imm.
    AllocObject
    /// A new array of length a and elements kind imm.
    AllocArray
    /// A new context cell holding a.
    AllocCell
    /// A new `arguments` object of its operands.
    AllocArguments
    /// JavaScript `[[Call]]` of a with `this` b and the rest as arguments, by the default form (CT2 route 1).
    CallJs
    /// JavaScript `[[Construct]]` of a with `new_target` b and the rest as arguments.
    ConstructJs
    /// A call of code object imm's native fast entry with closure a, `this` b and the rest as arguments (12 5.6).
    CallFast
    /// A call of runtime function imm with its operands.
    CallRuntime
    /// A call of IC stub record imm with its operands.
    CallStub
    /// The generic Mk function of Spectrum operation imm (`Otherwise`, 12 5.7).
    CallGeneric
    /// A back-edge interrupt poll of `cx.interrupt` (CT11.2), with the loop header's frame state.
    Poll
    /// Exits with the node's kind when a is 0 (6.1 step 2's split form of every check).
    Guard
    /// Exits unless a is of imm's `TagKind`.
    CheckTag
    /// Exits unless object a's shape id is one of the extra run (one to four ids).
    CheckShape
    /// Exits unless object a's elements kind is imm.
    CheckElementsKind
    /// Exits unless a < b, unsigned.
    CheckBounds
    /// Exits when a is the hole.
    CheckNotHole
    /// Exits unless closure a's function index is imm.
    CheckFunction
    /// Exits unless closure a's realm is `cx.realm`.
    CheckSameRealm
    /// Exits unless typed array a's buffer is attached and its length unchanged.
    CheckNotDetached
    /// Exits unless native wrapper a's brand id lies in [imm >> 32, imm & 0xFFFF_FFFF].
    CheckBrandRange
    /// Branchless polymorphic own-inline property load on cage object a; extra run holds [shape0, off0, ...] pairs; exits with Shape on miss.
    LoadPropPoly
    /// Single-block 2-way megamorphic property load on tagged receiver a for key atom imm; exits with IcMiss on miss.
    LoadPropMega
    /// Terminator: goes to the block's one successor.
    Jump
    /// Terminator: goes to successor 0 when a is 1, else successor 1.
    Branch
    /// Terminator: goes to successor i when a equals the extra run's word i, else to the last successor.
    Switch
    /// Terminator: returns a.
    Return
    /// Terminator: returns the EXC sentinel (imm 0) or the TERM sentinel (imm 1) (CT9.1, CT11.3).
    ReturnSentinel
    /// Terminator: exits with the node's kind and frame state (5.3's `Unreached`, 8.2's `TierUp`).
    Exit
    /// Lanes of typed-array data a from element b on. (The vector ops from here on are PROVISIONAL, ruling 2: the
    /// vectorizer's batch, L7-12, may amend their shapes by a decision.)
    VecLoad
    /// Stores lanes c to typed-array data a from element b on.
    VecStore
    /// a in every lane.
    VecSplat
    /// Lane-wise a + b (wrapping for integer lanes).
    VecAdd
    /// Lane-wise a - b.
    VecSub
    /// Lane-wise a * b.
    VecMul
    /// Lane-wise a / b (float lanes).
    VecDiv
    /// Lane-wise square root (float lanes).
    VecSqrt
    /// Lane-wise and.
    VecAnd
    /// Lane-wise or.
    VecOr
    /// Lane-wise xor.
    VecXor
    /// Lanes of a shifted left by b & 31.
    VecShl
    /// Lanes of a shifted right arithmetically by b & 31.
    VecSar
    /// Lanes of a shifted right logically by b & 31.
    VecShr
    /// Lane-wise signed minimum (integer lanes).
    VecMin
    /// Lane-wise signed maximum (integer lanes).
    VecMax
    /// Lane-wise all-ones where a == b.
    VecCmpEq
    /// Lane-wise all-ones where a < b.
    VecCmpLt
    /// Lane-wise b where mask a is set, else c.
    VecSelect
    /// The wrapping sum of a's lanes.
    VecReduceAdd
    /// The and of a's lanes.
    VecReduceAnd
    /// The or of a's lanes.
    VecReduceOr
    /// The xor of a's lanes.
    VecReduceXor
    /// The minimum of a's lanes.
    VecReduceMin
    /// The maximum of a's lanes.
    VecReduceMax
    /// a's and b's lanes packed to the next narrower lane with unsigned saturation (`Uint8ClampedArray`).
    VecPackSat
    /// a's lanes converted to the lane shape of imm's high byte (low byte: the node's own lanes).
    VecConvert
}

/// Number of `Op` variants (tags 0 to OpCount - 1 are contiguous).
export const OpCount: int = 190

/// `Param` slot of the closure.
export const ParamClosure: u64 = 0
/// `Param` slot of `new_target`.
export const ParamNewTarget: u64 = 1
/// `Param` slot of `argc` (a Word64).
export const ParamArgc: u64 = 2
/// `Param` slot of `this`.
export const ParamThis: u64 = 3
/// `Param` slot of argument 0; argument i is `ParamArg0 + i`.
export const ParamArg0: u64 = 4

/// `ReturnSentinel` immediate: the EXC sentinel.
export const SentinelExc: u64 = 0
/// `ReturnSentinel` immediate: the TERM sentinel.
export const SentinelTerm: u64 = 1

/// High-bit tag in `Op.LoadGlobal` / `Op.StoreGlobal` immediate selecting `RealmRecord.scope_base`
/// (script-scope lexical bindings, `01 EX8`) instead of `RealmRecord.dict_base`.
export const GlobalScopeSlotBit: u64 = 0x8000_0000

/// The `Op.LoadGlobal` / `Op.StoreGlobal` immediate for slot `slot` of the script-scope table (`is_scope`) or of the
/// global dictionary, or `none` when `slot` would collide with `GlobalScopeSlotBit` (review NB-9).
// INVARIANT NB-9: a slot index never reaches `GlobalScopeSlotBit` (both tables are indexed far below 2^31), so the bit
// alone selects the table and the low bits are the slot; a slot that would set it is refused, leaving the generic
// path, instead of silently addressing the other table.
export GlobalSlotImm(slot: u32, is_scope: bool): ?u64 {
    raw := u64(slot)
    if (raw & GlobalScopeSlotBit) != 0 {
        return none
    }
    return some(if is_scope { GlobalScopeSlotBit | raw } else { raw })
}
