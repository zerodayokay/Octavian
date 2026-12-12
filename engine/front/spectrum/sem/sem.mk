// Why: Spectrum definitions, generators, verifiers, and JITs need shared types for values, slots,
// operands, constants, function kinds, effects, and step opcodes.
//
// What: Layer, FallbackWord, MaxIcStubOps, SemType, IsRefType, Val, NoOperand, Case, SlotKind,
// OperandKind, ConstKind, FnKindMask, Fn*, OperandRow, OpMeta, EmptyOperandRow, Fb*, Eff*, RealmSel,
// AttachOp, StepOp, IsGuardStep, CanFailStep, Step, and CaseRec.
//
// How: defines compact plain value structs and bitmasks that survive compile-time evaluation and
// cross-module generation.

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1
}

/// Sentinel value word returned by runtime helpers to trigger fallback dispatch.
/// Matches oct_exec.rt.Fallback (0xFFFF_FFFF_FFFF_FFFD, below word.Exc).
export const FallbackWord: u64 = 0xFFFF_FFFF_FFFF_FFFD

/// Maximum run steps permitted in a single IC stub.
export const MaxIcStubOps: int = 32

/// Sem value types fixed when each step is recorded.
export enum SemType {
    /// Boxed NaN-tagged JavaScript value word (u64).
    Value
    /// Unboxed signed 32-bit integer (i32).
    Int32
    /// Unboxed IEEE-754 double (f64).
    Double
    /// Boolean condition (bool).
    Bool
    /// Object cage index (u32, reference type).
    Obj
    /// String cage index (u32, reference type).
    Str
    /// Symbol cage index (u32, reference type).
    Sym
    /// BigInt cage index (u32, reference type).
    Big
    /// Shape identifier (u32).
    Shape
    /// Elements storage cage index (u32, reference type).
    Elems
    /// Raw 64-bit integer word (u64).
    Word
    /// Inline-cache stub parameter constant (never a cage reference).
    IcParam
}

/// Returns true iff ty is a heap reference type that cannot survive MayCollect or enter IcParam.
export IsRefType(ty: SemType): bool {
    return match ty {
        SemType.Obj { true }
        SemType.Str { true }
        SemType.Sym { true }
        SemType.Big { true }
        SemType.Elems { true }
        _ { false }
    }
}

/// A numbered SSA-like value recorded inside a Sem definition.
export struct Val {
    /// Value index within the current definition.
    export id: u16
    /// Fixed Sem type of this value.
    export ty: SemType
    /// True iff this value was produced by an Operand or Slot load (reloadable across safepoints).
    export is_operand: bool
    /// True iff this value was produced by Sem.Param (IC stub constant).
    export is_param: bool
    /// The op's Row operand this value names (Sem.Operand's index), or NoOperand. Consumers bind by it, never by
    /// declaration order, so a definition may declare its operands in any order. It sits in the byte
    /// before `def_step` that alignment would pad, so a Val stays 8 bytes.
    export operand: u8
    /// Step index at which this value was defined (0 for operands).
    export def_step: u16
}

/// Val.operand of a value that names no Row operand: a step's result, the feedback slot, a failed record's value.
export const NoOperand: u8 = 0xFF

// The id-0 value a failed record returns, of type ty (the builder has already failed).
NullVal(ty: SemType, is_param: bool): Val {
    return Val(id: 0, ty: ty, is_operand: false, is_param: is_param, def_step: 0, operand: NoOperand)
}

/// Handle identifying a recorded fast-path or IC case inside a Sem definition.
export struct Case {
    /// Index into Sem.cases.
    export id: u16
    /// True iff this case is an inline-cache case (Sem.IcCase).
    export is_ic: bool
}

/// Feedback slot kind for an operation.
export enum SlotKind {
    /// Operation has no feedback slot.
    None
    /// Arithmetic or unary feedback lattice slot.
    Arith
    /// Comparison feedback lattice slot.
    Compare
    /// Named property inline-cache slot.
    Prop
    /// Keyed property inline-cache slot.
    KeyedProp
    /// Call inline-cache slot.
    Call
    /// Allocation site feedback slot.
    Alloc
    /// Iteration feedback slot.
    Iter
    /// Loop back-edge budget/OSR slot.
    Loop
}

/// Lumen bytecode operand kinds.
export enum OperandKind {
    /// Unused operand slot in fixed-width OperandRow arrays.
    None
    /// Frame register index (0 is this, 1..A args, A+1..A+R locals/temps).
    Reg
    /// Contiguous register run (first Reg and count).
    RegRun
    /// Signed integer immediate.
    Imm
    /// Constant-pool index (constrained by ConstKind).
    Const
    /// Feedback slot index (constrained by SlotKind).
    Slot
    /// Signed bytecode offset relative to instruction start.
    Jump
    /// Realm intrinsic number.
    Intrinsic
    /// Closure captured-slot index.
    Capture
    /// Per-function table index (suspend, module var, runtime fn, message id).
    Index
}

/// Lumen constant-pool entry kinds.
export enum ConstKind {
    /// Unused or non-constant operand slot.
    None
    /// Any scalar/literal constant (double, int32, string atom, BigInt).
    Any
    /// IEEE-754 double bits.
    Double
    /// Signed 32-bit integer.
    Int32
    /// Interned string atom.
    Atom
    /// BigInt literal digits.
    BigInt
    /// Frozen template object site.
    Template
    /// Regular expression literal (pattern + flags).
    RegExp
    /// Nested function code-table index.
    Function
    /// Object or array literal boilerplate.
    Boilerplate
    /// Class boilerplate (element list, private names count).
    Class
    /// Shared struct boilerplate (CreateSharedStruct).
    Struct
    /// Scope descriptor for DynEnv static scopes.
    ScopeDesc
    /// Switch jump table (SwitchInt, SwitchStr, SwitchCompletion).
    SwitchTable
    /// Global declaration list (DeclareGlobals).
    GlobalDecls
}

/// Bitmask of allowed function kinds for Lumen opcode verification (LV8).
export type FnKindMask = u32

/// Normal function kind bit.
export const FnNormal: FnKindMask = 1 << 0

/// Arrow function kind bit.
export const FnArrow: FnKindMask = 1 << 1

/// Method function kind bit.
export const FnMethod: FnKindMask = 1 << 2

/// Getter function kind bit.
export const FnGetter: FnKindMask = 1 << 3

/// Setter function kind bit.
export const FnSetter: FnKindMask = 1 << 4

/// Base class constructor kind bit.
export const FnBaseCtor: FnKindMask = 1 << 5

/// Derived class constructor kind bit.
export const FnDerivedCtor: FnKindMask = 1 << 6

/// Generator function kind bit.
export const FnGenerator: FnKindMask = 1 << 7

/// Async function kind bit.
export const FnAsync: FnKindMask = 1 << 8

/// Async generator function kind bit.
export const FnAsyncGenerator: FnKindMask = 1 << 9

/// Async arrow function kind bit.
export const FnAsyncArrow: FnKindMask = 1 << 10

/// Class field initializer kind bit.
export const FnFieldInit: FnKindMask = 1 << 11

/// Class static block kind bit.
export const FnStaticBlock: FnKindMask = 1 << 12

/// Script top-level body kind bit.
export const FnScript: FnKindMask = 1 << 13

/// Module top-level body kind bit.
export const FnModule: FnKindMask = 1 << 14

/// Eval body kind bit.
export const FnEval: FnKindMask = 1 << 15

/// Function kind mask permitting all function kinds.
export const FnMaskAll: FnKindMask = 0xFFFF

/// Function kind mask permitting generator functions (Yield, LV8).
export const FnMaskGenerator: FnKindMask = FnGenerator | FnAsyncGenerator

/// Function kind mask permitting async functions and modules (Await, LV8).
export const FnMaskAsync: FnKindMask = FnAsync | FnAsyncGenerator | FnAsyncArrow | FnModule

/// Function kind mask permitting async functions (AsyncReturn, AsyncThrow).
export const FnMaskAsyncFn: FnKindMask = FnAsync | FnAsyncGenerator | FnAsyncArrow

/// Function kind mask permitting generator or async functions (GenStart, GenResumeMode).
export const FnMaskGenOrAsync: FnKindMask = FnGenerator | FnAsync | FnAsyncGenerator | FnAsyncArrow

/// Function kind mask permitting derived class constructors and arrows inside them (SuperCall, BindThis, LV8).
export const FnMaskDerivedCtor: FnKindMask = FnDerivedCtor | FnArrow | FnAsyncArrow | FnEval

/// Function kind mask permitting module bodies only (LdModuleVar, StModuleVar, ImportMeta, LV8).
export const FnMaskModule: FnKindMask = FnModule

/// Function kind mask permitting functions that may hold a home object (GetSuper, SetSuper, LV8).
export const FnMaskHomeObject: FnKindMask = FnMethod | FnGetter | FnSetter | FnBaseCtor | FnDerivedCtor | FnArrow | FnAsyncArrow | FnFieldInit | FnStaticBlock | FnGenerator | FnAsync | FnAsyncGenerator | FnEval

/// Function kind mask permitting non-arrow functions (CoerceThis, LV8).
export const FnMaskNonArrow: FnKindMask = FnNormal | FnMethod | FnGetter | FnSetter | FnBaseCtor | FnDerivedCtor | FnGenerator | FnAsync | FnAsyncGenerator | FnScript | FnEval

/// Metadata and verifier/disassembler row for one Lumen opcode.
export plain view struct OperandRow {
    /// Base opcode byte (0..191).
    export opcode: u8
    /// Canonical specification mnemonic.
    export name: str
    /// Spectrum group id (1..9).
    export group: int
    /// Number of operands encoded after the opcode (0..5).
    export operand_count: u8
    /// Operand kind for each operand slot 0..4.
    export operands: [5]OperandKind
    /// Constant kind constraint for each Const operand slot 0..4.
    export const_kinds: [5]ConstKind
    /// Feedback slot kind constraint for Slot operands.
    export slot_kind: SlotKind
    /// Allowed function kinds bitmask (LV8).
    export fn_mask: FnKindMask
    /// Bitmask of operand indices (bit i) that write to a frame register (LV4, LV14).
    export write_mask: u8
    /// True iff instruction never falls through (LV2).
    export is_terminator: bool
    /// True iff instruction is the backward-jump safepoint (Loop, LV13).
    export is_backward_jump: bool
    /// True iff instruction can throw, call, or stop at a breakpoint.
    export can_throw: bool
    /// True iff the op reads or writes the running frame's own cells (the callee and what it reaches, its
    /// captures and home object; `new.target`; `this`; argc and the arguments; or the whole frame, to suspend it),
    /// or pushes a callee frame, so its fallback takes the frame form. Set in
    /// `spectrum/ops`, never derived.
    export frame_cells: bool
    /// Disassembly operand format template for the disassembler.
    export disasm_fmt: str
}

/// Alias for OperandRow used in Spectrum definitions and op metadata tables.
export type OpMeta = OperandRow

/// Constructs an empty default OperandRow for unattached Sem builders.
export EmptyOperandRow(): OperandRow {
    return OperandRow(
        opcode: 0,
        name: "",
        group: 0,
        operand_count: 0,
        operands: [OperandKind.None, OperandKind.None, OperandKind.None, OperandKind.None, OperandKind.None],
        const_kinds: [ConstKind.None, ConstKind.None, ConstKind.None, ConstKind.None, ConstKind.None],
        slot_kind: SlotKind.None,
        fn_mask: FnMaskAll,
        write_mask: 0,
        is_terminator: false,
        is_backward_jump: false,
        can_throw: false,
        frame_cells: false,
        disasm_fmt: "",
    )
}

/// Feedback lattice bit: no feedback recorded.
export const FbNone: u32 = 0

/// Feedback lattice bit: Int32 fast path observed.
export const FbInt32: u32 = 1 << 0

/// Feedback lattice bit: Double/Number fast path observed.
export const FbDouble: u32 = 1 << 1

/// Feedback lattice bit: String fast path observed.
export const FbString: u32 = 1 << 2

/// Feedback lattice bit: BigInt fast path observed.
export const FbBigInt: u32 = 1 << 3

/// Feedback lattice bit: Boolean fast path observed.
export const FbBool: u32 = 1 << 4

/// Feedback lattice bit: Monomorphic IC hit observed.
export const FbMono: u32 = 1 << 5

/// Feedback lattice bit: Polymorphic IC hit observed.
export const FbPoly: u32 = 1 << 6

/// Feedback lattice bit: Generic/fallback path observed.
export const FbAny: u32 = 1 << 7

/// Effect bit: pure step with no observable side effects.
export const EffPure: u32 = 0

/// Effect bit: reads heap or object state.
export const EffReads: u32 = 1 << 0

/// Effect bit: writes heap or object state.
export const EffWrites: u32 = 1 << 1

/// Effect bit: allocates in Halo (implies EffMayCollect).
export const EffAlloc: u32 = 1 << 2

/// Effect bit: may trigger garbage collection (safepoint).
export const EffMayCollect: u32 = 1 << 3

/// Effect bit: may return EXC sentinel.
export const EffMayThrow: u32 = 1 << 4

/// Effect bit: may invoke JavaScript (implies MayThrow, MayCollect, Reads, Writes).
export const EffMayRunScript: u32 = 1 << 5

/// Effect bit: may invalidate a realm assumption.
export const EffMayBreakAssumption: u32 = 1 << 6

/// Effect mask forbidding subsequent guards in the same case.
export const EffGuardBarrier: u32 = EffWrites | EffAlloc | EffMayThrow | EffMayRunScript

/// Realm selector for GuardValid.
export enum RealmSel {
    /// Current realm from cx.realm.
    Current
    /// Realm owning a guarded shape.
    OfShape
}

/// Attach-time IC probe operations.
export enum AttachOp {
    /// Look up own property on receiver object.
    LookupOwn
    /// Require found descriptor to be an inline data slot.
    RequireInlineData
    /// Read receiver shape id.
    ShapeOf
    /// Read inline slot offset from lookup result.
    SlotOffset
    /// Require receiver elements to be dense.
    RequireDenseElems
    /// Read elements kind from receiver.
    ElemsKindOf
    /// Look up property on prototype chain.
    LookupProto
    /// Require property to be absent on receiver and prototype chain.
    RequireAbsent
}

/// Closed Spectrum step vocabulary.
export enum StepOp {
    /// Guard value is Int32 and unbox to i32.
    GuardInt32
    /// Guard value is Double and unbox to f64.
    GuardDouble
    /// Guard value is Number (Int32 or Double) and widen to f64.
    GuardNumber
    /// Guard value is String and extract cage index.
    GuardString
    /// Guard value is Object and extract cage index.
    GuardObject
    /// Guard value is Symbol and extract cage index.
    GuardSymbol
    /// Guard value is BigInt and extract cage index.
    GuardBigInt
    /// Guard object has expected shape id.
    GuardShape
    /// Guard object elements kind belongs to allowed kind mask.
    GuardElemsKind
    /// Guard shape id lies within native BrandSlot range [p0, p1].
    GuardBrandRange
    /// Guard index is in bounds of length.
    GuardInBounds
    /// Guard realm validity cell is intact.
    GuardValid
    /// Guard boolean condition is true.
    GuardTrue
    /// Guard boolean condition is false.
    GuardFalse
    /// Guard value is undefined or null.
    GuardNullish
    /// Guard two values/words are identical.
    GuardSame
    /// Guard value is undefined.
    GuardUndefined
    /// Guard value is null.
    GuardNull
    /// Guard value is boolean.
    GuardBool
    /// Signed 32-bit addition; fails case on overflow.
    AddOverflow
    /// Signed 32-bit subtraction; fails case on overflow.
    SubOverflow
    /// Signed 32-bit multiplication; fails case on overflow or -0.
    MulOverflow
    /// Exact signed 32-bit division; fails case on remainder, -0, or zero divisor.
    DivExact
    /// Signed 32-bit remainder; fails case on zero divisor or -0.
    ModInt
    /// Signed 32-bit negation; fails case on MIN_I32 or 0.
    NegOverflow
    /// Bitwise AND on i32.
    BitAnd
    /// Bitwise OR on i32.
    BitOr
    /// Bitwise XOR on i32.
    BitXor
    /// Shift left on i32 (mask 0x1f).
    Shl
    /// Arithmetic shift right on i32 (mask 0x1f).
    Sar
    /// Logical shift right on i32; fails if result > MAX_I32.
    Shr
    /// Bitwise NOT on i32.
    BitNot
    /// Signed 32-bit increment; fails on overflow.
    IncOverflow
    /// Signed 32-bit decrement; fails on overflow.
    DecOverflow
    /// Signed 32-bit equality comparison.
    CmpEqI
    /// Signed 32-bit inequality comparison.
    CmpNeI
    /// Signed 32-bit less-than comparison.
    CmpLtI
    /// Signed 32-bit less-or-equal comparison.
    CmpLeI
    /// Signed 32-bit greater-than comparison.
    CmpGtI
    /// Signed 32-bit greater-or-equal comparison.
    CmpGeI
    /// Double addition.
    AddF
    /// Double subtraction.
    SubF
    /// Double multiplication.
    MulF
    /// Double division.
    DivF
    /// Double remainder.
    ModF
    /// Double exponentiation.
    ExpF
    /// Double negation.
    NegF
    /// Double increment (+ 1.0).
    IncF
    /// Double decrement (- 1.0).
    DecF
    /// Double equality comparison.
    CmpEqF
    /// Double inequality comparison.
    CmpNeF
    /// Double less-than comparison.
    CmpLtF
    /// Double less-or-equal comparison.
    CmpLeF
    /// Double greater-than comparison.
    CmpGtF
    /// Double greater-or-equal comparison.
    CmpGeF
    /// Boolean equality comparison.
    CmpEqB
    /// Boolean inequality comparison.
    CmpNeB
    /// Logical boolean NOT.
    NotBool
    /// Modular f64 -> i32 conversion (ECMA-262 ToInt32).
    ToInt32F
    /// Widening i32 -> f64 conversion.
    Int32ToF
    /// Box i32 into Value word.
    BoxInt32
    /// Box u32 into Value word (Int32 if fits, else Double).
    BoxUint32
    /// Box f64 into Value word with V1 canonical NaN.
    BoxDouble
    /// Box bool into True/False Value word.
    BoxBool
    /// Box Obj cage index into Object Value word.
    BoxObj
    /// Box Str cage index into String Value word.
    BoxStr
    /// Box Sym cage index into Symbol Value word.
    BoxSym
    /// Box Big cage index into BigInt Value word.
    BoxBig
    /// Produce Undefined Value word.
    Undefined
    /// Produce Null Value word.
    Null
    /// Produce True Value word.
    TrueVal
    /// Produce False Value word.
    FalseVal
    /// Load constant-pool entry at operand index.
    ConstVal
    /// Copy operand value unchanged.
    MovVal
    /// Compute ToBoolean on a Value word (fails case on ReadCell).
    ToBoolVal
    /// Compute typeof tag on a Value word.
    TypeOfVal
    /// Load object shape id.
    LoadShape
    /// Load prototype object from shape resolved in current realm (S3).
    LoadProtoOf
    /// Walk d prototype hops from guarded shape to holder object.
    LoadProtoHops
    /// Load inline property slot at offset.
    LoadSlot
    /// Load overflow property slot at index.
    LoadOverflow
    /// Load object elements storage.
    LoadElems
    /// Load length of elements or string.
    LoadLength
    /// Load dense element at index.
    LoadElem
    /// Load dictionary shape version (S7).
    LoadDictVersion
    /// Load function object's code-table index.
    LoadCodeIndex
    /// Load the running function object, the frame's callee cell (cell 5).
    LoadCallee
    /// Load BrandSlot native member word at byte offset.
    LoadMember
    /// Store inline property slot at offset.
    StoreSlot
    /// Store overflow property slot at index.
    StoreOverflow
    /// Store dense element at index.
    StoreElem
    /// Update object shape id after property transition.
    SetShape
    /// Store BrandSlot native member word at byte offset with barrier.
    StoreMember
    /// Allocate ordinary object in Halo (EffAlloc | EffMayCollect).
    AllocObject
    /// Allocate array object in Halo (EffAlloc | EffMayCollect).
    AllocArray
    /// Allocate closure cell in Halo (EffAlloc | EffMayCollect).
    AllocCell
    /// Load cached UTF-16 length of string.
    StrLen16
    /// Load byte at index of ASCII string (T1).
    StrByteAt
    /// Check whether string holds ASCII bytes only.
    StrIsAscii
    /// Load intrinsic value by number from cx.realm.
    Intrinsic
    /// Load realm validity cell state.
    ValidityCell
    /// Attach-time IC probe step (runs only on IC miss).
    AttachStep
    /// Capture attach-time value as IC stub IcParam constant.
    ParamStep
    /// Call a static runtime helper on Rt (effects from RtEffects).
    CallRuntime
    /// Call JavaScript function (EffMayRunScript).
    CallJs
    /// Conditional relative branch on Bool value.
    Branch
    /// Begin structured loop header.
    LoopBegin
    /// Conditional exit from structured loop.
    LoopExitIf
    /// Advance structured loop iteration state.
    LoopNext
    /// End structured loop and yield final Value.
    LoopEnd
    /// Return value as the operation's result.
    ReturnVal
    /// Relative bytecode jump to operand target.
    JumpRel
    /// Throw value as pending exception (returns EXC).
    ThrowVal
}

/// Returns true iff op is a guard step (must precede side effects).
export IsGuardStep(op: StepOp): bool {
    return match op {
        StepOp.GuardInt32 { true }
        StepOp.GuardDouble { true }
        StepOp.GuardNumber { true }
        StepOp.GuardString { true }
        StepOp.GuardObject { true }
        StepOp.GuardSymbol { true }
        StepOp.GuardBigInt { true }
        StepOp.GuardShape { true }
        StepOp.GuardElemsKind { true }
        StepOp.GuardBrandRange { true }
        StepOp.GuardInBounds { true }
        StepOp.GuardValid { true }
        StepOp.GuardTrue { true }
        StepOp.GuardFalse { true }
        StepOp.GuardNullish { true }
        StepOp.GuardSame { true }
        StepOp.GuardUndefined { true }
        StepOp.GuardNull { true }
        StepOp.GuardBool { true }
        _ { false }
    }
}

/// Returns true iff op can fail the case (guards and fused-guard pure arithmetic steps).
export CanFailStep(op: StepOp): bool {
    if IsGuardStep(op) {
        return true
    }
    return match op {
        StepOp.AddOverflow { true }
        StepOp.SubOverflow { true }
        StepOp.MulOverflow { true }
        StepOp.DivExact { true }
        StepOp.ModInt { true }
        StepOp.NegOverflow { true }
        StepOp.IncOverflow { true }
        StepOp.DecOverflow { true }
        StepOp.Shr { true }
        StepOp.ToBoolVal { true }
        _ { false }
    }
}

/// One recorded step inside a Sem definition.
export plain view struct Step {
    /// Owning case index in Sem.cases.
    export case_id: u16
    /// Step kind from the closed StepOp vocabulary.
    export op: StepOp
    /// Produced value (id 0 if void).
    export result: Val
    /// Up to 4 input Val arguments.
    export args: [4]Val
    /// Number of valid entries in args (0..4).
    export arg_count: u8
    /// Runtime function name (CallRuntime) or attach tag.
    export name: str
    /// Immediate payload (jump operand index, attach op code, or realm sel).
    export imm: i64
    /// Effect bitmask of this step.
    export effects: u32
}

/// Metadata for one recorded case (ordinary fast path or IC case).
export plain view struct CaseRec {
    /// Human-readable case name (e.g. "int32", "own-inline-slot").
    export name: str
    /// True iff this case was opened with Sem.IcCase.
    export is_ic: bool
    /// Feedback lattice bits recorded when this case succeeds.
    export feedback: u32
    /// True once any effect in EffGuardBarrier has been recorded.
    export has_effect: bool
    /// Step index of the most recent EffMayCollect step in this case, or -1.
    export last_collect_step: int
    /// Union of all step effect bits in this case.
    export effects: u32
    /// True once Return/Jump/Throw terminated this case.
    export terminated: bool
}
