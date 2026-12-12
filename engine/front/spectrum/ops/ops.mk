// Why: Lumen bytecode and all execution tiers need a single canonical opcode enum and metadata table
// keeping base opcodes within 0..191.
//
// What: Layer, GroupArith..GroupModule, OpCount, Op, OpSpec, OpSpecs, AllOps, OpCode, OpSpecOf,
// OpGroup, OpName, OpMetaOf, OpHasDest, OpIsSwitch, OpHasJump, OpEndsBlock, OpFallsThrough,
// OpFromCode, and GroupCount.
//
// How: pairs each Op variant with one OperandRow (operand kinds, constant/slot kind, function-kind
// mask, throw/jump/terminator/frame-cell flags, and disassembly format) in dense opcode order.

import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + sem.Layer()
}

/// Group id for arithmetic, bitwise, unary, and conversion operations (`defs/arith`).
export const GroupArith: int = 1

/// Group id for comparison operations without In/InstanceOf (`defs/compare`).
export const GroupCompare: int = 2

/// Group id for property, private/super, global, dynamic name/scope, In/InstanceOf (`defs/property`).
export const GroupProperty: int = 3

/// Group id for moves, constants, control, exceptions, resource management, throws, debugging (`defs/control`).
export const GroupControl: int = 4

/// Group id for calls, closures, cells, and TDZ (`defs/call`).
export const GroupCall: int = 5

/// Group id for literals, classes, and shared structs (`defs/object`).
export const GroupObject: int = 6

/// Group id for iteration operations (`defs/iteration`).
export const GroupIteration: int = 7

/// Group id for generator and async operations (`defs/generator`).
export const GroupGenerator: int = 8

/// Group id for module operations (`defs/module`).
export const GroupModule: int = 9

/// Total number of Spectrum base operations (169 <= 192 base opcode cap 0x00..0xBF).
export const OpCount: int = 169

/// Spectrum operation enum covering all Lumen base opcodes.
/// Indices 0..161 assign dense base opcode numbers in fixed order across all operation groups.
/// The dense `u8` tag equals the canonical opcode byte, verified at compile time against `OpSpecs` in `spectrum.gens.Rows`.
export enum Op: u8 {
    // Core arithmetic, bitwise, unary, and conversion ops (defs/arith: 0..21)
    /// Binary addition (int32, double, string, BigInt, generic).
    Add
    /// Binary subtraction.
    Sub
    /// Binary multiplication.
    Mul
    /// Binary division.
    Div
    /// Binary remainder.
    Mod
    /// Binary exponentiation.
    Exp
    /// Bitwise AND.
    BitAnd
    /// Bitwise OR.
    BitOr
    /// Bitwise XOR.
    BitXor
    /// Shift left.
    Shl
    /// Arithmetic shift right (>>).
    Sar
    /// Logical shift right (>>>).
    Shr
    /// Unary negation.
    Neg
    /// Unary bitwise NOT.
    BitNot
    /// Unary increment.
    Inc
    /// Unary decrement.
    Dec
    /// Conversion ToNumber.
    ToNumber
    /// Conversion ToNumeric.
    ToNumeric
    /// Conversion ToString.
    ToString
    /// Conversion ToPropertyKey (runs ToPrimitive).
    ToPropertyKey
    /// Logical NOT (runs ToBoolean).
    Not
    /// Unary typeof operator.
    TypeOf

    // Core comparison ops (defs/compare: 22..29)
    /// Abstract equality (==).
    Eq
    /// Strict equality (===).
    StrictEq
    /// Abstract inequality (!=).
    Ne
    /// Strict inequality (!==).
    StrictNe
    /// Less-than (<).
    Lt
    /// Less-or-equal (<=).
    Le
    /// Greater-than (>).
    Gt
    /// Greater-or-equal (>=).
    Ge

    // Core property ops (defs/property: 30..37)
    /// Named property load (with IC cases).
    GetNamed
    /// Named property store (with IC cases).
    SetNamed
    /// Keyed property load (with IC cases).
    GetKeyed
    /// Keyed property store (with IC cases).
    SetKeyed
    /// Keyed property existence check (with IC cases).
    HasKeyed
    /// Keyed property deletion.
    DeleteKeyed
    /// instanceof check.
    InstanceOf
    /// in operator check.
    In

    // Core control-flow, move, and constant ops (defs/control: 38..49)
    /// Unconditional relative jump.
    Jmp
    /// Jump if ToBoolean(s) is true.
    JmpTrue
    /// Jump if ToBoolean(s) is false.
    JmpFalse
    /// Jump if s is undefined or null.
    JmpNullish
    /// Return value from current frame.
    Return
    /// Throw exception value.
    Throw
    /// Load constant from constant pool.
    LdConst
    /// Copy register value.
    Mov
    /// Load undefined special word.
    LdUndef
    /// Load null special word.
    LdNull
    /// Load true special word.
    LdTrue
    /// Load false special word.
    LdFalse

    // Additional moves & constants (defs/control: 50..51)
    /// Load TDZ hole special word.
    LdHole
    /// Load signed integer immediate.
    LdInt

    // Binary arithmetic with immediate (defs/arith: 52..53)
    /// Binary addition with immediate operand.
    AddImm
    /// Binary subtraction with immediate operand.
    SubImm

    // Nullish/undefined predicates (defs/compare: 54..55)
    /// Test whether value is undefined or null.
    IsUndefOrNull
    /// Test whether value is undefined.
    IsUndef

    // Loops, switches, and nullish/undefined jumps (defs/control: 56..60)
    /// Jump if s is undefined.
    JmpUndef
    /// Backward jump with safepoint poll and OSR budget (LV13).
    Loop
    /// Integer switch jump table dispatch.
    SwitchInt
    /// String switch jump table dispatch.
    SwitchStr
    /// Re-throw exception value (for finally completion).
    ReThrow

    // Extended named/keyed property ops (defs/property: 61..64)
    /// Optional-chaining named property load.
    GetNamedOpt
    /// Define own named property.
    DefineNamed
    /// Define own keyed property.
    DefineKeyed
    /// Delete named property.
    DeleteNamed

    // Private & super property ops (defs/property: 65..72)
    /// Load private field or method.
    GetPrivate
    /// Store private field or method.
    SetPrivate
    /// Define private field or method on instance.
    DefinePrivate
    /// Brand check (#x in o).
    HasPrivate
    /// Load named property via super.
    GetSuper
    /// Store named property via super.
    SetSuper
    /// Load keyed property via super.
    GetSuperKeyed
    /// Store keyed property via super.
    SetSuperKeyed

    // Global binding ops (defs/property: 73..76)
    /// Load global property via global IC.
    GetGlobal
    /// Store global property via global IC.
    SetGlobal
    /// typeof global identifier without ReferenceError.
    TypeOfGlobal
    /// Execute GlobalDeclarationInstantiation list.
    DeclareGlobals

    // Dynamic names & scope ops (defs/property: 77..83)
    /// Load identifier through DynEnv chain.
    LdName
    /// typeof identifier through DynEnv chain.
    TypeOfName
    /// delete identifier through DynEnv chain.
    DeleteName
    /// Store identifier through DynEnv chain.
    StName
    /// Push a `with` DynEnv entry.
    PushWith
    /// Push an `evalvars` DynEnv entry.
    PushEvalScope
    /// Push a `static` DynEnv entry.
    PushStaticScope

    // Closures, cells, and TDZ ops (defs/call: 84..97)
    /// Load capture-by-value closure slot.
    LdCapture
    /// Load cell value without TDZ check.
    LdCell
    /// Store cell value without TDZ check.
    StCell
    /// Load cell value with TDZ check.
    LdCellChecked
    /// Store cell value with TDZ check.
    StCellChecked
    /// Allocate new mutable closure cell.
    NewCell
    /// Load local cell register value.
    LdLocalCell
    /// Store local cell register value.
    StLocalCell
    /// Throw ReferenceError if register holds TDZ hole.
    CheckTdz
    /// Instantiate closure object from function constant.
    CreateClosure
    /// Create mapped or unmapped arguments object.
    CreateArgs
    /// Create rest parameter Array from overflow arguments.
    CreateRest
    /// Bind `this` inside derived constructor after super().
    BindThis
    /// Coerce `this` in sloppy non-arrow function prologue.
    CoerceThis

    // Call and constructor ops (defs/call: 98..106)
    /// Call function with explicit receiver and contiguous args.
    Call
    /// Call function with undefined receiver and contiguous args.
    CallUndefThis
    /// Call function with spread arguments array.
    CallSpread
    /// Construct object with `new` and contiguous args.
    New
    /// Construct object with `new` and spread arguments array.
    NewSpread
    /// Derived constructor `super(...)` call.
    SuperCall
    /// Derived constructor `super(...args)` spread call.
    SuperCallSpread
    /// Call realm intrinsic by number.
    CallIntrinsic
    /// Call internal runtime helper by per-function index.
    CallRuntime

    // Literals, classes, and shared structs (defs/object: 107..120)
    /// Instantiate object literal from boilerplate.
    NewObject
    /// Instantiate array literal from boilerplate.
    NewArray
    /// Instantiate array literal from contiguous register run.
    NewArrayFromRun
    /// Spread iterable into array literal.
    SpreadInto
    /// Copy own enumerable data properties into object literal.
    CopyDataProps
    /// Instantiate RegExp object from pattern/flags constant.
    NewRegExp
    /// Load frozen tagged template object for site.
    GetTemplateObject
    /// Evaluate class declaration/expression.
    CreateClass
    /// Define method property on object or prototype.
    DefineMethod
    /// Define getter property on object or prototype.
    DefineGetter
    /// Define setter property on object or prototype.
    DefineSetter
    /// Set function `.name` property per SetFunctionName.
    SetFunctionName
    /// Declare shared struct type (experimental_structs).
    CreateSharedStruct
    /// Allocate shared struct instance (experimental_structs).
    NewSharedStruct

    // Iteration ops (defs/iteration: 121..127)
    /// Acquire sync iterator record (iterator, next, done).
    GetIterator
    /// Acquire async iterator record.
    GetAsyncIterator
    /// Advance iterator and read next value.
    IterNext
    /// Close iterator on abrupt completion.
    IterClose
    /// Close iterator ignoring completion error.
    IterCloseQuiet
    /// Prepare for-in property enumeration state.
    ForInPrepare
    /// Advance for-in enumeration or jump when exhausted.
    ForInNext

    // Generator & async ops (defs/generator: 128..133)
    /// Generator/async prologue object creation.
    GenStart
    /// Suspend generator at yield point.
    Yield
    /// Suspend async function/module at await point.
    Await
    /// Read generator resume mode and sent value.
    GenResumeMode
    /// Resolve async function promise and return.
    AsyncReturn
    /// Reject async function promise and return.
    AsyncThrow

    // Exception & completion ops (defs/control: 134..135)
    /// Consume pending exception into (kind, val) completion pair.
    GetPending
    /// Dispatch finally completion (normal, break, continue, return, throw).
    SwitchCompletion

    // Resource management ops (defs/control: 136..137)
    /// Push disposable resource onto disposal stack.
    AddDisposable
    /// Dispose resources on scope exit.
    DisposeResources

    // Module ops (defs/module: 138..141)
    /// Load module environment binding.
    LdModuleVar
    /// Store module environment binding.
    StModuleVar
    /// Load import.meta object.
    ImportMeta
    /// Dynamic import(specifier, options).
    DynamicImport

    // Conversions & typed throw ops (ToObject -> defs/arith: 142; throws -> defs/control: 143..145)
    /// Convert value to Object (throws TypeError on null/undefined).
    ToObject
    /// Throw TypeError for assignment to const binding.
    ThrowConstAssign
    /// Throw TypeError with message table index.
    ThrowTypeError
    /// Throw ReferenceError with message table index.
    ThrowReferenceError

    // Debugging ops (defs/control: 146..148)
    /// Execute debugger statement hook.
    Debugger
    /// Breakpoint trap opcode patched into debug copies.
    Break
    /// No-operation padding opcode.
    Nop

    // Callee/local-cell/global-lexical scope ops (defs/call: 149..151; defs/property: 152)
    /// Load the running function object, frame cell 5 (a named function expression's own name, 15.2.5 step 3).
    LdCallee
    /// Load local cell register value, throwing a ReferenceError while its binding is in the TDZ.
    LdLocalCellChecked
    /// Store local cell register value, throwing a ReferenceError while its binding is in the TDZ.
    StLocalCellChecked
    /// Initialize a script-scope lexical binding (let/const/class) declared by DeclareGlobals (16.1.7, 01 EX8).
    InitGlobalLexical

    // O05A opcodes (defs/call: 153..155; defs/property: 156, 158; defs/object: 157)
    /// Load `new.target` from frame cell 6 (ECMA-262 13.3.12.1).
    LdNewTarget
    /// Direct `eval(...)` call with current scope env and contiguous args (ECMA-262 13.3.6.1).
    CallEval
    /// Direct `eval(...args)` spread call with current scope env (ECMA-262 13.3.6.1).
    CallEvalSpread
    /// Delete a global binding (`delete ident` targeting global scope, ECMA-262 13.5.1.2).
    DeleteGlobal
    /// Set object literal prototype (`{ __proto__: v }`, ECMA-262 B.3.1 / 13.2.5.5).
    SetProtoLiteral
    /// Resolve identifier through DynEnv and capture its `with` base object as `this` (ECMA-262 13.3.6.1 step 4.a).
    WithBaseObject
    /// Resolve a dynamic identifier to its environment before evaluating a right-hand side.
    ResolveName
    /// Read the binding of an already resolved dynamic identifier.
    LdResolvedName
    /// Write a resolved binding without repeating @@unscopables or choosing another scope.
    StResolvedName
    /// Check an iterator method result before accessing its properties.
    CheckIterResult
    /// Suspend a sync generator with an existing delegated IteratorResult.
    YieldResult
    /// Capture [[HomeObject]].[[Prototype]] before coercion and assignment.
    LdSuperBase
    /// Select the parent constructor before evaluating arguments.
    LdSuperConstructor
    /// Allocate the private identity before evaluating class element keys.
    NewPrivateName
    /// End of the module declaration instantiation prefix.
    ModuleBody
    /// Store a sloppy eval hoist in its variable environment (19.2.1.3).
    InitEvalFunction
}

/// Single-source metadata specification for one Spectrum base operation.
/// Every opcode property consumed by Lumen, Ray, Runtime, Glint, and Helios is derived from `OpSpecs`.
export plain view struct OpSpec {
    /// Canonical enum tag of this operation.
    export op: Op
    /// Full Lumen operand, constant, slot, function-kind, and disassembly row.
    export meta: sem.OpMeta
    /// True iff operand 0 is a register written by the instruction (`(meta.write_mask & 1) != 0`).
    export has_dest: bool
    /// True iff the operation dispatches through a `ConstKind.SwitchTable` constant (`SwitchInt`, `SwitchStr`, `SwitchCompletion`).
    export is_switch: bool
    /// True iff the operation carries an `OperandKind.Jump` operand.
    export has_jump: bool
    /// True iff the operation ends its basic block (`is_terminator || is_switch || has_jump`).
    export ends_block: bool
    /// True iff control may fall through to the following instruction (`!is_terminator`).
    export falls_through: bool
}

const KNone: sem.OperandKind = sem.OperandKind.None
const KReg: sem.OperandKind = sem.OperandKind.Reg
const KRun: sem.OperandKind = sem.OperandKind.RegRun
const KImm: sem.OperandKind = sem.OperandKind.Imm
const KConst: sem.OperandKind = sem.OperandKind.Const
const KSlot: sem.OperandKind = sem.OperandKind.Slot
const KJump: sem.OperandKind = sem.OperandKind.Jump
const KIntr: sem.OperandKind = sem.OperandKind.Intrinsic
const KCap: sem.OperandKind = sem.OperandKind.Capture
const KIdx: sem.OperandKind = sem.OperandKind.Index

const CNone: sem.ConstKind = sem.ConstKind.None
const CAny: sem.ConstKind = sem.ConstKind.Any
const CAtom: sem.ConstKind = sem.ConstKind.Atom
const CFn: sem.ConstKind = sem.ConstKind.Function
const CBoil: sem.ConstKind = sem.ConstKind.Boilerplate
const CClass: sem.ConstKind = sem.ConstKind.Class
const CStruct: sem.ConstKind = sem.ConstKind.Struct
const CScope: sem.ConstKind = sem.ConstKind.ScopeDesc
const CSwitch: sem.ConstKind = sem.ConstKind.SwitchTable
const CGlob: sem.ConstKind = sem.ConstKind.GlobalDecls
const CRegexp: sem.ConstKind = sem.ConstKind.RegExp
const CTpl: sem.ConstKind = sem.ConstKind.Template

const SNone: sem.SlotKind = sem.SlotKind.None
const SArith: sem.SlotKind = sem.SlotKind.Arith
const SCmp: sem.SlotKind = sem.SlotKind.Compare
const SProp: sem.SlotKind = sem.SlotKind.Prop
const SKeyed: sem.SlotKind = sem.SlotKind.KeyedProp
const SCall: sem.SlotKind = sem.SlotKind.Call
const SAlloc: sem.SlotKind = sem.SlotKind.Alloc
const SIter: sem.SlotKind = sem.SlotKind.Iter
const SLoop: sem.SlotKind = sem.SlotKind.Loop

const FAll: sem.FnKindMask = sem.FnMaskAll

Spec(
    op: Op,
    name: str,
    group: int,
    n: u8,
    o0: sem.OperandKind,
    o1: sem.OperandKind,
    o2: sem.OperandKind,
    o3: sem.OperandKind,
    o4: sem.OperandKind,
    ck0: sem.ConstKind,
    ck1: sem.ConstKind,
    ck2: sem.ConstKind,
    ck3: sem.ConstKind,
    sk: sem.SlotKind,
    fn_mask: sem.FnKindMask,
    write_mask: u8,
    is_term: bool,
    is_back: bool,
    can_throw: bool,
    fmt: str,
): OpSpec {
    is_switch := ck0 == CSwitch || ck1 == CSwitch || ck2 == CSwitch || ck3 == CSwitch
    has_jump := o0 == KJump || o1 == KJump || o2 == KJump || o3 == KJump || o4 == KJump
    return OpSpec(
        op: op,
        meta: sem.OperandRow(
            opcode: u8(op),
            name: name,
            group: group,
            operand_count: n,
            operands: [o0, o1, o2, o3, o4],
            const_kinds: [ck0, ck1, ck2, ck3, CNone],
            slot_kind: sk,
            fn_mask: fn_mask,
            write_mask: write_mask,
            is_terminator: is_term,
            is_backward_jump: is_back,
            can_throw: can_throw,
            frame_cells: false,
            disasm_fmt: fmt,
        ),
        has_dest: (write_mask & 1) != 0,
        is_switch: is_switch,
        has_jump: has_jump,
        ends_block: is_term || is_switch || has_jump,
        falls_through: !is_term,
    )
}

// Returns `spec` marked as reading or writing the running frame's own cells, so its fallback takes
// the frame form (`frame_cells`): `this` (cell 7), argc and arguments, the callee
// (cell 5) and what it reaches (its captures, home object, script or module), `new.target`, the whole frame (to
// make or resume a generator or async function), or the pc (Debugger); or of an op that pushes a callee frame,
// which needs the VM stack and pc for the callee's return state (CallSpread, NewSpread).
FrameCells(spec: OpSpec): OpSpec {
    var s := spec
    s.meta.frame_cells = true
    return s
}

SpecBinArith(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupArith, 4, KReg, KReg, KReg, KSlot, KNone, CNone, CNone, CNone, CNone, SArith, FAll, 1, false, false, true, "d, a, b, f")
}

SpecBinImm(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupArith, 4, KReg, KReg, KImm, KSlot, KNone, CNone, CNone, CNone, CNone, SArith, FAll, 1, false, false, true, "d, a, v, f")
}

SpecUnArith(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupArith, 3, KReg, KReg, KSlot, KNone, KNone, CNone, CNone, CNone, CNone, SArith, FAll, 1, false, false, true, "d, a, f")
}

SpecUnPure(op: Op, name: str, group: int): OpSpec {
    return Spec(op, name, group, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, false, "d, a")
}

SpecConvThrow(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupArith, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, true, "d, s")
}

SpecCmp(op: Op, name: str, group: int): OpSpec {
    return Spec(op, name, group, 4, KReg, KReg, KReg, KSlot, KNone, CNone, CNone, CNone, CNone, SCmp, FAll, 1, false, false, true, "d, a, b, f")
}

SpecGetNamed(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupProperty, 4, KReg, KReg, KConst, KSlot, KNone, CNone, CNone, CAtom, CNone, SProp, FAll, 1, false, false, true, "d, o, k, f")
}

SpecSetNamed(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupProperty, 4, KReg, KConst, KReg, KSlot, KNone, CNone, CAtom, CNone, CNone, SProp, FAll, 0, false, false, true, "o, k, v, f")
}

SpecGetKeyed(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupProperty, 4, KReg, KReg, KReg, KSlot, KNone, CNone, CNone, CNone, CNone, SKeyed, FAll, 1, false, false, true, "d, o, key, f")
}

SpecSetKeyed(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupProperty, 4, KReg, KReg, KReg, KSlot, KNone, CNone, CNone, CNone, CNone, SKeyed, FAll, 0, false, false, true, "o, key, v, f")
}

SpecGetPriv(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupProperty, 4, KReg, KReg, KReg, KSlot, KNone, CNone, CNone, CNone, CNone, SProp, FAll, 1, false, false, true, "d, o, n, f")
}

SpecSetPriv(op: Op, name: str): OpSpec {
    return FrameCells(Spec(op, name, GroupProperty, 4, KReg, KCap, KReg, KSlot, KNone, CNone, CNone, CNone, CNone, SProp, FAll, 0, false, false, true, "o, n, v, f"))
}

SpecGetGlob(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupProperty, 3, KReg, KConst, KSlot, KNone, KNone, CNone, CAtom, CNone, CNone, SProp, FAll, 1, false, false, true, "d, k, f")
}

SpecGetDyn(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupProperty, 4, KReg, KReg, KConst, KSlot, KNone, CNone, CNone, CAtom, CNone, SProp, FAll, 1, false, false, true, "d, env, k, f")
}

SpecSetDyn(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupProperty, 4, KReg, KConst, KReg, KSlot, KNone, CNone, CAtom, CNone, CNone, SProp, FAll, 0, false, false, true, "env, k, v, f")
}

SpecJmpCond(op: Op, name: str, can_throw: bool): OpSpec {
    return Spec(op, name, GroupControl, 2, KReg, KJump, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, can_throw, "s, o")
}

SpecSwitch(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupControl, 2, KReg, KConst, KNone, KNone, KNone, CNone, CSwitch, CNone, CNone, SNone, FAll, 0, false, false, false, "s, k")
}

SpecThrow(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupControl, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, true, false, true, "s")
}

SpecLdImmConst(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupControl, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, false, "d")
}

SpecThrowMsg(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupControl, 1, KIdx, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, "m")
}

SpecDefProp(op: Op, name: str): OpSpec {
    return Spec(op, name, GroupObject, 4, KReg, KReg, KReg, KImm, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, "o, key, fn, flags")
}

/// Single-source table of all 153 Spectrum base operations in canonical opcode order (0..152).
/// Verified at compile time against `Op`'s variants and discriminants in `spectrum.gens.Rows`.
export const OpSpecs: [OpCount]OpSpec = [
    // 0..21: defs/arith
    SpecBinArith(Op.Add, "Add"),
    SpecBinArith(Op.Sub, "Sub"),
    SpecBinArith(Op.Mul, "Mul"),
    SpecBinArith(Op.Div, "Div"),
    SpecBinArith(Op.Mod, "Mod"),
    SpecBinArith(Op.Exp, "Exp"),
    SpecBinArith(Op.BitAnd, "BitAnd"),
    SpecBinArith(Op.BitOr, "BitOr"),
    SpecBinArith(Op.BitXor, "BitXor"),
    SpecBinArith(Op.Shl, "Shl"),
    SpecBinArith(Op.Sar, "Sar"),
    SpecBinArith(Op.Shr, "Shr"),
    SpecUnArith(Op.Neg, "Neg"),
    SpecUnArith(Op.BitNot, "BitNot"),
    SpecUnArith(Op.Inc, "Inc"),
    SpecUnArith(Op.Dec, "Dec"),
    SpecUnArith(Op.ToNumber, "ToNumber"),
    SpecUnArith(Op.ToNumeric, "ToNumeric"),
    SpecConvThrow(Op.ToString, "ToString"),
    SpecConvThrow(Op.ToPropertyKey, "ToPropertyKey"),
    SpecUnPure(Op.Not, "Not", GroupArith),
    SpecUnPure(Op.TypeOf, "TypeOf", GroupArith),

    // 22..29: defs/compare
    SpecCmp(Op.Eq, "Eq", GroupCompare),
    SpecCmp(Op.StrictEq, "StrictEq", GroupCompare),
    SpecCmp(Op.Ne, "Ne", GroupCompare),
    SpecCmp(Op.StrictNe, "StrictNe", GroupCompare),
    SpecCmp(Op.Lt, "Lt", GroupCompare),
    SpecCmp(Op.Le, "Le", GroupCompare),
    SpecCmp(Op.Gt, "Gt", GroupCompare),
    SpecCmp(Op.Ge, "Ge", GroupCompare),

    // 30..37: defs/property
    SpecGetNamed(Op.GetNamed, "GetNamed"),
    SpecSetNamed(Op.SetNamed, "SetNamed"),
    SpecGetKeyed(Op.GetKeyed, "GetKeyed"),
    SpecSetKeyed(Op.SetKeyed, "SetKeyed"),
    SpecGetKeyed(Op.HasKeyed, "HasKeyed"),
    Spec(Op.DeleteKeyed, "DeleteKeyed", GroupProperty, 3, KReg, KReg, KReg, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, true, "d, o, key"),
    SpecCmp(Op.InstanceOf, "InstanceOf", GroupProperty),
    SpecCmp(Op.In, "In", GroupProperty),

    // 38..49: defs/control
    Spec(Op.Jmp, "Jmp", GroupControl, 1, KJump, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, true, false, false, "o"),
    SpecJmpCond(Op.JmpTrue, "JmpTrue", true),
    SpecJmpCond(Op.JmpFalse, "JmpFalse", true),
    SpecJmpCond(Op.JmpNullish, "JmpNullish", false),
    Spec(Op.Return, "Return", GroupControl, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, true, false, false, "s"),
    SpecThrow(Op.Throw, "Throw"),
    Spec(Op.LdConst, "LdConst", GroupControl, 2, KReg, KConst, KNone, KNone, KNone, CNone, CAny, CNone, CNone, SNone, FAll, 1, false, false, false, "d, k"),
    Spec(Op.Mov, "Mov", GroupControl, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, false, "d, s"),
    SpecLdImmConst(Op.LdUndef, "LdUndef"),
    SpecLdImmConst(Op.LdNull, "LdNull"),
    SpecLdImmConst(Op.LdTrue, "LdTrue"),
    SpecLdImmConst(Op.LdFalse, "LdFalse"),

    // 50..51: LdHole, LdInt
    SpecLdImmConst(Op.LdHole, "LdHole"),
    Spec(Op.LdInt, "LdInt", GroupControl, 2, KReg, KImm, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, false, "d, v"),

    // 52..53: AddImm, SubImm
    SpecBinImm(Op.AddImm, "AddImm"),
    SpecBinImm(Op.SubImm, "SubImm"),

    // 54..55: IsUndefOrNull, IsUndef
    SpecUnPure(Op.IsUndefOrNull, "IsUndefOrNull", GroupCompare),
    SpecUnPure(Op.IsUndef, "IsUndef", GroupCompare),

    // 56..60: JmpUndef..ReThrow
    SpecJmpCond(Op.JmpUndef, "JmpUndef", false),
    Spec(Op.Loop, "Loop", GroupControl, 2, KJump, KSlot, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SLoop, FAll, 0, true, true, true, "o, f"),
    SpecSwitch(Op.SwitchInt, "SwitchInt"),
    SpecSwitch(Op.SwitchStr, "SwitchStr"),
    SpecThrow(Op.ReThrow, "ReThrow"),

    // 61..83: GetNamedOpt..PushStaticScope (defs/property)
    SpecGetNamed(Op.GetNamedOpt, "GetNamedOpt"),
    SpecSetNamed(Op.DefineNamed, "DefineNamed"),
    SpecSetKeyed(Op.DefineKeyed, "DefineKeyed"),
    Spec(Op.DeleteNamed, "DeleteNamed", GroupProperty, 3, KReg, KReg, KConst, KNone, KNone, CNone, CNone, CAtom, CNone, SNone, FAll, 1, false, false, true, "d, o, k"),
    SpecGetPriv(Op.GetPrivate, "GetPrivate"),
    Spec(Op.SetPrivate, "SetPrivate", GroupProperty, 4, KReg, KReg, KReg, KSlot, KNone, CNone, CNone, CNone, CNone, SProp, FAll, 0, false, false, true, "o, n, v, f"),
    SpecSetPriv(Op.DefinePrivate, "DefinePrivate"),
    SpecGetPriv(Op.HasPrivate, "HasPrivate"),
    FrameCells(Spec(Op.GetSuper, "GetSuper", GroupProperty, 4, KReg, KConst, KReg, KSlot, KNone, CNone, CAtom, CNone, CNone, SProp, sem.FnMaskHomeObject, 1, false, false, true, "d, k, base, f")),
    FrameCells(Spec(Op.SetSuper, "SetSuper", GroupProperty, 4, KConst, KReg, KReg, KSlot, KNone, CAtom, CNone, CNone, CNone, SProp, sem.FnMaskHomeObject, 0, false, false, true, "k, v, base, f")),
    FrameCells(Spec(Op.GetSuperKeyed, "GetSuperKeyed", GroupProperty, 4, KReg, KReg, KReg, KSlot, KNone, CNone, CNone, CNone, CNone, SKeyed, sem.FnMaskHomeObject, 1, false, false, true, "d, key, base, f")),
    FrameCells(Spec(Op.SetSuperKeyed, "SetSuperKeyed", GroupProperty, 4, KReg, KReg, KReg, KSlot, KNone, CNone, CNone, CNone, CNone, SKeyed, sem.FnMaskHomeObject, 0, false, false, true, "key, v, base, f")),
    SpecGetGlob(Op.GetGlobal, "GetGlobal"),
    Spec(Op.SetGlobal, "SetGlobal", GroupProperty, 3, KConst, KReg, KSlot, KNone, KNone, CAtom, CNone, CNone, CNone, SProp, FAll, 0, false, false, true, "k, v, f"),
    SpecGetGlob(Op.TypeOfGlobal, "TypeOfGlobal"),
    Spec(Op.DeclareGlobals, "DeclareGlobals", GroupProperty, 1, KConst, KNone, KNone, KNone, KNone, CGlob, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, "k"),
    SpecGetDyn(Op.LdName, "LdName"),
    SpecGetDyn(Op.TypeOfName, "TypeOfName"),
    SpecGetDyn(Op.DeleteName, "DeleteName"),
    SpecSetDyn(Op.StName, "StName"),
    Spec(Op.PushWith, "PushWith", GroupProperty, 3, KReg, KReg, KReg, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, true, "d, o, outer"),
    Spec(Op.PushEvalScope, "PushEvalScope", GroupProperty, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, false, "d, outer"),
    Spec(Op.PushStaticScope, "PushStaticScope", GroupProperty, 4, KReg, KRun, KReg, KConst, KNone, CNone, CNone, CNone, CScope, SNone, FAll, 1, false, false, false, "d, cells, outer, k"),

    // 84..106: LdCapture..CallRuntime (defs/call)
    FrameCells(Spec(Op.LdCapture, "LdCapture", GroupCall, 2, KReg, KCap, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, false, "d, n")),
    FrameCells(Spec(Op.LdCell, "LdCell", GroupCall, 2, KReg, KCap, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, false, "d, n")),
    FrameCells(Spec(Op.StCell, "StCell", GroupCall, 2, KCap, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, false, "n, v")),
    FrameCells(Spec(Op.LdCellChecked, "LdCellChecked", GroupCall, 2, KReg, KCap, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, true, "d, n")),
    FrameCells(Spec(Op.StCellChecked, "StCellChecked", GroupCall, 2, KCap, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, "n, v")),
    Spec(Op.NewCell, "NewCell", GroupCall, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, true, "d, s"),
    Spec(Op.LdLocalCell, "LdLocalCell", GroupCall, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, false, "d, c"),
    Spec(Op.StLocalCell, "StLocalCell", GroupCall, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, false, "c, v"),
    Spec(Op.CheckTdz, "CheckTdz", GroupCall, 2, KReg, KConst, KNone, KNone, KNone, CNone, CAtom, CNone, CNone, SNone, FAll, 0, false, false, true, "s, k"),
    FrameCells(Spec(Op.CreateClosure, "CreateClosure", GroupCall, 3, KReg, KConst, KSlot, KNone, KNone, CNone, CFn, CNone, CNone, SAlloc, FAll, 1, false, false, false, "d, k, f")),
    FrameCells(Spec(Op.CreateArgs, "CreateArgs", GroupCall, 3, KReg, KImm, KRun, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskNonArrow & ~(sem.FnScript | sem.FnEval), 1, false, false, true, "d, mode, cells")),
    FrameCells(Spec(Op.CreateRest, "CreateRest", GroupCall, 2, KReg, KImm, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, false, "d, mode")),
    FrameCells(Spec(Op.BindThis, "BindThis", GroupCall, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskDerivedCtor, 1, false, false, true, "d, s")),
    FrameCells(Spec(Op.CoerceThis, "CoerceThis", GroupCall, 0, KNone, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskNonArrow, 0, false, false, true, "")),
    Spec(Op.Call, "Call", GroupCall, 5, KReg, KReg, KReg, KRun, KSlot, CNone, CNone, CNone, CNone, SCall, FAll, 1, false, false, true, "d, fn, this, args, f"),
    Spec(Op.CallUndefThis, "CallUndefThis", GroupCall, 4, KReg, KReg, KRun, KSlot, KNone, CNone, CNone, CNone, CNone, SCall, FAll, 1, false, false, true, "d, fn, args, f"),
    FrameCells(Spec(Op.CallSpread, "CallSpread", GroupCall, 5, KReg, KReg, KReg, KReg, KSlot, CNone, CNone, CNone, CNone, SCall, FAll, 1, false, false, true, "d, fn, this, arr, f")),
    Spec(Op.New, "New", GroupCall, 5, KReg, KReg, KReg, KRun, KSlot, CNone, CNone, CNone, CNone, SCall, FAll, 1, false, false, true, "d, fn, nt, args, f"),
    FrameCells(Spec(Op.NewSpread, "NewSpread", GroupCall, 5, KReg, KReg, KReg, KReg, KSlot, CNone, CNone, CNone, CNone, SCall, FAll, 1, false, false, true, "d, fn, nt, arr, f")),
    FrameCells(Spec(Op.SuperCall, "SuperCall", GroupCall, 4, KReg, KRun, KReg, KSlot, KNone, CNone, CNone, CNone, CNone, SCall, sem.FnMaskDerivedCtor, 1, false, false, true, "d, args, ctor, f")),
    FrameCells(Spec(Op.SuperCallSpread, "SuperCallSpread", GroupCall, 4, KReg, KReg, KReg, KSlot, KNone, CNone, CNone, CNone, CNone, SCall, sem.FnMaskDerivedCtor, 1, false, false, true, "d, arr, ctor, f")),
    Spec(Op.CallIntrinsic, "CallIntrinsic", GroupCall, 3, KReg, KIntr, KRun, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, true, "d, i, args"),
    Spec(Op.CallRuntime, "CallRuntime", GroupCall, 3, KReg, KIdx, KRun, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, true, "d, r, args"),

    // 107..120: NewObject..NewSharedStruct (defs/object)
    Spec(Op.NewObject, "NewObject", GroupObject, 3, KReg, KConst, KSlot, KNone, KNone, CNone, CBoil, CNone, CNone, SAlloc, FAll, 1, false, false, false, "d, k, f"),
    Spec(Op.NewArray, "NewArray", GroupObject, 3, KReg, KConst, KSlot, KNone, KNone, CNone, CBoil, CNone, CNone, SAlloc, FAll, 1, false, false, false, "d, k, f"),
    Spec(Op.NewArrayFromRun, "NewArrayFromRun", GroupObject, 3, KReg, KRun, KSlot, KNone, KNone, CNone, CNone, CNone, CNone, SAlloc, FAll, 1, false, false, false, "d, elems, f"),
    Spec(Op.SpreadInto, "SpreadInto", GroupObject, 3, KReg, KReg, KSlot, KNone, KNone, CNone, CNone, CNone, CNone, SAlloc, FAll, 1, false, false, true, "d, s, f"),
    Spec(Op.CopyDataProps, "CopyDataProps", GroupObject, 3, KReg, KReg, KRun, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, true, "d, s, excl"),
    Spec(Op.NewRegExp, "NewRegExp", GroupObject, 2, KReg, KConst, KNone, KNone, KNone, CNone, CRegexp, CNone, CNone, SNone, FAll, 1, false, false, true, "d, k"),
    Spec(Op.GetTemplateObject, "GetTemplateObject", GroupObject, 2, KReg, KConst, KNone, KNone, KNone, CNone, CTpl, CNone, CNone, SNone, FAll, 1, false, false, false, "d, k"),
    FrameCells(Spec(Op.CreateClass, "CreateClass", GroupObject, 4, KReg, KConst, KReg, KConst, KNone, CNone, CFn, CNone, CClass, SNone, FAll, 1, false, false, true, "d, ctor, parent, k")),
    SpecDefProp(Op.DefineMethod, "DefineMethod"),
    SpecDefProp(Op.DefineGetter, "DefineGetter"),
    SpecDefProp(Op.DefineSetter, "DefineSetter"),
    Spec(Op.SetFunctionName, "SetFunctionName", GroupObject, 3, KReg, KReg, KImm, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, "fn, name, prefix"),
    Spec(Op.CreateSharedStruct, "CreateSharedStruct", GroupObject, 2, KReg, KConst, KNone, KNone, KNone, CNone, CStruct, CNone, CNone, SNone, FAll, 1, false, false, true, "d, k"),
    Spec(Op.NewSharedStruct, "NewSharedStruct", GroupObject, 4, KReg, KReg, KRun, KSlot, KNone, CNone, CNone, CNone, CNone, SAlloc, FAll, 1, false, false, true, "d, s, args, f"),

    // 121..127: GetIterator..ForInNext (defs/iteration)
    Spec(Op.GetIterator, "GetIterator", GroupIteration, 3, KReg, KReg, KSlot, KNone, KNone, CNone, CNone, CNone, CNone, SIter, FAll, 1, false, false, true, "rec, o, f"),
    Spec(Op.GetAsyncIterator, "GetAsyncIterator", GroupIteration, 3, KReg, KReg, KSlot, KNone, KNone, CNone, CNone, CNone, CNone, SIter, FAll, 1, false, false, true, "rec, o, f"),
    Spec(Op.IterNext, "IterNext", GroupIteration, 3, KReg, KReg, KSlot, KNone, KNone, CNone, CNone, CNone, CNone, SIter, FAll, 1, false, false, true, "d, rec, f"),
    Spec(Op.IterClose, "IterClose", GroupIteration, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, "rec"),
    Spec(Op.IterCloseQuiet, "IterCloseQuiet", GroupIteration, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, false, "rec"),
    Spec(Op.ForInPrepare, "ForInPrepare", GroupIteration, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, true, "st, o"),
    Spec(Op.ForInNext, "ForInNext", GroupIteration, 4, KReg, KReg, KJump, KSlot, KNone, CNone, CNone, CNone, CNone, SIter, FAll, 1, false, false, true, "d, st, o, f"),

    // 128..133: GenStart..AsyncThrow (defs/generator)
    FrameCells(Spec(Op.GenStart, "GenStart", GroupGenerator, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskGenOrAsync, 1, false, false, false, "d")),
    FrameCells(Spec(Op.Yield, "Yield", GroupGenerator, 3, KReg, KReg, KIdx, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskGenerator, 1, false, false, true, "d, s, i")),
    FrameCells(Spec(Op.Await, "Await", GroupGenerator, 3, KReg, KReg, KIdx, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskAsync, 1, false, false, true, "d, s, i")),
    FrameCells(Spec(Op.GenResumeMode, "GenResumeMode", GroupGenerator, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskGenOrAsync, 3, false, false, false, "mode, val")),
    FrameCells(Spec(Op.AsyncReturn, "AsyncReturn", GroupGenerator, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskAsyncFn, 0, true, false, false, "s")),
    FrameCells(Spec(Op.AsyncThrow, "AsyncThrow", GroupGenerator, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskAsyncFn, 0, true, false, true, "s")),

    // 134..137: GetPending, SwitchCompletion, AddDisposable, DisposeResources (defs/control)
    Spec(Op.GetPending, "GetPending", GroupControl, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 3, false, false, false, "kind, val"),
    // Not a terminator: a normal completion falls through.
    Spec(Op.SwitchCompletion, "SwitchCompletion", GroupControl, 3, KReg, KReg, KConst, KNone, KNone, CNone, CNone, CSwitch, CNone, SNone, FAll, 0, false, false, true, "kind, val, k"),
    Spec(Op.AddDisposable, "AddDisposable", GroupControl, 4, KReg, KReg, KImm, KSlot, KNone, CNone, CNone, CNone, CNone, SCall, FAll, 0, false, false, true, "stack, v, hint, f"),
    Spec(Op.DisposeResources, "DisposeResources", GroupControl, 3, KReg, KReg, KReg, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, "stack, kind, val"),

    // 138..141: LdModuleVar..DynamicImport (defs/module)
    FrameCells(Spec(Op.LdModuleVar, "LdModuleVar", GroupModule, 2, KReg, KIdx, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskModule, 1, false, false, true, "d, n")),
    FrameCells(Spec(Op.StModuleVar, "StModuleVar", GroupModule, 2, KReg, KIdx, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskModule, 0, false, false, false, "s, n")),
    FrameCells(Spec(Op.ImportMeta, "ImportMeta", GroupModule, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskModule, 1, false, false, false, "d")),
    FrameCells(Spec(Op.DynamicImport, "DynamicImport", GroupModule, 4, KReg, KReg, KReg, KImm, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, true, "d, spec, opts, phase")),

    // 142: ToObject (defs/arith)
    SpecConvThrow(Op.ToObject, "ToObject"),

    // 143..148: ThrowConstAssign..Nop (defs/control)
    SpecThrowMsg(Op.ThrowConstAssign, "ThrowConstAssign"),
    SpecThrowMsg(Op.ThrowTypeError, "ThrowTypeError"),
    SpecThrowMsg(Op.ThrowReferenceError, "ThrowReferenceError"),
    FrameCells(Spec(Op.Debugger, "Debugger", GroupControl, 0, KNone, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, "")),
    Spec(Op.Break, "Break", GroupControl, 0, KNone, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, ""),
    Spec(Op.Nop, "Nop", GroupControl, 0, KNone, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, false, ""),

    // 149..151: LdCallee, LdLocalCellChecked, StLocalCellChecked (defs/call)
    FrameCells(Spec(Op.LdCallee, "LdCallee", GroupCall, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskNonArrow, 1, false, false, false, "d")),
    Spec(Op.LdLocalCellChecked, "LdLocalCellChecked", GroupCall, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, true, "d, c"),
    Spec(Op.StLocalCellChecked, "StLocalCellChecked", GroupCall, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, "c, v"),

    // 152: InitGlobalLexical (defs/property)
    Spec(Op.InitGlobalLexical, "InitGlobalLexical", GroupProperty, 2, KConst, KReg, KNone, KNone, KNone, CAtom, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, "k, v"),

    // 153..155: LdNewTarget, CallEval, CallEvalSpread (defs/call)
    FrameCells(Spec(Op.LdNewTarget, "LdNewTarget", GroupCall, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 1, false, false, false, "d")),
    FrameCells(Spec(Op.CallEval, "CallEval", GroupCall, 5, KReg, KReg, KReg, KRun, KSlot, CNone, CNone, CNone, CNone, SCall, FAll, 1, false, false, true, "d, fn, env, args, f")),
    FrameCells(Spec(Op.CallEvalSpread, "CallEvalSpread", GroupCall, 5, KReg, KReg, KReg, KReg, KSlot, CNone, CNone, CNone, CNone, SCall, FAll, 1, false, false, true, "d, fn, env, arr, f")),

    // 156: DeleteGlobal (defs/property)
    Spec(Op.DeleteGlobal, "DeleteGlobal", GroupProperty, 2, KReg, KConst, KNone, KNone, KNone, CNone, CAtom, CNone, CNone, SNone, FAll, 1, false, false, true, "d, k"),

    // 157: SetProtoLiteral (defs/object)
    Spec(Op.SetProtoLiteral, "SetProtoLiteral", GroupObject, 2, KReg, KReg, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, "o, v"),

    // 158: WithBaseObject (defs/property)
    Spec(Op.WithBaseObject, "WithBaseObject", GroupProperty, 5, KReg, KReg, KReg, KConst, KSlot, CNone, CNone, CNone, CAtom, SProp, FAll, 3, false, false, true, "fn, this, env, k, f"),
    // Append operations so existing bytecode retains its opcode assignments.
    SpecGetDyn(Op.ResolveName, "ResolveName"),
    SpecGetDyn(Op.LdResolvedName, "LdResolvedName"),
    SpecSetDyn(Op.StResolvedName, "StResolvedName"),
    Spec(Op.CheckIterResult, "CheckIterResult", GroupIteration, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, FAll, 0, false, false, true, "result"),
    FrameCells(Spec(Op.YieldResult, "YieldResult", GroupGenerator, 3, KReg, KReg, KIdx, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnGenerator, 1, false, false, true, "d, result, i")),
    FrameCells(Spec(Op.LdSuperBase, "LdSuperBase", GroupProperty, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskHomeObject, 1, false, false, true, "d")),
    FrameCells(Spec(Op.LdSuperConstructor, "LdSuperConstructor", GroupCall, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskDerivedCtor, 1, false, false, true, "d")),
    Spec(Op.NewPrivateName, "NewPrivateName", GroupProperty, 2, KReg, KConst, KNone, KNone, KNone, CNone, CAtom, CNone, CNone, SNone, FAll, 1, false, false, true, "d, name"),
    FrameCells(Spec(Op.ModuleBody, "ModuleBody", GroupModule, 1, KReg, KNone, KNone, KNone, KNone, CNone, CNone, CNone, CNone, SNone, sem.FnMaskModule, 0, false, false, true, "env")),
    Spec(Op.InitEvalFunction, "InitEvalFunction", GroupProperty, 4, KReg, KConst, KReg, KSlot, KNone, CNone, CAtom, CNone, CNone, SProp, sem.FnEval, 0, false, false, true, "env, k, v, f"),
]

BuildAllOps(): [OpCount]Op {
    var out: [OpCount]Op = [Op.Add; OpCount]
    for i in 0..OpCount {
        out[i] = OpSpecs[i].op
    }
    return out
}

/// All 153 base operations in canonical opcode order (0..152), derived from `OpSpecs`.
export const AllOps: [OpCount]Op = BuildAllOps()

/// Returns the 0-based opcode byte for op (0..152).
export OpCode(op: Op): u8 {
    return u8(op)
}

/// Returns the single-source `OpSpec` for `op`.
export OpSpecOf(op: Op): OpSpec {
    return OpSpecs[Cast[int](u8(op))]
}

/// Returns the group id for op (GroupArith..GroupModule).
export OpGroup(op: Op): int {
    return OpSpecs[Cast[int](u8(op))].meta.group
}

/// Returns the canonical specification name of op.
export OpName(op: Op): str {
    return OpSpecs[Cast[int](u8(op))].meta.name
}

/// Returns the Lumen operand, constant, slot, function-kind, and disassembly metadata for op.
export OpMetaOf(op: Op): sem.OpMeta {
    return OpSpecs[Cast[int](u8(op))].meta
}

/// Returns true iff operand 0 of `op` is a destination register written by the instruction (`(write_mask & 1) != 0`).
export OpHasDest(op: Op): bool {
    return OpSpecs[Cast[int](u8(op))].has_dest
}

/// Returns true iff `op` dispatches through a switch-table constant (`SwitchInt`, `SwitchStr`, `SwitchCompletion`).
export OpIsSwitch(op: Op): bool {
    return OpSpecs[Cast[int](u8(op))].is_switch
}

/// Returns true iff `op` carries a relative `Jump` operand.
export OpHasJump(op: Op): bool {
    return OpSpecs[Cast[int](u8(op))].has_jump
}

/// Returns true iff `op` ends a basic block (`is_terminator || is_switch || has_jump`).
export OpEndsBlock(op: Op): bool {
    return OpSpecs[Cast[int](u8(op))].ends_block
}

/// Returns true iff control may fall through past `op` to the next instruction (`!is_terminator`).
export OpFallsThrough(op: Op): bool {
    return OpSpecs[Cast[int](u8(op))].falls_through
}

/// Decodes a bytecode opcode byte into Op, or none if outside the base opcode range.
export OpFromCode(code: u8): ?Op {
    idx := Cast[int](code)
    if idx < 0 || idx >= OpCount {
        return none
    }
    return some(OpSpecs[idx].op)
}

/// Counts the number of operations in group g.
export GroupCount(group: int): int {
    var n: int = 0
    for spec in OpSpecs {
        if spec.meta.group == group {
            n = n + 1
        }
    }
    return n
}
