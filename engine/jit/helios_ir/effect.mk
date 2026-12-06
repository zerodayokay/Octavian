// Why: Helios IR passes and verifiers need shared representations for side effects,
// call capabilities, guard checks, value tags, SIMD lane shapes, and memory alias sets.
// What: Effect, CallMay*, Store*/LoadSharedMem flags, CheckKind, TagKind, CmpCode,
// Lanes, and LocSet (with alias helpers such as TypedArrays and ForElementsKind).
// How: effect metadata is packed into small enums and a 64-bit LocSet bitmask so
// alias checks are single bitwise ANDs and conservative defaults cover unknown calls.

/// A node's effect class. The payload of each class lives in the node: the location set of `Read` and
/// `Write` (and the may-write set of `Call`), the call flags of `Call`, the check kind of `Check`.
export enum Effect: u8 {
    /// No memory access and cannot leave the code (when the op is pure).
    Pure
    /// Reads the abstract locations of the node's set.
    Read
    /// Writes the abstract locations of the node's set.
    Write
    /// Allocates in the nursery; a safepoint on the slow path.
    Alloc
    /// Calls out of the code, with the node's flags; writes the node's set and every typed-array class.
    Call
    /// May exit eagerly, with the node's check kind and frame state.
    Check
}

/// Number of `Effect` variants.
export const EffectCount: int = 6

/// The text form's name of `self`.
export Effect.Name(self): str {
    return match self {
        .Pure { "Pure" }
        .Read { "Read" }
        .Write { "Write" }
        .Alloc { "Alloc" }
        .Call { "Call" }
        .Check { "Check" }
    }
}

/// The effect whose `Name` is `s`, or none.
export EffectFromName(s: str): ?Effect {
    for i in 0..EffectCount {
        e := Cast[Effect](Trunc[u8](i))
        if e.Name() == s {
            return some(e)
        }
    }
    return none
}

/// Call flag: the call may collect (a safepoint). The bits mirror oct_front.spectrum's effect bits
/// (`EffMayCollect`, `EffMayThrow`, `EffMayRunScript`, `EffMayBreakAssumption`) at positions of their own.
export const CallMayCollect: u8 = 1 << 0
/// Call flag: the call may return the EXC or TERM sentinel.
export const CallMayThrow: u8 = 1 << 1
/// Call flag: the call may run script.
export const CallMayRunScript: u8 = 1 << 2
/// Call flag: the call may break an assumption, so a post-call check follows it.
export const CallMayBreakAssumption: u8 = 1 << 3
/// Every call flag: conservative default for generic or unknown calls.
export const CallAll: u8 = CallMayCollect | CallMayThrow | CallMayRunScript | CallMayBreakAssumption

/// Store flag (the flags byte of a `Write` node): the store writes a reference and takes a write barrier.
export const StoreBarrier: u8 = 1 << 0
/// Store flag: an initializing store into an object allocated in this code with no intervening safepoint,
/// allowing the write barrier to be skipped.
export const StoreInit: u8 = 1 << 1
/// Store flag: writes to a `SharedStruct` or `SharedArray` slot and requires a dominating value-shareability
/// guard. Uses bit 4 so `flags` never overlaps `CallMay*` bits 0..3 (`CheckAssume`).
export const StoreSharedStruct: u8 = 1 << 4
/// Load flag: reads from shared memory (`SharedStruct` / `SharedArray` / `SharedArrayBuffer`) subject to
/// no-duplication and seq-cst barrier rules. Uses bit 5 so `flags` never overlaps `CallMay*` bits 0..3.
export const LoadSharedMem: u8 = 1 << 5

/// The kind of a `Check` node or an `Exit` terminator: a feedback ledger bit position (`TierUp` is not a guard).
/// Used by `Check` nodes, guards, and `Exit` terminators.
export enum CheckKind: u8 {
    /// The value is an int32.
    Int32
    /// The value is a number.
    Number
    /// The value is a string.
    String
    /// The value is a symbol.
    Symbol
    /// The value is a BigInt.
    BigInt
    /// The value is an object.
    Object
    /// The shape id is one of one to four ids.
    Shape
    /// The elements kind byte equals the expected kind.
    ElementsKind
    /// `0 <= i < length`, unsigned.
    Bounds
    /// Not the hole special.
    NotHole
    /// Int32 arithmetic did not overflow (and, for division and modulus, gave an exact int32).
    NoOverflow
    /// The int32 result is not minus zero.
    NotMinusZero
    /// The closure's function index equals a constant.
    Function
    /// The closure's realm equals `cx.realm`.
    SameRealm
    /// A typed array's buffer is attached and its length unchanged.
    NotDetached
    /// A native wrapper's brand id lies in `[lo, hi]`.
    BrandRange
    /// A Spectrum case the site has not seen.
    CaseMiss
    /// An IC stub the site has not seen.
    IcMiss
    /// Never true: a block whose bytecode never ran.
    Unreached
    /// A hoisted check failed in a preheader.
    Hoist
    /// Tier-up back-edge exit; not a guard and sets no ledger bit.
    TierUp
}

/// Number of `CheckKind` variants.
export const CheckKindCount: int = 21

/// The text form's name of `self`.
export CheckKind.Name(self): str {
    return match self {
        .Int32 { "Int32" }
        .Number { "Number" }
        .String { "String" }
        .Symbol { "Symbol" }
        .BigInt { "BigInt" }
        .Object { "Object" }
        .Shape { "Shape" }
        .ElementsKind { "ElementsKind" }
        .Bounds { "Bounds" }
        .NotHole { "NotHole" }
        .NoOverflow { "NoOverflow" }
        .NotMinusZero { "NotMinusZero" }
        .Function { "Function" }
        .SameRealm { "SameRealm" }
        .NotDetached { "NotDetached" }
        .BrandRange { "BrandRange" }
        .CaseMiss { "CaseMiss" }
        .IcMiss { "IcMiss" }
        .Unreached { "Unreached" }
        .Hoist { "Hoist" }
        .TierUp { "TierUp" }
    }
}

/// The check kind whose `Name` is `s`, or none.
export CheckKindFromName(s: str): ?CheckKind {
    for i in 0..CheckKindCount {
        k := Cast[CheckKind](Trunc[u8](i))
        if k.Name() == s {
            return some(k)
        }
    }
    return none
}

/// The value classes `TagTest` and `CheckTag` test (the immediate of both) over NaN-boxed tags.
export enum TagKind: u8 {
    /// An int32 value word.
    Int32
    /// A double value word (a number that is not an int32 word).
    Double
    /// An int32 or a double.
    Number
    /// A string reference.
    String
    /// A symbol reference.
    Symbol
    /// A BigInt reference.
    BigInt
    /// An object reference.
    Object
    /// `undefined`.
    Undefined
    /// `null`.
    Null
    /// `undefined` or `null`.
    Nullish
    /// `true` or `false`.
    Boolean
    /// The hole special.
    Hole
    /// The EXC or TERM sentinel.
    Sentinel
    /// The TERM sentinel.
    Term
    /// Any cage reference (object, string, symbol, BigInt).
    Reference
}

/// Number of `TagKind` variants.
export const TagKindCount: int = 15

/// A comparison code: the immediate of `Refine` (on the node's path, `x <code> y` holds).
export enum CmpCode: u8 {
    /// Equal.
    Eq
    /// Not equal.
    Ne
    /// Signed less than.
    Lt
    /// Signed less than or equal.
    Le
    /// Signed greater than.
    Gt
    /// Signed greater than or equal.
    Ge
    /// Unsigned less than.
    ULt
    /// Unsigned less than or equal.
    ULe
}

/// The lane shape of a vector op (the immediate of every `Vec*` op).
export enum Lanes: u8 {
    /// Four int32 lanes (SSE2).
    I32x4
    /// Eight int32 lanes (`v3`).
    I32x8
    /// Two double lanes.
    F64x2
    /// Four double lanes.
    F64x4
    /// Four float lanes.
    F32x4
    /// Eight float lanes.
    F32x8
    /// Sixteen byte lanes.
    U8x16
    /// Thirty-two byte lanes.
    U8x32
}

/// An abstract location set: a 64-bit set of location classes, so union is bitwise OR and may-alias is AND.
/// Classes: bits 0 to 31 are field classes, a hash of (shape family, field offset); bits 32 to 43 the elements of
/// the non-typed elements kinds (kinds 0 to 11); bits 44 to 55 the typed-array views (kinds 12
/// to 23; bit 56 the realm's global cells; bit 57 array lengths; bit 58 buffer state (detach and resize); bit 59 the
/// Lumen frame's cells (`OsrValue`). Two distinct fields may share a class, which only loses precision: may-alias
/// stays sound. The empty set names immutable memory (string contents, shapes), which no write reaches.
///
/// Soundness needs one class per location: two accesses of one word under classes that do not alias are a missed
/// alias, a miscompile in load forwarding. So every access of a location takes the class the rule below gives it,
/// whatever the access's own shape knowledge:
///   - a header word of word 0 or word 1 (the shape id at byte 0, the kind byte at 4, the elements and overflow
///     references at 8 and 12) is in every shape family: it takes family 0, `Field(0, offset)`;
///   - an elements store's length takes `Lengths`, never a field class; a typed array's attachment and length
///     `BufferState`;
///   - elements take `Elements(kind)`, which covers every kind that shares the store's layout, and typed-array data
///     every typed class (views of two kinds may share one buffer);
///   - memory with no class of its own (validity cells, the dependency byte, trusted tables) keeps `Unknown`.
/// A `Call` and an `Atomic` node write every typed-array class whatever their sets say, since no buffer is proved
/// unshared: a pass reads a call's set as `locs.Union(TypedArrays())`.
export struct LocSet {
    /// The class bits.
    export bits: u64
}

/// The empty set: immutable memory.
export LocSet.Empty(): LocSet {
    return LocSet(bits: 0)
}

/// Every location ("unknown").
export LocSet.Unknown(): LocSet {
    return LocSet(bits: 0xFFFF_FFFF_FFFF_FFFF)
}

/// The class of the field at byte `offset` of objects of shape family `family`; a header word takes family 0 (see
/// the type's rule).
export LocSet.Field(family: u32, offset: u32): LocSet {
    // Fibonacci hashing of the pair onto 32 classes; the multiplies wrap by design.
    h := (u64(family) *% 0x9E37_79B9_7F4A_7C15) ^ (u64(offset) *% 0xC2B2_AE3D_27D4_EB4F)
    return LocSet(bits: u64(1) << (h >> 59))
}

/// The elements an access of elements kind `kind` may touch: for a lattice kind (0 to 7) both packed and holey
/// variants of its cell type (since a store transitions between them in place); for
/// Dictionary, MappedArguments, StringWrapper and None (8 to 11) the kind's own class; for a typed kind (12 to 23)
/// every typed-array class (since views of two kinds may share one buffer); any other kind every elements and
/// view class.
export LocSet.Elements(kind: u8): LocSet {
    if kind < 8 {
        return LocSet(bits: u64(3) << (32 + u64(kind & 6)))
    }
    if kind < 12 {
        return LocSet(bits: u64(1) << (32 + u64(kind)))
    }
    if kind < 24 {
        return LocSet.TypedArrays()
    }
    return LocSet(bits: 0x00FF_FFFF_0000_0000)
}

/// Every typed-array view class (kinds 12 to 23).
export LocSet.TypedArrays(): LocSet {
    return LocSet(bits: 0x00FF_F000_0000_0000)
}

/// The realm's global cells.
export LocSet.Globals(): LocSet {
    return LocSet(bits: u64(1) << 56)
}

/// Array lengths.
export LocSet.Lengths(): LocSet {
    return LocSet(bits: u64(1) << 57)
}

/// Buffer state: a typed array's attachment and length (detach, resize).
export LocSet.BufferState(): LocSet {
    return LocSet(bits: u64(1) << 58)
}

/// The Lumen frame's cells.
export LocSet.Frame(): LocSet {
    return LocSet(bits: u64(1) << 59)
}

/// The union of `self` and `other`.
export LocSet.Union(self, other: LocSet): LocSet {
    return LocSet(bits: self.bits | other.bits)
}

/// True when an access to `self` may touch a location of `other`.
export LocSet.MayAlias(self, other: LocSet): bool {
    return (self.bits & other.bits) != 0
}

/// True when `self` names no location.
export LocSet.IsEmpty(self): bool {
    return self.bits == 0
}

/// True when `self` is every location.
export LocSet.IsUnknown(self): bool {
    return self.bits == 0xFFFF_FFFF_FFFF_FFFF
}
