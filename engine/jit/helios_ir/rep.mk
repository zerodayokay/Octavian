// Why: IR lowering, representation selection, and register allocation need exact
// machine value kinds, register classes, and op-table operand matching predicates.
// What: Rep (10 variants), RepCount, RegClass, RepSpec, and Rep helpers.
// How: distinguishes tagged JS values, unboxed scalars, cage indices, raw addresses,
// and SIMD vectors, mapping each to its register class and GC stack-map requirement.

/// The machine representation of a node's value (`Vec` for O2 SIMD vectors, `None` for
/// nodes that define nothing such as stores, checks, and terminators).
export enum Rep: u8 {
    /// A full NaN-boxed value word; general register.
    Tagged
    /// An untagged 32-bit signed integer; general register.
    Int32
    /// An untagged 32-bit unsigned integer; general register.
    Uint32
    /// An untagged double; XMM register.
    Float64
    /// A branch condition or JavaScript boolean, 0 or 1; general register.
    Bit
    /// A cage index of a known object kind; general register, reference-typed.
    Index32
    /// A raw word (lengths, offsets, data-cage offsets); general register.
    Word64
    /// A decoded address; general register, never live across a safepoint.
    Addr
    /// A 128- or 256-bit lane vector of Helios O2's vectorizer; XMM or YMM register.
    /// Lane layout is carried by the node's `Lanes` immediate.
    Vec
    /// No value.
    None
}

/// Number of `Rep` variants (tags 0 to RepCount - 1 are contiguous).
export const RepCount: int = 10

/// The register class a representation is allocated in.
export enum RegClass: u8 {
    /// Allocatable general registers (`rax`..`r13`, excluding reserved registers).
    General
    /// Allocatable vector registers (`xmm0`..`xmm14`, excluding scratch `xmm15`).
    Xmm
    /// A node with no value takes no register.
    None
}

/// The register class of `self`.
export Rep.Class(self): RegClass {
    return match self {
        .Float64 | .Vec { RegClass.Xmm }
        .None { RegClass.None }
        _ { RegClass.General }
    }
}

/// True for a representation whose value may be a reference that a stack map must name: a value word or a cage
/// index.
export Rep.IsReference(self): bool {
    return match self {
        .Tagged | .Index32 { true }
        _ { false }
    }
}

/// The short name the text form prints for `self` (`T`, `I32`, `U32`, `F64`, `B`, `X`, `W`, `A`, `V`, `-`).
export Rep.Name(self): str {
    return match self {
        .Tagged { "T" }
        .Int32 { "I32" }
        .Uint32 { "U32" }
        .Float64 { "F64" }
        .Bit { "B" }
        .Index32 { "X" }
        .Word64 { "W" }
        .Addr { "A" }
        .Vec { "V" }
        .None { "-" }
    }
}

/// The representation whose `Name` is `s`, or none.
export RepFromName(s: str): ?Rep {
    for i in 0..RepCount {
        r := Cast[Rep](Trunc[u8](i))
        if r.Name() == s {
            return some(r)
        }
    }
    return none
}

/// What the op table says a node's operand or result representation is.
export enum RepSpec: u8 {
    /// Exactly `Rep.Tagged`.
    Tagged
    /// Exactly `Rep.Int32`.
    Int32
    /// Exactly `Rep.Uint32`.
    Uint32
    /// Exactly `Rep.Float64`.
    Float64
    /// Exactly `Rep.Bit`.
    Bit
    /// Exactly `Rep.Index32`.
    Index32
    /// Exactly `Rep.Word64`.
    Word64
    /// Exactly `Rep.Addr`.
    Addr
    /// Exactly `Rep.Vec`.
    Vec
    /// Exactly `Rep.None` (a result only).
    None
    /// The node's own result representation (a phi's inputs, `Select`'s arms, `Copy`).
    Out
    /// Any representation but `None`, chosen per node (a load's result, a runtime call's operands).
    Any
}

/// True when a value of representation `r` satisfies `self` for a node whose result representation is `out`.
export RepSpec.Accepts(self, r: Rep, out: Rep): bool {
    return match self {
        .Tagged { r == Rep.Tagged }
        .Int32 { r == Rep.Int32 }
        .Uint32 { r == Rep.Uint32 }
        .Float64 { r == Rep.Float64 }
        .Bit { r == Rep.Bit }
        .Index32 { r == Rep.Index32 }
        .Word64 { r == Rep.Word64 }
        .Addr { r == Rep.Addr }
        .Vec { r == Rep.Vec }
        .None { r == Rep.None }
        .Out { r == out && r != Rep.None }
        .Any { r != Rep.None }
    }
}
