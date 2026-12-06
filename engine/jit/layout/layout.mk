// Why: Defines the `oct_jit.layout` module entry point and non-panicking `CompileError` error type shared across all JIT layers.
// What: `Layer`, `CompileErrorKind` (`Internal`, `CodeSpace`, `Reach`, `Verify`, `Limit`, `Unsupported`), and `CompileError` constructors.
// How: Centralizes every byte offset and structure size read by `masm_x64`, `masm`, `icc`, Glint, and Helios in sibling files (`cx.mk`, `frames.mk`, `cells.mk`, `tables.mk`, `realm.mk`) derived from owner `mem.OffsetOf`/`SizeOf` constants.

import oct_front.lumen
import oct_heap.cx

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + lumen.Layer() + cx.Layer()
}

/// Failure reason carried by CompileError.
export enum CompileErrorKind {
    /// Internal compiler invariant or table bounds check failed.
    Internal
    /// Executable code space remained exhausted after code GC.
    CodeSpace
    /// A rel32 relocation target was out of reach.
    Reach
    /// The IR verifier rejected a compiled function.
    Verify
    /// A per-compile limit was passed: the compile's arena is exhausted, or a compiler budget limit
    /// (IR nodes, arena bytes, time) was reached; the function stays in its tier.
    Limit
    /// A pass refuses its input by design (an operation or shape it does not compile); the function stays in its
    /// tier.
    Unsupported
}

/// Non-panicking error returned by JIT compilers and installers in `CompileError!T`.
export error CompileError(kind: CompileErrorKind)

/// Constructs a CompileError with kind Internal.
export CompileError.Internal(): CompileError {
    return CompileError(kind: CompileErrorKind.Internal)
}

/// Constructs a CompileError with kind CodeSpace.
export CompileError.CodeSpace(): CompileError {
    return CompileError(kind: CompileErrorKind.CodeSpace)
}

/// Constructs a CompileError with kind Reach.
export CompileError.Reach(): CompileError {
    return CompileError(kind: CompileErrorKind.Reach)
}

/// Constructs a CompileError with kind Verify.
export CompileError.Verify(): CompileError {
    return CompileError(kind: CompileErrorKind.Verify)
}
