// Why: Centralizes the interpreter dispatch shape constants shared between bytecode execution and code generation.
// What: `Layer`, `DispatchShape` (`S`, `T4`, `T4p`, `T6`), `DispatchS`, `DispatchT4`, `DispatchT4p`, `DispatchT6`, `DefaultDispatch`, and `DefaultDispatchId`.
// How: Defaults to `DispatchShape.T4`, matching the `$pnone` (`preserve_nonecc`) tail-call threaded dispatch shape.

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1
}

/// Ray interpreter dispatch shape.
export enum DispatchShape {
    /// Switch/match loop shape S.
    S
    /// Tail-call threaded 4-argument shape T4 (h, cx, fp, pc).
    T4
    /// Tail-call threaded 4-argument shape T4p (preserve_nonecc variant).
    T4p
    /// Tail-call threaded 6-argument shape T6.
    T6
}

/// Integer identifier for dispatch shape S, used as a generator argument.
export const DispatchS: int = 0

/// Integer identifier for dispatch shape T4, used as a generator argument.
export const DispatchT4: int = 1

/// Integer identifier for dispatch shape T4p, used as a generator argument.
export const DispatchT4p: int = 2

/// Integer identifier for dispatch shape T6, used as a generator argument.
export const DispatchT6: int = 3

/// Default Ray dispatch shape: Mk 0.9 `$pnone` (`preserve_nonecc`) threaded `become` dispatch.
export const DefaultDispatch: DispatchShape = DispatchShape.T4

/// Default Ray dispatch shape integer id for generated code.
export const DefaultDispatchId: int = DispatchT4
