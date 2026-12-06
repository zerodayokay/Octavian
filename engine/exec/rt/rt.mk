// Why: Defines the `Rt` namespace struct, `Fallback` sentinel word, `Layer` witness, and basic code-reading/debug stubs.
// What: `Layer`, `Fallback`, `IsFallback`, `Rt`, `Rt.ReadCodeByte`, and `Rt.DebugBreak`.
// How: Provides the `$rt` receiver spliced into Spectrum-generated Ray dispatch arms; `Fallback` sits below `word.Exc` in the reserved `0xFFFF` tag space.

import builtins
import oct_heap.cx
import oct_heap.word
import runtime

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer() + runtime.Layer()
}

/// Sentinel word returned by stub `Rt` helpers so generated Ray arms run their fallback path.
/// Sits in the reserved 0xFFFF tag space below word.Exc (0xFFFF_FFFF_FFFF_FFFE).
export const Fallback: word.Value = 0xFFFF_FFFF_FFFF_FFFD

/// Returns `true` iff `w` is the `Fallback` sentinel.
export IsFallback(w: word.Value): bool {
    return w == Fallback
}

/// Runtime helper namespace spliced into Spectrum consumers as `$rt.$fn(...)`.
/// Every static method matches one row of `oct_front.spectrum/sem.RtEffects` (184 entries), and each fallback and
/// runtime call has the form its Row gives it, value or frame (`oct_front.spectrum` generator forms).
export struct Rt {}

/// The byte at `pc` of `code`, the running frame's verified code array as Ray's loop holds it ( 4.1.1,
/// ); 0xFF, which is no opcode, past the code. A checked read for slow paths: T4's per-dispatch read is the
/// perimeter's unchecked bytecode reader, not this one.
export Rt.ReadCodeByte(code: []u8, pc: u32): u8 {
    b := code.Get(Cast[int](pc)) else {
        return 0xFF
    }
    return *b
}

/// Debugger breakpoint fallback returning replaced side-table opcode.
/// Stub returning `0xFF` when no breakpoint table is consulted here.
export Rt.DebugBreak(cx_ref: mut cx.Cx, pc: u32): u8 {
    _ = cx_ref
    _ = pc
    return 0xFF
}
