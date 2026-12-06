// Why: Declares `Rt` string concatenation and comparison runtime entry points for Spectrum-generated Ray cases.
// What: `Rt.StringConcat`, `Rt.StringEq`, `Rt.StringNe`, and `Rt.StringCompare`.
// How: Stubs returning `Fallback` so generated Ray arms exit to `runtime.Env` to operate on string heap cells.

import oct_heap.roots
import oct_heap.word

// Rt's string runtime functions (03 3.1): the calls Spectrum's string cases make, each string operand its
// cage index (03 3.2's Ray form, which every tier passes; rt-convention Q5).

/// L0 stub: returns Fallback sentinel.
export Rt.StringConcat(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Fast same-cell identity check for String equality; unequal cells fall back to full WTF-8 comparison.
export Rt.StringEq(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    if a == b {
        return word.True
    }
    return Fallback
}

/// Fast same-cell identity check for String inequality; unequal cells fall back to full WTF-8 comparison.
export Rt.StringNe(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    if a == b {
        return word.False
    }
    return Fallback
}

/// L0 stub: returns Fallback sentinel.
export Rt.StringCompare(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}
