// Why: Declares `Rt` string concatenation and comparison runtime entry points for Spectrum-generated Ray cases.
// What: `Rt.StringConcat`, `Rt.StringEq`, `Rt.StringNe`, and `Rt.StringCompare`.
// How: Stubs returning `Fallback` so generated Ray arms exit to `runtime.Env` to operate on string heap cells.

import oct_heap.roots
import oct_heap.word

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.StringConcat(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.StringEq(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.StringNe(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.StringCompare(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}
