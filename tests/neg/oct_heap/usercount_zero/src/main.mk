import oct_heap.trusted
import std.mem

/// A guard cannot be made of zero bytes (it holds a reference to its gate, so it is not zero-valid): `mem.Zeroed`
/// forges no count (C1u review; E0701).
export ZeroCount() {
    c := mem.Zeroed[trusted.UserCount]()
    c.Release()
}
