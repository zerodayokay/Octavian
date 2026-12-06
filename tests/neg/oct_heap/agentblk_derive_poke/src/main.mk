import oct_heap.cx
import std.raw

/// No safe module derives the poke record from a `mut Cx` (cx-poke-split C3): computing an address needs std.raw,
/// which only unsafe modules import (derive_poke; L-352; E0202).
export DerivePoke(c: mut cx.Cx): uint {
    return raw.Addr(raw.OfMut(c)) - 16
}
