// Why: accessor properties store both a getter and a setter in a single immutable slot-referenced cell.
// What: AccessorPairBytes, NewAccessorPair, PairGetter, PairSetter, and ReplacedPair.
// How: allocates a 24-byte InstanceInternalAccessorPair cell holding getter and setter Values and creates a fresh pair whenever either accessor changes so concurrent IC reads stay consistent.

import cell
import elements
import oct_heap.word
import oct_platform.vm

// PR2: an accessor property's slot holds an accessor pair, a 24-byte internal cell (word 0, getter, setter). A pair is
// initialized once and never written again: a define that changes either function makes a new pair, so a stub that
// loaded a pair sees a consistent (getter, setter) whatever a define does meanwhile.
// The slot names the pair by its cage index boxed with the Object tag, which tracing needs, as a capture word names a
// closure cell, and as getter/setter stubs load it; an accessor's slot is one of the internal positions
// where such a word may sit, read only by property access that knows the slot is an accessor.

/// An accessor pair's size (PR2): word 0, the getter, the setter.
export const AccessorPairBytes: u64 = 24

/// The getter's word in a pair (no word 1: O9).
export const OffGetter: u64 = 8

/// The setter's word in a pair.
export const OffSetter: u64 = 16

/// A new accessor pair of `getter` and `setter` (each a function object or `undefined`), as the word an accessor's
/// slot holds. Allocates, so a safepoint.
export NewAccessorPair(h: mut elements.ObjectHeap, getter: word.Value, setter: word.Value): vm.Error!word.Value {
    get_r := elements.PushWordRoot(h.root_scope, getter)
    defer get_r.Pop()
    set_r := elements.PushWordRoot(h.root_scope, setter)
    defer set_r.Pop()
    pair := try h.Alloc(AccessorPairBytes, u32(cell.InstanceInternalAccessorPair), 0)
    if !h.InitValue(pair, AccessorPairBytes, OffGetter, get_r.Get()) || !h.InitValue(pair, AccessorPairBytes, OffSetter, set_r.Get()) {
        fail vm.RangeError
    }
    return word.EncodeObjectUnchecked(pair)
}

/// The getter of the pair an accessor's slot holds (PR2's [[Get]]).
export PairGetter(h: &elements.ObjectHeap, pair: word.Value): word.Value {
    return h.LoadValue(word.RefIndex(pair), AccessorPairBytes, OffGetter)
}

/// The setter of the pair an accessor's slot holds (PR2's [[Set]]).
export PairSetter(h: &elements.ObjectHeap, pair: word.Value): word.Value {
    return h.LoadValue(word.RefIndex(pair), AccessorPairBytes, OffSetter)
}

/// The pair a define of an accessor property makes from the pair `pair` its slot holds (ValidateAndApplyPropertyDescriptor
/// step 6, ECMA-262 10.1.6.3): a new pair with `getter` and `setter` where they are present and the old functions
/// where not, never a write to `pair` (PR2). Returns `pair` itself when nothing changes, so a define of the same
/// functions allocates nothing.
export ReplacedPair(h: mut elements.ObjectHeap, pair: word.Value, getter: ?word.Value, setter: ?word.Value): vm.Error!word.Value {
    old_get := PairGetter(&*h, pair)
    old_set := PairSetter(&*h, pair)
    get := getter else { old_get }
    set := setter else { old_set }
    if get == old_get && set == old_set {
        return pair
    }
    return try NewAccessorPair(h, get, set)
}
