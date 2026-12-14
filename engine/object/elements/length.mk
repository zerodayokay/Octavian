// Why: Array length reads and mutations must enforce ECMA-262 ArraySetLength semantics, including non-configurable stops and storage shrinking.
// What: OffArrayLength, ArrayLength, SetArrayLengthField, and SetArrayLength.
// How: stores length as an Int32 or canonical Double at byte 16, deletes elements downward from the old length when truncating, and shrinks over-provisioned lattice stores past the shrink divisor.

import oct_heap.word
import oct_platform.vm
import tuning

/// Byte offset of an Array's `length`, its first internal field (E10, O9).
export const OffArrayLength: u64 = 16

/// Bytes of an Array cell up to and including its `length` field.
export const ArrayLengthEnd: u64 = 24

/// Decodes an array's `length` word (E10): an Int32 or a Double word holding an integer in [0, 2^32 - 1].
export DecodeArrayLength(w: word.Value): u32 {
    if word.IsInt32(w) {
        return Trunc[u32](w)
    }
    d := word.UnboxDouble(w)
    return if d >= 0.0 && d <= 4294967295.0 { Trunc[u32](Cast[u64](d)) } else { 0 }
}

/// Returns array `arr`'s `length` (E10): an Int32 or a Double word holding an integer in [0, 2^32 - 1]. A corrupted
/// word gives a wrong length in range, never a panic (CS20).
export ArrayLength(h: &ObjectHeap, arr: u32): u32 {
    return DecodeArrayLength(h.LoadValue(arr, ArrayLengthEnd, OffArrayLength))
}

/// Returns `len` as the `length` field holds it: an Int32 when it fits, else an exact Double (V8).
LengthWord(len: u32): word.Value {
    return if len <= 0x7FFF_FFFF { word.BoxInt32(Trunc[i32](len)) } else { word.Box(f64(len)) }
}

/// Writes array `arr`'s `length` field (E10).
export SetArrayLengthField(h: mut ObjectHeap, arr: u32, len: u32): bool {
    return h.StoreValue(arr, ArrayLengthEnd, OffArrayLength, LengthWord(len))
}

/// The storage half of ArraySetLength (ECMA-262 10.4.2.4, esid sec-arraysetlength), steps 12 and 16 to 18, for array
/// `arr` with a writable `length` (whose attribute lives in the shape, E10, and which the caller checks with steps 1
/// to 11, 13 to 15 and 19) and shape flags `flags` (S10: every element of a sealed or frozen array is
/// non-configurable). Returns the length it set: `new_len`, or more when a non-configurable element stopped the
/// truncation (the caller then returns false, step 18.b.iv). Lengthening past the store leaves holes (E5: holey);
/// shortening clears the store's tail to holes and, under `1 / tuning.ElementsShrinkDivisor` of its capacity, replaces
/// the store by a smaller one (E10). May allocate, so a safepoint (E7).
/// OCT: E9 sends an array whose length passes the largest store capacity to a Dictionary store; this switch is made
/// when an element past that capacity is stored (SetElement's GoesSparse), not when the length is set, which is the
/// same to every observer and allocates nothing for a length change.
export SetArrayLength(h: mut ObjectHeap, arr: u32, new_len: u32, flags: u16): vm.Error!u32 {
    // 11. Let oldLen be oldLenDesc.[[Value]].
    old_len := ArrayLength(&*h, arr)
    var sv := ReadStore(&*h, arr)
    // 12. If newLen >= oldLen, return ! OrdinaryDefineOwnProperty(A, "length", newLenDesc).
    if new_len >= old_len {
        if IsLatticeKind(sv.kind) && !IsHoley(sv.kind) && new_len > sv.len {
            _ = try Widen(h, arr, &sv, sv.kind | 1, sv.cap)
        }
        if !SetArrayLengthField(h, arr, new_len) {
            fail vm.RangeError
        }
        return new_len
    }
    // 18. Delete every element at or above newLen from the highest down; a non-configurable one stops it.
    var final := new_len
    if sv.kind == KindDictionary {
        final = try DictTruncate(h, arr, &sv, old_len, new_len, flags)
    } else if IsLatticeKind(sv.kind) && new_len < sv.len {
        if ElementsSealed(flags) {
            final = LastElementEnd(&*h, &sv, new_len)
        }
        if final < sv.len {
            try TruncateLattice(h, arr, mut sv, final)
        }
    }
    // 16, 18.b.iii. Set the length (a non-writable length is the caller's shape transition, step 19).
    if !SetArrayLengthField(h, arr, final) {
        fail vm.RangeError
    }
    return final
}

/// Returns one past the highest element of lattice store `sv` at or above `from`, or `from` when there is none: where
/// a truncation of a sealed array stops (ArraySetLength step 18.b.i), scanning down from the store's length.
LastElementEnd(h: &ObjectHeap, sv: &StoreView, from: u32): u32 {
    var i := sv.len
    for i > from {
        if ReadSlot(h, sv, SlotOf(sv, i -% 1)).IsSome() {
            return i
        }
        i = i -% 1
    }
    return from
}

// A one-element stack often goes back to zero. Reallocating a minimum
// store there gains no space and makes every push/pop pair allocate.
ShouldShrink(cap: u32, len: u32): bool {
    return cap > tuning.ElementsMinGrowCap && len < cap / tuning.ElementsShrinkDivisor
}

/// Remove the last own element of a writable lattice array. The caller
/// checks the shape. A hole needs the prototype walk, and a large sparse
/// buffer needs the allocating length path. Neither miss changes the array.
export PopOwn(h: mut ObjectHeap, arr: u32): ?word.Value {
    var sv := ReadStore(&*h, arr)
    if !IsLatticeKind(sv.kind) || sv.len == 0 || sv.len != ArrayLength(&*h, arr) ||
        sv.start >= sv.cap || sv.len > sv.cap -% sv.start { return none }
    idx := sv.len -% 1
    if ShouldShrink(sv.cap, idx) { return none }
    slot := SlotOf(&sv, idx)
    v := ReadSlot(&*h, &sv, slot) else { return none }
    result := PushWordRoot(h.root_scope, v)
    defer result.Pop()
    if !WriteHole(h, &sv, slot) || !SetStoreLength(&*h, mut sv, idx) || !SetArrayLengthField(h, arr, idx) {
        return some(word.Exc)
    }
    return some(result.Get())
}

/// Clears lattice store `sv`'s elements `[new_len, len)` to holes and sets its length; under
/// `1 / tuning.ElementsShrinkDivisor` of the capacity the store is replaced by one sized for the new length (E10, AL7).
TruncateLattice(h: mut ObjectHeap, arr: u32, sv: mut StoreView, new_len: u32): vm.Error!void {
    if ShouldShrink(sv.cap, new_len) {
        _ = try Reallocate(h, arr, &*sv, sv.kind, GrowCap(new_len), new_len)
        return
    }
    var i := new_len
    for i < sv.len {
        if !WriteHole(h, &*sv, SlotOf(&*sv, i)) {
            fail vm.RangeError
        }
        i = i +% 1
    }
    if !SetStoreLength(&*h, mut *sv, new_len) {
        fail vm.RangeError
    }
}
