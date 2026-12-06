// Why: Array exotic objects couple an internal length word with element storage and enforce ECMA-262 ArrayCreate, ArraySetLength, and [[DefineOwnProperty]] index rules.
// What: ArrayCreate, LengthAttrs, ArrayLengthProperty, LengthResult, ArraySetLength, ArrayDefineIndex, ArraySetIndex, ArrayIndexRefused, ArraySetIndexInPlace, and ExtendLength.
// How: delegates element storage to oct_object.elements while keeping length writability in the shape flags and extending length monotonically when storing an index >= length.

import cell
import closure
import elements
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import shape

// Array exotic objects (ECMA-262 10.4.2): an ordinary object of the Array instance type
// whose `length` is its one internal word and whose elements are any kind of `oct_object.elements`. Reads of an index
// are `elements.GetElement`, and of the length `elements.ArrayLength`, with no wrapper here. `length`'s writable
// attribute lives in the shape (E10): the caller reads it there and passes it as `length_writable`, and makes the
// shape transition a result's `make_read_only` asks for.

/// Bytes of an Array cell up to the end of its `length` word.
const LengthEnd: u64 = 24

/// The largest array index, 2^32 - 2 (PR1): 2^32 - 1 is a named property's key.
const MaxArrayIndex: u32 = 0xFFFF_FFFE

/// ECMA-262 10.4.2.2 ArrayCreate (esid sec-arraycreate), its object side: an array of shape `shape_id` (record `rec`,
/// the Array instance type with its one internal word) and length `length`, with no elements store.
export ArrayCreate(h: mut elements.ObjectHeap, shape_id: u32, rec: &trusted.ShapeRecord, length: u64): vm.Error!u32 {
    // 1. If length > 2^32 - 1, throw a RangeError exception.
    if length > 0xFFFF_FFFF || rec.instance_type != cell.InstanceArray || rec.internal_words != 1 {
        fail vm.RangeError
    }
    // 2-6. Let A be MakeBasicObject with the Array internal methods and proto (the instance type and the shape).
    // E4: no store yet, so the first stored value picks the cell type; a nonzero length is all holes (E8, E10), so
    // the kind is holey, as `elements.SetArrayLength` makes a lengthened array.
    kind := if length == 0 { elements.KindPackedInt32 } else { elements.KindHoleyInt32 }
    o := try closure.NewObjectCell(h, shape_id, rec, kind, closure.NoSlots[..])
    // 7. Perform ! OrdinaryDefineOwnProperty(A, "length", { [[Value]]: length, [[Writable]]: true, [[Enumerable]]:
    // false, [[Configurable]]: false }): the internal word (E10), its attributes the shape's.
    if !h.InitValue(o.idx, o.size, elements.OffArrayLength, word.BoxInt32(0)) {
        fail vm.RangeError
    }
    if length != 0 && !elements.SetArrayLengthField(h, o.idx, Trunc[u32](length)) {
        fail vm.RangeError
    }
    // 8. Return A.
    return o.idx
}

/// The attributes of an array's `length` (ECMA-262 10.4.2: non-enumerable, non-configurable), writable as the shape
/// says (E10).
export LengthAttrs(length_writable: bool): u8 {
    return if length_writable { shape.AttrWritable } else { 0 }
}

/// OrdinaryGetOwnProperty(A, "length") for array `arr`: the `length` word as stored (an Int32, or an exact Double past
/// 2^31 - 1, V8) and its attributes.
export ArrayLengthProperty(h: &elements.ObjectHeap, arr: u32, length_writable: bool): elements.Property {
    return elements.Property(value: h.LoadValue(arr, LengthEnd, elements.OffArrayLength), attrs: LengthAttrs(length_writable))
}

/// What an array's `length` define did: whether it succeeded, and whether the caller must make `length` non-writable
/// (the shape transition of E10, which ArraySetLength's steps 18.b.ii and 19 ask for).
export struct LengthResult {
    /// The define's result.
    export ok: bool
    /// True when `length` becomes non-writable.
    export make_read_only: bool
}

/// ECMA-262 10.4.2.4 ArraySetLength (esid sec-arraysetlength), from step 7, for array `arr` with shape flags `flags`
/// (S10). The caller has done steps 1 to 6: `new_len` is the converted length and `desc_writable` the descriptor's
/// [[Writable]] field (none when absent); OrdinaryDefineOwnProperty's checks of [[Enumerable]], [[Configurable]] and an
/// accessor descriptor against `length` (PR3) are the caller's. `length_writable` is the old length's attribute (E10).
/// Deleting elements is `elements.SetArrayLength`'s, O(deleted) for a lattice store.
export ArraySetLength(
    h: mut elements.ObjectHeap,
    arr: u32,
    new_len: u32,
    desc_writable: ?bool,
    length_writable: bool,
    flags: u16,
): vm.Error!LengthResult {
    // 7-11. Let oldLenDesc be OrdinaryGetOwnProperty(A, "length"); let oldLen be oldLenDesc.[[Value]].
    old_len := elements.ArrayLength(&*h, arr)
    // 14-15. newWritable is false only when newLenDesc has [[Writable]] false.
    new_writable := (desc_writable else { true })
    // 12. If newLen >= oldLen, return ! OrdinaryDefineOwnProperty(A, "length", newLenDesc): a non-writable length
    // takes no new value and never becomes writable again (ValidateAndApplyPropertyDescriptor).
    if new_len >= old_len {
        if !length_writable {
            return LengthResult(ok: new_len == old_len && !(desc_writable else { false }), make_read_only: false)
        }
        _ = try elements.SetArrayLength(h, arr, new_len, flags)
        return LengthResult(ok: true, make_read_only: !new_writable)
    }
    // 13. If oldLenDesc.[[Writable]] is false, return false.
    if !length_writable {
        return LengthResult(ok: false, make_read_only: false)
    }
    // 16-17. Let succeeded be ! OrdinaryDefineOwnProperty(A, "length", newLenDesc): the length is writable, so it is.
    // 18. Delete each index at or above newLen, from the highest down; a non-configurable one stops it there.
    final := try elements.SetArrayLength(h, arr, new_len, flags)
    // 18.b.i-iv. The length is one past the element that stopped it, read-only if newWritable is false; return false.
    // 19. If newWritable is false, make `length` non-writable. 20. Return true.
    return LengthResult(ok: final == new_len, make_read_only: !new_writable)
}

/// ECMA-262 10.4.2.1 [[DefineOwnProperty]] (esid sec-array-exotic-objects-defineownproperty-p-desc), step 2, for
/// array index `index` of array `arr`: stores the element `p` that the caller's OrdinaryDefineOwnProperty decided
/// (PR3's validation done), then extends `length` past it. False when `index` is at or past a non-writable length;
/// an error, before any store, for 2^32 - 1, which is no array index (PR1).
export ArrayDefineIndex(h: mut elements.ObjectHeap, arr: u32, index: u32, p: elements.Property, length_writable: bool): vm.Error!bool {
    if index > MaxArrayIndex {
        fail vm.RangeError
    }
    // 2.a-d. Let length be the length's [[Value]]. 2.e. Let index be ! ToUint32(P).
    length := elements.ArrayLength(&*h, arr)
    // 2.f. If index >= length and lengthDesc.[[Writable]] is false, return false.
    if index >= length && !length_writable {
        return false
    }
    // 2.g. Let succeeded be ! OrdinaryDefineOwnProperty(A, P, Desc). 2.h. It is: the caller validated it.
    try elements.DefineElement(h, arr, index, p.value, p.attrs)
    // 2.i. If index >= length, set the length to index + 1 (an array index is below 2^32 - 1, so it fits).
    return try ExtendLength(h, arr, index, length)
}

/// The array fast path of [[Set]] for an own or absent element `index` of array `arr` with the receiver `arr` itself
/// (OrdinarySet, ECMA-262 10.1.9.1, esid sec-ordinaryset, then 10.4.2.1 step 2 for a new index): an existing element
/// keeps its attributes; a new one is a default data element, refused past a non-writable length. One length load,
/// `elements.SetElement`, and one length store when the array grows; no lookup beyond them. The caller has checked
/// that an existing element is a writable data property and, for a new one, that the array is extensible. An error,
/// before any store, for 2^32 - 1 (PR1).
/// OCT: one step, as elements.SetElement is; the runtime takes ArrayIndexRefused and ArraySetIndexInPlace's three steps
/// in one step.
export ArraySetIndex(h: mut elements.ObjectHeap, arr: u32, index: u32, v: word.Value, length_writable: bool): vm.Error!bool {
    if index > MaxArrayIndex {
        fail vm.RangeError
    }
    length := elements.ArrayLength(&*h, arr)
    if index >= length && !length_writable {
        return false
    }
    try elements.SetElement(h, arr, index, v)
    return try ExtendLength(h, arr, index, length)
}

/// 10.4.2.1 step 2.h's refusal: true when `index` is at or past array `arr`'s length and the length is not writable.
export ArrayIndexRefused(h: &elements.ObjectHeap, arr: u32, index: u32, length_writable: bool): bool {
    return index >= elements.ArrayLength(h, arr) && !length_writable
}

/// Attempt phase of `ArraySetIndex` for an accepted index: writes the element and extends length if needed,
/// and none, or the lattice store the array must move to first (elements.SetElementInPlace), with nothing changed.
export ArraySetIndexInPlace(h: mut elements.ObjectHeap, arr: u32, index: u32, v: word.Value): vm.Error!?elements.Growth {
    if index > MaxArrayIndex {
        fail vm.RangeError
    }
    length := elements.ArrayLength(&*h, arr)
    if g := try elements.SetElementInPlace(h, arr, index, v) {
        return some(g)
    }
    _ = try ExtendLength(h, arr, index, length)
    return none
}

/// 10.4.2.1 step 2.i: after element `index` (an array index, so `index + 1` fits) of `arr` was stored, the length
/// becomes `index + 1` if it was at most `index`; returns step 2.j's true.
ExtendLength(h: mut elements.ObjectHeap, arr: u32, index: u32, length: u32): vm.Error!bool {
    if index >= length && !elements.SetArrayLengthField(h, arr, index +% 1) {
        fail vm.RangeError
    }
    return true
}
