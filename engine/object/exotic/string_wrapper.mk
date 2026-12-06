// Why: String exotic objects expose immutable UTF-16 code-unit properties from [[StringData]] alongside an extra-index backing store.
// What: OffStringData, StringIndexAttrs, StringCreate, StringData, IsStringIndex, StringWrapperOwnElement, StringWrapperDefineElement, StringWrapperDeleteElement, and StringWrapperIndexes.
// How: stores [[StringData]] in its one internal word, answers valid code-unit indices directly from string.StrHeap.CharCodeAt with non-writable/non-configurable enumerable attributes, and delegates out-of-range indices to ExoticStore.

import cell
import closure
import elements
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import shape
import string

// String exotic objects (ECMA-262 10.4.3): uses the StringWrapper kind; [[StringData]] is
// the one internal word of `cell`'s row, `length` is an own non-writable,
// non-enumerable, non-configurable property in the shape's first slot, and every other index an element of the
// exotic store (a Dictionary store, `store.mk`). An index below the string's length is an own, enumerable,
// non-writable, non-configurable property whose value the caller makes from the code unit (StringGetOwnProperty).

/// Byte offset of [[StringData]].
export const OffStringData: u64 = 16

/// Bytes of a String wrapper up to the end of [[StringData]].
const StringDataEnd: u64 = 24

/// The attributes of a String wrapper's string index (StringGetOwnProperty, ECMA-262 10.4.3.5,
/// esid sec-stringgetownproperty, step 12: enumerable, neither writable nor configurable).
export const StringIndexAttrs: u8 = shape.AttrEnumerable

/// ECMA-262 10.4.3.4 StringCreate (esid sec-stringcreate), its object side: a String wrapper of shape `shape_id`
/// (record `rec`: the StringWrapper instance type, its prototype, and `length` as its first property) over string `s`.
export StringCreate(h: mut elements.ObjectHeap, shape_id: u32, rec: &trusted.ShapeRecord, s: word.Value): vm.Error!u32 {
    if rec.instance_type != cell.InstanceStringWrapper || rec.internal_words != 1 || rec.prop_count == 0 || rec.inline_cap == 0 || !word.IsString(s) {
        fail vm.RangeError
    }
    s_r := elements.PushWordRoot(h.root_scope, s)
    defer s_r.Pop()
    // 7. Let length be the length of value. 8. DefinePropertyOrThrow(S, "length", { [[Value]]: length, all false }):
    // the shape's first slot (a string's length is below 2^30, so an Int32).
    length := [word.BoxInt32(Trunc[i32](StringUnits(&*h, s_r.Get())))]
    // 1-6. Let S be MakeBasicObject with [[StringData]] and the String exotic internal methods, [[Prototype]] the
    // shape's; no elements store until an extra index is defined.
    o := try closure.NewObjectCell(h, shape_id, rec, elements.KindStringWrapper, length[..])
    // 2. Set S.[[StringData]] to value.
    if !h.InitValue(o.idx, o.size, OffStringData, s_r.Get()) {
        fail vm.RangeError
    }
    // 9. Return S.
    return o.idx
}

/// Returns String wrapper `w`'s [[StringData]].
export StringData(h: &elements.ObjectHeap, w: u32): word.Value {
    return h.LoadValue(w, StringDataEnd, OffStringData)
}

/// Returns the UTF-16 length of string `s`.
StringUnits(h: &elements.ObjectHeap, s: word.Value): u32 {
    cl := string.Cells(c: h.Cage(), bt: h.Blocks())
    return cl.Units(word.RefIndex(s))
}

/// StringGetOwnProperty (ECMA-262 10.4.3.5, esid sec-stringgetownproperty) for an index of String wrapper `w`: true
/// when `index` is below the string's length, so the own property is the code unit there with `StringIndexAttrs`.
export IsStringIndex(h: &elements.ObjectHeap, w: u32, index: u32): bool {
    // 6. Let str be S.[[StringData]]. 9. Let len be the length of str. 10. If ℝ(index) >= len, return undefined.
    return index < StringUnits(h, StringData(h, w))
}

/// ECMA-262 10.4.3.1 [[GetOwnProperty]] (esid sec-string-exotic-objects-getownproperty-p) for an index that is not a
/// string index (`IsStringIndex` false): OrdinaryGetOwnProperty over the exotic store, attributes under the shape
/// flags `flags` (S10). The step order is the specification's: an ordinary own property first, and a string index
/// can never be one (10.4.3.2 refuses to make one).
export StringWrapperOwnElement(h: &elements.ObjectHeap, w: u32, index: u32, flags: u16): ?elements.Property {
    p := ExoticStoreFind(h, w, index) else {
        return none
    }
    return some(elements.Property(value: p.value, attrs: shape.EffectiveAttrs(flags, p.attrs)))
}

/// ECMA-262 10.4.3.2 [[DefineOwnProperty]] (esid sec-string-exotic-objects-defineownproperty-p-desc) for an index:
/// a string index is never stored (step 1.b returns IsCompatiblePropertyDescriptor's answer, the caller's, PR3), so
/// this refuses it; any other index stores the element `p` the caller's OrdinaryDefineOwnProperty decided (step 2).
/// OCT: false for a string index means "not stored", not step 1.b's answer: the caller, which validates descriptors
/// (PR3), answers it against `StringIndexAttrs` and the code unit.
export StringWrapperDefineElement(h: mut elements.ObjectHeap, w: u32, index: u32, p: elements.Property): vm.Error!bool {
    // 1.a. Let stringDesc be StringGetOwnProperty(S, P). 1.b. If stringDesc is not undefined: not stored.
    if IsStringIndex(&*h, w, index) {
        return false
    }
    // 2. Return ! OrdinaryDefineOwnProperty(S, P, Desc).
    try ExoticStorePut(h, w, index, p.value, p.attrs, false)
    return true
}

/// [[Delete]] (OrdinaryDelete, ECMA-262 10.1.10.1, esid sec-ordinarydelete) for an index of String wrapper `w` with
/// shape flags `flags`: a string index is non-configurable, so false (step 4); any other is the exotic store's.
export StringWrapperDeleteElement(h: mut elements.ObjectHeap, w: u32, index: u32, flags: u16): vm.Error!bool {
    if IsStringIndex(&*h, w, index) {
        return false
    }
    return try ExoticStoreDelete(h, w, index, flags)
}

/// ECMA-262 10.4.3.3 [[OwnPropertyKeys]] (esid sec-string-exotic-objects-ownpropertykeys), steps 1 to 6: the integer
/// keys of String wrapper `w`, ascending, appended to `out`. The string's and symbol keys (steps 7 and 8) are the
/// shape's.
export StringWrapperIndexes(h: &elements.ObjectHeap, w: u32, out: mut List[u32]): OutOfMemory!void {
    // 2-3. Let str be O.[[StringData]]; let len be its length.
    len := StringUnits(h, StringData(h, w))
    // 5. For each integer i such that 0 <= i < len, in ascending order, append ! ToString(i): one growth, then the
    // indices written in place.
    base := out.Len()
    try out.Resize(base + Cast[int](len), 0)
    tail := (mut out.ItemsMut()[base..])
    var i: u32 = 0
    for slot in mut tail {
        *slot = i
        i = i +% 1
    }
    // 6. For each own property key P of O such that P is an array index and ! ToIntegerOrInfinity(P) >= len, in
    // ascending numeric index order, append P.
    try ExoticStoreIndexes(h, w, len, out)
}
