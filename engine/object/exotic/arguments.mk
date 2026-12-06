// Why: ECMA-262 unmapped and mapped arguments exotic objects need heap representations and indexed parameter-cell forwarding.
// What: InstanceInternalParameterMap, ParameterMapLayout, OffParameterMap, UnmappedInternalWords, MappedInternalWords, RegisterExoticTypes, ParameterMapBytes, CreateUnmappedArguments, CreateMappedArguments, MappedCell, ArgumentsGetOwnElement, ArgumentsGetElement, ArgumentsSetMapped, ArgumentsUnmapAll, ArgumentsDefineElement, and ArgumentsDeleteElement.
// How: unmapped arguments use an ordinary Any store; mapped arguments add an internal parameter-map cell of ref32 closure-cell links so index reads/writes alias formal parameters until deleted, frozen, or made non-writable.

import cell
import closure
import elements
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import shape

// Arguments objects (ECMA-262 10.4.4). An unmapped one is an ordinary object with an Any
// elements store (10.4.4.6: its elements are `oct_object.elements`' from then on); its `length`, `callee` and
// @@iterator are ordinary properties of the shape the caller gives. A mapped one has the MappedArguments kind (E4), an
// Any store of the argument values, and in its third internal word (`cell`'s row: value, value, ref32) the parameter
// map, 0 when no index is mapped: a cell of `ParameterMapLayout` holding, for each index below min(argc, the parameter
// count), the cage index of the parameter's cell (CL3), or 0 when that index is not mapped (a duplicated name) or its
// mapping was broken. A mapped index reads and writes its cell; the Any store's word at that index is refreshed
// whenever the mapping breaks, so it never serves a stale value (step 4.a of [[DefineOwnProperty]] and [[Delete]]
// then read the store as OrdinaryDefineOwnProperty and OrdinaryDelete would). A mapped index is always a writable data
// property: a define that would end that breaks the mapping, and so must a freeze (`ArgumentsUnmapAll`, pending the
// `Arguments*` internal methods operate on a mapped object directly.

/// Engine-internal layout: a mapped arguments object's parameter map. Registered by `RegisterExoticTypes`.
export const InstanceInternalParameterMap: u16 = 141

/// The layout id of a parameter map.
export const ParameterMapLayout: u32 = u32(InstanceInternalParameterMap)

/// Byte offset of a parameter map's entry count (raw, low 32 bits; it sizes the cell, O1).
const OffMapCount: u64 = 8

/// Byte offset of a parameter map's first entry (`ref32` fields).
const OffMapEntries: u64 = 16

/// Byte offset of a mapped arguments object's parameter map reference (its third internal word, low half).
export const OffParameterMap: u64 = 32

/// Bytes of a mapped arguments object up to the end of its parameter map word.
const MappedFixedEnd: u64 = 40

/// The internal words of `cell`'s arguments rows: two value words, and for the mapped kind the parameter map's word.
/// OCT: EX4 gives the unmapped object no internal field and the mapped one only the map; the two value words are the
/// rows, held `undefined`.
export const UnmappedInternalWords: u32 = 2

/// The mapped arguments row's internal words: the two value words, then the parameter map's word (above).
export const MappedInternalWords: u32 = 3

/// Byte offsets of the rows' two value words, unused by EX4 (above).
const OffArgsValueWord0: u64 = 16
const OffArgsValueWord1: u64 = 24

/// The parameter map's row of the instance-type table: no word 1, one raw fixed word (the count), then the
/// counted `ref32` entries (QR6).
ParameterMapDesc(): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: InstanceInternalParameterMap,
        fixed_internal_words: 1,
        flags: trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1,
        var_count_offset: Trunc[u8](OffMapCount),
        has_word1_refs: 0,
        var_unit: 4,
        var_kind: trusted.VarRef32,
        field_kinds: [trusted.FieldKindRaw, 0, 0, 0, 0, 0, 0, 0],
    )
}

/// Registers the layouts this module owns in the cluster's instance-type table, after `cell.PopulateInstanceTypeTable`
/// for the parameter map and shared types, called at cluster creation.
export RegisterExoticTypes(tbl: mut trusted.InstanceTypeTable): vm.Error!void {
    try tbl.Register(ParameterMapDesc())
    try RegisterSharedTypes(tbl)
}

/// Byte size of a parameter map of `n` entries (O1).
export ParameterMapBytes(n: u32): u64 {
    return (OffMapEntries +% (u64(n) << 2) +% 7) & ~u64(7)
}

/// Byte offset of parameter map entry `i`.
MapEntryOffset(i: u32): u64 {
    return OffMapEntries +% (u64(i) << 2)
}

/// The 8-byte-aligned prefix of a parameter map that holds the entry at `off`: a cell access's size is whole words
/// (HV4).
EntryEnd(off: u64): u64 {
    return (off & ~u64(7)) +% 8
}

/// Allocates an arguments object of shape `shape_id` (record `rec`, of instance type `t` with `words` internal words)
/// with kind byte `kind`, elements store `store` (0 for none), its value internal words `undefined`, its inline slots
/// `slots` (the shape's properties in slot order) and the rest `undefined`. The caller has allocated every cell the
/// object names (AL7) and writes a mapped object's map word before the next safepoint. Returns the cell and its size.
NewArgumentsCell(
    h: mut elements.ObjectHeap,
    shape_id: u32,
    rec: &trusted.ShapeRecord,
    t: u16,
    words: u32,
    kind: u8,
    store: u32,
    slots: []word.Value,
): vm.Error!(idx: u32, size: u64) {
    if rec.instance_type != t || u32(rec.internal_words) != words {
        fail vm.RangeError
    }
    o := try closure.NewObjectCell(h, shape_id, rec, kind, slots)
    if !h.InitValue(o.idx, o.size, OffArgsValueWord0, word.Undefined) || !h.InitValue(o.idx, o.size, OffArgsValueWord1, word.Undefined) {
        fail vm.RangeError
    }
    if store != 0 && !h.InitRef32(o.idx, o.size, cage.OffElements, store) {
        fail vm.RangeError
    }
    return o
}

/// The object side of ECMA-262 10.4.4.6 CreateUnmappedArgumentsObject (esid sec-createunmappedargumentsobject): an
/// unmapped arguments object of shape `shape_id` (record `rec`), whose properties the caller's shape holds in slot
/// order, initialized from `slots`, with elements `args`.
export CreateUnmappedArguments(
    h: mut elements.ObjectHeap,
    shape_id: u32,
    rec: &trusted.ShapeRecord,
    args: []word.Value,
    slots: []word.Value,
): vm.Error!u32 {
    // 1. Let len be the number of elements in argumentsList. 5-6. For each index below len,
    // CreateDataPropertyOrThrow(obj, ! ToString(index), argumentsList[index]): the Any store, allocated first (AL7).
    store := try NewAnyStore(h, args)
    // 2. Let obj be OrdinaryObjectCreate(%Object.prototype%, « [[ParameterMap]] »): the shape's prototype. 3. Set
    // obj.[[ParameterMap]] to undefined: an unmapped object has no map. 4, 7, 8. `length`, @@iterator and `callee`
    // are the shape's properties, filled from `slots`.
    o := try NewArgumentsCell(h, shape_id, rec, cell.InstanceUnmappedArguments, UnmappedInternalWords, elements.KindPackedAny, store, slots)
    // 9. Return obj.
    return o.idx
}

/// The object side of ECMA-262 10.4.4.7 CreateMappedArgumentsObject (esid sec-createmappedargumentsobject), with the
/// parameter cells given as an explicit cell run: `param_cells[i]` is the cell of the
/// parameter that index i maps (the last parameter of that name, step 19), or 0 when index i maps none; it has
/// min(argc, the parameter count) entries. The shape `shape_id` (record `rec`) holds `length`, @@iterator and `callee`,
/// filled from `slots`.
export CreateMappedArguments(
    h: mut elements.ObjectHeap,
    shape_id: u32,
    rec: &trusted.ShapeRecord,
    args: []word.Value,
    param_cells: []u32,
    slots: []word.Value,
): vm.Error!u32 {
    // 1-2. len is the number of arguments; the mapped entries cannot outnumber them.
    if Cast[u64](param_cells.Len()) > Cast[u64](args.Len()) {
        fail vm.RangeError
    }
    // The cells the object names first, so no allocation falls between its own and its internal words (AL7).
    // 15. CreateDataPropertyOrThrow for each argument: the Any store.
    store := try NewAnyStore(h, args)
    // 10-11, 12-19. Let map be OrdinaryObjectCreate(null), and define each mapped index on it: the map of cells.
    pm := try NewParameterMap(h, param_cells)
    // 3-9. obj = MakeBasicObject with the arguments exotic internal methods (the instance type, MappedArguments kind)
    // and %Object.prototype% (the shape). 11. Set obj.[[ParameterMap]] to map. 16, 20, 21. `length`, @@iterator and
    // `callee`: the shape's properties, from `slots`.
    o := try NewArgumentsCell(h, shape_id, rec, cell.InstanceMappedArguments, MappedInternalWords, elements.KindMappedArguments, store, slots)
    if !h.InitRef32(o.idx, o.size, OffParameterMap, pm) || !h.StoreRaw32(o.idx, o.size, OffParameterMap +% 4, 0) {
        fail vm.RangeError
    }
    // 22. Return obj.
    return o.idx
}

/// Allocates the parameter map of cell run `param_cells` (each 0 or a closure cell, CL3), or returns 0 when the run is
/// empty (no index can be mapped, so no map: `MappedCell` reads 0 as none).
NewParameterMap(h: mut elements.ObjectHeap, param_cells: []u32): vm.Error!u32 {
    n := Trunc[u32](Cast[u64](param_cells.Len()))
    if n == 0 {
        return 0
    }
    size := ParameterMapBytes(n)
    pm := try h.Alloc(size, ParameterMapLayout, 0)
    // The layout has no word 1 (`InstFlagNoWord1`): word 1 is the raw count word, written whole.
    if !h.StoreRaw64(pm, size, OffMapCount, u64(n)) {
        fail vm.RangeError
    }
    var i: u32 = 0
    for c in param_cells {
        if (c != 0 && h.ShapeId(c) != closure.CellLayout) || !h.InitRef32(pm, size, MapEntryOffset(i), c) {
            fail vm.RangeError
        }
        i = i +% 1
    }
    // An odd count leaves half a word of padding, which is no field: written 0 so the cell holds no stale bytes.
    if (n & 1) != 0 && !h.StoreRaw32(pm, size, MapEntryOffset(n), 0) {
        fail vm.RangeError
    }
    return pm
}

/// Returns the cell that index `index` of arguments object `args` maps, or 0 when it maps none (an unmapped object, no
/// map, an index past the map, a duplicated name or a broken mapping): HasOwnProperty(map, P) of EX4's internal
/// methods. Four loads (the kind byte, the map, its count, the entry), no allocation.
export MappedCell(h: &elements.ObjectHeap, args: u32, index: u32): u32 {
    if h.Kind(args) != elements.KindMappedArguments {
        return 0
    }
    pm := h.LoadU32(args, MappedFixedEnd, OffParameterMap)
    if pm == 0 || index >= h.LoadU32(pm, OffMapEntries, OffMapCount) {
        return 0
    }
    off := MapEntryOffset(index)
    return h.LoadU32(pm, EntryEnd(off), off)
}

/// Breaks index `index`'s mapping: map.[[Delete]](P). The entry becomes 0 through the `ref32` barrier (BR1).
Unmap(h: mut elements.ObjectHeap, args: u32, index: u32): vm.Error!void {
    pm := h.LoadU32(args, MappedFixedEnd, OffParameterMap)
    off := MapEntryOffset(index)
    if !h.StoreRef32(pm, EntryEnd(off), off, 0) {
        fail vm.RangeError
    }
}

/// ECMA-262 10.4.4.1 [[GetOwnProperty]] (esid sec-arguments-exotic-objects-getownproperty-p) for an index: the own
/// element of arguments object `args`, attributes under its shape flags `flags` (S10), or none.
export ArgumentsGetOwnElement(h: &elements.ObjectHeap, args: u32, index: u32, flags: u16): ?elements.Property {
    // 1. Let desc be OrdinaryGetOwnProperty(args, P). 2. If desc is undefined, return undefined.
    p := ExoticStoreFind(h, args, index) else {
        return none
    }
    // 3-4. Let map be args.[[ParameterMap]]; let isMapped be ! HasOwnProperty(map, P).
    c := MappedCell(h, args, index)
    // 5. If isMapped is true, set desc.[[Value]] to ! Get(map, P).
    v := if c != 0 { closure.LoadCell(h, c) } else { p.value }
    // 6. Return desc.
    return some(elements.Property(value: v, attrs: shape.EffectiveAttrs(flags, p.attrs)))
}

/// ECMA-262 10.4.4.3 [[Get]] (esid sec-arguments-exotic-objects-get-p-receiver) for an own index: a mapped index
/// reads its cell, any other reads the store; none when `args` has no such element (step 3's OrdinaryGet then goes up
/// the prototype chain, the caller's). An accessor element's value is its pair, which the caller calls.
export ArgumentsGetElement(h: &elements.ObjectHeap, args: u32, index: u32): ?word.Value {
    // 1-2. Let map be args.[[ParameterMap]]; let isMapped be ! HasOwnProperty(map, P).
    c := MappedCell(h, args, index)
    // 4. Assert: map contains a formal parameter mapping for P. Return ! Get(map, P).
    if c != 0 {
        return some(closure.LoadCell(h, c))
    }
    // 3. If isMapped is false, then return ? OrdinaryGet(args, P, Receiver).
    p := ExoticStoreFind(h, args, index) else {
        return none
    }
    return some(p.value)
}

/// ECMA-262 10.4.4.4 [[Set]] (esid sec-arguments-exotic-objects-set-p-v-receiver), steps 1 to 3, for index `index`
/// when the receiver is `args` itself (step 1): a mapped index stores JavaScript value `v` into its cell and is done,
/// since its element is a writable data property (a freeze unmaps first, `ArgumentsUnmapAll`) whose stored word is
/// refreshed when the mapping breaks, so step 4's OrdinarySet would store the same value; returns false for any other
/// index, where the caller runs step 4's OrdinarySet (an own element through `ArgumentsDefineElement`).
/// OCT: a mapped index skips step 4's OrdinarySet, whose define would write the same value to the store word, which
/// no read sees while the mapping holds (the word is refreshed when it breaks): one store instead of a store, a
/// define and a second cell store.
export ArgumentsSetMapped(h: mut elements.ObjectHeap, args: u32, index: u32, v: word.Value): bool {
    // 2. Let isMapped be ! HasOwnProperty(map, P).
    c := MappedCell(&*h, args, index)
    // 3. If isMapped is true, then a. Let setStatus be Set(map, P, V, false). b. Assert: setStatus is true. The cell is
    // the parameter's binding, which JavaScript reads: V7 keeps every special 4 to 7 out of it.
    return c != 0 && IsVisibleValue(v) && closure.StoreCell(h, c, v)
}

/// The object side of SetIntegrityLevel(args, frozen) (ECMA-262 7.3.15, esid sec-setintegritylevel) for mapped
/// arguments object `args`: the specification's freeze defines every index non-writable, which breaks each mapping
/// with the element keeping its cell's value (10.4.4.2 steps 4.a and 7.b.ii). S10's frozen flag makes the elements
/// non-writable without those defines, so the freeze calls this first: each mapped element takes its cell's value,
/// keeping its attributes, and the map is dropped. A seal keeps the mappings (no [[Writable]] in its defines). May
/// allocate (a Dictionary store's growth), so a safepoint (E7).
/// OCT: unmaps all mapped parameters when freezing so the object's store retains the frozen values and attributes
/// implied by the specification's per-index property definitions.
export ArgumentsUnmapAll(h: mut elements.ObjectHeap, args: u32): vm.Error!void {
    if h.Kind(args) != elements.KindMappedArguments {
        return
    }
    pm := h.LoadU32(args, MappedFixedEnd, OffParameterMap)
    if pm == 0 {
        return
    }
    n := h.LoadU32(pm, OffMapEntries, OffMapCount)
    var i: u32 = 0
    for i < n {
        // The map is read again for each index because a put may allocate and move cells.
        c := MappedCell(&*h, args, i)
        if c != 0 {
            // A mapped index always has its element (a delete unmaps it), so the put keeps that element's attributes.
            try ExoticStorePut(h, args, i, closure.LoadCell(&*h, c), shape.AttrDefaultData, true)
        }
        i = i +% 1
    }
    if !h.StoreRef32(args, MappedFixedEnd, OffParameterMap, 0) {
        fail vm.RangeError
    }
}

/// ECMA-262 10.4.4.2 [[DefineOwnProperty]] (esid sec-arguments-exotic-objects-defineownproperty-p-desc), after the
/// caller's step 5 validation: stores the element `p` that OrdinaryDefineOwnProperty decided (its value and attributes,
/// `p.value` the descriptor's [[Value]] when `has_value`, else the current value) and keeps the map (step 7).
export ArgumentsDefineElement(h: mut elements.ObjectHeap, args: u32, index: u32, p: elements.Property, has_value: bool): vm.Error!void {
    // 1-2. Let map be args.[[ParameterMap]]; let isMapped be ! HasOwnProperty(map, P).
    c := MappedCell(&*h, args, index)
    accessor := (p.attrs & shape.AttrAccessor) != 0
    // 3-4. If isMapped and IsDataDescriptor(Desc) and Desc has no [[Value]]: newArgDesc.[[Value]] is ! Get(map, P).
    // OCT: step 4.a asks this only when Desc.[[Writable]] is false; doing it for every such define stores the
    // current value, which no read can tell from the stale word kept otherwise (a mapped index reads its cell).
    var value := p.value
    if c != 0 && !accessor && !has_value {
        value = closure.LoadCell(&*h, c)
    }
    // 5. Perform ! OrdinaryDefineOwnProperty(args, P, newArgDesc): its storage half.
    try ExoticStorePut(h, args, index, value, p.attrs, false)
    if c == 0 {
        // 8. Return true.
        return
    }
    // 7.a. If IsAccessorDescriptor(Desc) is true, then perform ! map.[[Delete]](P).
    if accessor {
        try Unmap(h, args, index)
        return
    }
    // 7.b.i. If Desc has a [[Value]] field, then: Set(map, P, Desc.[[Value]], false).
    if has_value && !closure.StoreCell(h, c, value) {
        fail vm.RangeError
    }
    // 7.b.ii. If Desc has a [[Writable]] field and Desc.[[Writable]] is false: ! map.[[Delete]](P).
    if (p.attrs & shape.AttrWritable) == 0 {
        try Unmap(h, args, index)
    }
    // 8. Return true.
}

/// ECMA-262 10.4.4.5 [[Delete]] (esid sec-arguments-exotic-objects-delete-p) for an index of arguments object `args`
/// with shape flags `flags` (S10): false only for a non-configurable element.
export ArgumentsDeleteElement(h: mut elements.ObjectHeap, args: u32, index: u32, flags: u16): vm.Error!bool {
    // 1-2. Let map be args.[[ParameterMap]]; let isMapped be ! HasOwnProperty(map, P).
    c := MappedCell(&*h, args, index)
    // 3. Let result be ? OrdinaryDelete(args, P).
    result := try ExoticStoreDelete(h, args, index, flags)
    // 4. If result is true and isMapped is true, then perform ! map.[[Delete]](P).
    if result && c != 0 {
        try Unmap(h, args, index)
    }
    // 5. Return result.
    return result
}
