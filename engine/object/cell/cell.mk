import oct_base.hash
import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import tuning
import value

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cage.Layer() + trusted.Layer() + halo.Layer() + value.Layer() + tuning.Layer() + hash.Layer()
}

/// Byte offset of word 1 full 32-bit identity hash inside an O7 overflow store (01-values-objects.md O5, O7).
export const OffOverflowHash: u64 = 8

/// Byte offset of word 1 32-bit slot capacity inside an O7 overflow store (01-values-objects.md O7).
export const OffOverflowCap: u64 = 12

/// Header size in bytes of an O7 overflow store (word 0 + word 1).
export const OverflowHeaderBytes: u64 = 16

/// O10 instance type: ordinary JavaScript object.
export const InstanceOrdinary: u16 = 1

/// O10 instance type: Array exotic object (EX1, E10).
export const InstanceArray: u16 = 2

/// O10 instance type: ordinary JavaScript function / closure (CL1).
export const InstanceFunction: u16 = 3

/// O10 instance type: arrow function (CL1).
export const InstanceArrowFunction: u16 = 4

/// O10 instance type: method function (CL1).
export const InstanceMethodFunction: u16 = 5

/// O10 instance type: class constructor function (CL1).
export const InstanceClassConstructor: u16 = 6

/// O10 instance type: generator function (CL1).
export const InstanceGeneratorFunction: u16 = 7

/// O10 instance type: async function (CL1).
export const InstanceAsyncFunction: u16 = 8

/// O10 instance type: async generator function (CL1).
export const InstanceAsyncGeneratorFunction: u16 = 9

/// O10 instance type: bound function exotic object (EX2).
export const InstanceBoundFunction: u16 = 10

/// O10 instance type: Proxy exotic object (EX3).
export const InstanceProxy: u16 = 11

/// O10 instance type: mapped arguments exotic object (EX4).
export const InstanceMappedArguments: u16 = 12

/// O10 instance type: unmapped arguments object (EX4).
export const InstanceUnmappedArguments: u16 = 13

/// O10 instance type: String wrapper exotic object (EX5).
export const InstanceStringWrapper: u16 = 14

/// O10 instance type: Number wrapper object.
export const InstanceNumberWrapper: u16 = 15

/// O10 instance type: Boolean wrapper object.
export const InstanceBooleanWrapper: u16 = 16

/// O10 instance type: Symbol wrapper object.
export const InstanceSymbolWrapper: u16 = 17

/// O10 instance type: BigInt wrapper object.
export const InstanceBigIntWrapper: u16 = 18

/// O10 instance type: Date object.
export const InstanceDate: u16 = 19

/// O10 instance type: RegExp object.
export const InstanceRegExp: u16 = 20

/// O10 instance type: Error object.
export const InstanceError: u16 = 21

/// O10 instance type: Map object.
export const InstanceMap: u16 = 22

/// O10 instance type: Set object.
export const InstanceSet: u16 = 23

/// O10 instance type: WeakMap object.
export const InstanceWeakMap: u16 = 24

/// O10 instance type: WeakSet object.
export const InstanceWeakSet: u16 = 25

/// O10 instance type: WeakRef object.
export const InstanceWeakRef: u16 = 26

/// O10 instance type: FinalizationRegistry object.
export const InstanceFinalizationRegistry: u16 = 27

/// O10 instance type: ArrayBuffer object.
export const InstanceArrayBuffer: u16 = 28

/// O10 instance type: SharedArrayBuffer object (EX10 / 04).
export const InstanceSharedArrayBuffer: u16 = 29

/// O10 instance type: DataView object.
export const InstanceDataView: u16 = 30

/// O10 instance type: Int8Array integer-indexed exotic (TA1).
export const InstanceInt8Array: u16 = 31

/// O10 instance type: Uint8Array integer-indexed exotic (TA1).
export const InstanceUint8Array: u16 = 32

/// O10 instance type: Uint8ClampedArray integer-indexed exotic (TA1).
export const InstanceUint8ClampedArray: u16 = 33

/// O10 instance type: Int16Array integer-indexed exotic (TA1).
export const InstanceInt16Array: u16 = 34

/// O10 instance type: Uint16Array integer-indexed exotic (TA1).
export const InstanceUint16Array: u16 = 35

/// O10 instance type: Int32Array integer-indexed exotic (TA1).
export const InstanceInt32Array: u16 = 36

/// O10 instance type: Uint32Array integer-indexed exotic (TA1).
export const InstanceUint32Array: u16 = 37

/// O10 instance type: Float16Array integer-indexed exotic (TA1).
export const InstanceFloat16Array: u16 = 38

/// O10 instance type: Float32Array integer-indexed exotic (TA1).
export const InstanceFloat32Array: u16 = 39

/// O10 instance type: Float64Array integer-indexed exotic (TA1).
export const InstanceFloat64Array: u16 = 40

/// O10 instance type: BigInt64Array integer-indexed exotic (TA1).
export const InstanceBigInt64Array: u16 = 41

/// O10 instance type: BigUint64Array integer-indexed exotic (TA1).
export const InstanceBigUint64Array: u16 = 42

/// O10 instance type: Promise object.
export const InstancePromise: u16 = 43

/// Tagged utility cells such as array iterators. Suspended frames have a separate layout.
export const InstanceGenerator: u16 = 44

/// O10 instance type: module namespace exotic object (EX7).
export const InstanceModuleNamespace: u16 = 45

/// O10 instance type: global object (EX8).
export const InstanceGlobalObject: u16 = 46

/// O10 instance type: WindowProxy exotic object (EX9).
export const InstanceWindowProxy: u16 = 47

/// O10 instance type: native class instance (`06-embedding.md` N1).
export const InstanceNativeClass: u16 = 48

/// O10 instance type: shared struct object (EX10).
export const InstanceSharedStruct: u16 = 49

// Note: O10 instance types 50..52 are owned by `oct_object.shape` / `oct_object.exotic`
// (`InstanceSharedArray = 50`, `InstanceMutex = 51`, `InstanceCondition = 52`).

/// O10 instance type: `WebAssembly.Module` object (1 raw internal handle word at +16).
export const InstanceWasmModule: u16 = 53

/// O10 instance type: `WebAssembly.Instance` object (raw handle word at +16, traced exports value slot at +24).
export const InstanceWasmInstance: u16 = 54

/// O10 instance type: `WebAssembly.Memory` object (raw handle word at +16, traced cached `.buffer` value slot at +24).
export const InstanceWasmMemory: u16 = 55

/// O10 instance type: `WebAssembly.Table` object (1 raw internal handle word at +16).
export const InstanceWasmTable: u16 = 56

/// O10 instance type: `WebAssembly.Global` object (1 raw internal handle word at +16).
export const InstanceWasmGlobal: u16 = 57

/// A Map or Set iterator keeps the traced owner and its cursor in one cell.
/// Distinct brands let the native next methods reject each other's receivers.
export const InstanceMapIterator: u16 = 58

/// The iterator returned by Set.prototype.values, keys and entries.
export const InstanceSetIterator: u16 = 59

/// A suspended generator or async function owns a frame and an optional
/// request queue. Both point to internal capture lists, never JS objects.
export const InstanceSuspension: u16 = 60

/// The first word records the execution state. The second holds two traced references.
export const SuspensionWords: u8 = 2

/// Collections store a table index and the last live count in one word.
export const CollectionWords: u8 = 1

/// Only the first iterator field is traced. The others hold kind and hint,
/// capacity and generation, and the sequence number of the last entry.
export const CollectionIteratorWords: u8 = 4

/// Byte offset of the raw 64-bit store handle word on every `InstanceWasm*` cell (+16).
export const OffWasmHandle: u64 = cage.ObjectHeaderBytes

/// Byte offset of the traced second internal value slot on `InstanceWasmInstance` (exports) and `InstanceWasmMemory`
/// (cached `.buffer`) cells (+24).
export const OffWasmRefSlot: u64 = cage.ObjectHeaderBytes +% 8

/// O10 engine-internal layout: `DynEnv` scope record (CL4).
export const InstanceInternalDynEnv: u16 = 128

/// O10 engine-internal layout: captured variable Cell (CL3, 16 bytes).
export const InstanceInternalCell: u16 = 129

/// O10 engine-internal layout: O7 overflow property store.
export const InstanceInternalOverflow: u16 = 130

/// Shape id of an O7 overflow store: an internal cell's shape id is its internal instance type (01 section 2, O10).
export const InternalShapeOverflowStore: u32 = u32(InstanceInternalOverflow)

/// O10 engine-internal layout: PR2 accessor pair cell (24 bytes).
export const InstanceInternalAccessorPair: u16 = 131

/// O10 engine-internal layout: flat inline string cell (T11); `oct_object.string` registers its row.
export const InstanceInternalStringFlat: u16 = 132

/// O10 engine-internal layout: rope string cell (T11).
export const InstanceInternalStringRope: u16 = 133

/// O10 engine-internal layout: slice string cell (T11).
export const InstanceInternalStringSlice: u16 = 134

/// O10 engine-internal layout: thin forwarding string cell (T11); `oct_object.string` registers its row.
export const InstanceInternalStringThin: u16 = 135

/// O10 engine-internal layout: Symbol cell (SY1, 24 bytes).
export const InstanceInternalSymbol: u16 = 136

/// O10 engine-internal layout: BigInt cell (BG1).
export const InstanceInternalBigInt: u16 = 137

/// Returns true for the function instance types, whose cells add k capture words (CL1, O9).
export IsFunctionType(t: u16): bool {
    return t >= InstanceFunction && t <= InstanceAsyncGeneratorFunction
}

/// Returns true for the typed arrays, the integer-indexed exotics (EX6).
export IsTypedArrayType(t: u16): bool {
    return t >= InstanceInt8Array && t <= InstanceBigUint64Array
}

/// Returns true for the instance types whose shapes take no plain shape-keyed property IC (PR4): Proxy, mapped
/// arguments, the String wrapper, the module namespace, the global object (its named properties are property cells,
/// EX8), WindowProxy, and the typed arrays (EX6). Unmapped arguments and bound functions are ordinary (EX2, EX4).
export IsExoticGetType(t: u16): bool {
    return t == InstanceProxy || t == InstanceMappedArguments || t == InstanceStringWrapper || t == InstanceModuleNamespace || t == InstanceGlobalObject || t == InstanceWindowProxy || IsTypedArrayType(t)
}

MakeDesc(
    inst: u16,
    fixed_words: u8,
    flags: u8,
    has_word1: u8,
    k0: u8,
    k1: u8,
    k2: u8,
    k3: u8,
): trusted.InstanceTypeDesc {
    exotic := if IsExoticGetType(inst) { trusted.InstFlagExoticGet } else { u8(0) }
    return trusted.InstanceTypeDesc(
        instance_type: inst,
        fixed_internal_words: fixed_words,
        flags: flags | exotic,
        var_count_offset: 0,
        has_word1_refs: has_word1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [k0, k1, k2, k3, 0, 0, 0, 0],
    )
}

/// `d` with a variable part of `value` words of `kind` (`VarCaptures` or `VarSlots`), counted by the raw 32-bit word
/// at byte `count_off`, which sizes the cell (O1, review QR6).
VarValues(d: trusted.InstanceTypeDesc, count_off: u64, kind: u8): trusted.InstanceTypeDesc {
    var v := d
    v.var_count_offset = Trunc[u8](count_off)
    v.var_unit = 8
    v.var_kind = kind
    return v
}

/// The row of internal layout `inst` (O10) with an 8-byte header and no word 1, `words` fixed internal words of
/// `kinds`, and a variable part of `unit`-byte units of `kind` counted by the raw 32-bit field at byte `count_off`
/// (O1, O9, O11; QR6); `flags` adds `InstFlagVarMinWord` or `InstFlagVarPresence`. The module that owns such a layout
/// registers its row with it: `oct_object.string`'s strings and index, `oct_object.elements`' lattice stores.
export InternalVarLayout(inst: u16, words: u8, kinds: [8]u8, flags: u8, count_off: u64, unit: u8, kind: u8): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: inst,
        fixed_internal_words: words,
        flags: trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1 | flags,
        var_count_offset: Trunc[u8](count_off),
        has_word1_refs: 0,
        var_unit: unit,
        var_kind: kind,
        field_kinds: kinds,
    )
}

/// The row of an O7-shaped table cell `inst`: word 1 raw (a 32-bit field, then the slot count at `OffOverflowCap`,
/// which sizes the cell, O1), then `value` slots that are property slots, so V7's slot rules apply (review QR1). The
/// overflow store's row (a property dictionary is one, S18) and the Dictionary elements store's (E9;).
export SlotTableLayout(inst: u16): trusted.InstanceTypeDesc {
    return VarValues(MakeDesc(inst, 0, trusted.InstFlagInternalLayout, 0, 0, 0, 0, 0), OffOverflowCap, trusted.VarSlots)
}

/// Populates `tbl` with every O10 instance type and its O9/O11 internal field-kind map, except the variable
/// layouts whose owning module registers its own rows with their sizing rule (O1; heap-access ruling): the flat and
/// thin strings and the breadcrumb index (`oct_object.string.RegisterTypes`) and the elements stores, 250 to 255
/// (`oct_object.elements.RegisterStoreTypes`). The layouts of Array (E10), the bound function (EX2), Proxy (EX3), the
/// wrappers (EX5), the shared struct (EX10) and the internal cells their sections fix are those sections'; the others
/// are provisional until their owning sections write them (13's builtins, CL1 at L1-22, EX4), and each owner replaces
/// its row (review Q11).
export PopulateInstanceTypeTable(tbl: mut trusted.InstanceTypeTable): vm.Error!void {
    val := trusted.FieldKindValue
    raw_k := trusted.FieldKindRaw
    ref_lo := trusted.FieldKindRef32Lo
    ref_hi := trusted.FieldKindRef32Hi
    ref_pair := trusted.FieldKindRef32Pair
    int_now1 := trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1

    try tbl.Register(MakeDesc(InstanceOrdinary, 0, 0, 1, 0, 0, 0, 0))
    try tbl.Register(MakeDesc(InstanceArray, 1, 0, 1, val, 0, 0, 0))

    // Function layouts (CL1): code or function index (raw), capture count k (raw, at byte 24), home object (value).
    for ftype in [
        InstanceFunction,
        InstanceArrowFunction,
        InstanceMethodFunction,
        InstanceClassConstructor,
        InstanceGeneratorFunction,
        InstanceAsyncFunction,
        InstanceAsyncGeneratorFunction,
    ] {
        try tbl.Register(VarValues(MakeDesc(ftype, 3, 0, 1, raw_k, raw_k, val, 0), 24, trusted.VarCaptures))
    }

    try tbl.Register(MakeDesc(InstanceBoundFunction, 3, 0, 1, val, val, ref_lo, 0))
    try tbl.Register(MakeDesc(InstanceProxy, 2, 0, 1, val, val, 0, 0))
    try tbl.Register(MakeDesc(InstanceMappedArguments, 3, 0, 1, val, val, ref_lo, 0))
    try tbl.Register(MakeDesc(InstanceUnmappedArguments, 2, 0, 1, val, val, 0, 0))
    for wrapper in [InstanceStringWrapper, InstanceNumberWrapper, InstanceBooleanWrapper, InstanceSymbolWrapper, InstanceBigIntWrapper, InstanceDate, InstanceWeakRef] {
        try tbl.Register(MakeDesc(wrapper, 1, 0, 1, val, 0, 0, 0))
    }
    try tbl.Register(MakeDesc(InstanceRegExp, 3, 0, 1, val, raw_k, raw_k, 0))
    try tbl.Register(MakeDesc(InstanceError, 2, 0, 1, raw_k, val, 0, 0))
    for col in [InstanceMap, InstanceSet] {
        try tbl.Register(MakeDesc(col, CollectionWords, 0, 1, ref_lo, 0, 0, 0))
    }
    for cursor in [InstanceMapIterator, InstanceSetIterator] {
        try tbl.Register(MakeDesc(cursor, CollectionIteratorWords, 0, 1, val, raw_k, raw_k, raw_k))
    }
    for raw_one in [InstanceWeakMap, InstanceWeakSet, InstanceSharedArrayBuffer, InstanceGlobalObject] {
        try tbl.Register(MakeDesc(raw_one, 1, 0, 1, raw_k, 0, 0, 0))
    }
    // ArrayBuffer carries `OffBufferMeta` (+16) and `OffBufferExt` (+24) for DataCage / external Wasm backing & detach key.
    try tbl.Register(MakeDesc(InstanceArrayBuffer, 2, 0, 1, raw_k, raw_k, 0, 0))
    try tbl.Register(MakeDesc(InstanceFinalizationRegistry, 2, 0, 1, val, raw_k, 0, 0))
    try tbl.Register(MakeDesc(InstanceDataView, 3, 0, 1, val, raw_k, raw_k, 0))
    var ta := InstanceInt8Array
    for ta <= InstanceBigUint64Array {
        try tbl.Register(MakeDesc(ta, 4, 0, 1, val, raw_k, raw_k, raw_k))
        ta = ta +% 1
    }
    try tbl.Register(MakeDesc(InstancePromise, 3, 0, 1, raw_k, val, ref_pair, 0))
    try tbl.Register(MakeDesc(InstanceGenerator, 3, 0, 1, raw_k, val, ref_lo, 0))
    try tbl.Register(MakeDesc(InstanceSuspension, SuspensionWords, 0, 1, raw_k, ref_pair, 0, 0))
    try tbl.Register(MakeDesc(InstanceModuleNamespace, 2, 0, 1, raw_k, ref_lo, 0, 0))
    try tbl.Register(MakeDesc(InstanceWindowProxy, 1, 0, 1, val, 0, 0, 0))
    try tbl.Register(MakeDesc(InstanceNativeClass, 2, 0, 1, raw_k, raw_k, 0, 0))
    // EX10: no word 1 references (no elements, no overflow); the lock word and the hash share the first raw word.
    try tbl.Register(MakeDesc(InstanceSharedStruct, 1, 0, 0, raw_k, 0, 0, 0))

    // WebAssembly Core 2.0 host object cells (W1D).
    for wasm_one in [InstanceWasmModule, InstanceWasmTable, InstanceWasmGlobal] {
        try tbl.Register(MakeDesc(wasm_one, 1, 0, 1, raw_k, 0, 0, 0))
    }
    for wasm_two in [InstanceWasmInstance, InstanceWasmMemory] {
        try tbl.Register(MakeDesc(wasm_two, 2, 0, 1, raw_k, val, 0, 0))
    }

    // Engine-internal layouts (O10, CL3, CL4, PR2, O7, T11, SY1). The BigInt cell's row, whose limb count sizes it, is
    // `oct_object.bigint.RegisterTypes`'s (BG1).
    try tbl.Register(MakeDesc(InstanceInternalDynEnv, 3, int_now1, 0, raw_k, val, val, 0))
    try tbl.Register(MakeDesc(InstanceInternalCell, 1, int_now1, 0, val, 0, 0, 0))
    // O7: word 1 is raw (the hash and the slot count), and the slot count at byte 12 sizes the cell (O1).
    try tbl.Register(SlotTableLayout(InstanceInternalOverflow))
    try tbl.Register(MakeDesc(InstanceInternalAccessorPair, 2, int_now1, 0, val, val, 0, 0))
    try tbl.Register(MakeDesc(InstanceInternalStringRope, 3, int_now1, 0, raw_k, ref_hi, ref_lo, 0))
    try tbl.Register(MakeDesc(InstanceInternalStringSlice, 3, int_now1, 0, raw_k, ref_hi, raw_k, 0))
    try tbl.Register(MakeDesc(InstanceInternalSymbol, 2, int_now1, 0, raw_k, val, 0, 0))
}

/// Computes the byte size of an object cell with internal_words and inline_capacity slots (O1, O7).
/// Always a multiple of 8 bytes >= 16, using wrapping u64 arithmetic (CS20).
export ObjectCellSize(internal_words: u32, inline_capacity: u32): u64 {
    total_words := u64(internal_words) +% u64(inline_capacity)
    return cage.ObjectHeaderBytes +% (total_words << 3)
}

/// Computes the byte offset of inline property slot_index in an object cell (O7: 16 + 8*internal_words + 8*slot_index).
export InlineSlotOffset(internal_words: u32, slot_index: u32): u64 {
    word_index := u64(internal_words) +% u64(slot_index)
    return cage.ObjectHeaderBytes +% (word_index << 3)
}

/// Computes the byte size of an O7 overflow property store holding `slot_cap` slots (`16 + 8 * slot_cap`).
/// An empty overflow store (`slot_cap == 0`, allocated only for O5 identity hash) is 16 bytes.
export OverflowCellSize(slot_cap: u32): u64 {
    return OverflowHeaderBytes +% (u64(slot_cap) << 3)
}

/// Computes the byte offset of overflow property slot `overflow_slot` inside an O7 overflow store.
export OverflowSlotOffset(overflow_slot: u32): u64 {
    return OverflowHeaderBytes +% (u64(overflow_slot) << 3)
}

/// Initializes an object cell's word 0 (at field widths) and word 1 (two ref32 fields) (O2, O3, O11, AL1).
/// Masks kind to bits 0..4 (KindMask) so bits 5..7 stay reserved zero.
export InitObjectHeader(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    index: u32,
    cell_size: u64,
    shape_id: u32,
    kind: u8,
    gc: u8,
    elements: u32,
    overflow: u32,
): bool {
    if !c.InitWord0(bounds, index, cell_size, shape_id, kind & cage.KindMask, gc, 0) {
        return false
    }
    return c.InitWord1(bounds, index, cell_size, elements, overflow)
}

/// Initializes an O7 overflow property store cell at `ov_idx` with `slot_cap` slots and initial `hash32` (O5, O7, AL7).
/// Every property slot is initialized to `word.Undefined` so tracing never sees an uninitialized word.
export InitOverflowStore(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    ov_idx: u32,
    slot_cap: u32,
    gc: u8,
    hash32: u32,
): bool {
    ov_size := OverflowCellSize(slot_cap)
    if !c.InitWord0(bounds, ov_idx, ov_size, InternalShapeOverflowStore, 0, gc, 0) {
        return false
    }
    // Word 1 holds hash32 (+8) and slot capacity (+12) as two 4-byte fields (never 8-byte mixed access, O2/O11).
    if !c.InitWord1(bounds, ov_idx, ov_size, hash32, slot_cap) {
        return false
    }
    var i: u32 = 0
    for i < slot_cap {
        if !c.InitValueSlot(bounds, ov_idx, ov_size, OverflowSlotOffset(i), word.Undefined) {
            return false
        }
        i = i +% 1
    }
    return true
}

/// Reads the 32-bit identity hash stored in overflow store word 1 (+8, O5, O7).
export OverflowHash(c: &cage.Cage, bounds: cage.NurseryBounds, ov_idx: u32, ov_size: u64): u32 {
    return c.LoadRef32(bounds, ov_idx, ov_size, OffOverflowHash)
}

/// Reads the 32-bit slot capacity stored in overflow store word 1 (+12, O7).
export OverflowCapacity(c: &cage.Cage, bounds: cage.NurseryBounds, ov_idx: u32, ov_size: u64): u32 {
    return c.LoadRef32(bounds, ov_idx, ov_size, OffOverflowCap)
}

/// Loads overflow property slot `overflow_slot` with relaxed 8-byte atomic semantics (O7, V5).
export LoadOverflowSlot(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    ov_idx: u32,
    ov_size: u64,
    overflow_slot: u32,
): word.Value {
    return c.LoadValueSlot(bounds, ov_idx, ov_size, OverflowSlotOffset(overflow_slot))
}

/// Stores `val` into overflow property slot `overflow_slot` with relaxed 8-byte atomic semantics (O7, V5).
export StoreOverflowSlot(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    ov_idx: u32,
    ov_size: u64,
    overflow_slot: u32,
    val: word.Value,
): bool {
    return c.StoreValueSlot(bounds, ov_idx, ov_size, OverflowSlotOffset(overflow_slot), val)
}

/// Computes the next O7 overflow capacity when growing (`max(OverflowMinGrowCap, cur_cap * 2, min_needed)`).
export NextOverflowCapacity(cur_cap: u32, min_needed: u32): u32 {
    doubled := if cur_cap == 0 {
        tuning.OverflowMinGrowCap
    } else if cur_cap > 0x7FFF_FFFF {
        cur_cap
    } else {
        cur_cap << 1
    }
    var cap := if doubled < tuning.OverflowMinGrowCap { tuning.OverflowMinGrowCap } else { doubled }
    if cap < min_needed {
        cap = min_needed
    }
    return cap
}

/// Grows an object's O7 overflow store into `new_ov_idx` (pre-allocated with `new_cap` slots),
/// copying the identity hash and all existing slots, filling unused slots with `undefined`,
/// and updating the object's `overflow` ref32 (O7, AL7, OS6).
export GrowOverflowStore(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    obj_idx: u32,
    obj_size: u64,
    old_ov_idx: u32,
    new_ov_idx: u32,
    new_cap: u32,
    gc: u8,
): bool {
    if new_ov_idx == 0 || new_cap < tuning.OverflowMinGrowCap {
        return false
    }
    var hash32: u32 = 0
    var old_cap: u32 = 0
    if old_ov_idx != 0 {
        // Read capacity from minimal 16-byte header first, then copy slots safely.
        old_cap = OverflowCapacity(c, bounds, old_ov_idx, OverflowHeaderBytes)
        old_size := OverflowCellSize(old_cap)
        hash32 = OverflowHash(c, bounds, old_ov_idx, old_size)
        if new_cap < old_cap {
            return false
        }
        if !InitOverflowStore(c, bounds, new_ov_idx, new_cap, gc, hash32) {
            return false
        }
        new_size := OverflowCellSize(new_cap)
        var i: u32 = 0
        for i < old_cap {
            v := LoadOverflowSlot(c, bounds, old_ov_idx, old_size, i)
            if !StoreOverflowSlot(c, bounds, new_ov_idx, new_size, i, v) {
                return false
            }
            i = i +% 1
        }
    } else {
        if !InitOverflowStore(c, bounds, new_ov_idx, new_cap, gc, 0) {
            return false
        }
    }
    return SetOverflowRef(c, bounds, obj_idx, obj_size, new_ov_idx)
}

/// The agent's HS3 identity-hash generator (01-values-objects.md HS3, O5): a counter through the keyed mix, seeded from
/// the cluster secret and the agent id. Its state, the seed and the counter, lives in the HS3 words of the agent's
/// object-state record, reached through the record's typed O(1) accessors (objects-core P8). The seed
/// never changes after New, so the handle keeps it; a draw reads and writes the counter.
export view struct AgentHashGen {
    state: &halo.AgentObjectState
    secret: hash.Secret
    seed: u64
}

/// Seeds agent `agent_id`'s generator in its object-state record (HS3).
export AgentHashGen.New(state: &halo.AgentObjectState, agent_id: u32, secret: hash.Secret): AgentHashGen from state {
    st := hash.IdentityHashState.New(u64(agent_id), secret)
    state.SetHashSeed(st.seed)
    state.SetHashCounter(st.counter)
    return AgentHashGen(state: state, secret: secret, seed: st.seed)
}

/// Draws the next identity hash: 32 bits whose low 16 are never 0, so neither `hash16` nor the full hash is ever the
/// "no hash yet" value (O5).
export AgentHashGen.Next(&self): u32 {
    var st := hash.IdentityHashState(seed: self.seed, counter: self.state.HashCounter())
    h := hash.NextIdentityHash(mut st, self.secret)
    self.state.SetHashCounter(st.counter)
    return h
}

/// Returns the identity hash of a private object, drawing one on first use (O5). It lives in word 1 of the object's
/// overflow store; an object without one gets the empty 16-byte store the caller allocated at `empty_ov_idx`.
/// The object is private, so only this agent writes the word: a 4-byte store, no compare-and-swap.
export PrivateObjectIdentityHash(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    obj_idx: u32,
    obj_size: u64,
    empty_ov_idx: u32,
    hasher: &AgentHashGen,
): ?u32 {
    ov_idx := OverflowRef(c, bounds, obj_idx, obj_size)
    if ov_idx != 0 {
        // The hash is in the store's 16-byte header, so the header is all this reads or writes: no capacity load, and
        // no cell size taken from a heap word.
        existing := OverflowHash(c, bounds, ov_idx, OverflowHeaderBytes)
        if existing != 0 {
            return some(existing)
        }
        h := hasher.Next()
        // The hash is a raw 4-byte field (O7, O11); Cage.StoreRef32 is the store at that width.
        if !c.StoreRef32(bounds, ov_idx, OverflowHeaderBytes, OffOverflowHash, h) {
            return none
        }
        _ = AssignHash16(c, bounds, obj_idx, obj_size, Trunc[u16](h))
        return some(h)
    }
    if empty_ov_idx == 0 {
        return none
    }
    h := hasher.Next()
    if !InitOverflowStore(c, bounds, empty_ov_idx, 0, 0, h) || !SetOverflowRef(c, bounds, obj_idx, obj_size, empty_ov_idx) {
        return none
    }
    _ = AssignHash16(c, bounds, obj_idx, obj_size, Trunc[u16](h))
    return some(h)
}

/// Returns the identity hash of a public or pinned object, which any agent may hash at once (O5): the full hash is
/// published once, by a 4-byte CAS from 0 on its overflow store's word 1, or, with no overflow store, by an insert into
/// the cluster's pinned-hash table (such cells never move). Every caller gets the one winning value.
export PinnedObjectIdentityHash(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    pool: &trusted.TrustedPool,
    pinned_hashes: &trusted.ConcurrentTable[u32, u32],
    obj_idx: u32,
    obj_size: u64,
    hasher: &AgentHashGen,
): vm.Error!u32 {
    ov_idx := bt.CellLoadRef32(c, obj_idx, obj_size, cage.OffOverflow)
    var h: u32 = 0
    if ov_idx != 0 {
        // As in PrivateObjectIdentityHash, only the store's header is touched.
        h = bt.CellLoadRef32(c, ov_idx, OverflowHeaderBytes, OffOverflowHash)
        if h == 0 {
            cand := hasher.Next()
            cas := bt.CellCasU32(c, ov_idx, OverflowHeaderBytes, OffOverflowHash, 0, cand)
            h = if cas.ok { cand } else { cas.value }
        }
    } else if existing := pinned_hashes.Get(obj_idx) {
        h = existing
    } else {
        h = (try pinned_hashes.InsertIfAbsent(pool, obj_idx, hasher.Next())).value
    }
    if h == 0 {
        fail vm.RangeError
    }
    // hash16 caches the low half; the full hash above is authoritative, so a lost CAS changes nothing. A cell whose
    // hash16 is set, such as a read-only image cell (02 IMG3), is only read.
    _ = bt.CellCasAux16(c, obj_idx, obj_size, 0, Trunc[u16](h))
    return h
}

/// Hash function of the pinned-hash table, a `ConcurrentTable[u32, u32]` keyed by cage index (O5).
export HashCageIndex(idx: u32): u64 {
    return trusted.Mix64(u64(idx))
}

/// Equality predicate for `ConcurrentTable[u32, u32]` pinned-hash tables (O5).
export EqCageIndex(a: u32, b: u32): bool {
    return a == b
}

/// Reads an object cell's shape id (word 0 bytes 0..3, O2).
export ShapeId(c: &cage.Cage, bounds: cage.NurseryBounds, index: u32, cell_size: u64): u32 {
    return c.LoadShapeId(bounds, index, cell_size)
}

/// Publishes a new shape id on an object cell with release ordering (O2, OS5).
export SetShapeId(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    index: u32,
    cell_size: u64,
    shape_id: u32,
): bool {
    return c.StoreShapeId(bounds, index, cell_size, shape_id)
}

/// Reads an object cell's elements kind byte (word 0 byte 4, bits 0..4, O4).
export ElementsKind(c: &cage.Cage, bounds: cage.NurseryBounds, index: u32, cell_size: u64): u8 {
    return c.LoadAux8(bounds, index, cell_size) & cage.KindMask
}

/// Writes an object cell's elements kind byte (word 0 byte 4, masked to bits 0..4, O2, O4).
export SetElementsKind(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    index: u32,
    cell_size: u64,
    kind: u8,
): bool {
    return c.StoreAux8(bounds, index, cell_size, kind & cage.KindMask)
}

/// Reads a cell's O3 gc byte (word 0 byte 5, acquire order).
export GcFlags(c: &cage.Cage, bounds: cage.NurseryBounds, index: u32, cell_size: u64): u8 {
    return c.LoadGc(bounds, index, cell_size)
}

/// Atomically sets O3 gc byte bits (1-byte fetch-or, O2, O3).
export SetGcFlags(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    index: u32,
    cell_size: u64,
    flag_bits: u8,
): u8 {
    return c.FetchOrGc(bounds, index, cell_size, flag_bits)
}

/// Atomically clears O3 gc byte bits (1-byte fetch-and with bitwise NOT of flag_bits, O2, O3).
export ClearGcFlags(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    index: u32,
    cell_size: u64,
    flag_bits: u8,
): u8 {
    return c.FetchAndGc(bounds, index, cell_size, ~flag_bits)
}

/// Reads an object cell's 16-bit identity hash prefix (word 0 bytes 6..7, O5).
export Hash16(c: &cage.Cage, bounds: cage.NurseryBounds, index: u32, cell_size: u64): u16 {
    return c.LoadAux16(bounds, index, cell_size)
}

/// Assigns an object cell's 16-bit identity hash once via 2-byte CAS from 0 (O2, O5).
/// Refuses hash16 == 0 (0 is the "no hash yet" sentinel per O5).
/// Returns (ok: true, value: 0) on first assignment, or (ok: false, value: existing) if already set or zero.
export AssignHash16(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    index: u32,
    cell_size: u64,
    hash16: u16,
): (ok: bool, value: u16) {
    if hash16 == 0 {
        return (ok: false, value: 0)
    }
    return c.CasAux16(bounds, index, cell_size, 0, hash16)
}

/// Forwards a moved cell to new_index via O6's 4-byte shape_id store + 1-byte release fetch-or.
export ForwardTo(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    index: u32,
    cell_size: u64,
    new_index: u32,
): u8 {
    return c.ForwardCell(bounds, index, cell_size, new_index)
}

/// Reads object word 1 elements ref32 (bytes 8..11, O11).
export ElementsRef(c: &cage.Cage, bounds: cage.NurseryBounds, index: u32, cell_size: u64): u32 {
    return c.LoadRef32(bounds, index, cell_size, cage.OffElements)
}

/// Writes object word 1 elements ref32 (bytes 8..11, O11).
export SetElementsRef(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    index: u32,
    cell_size: u64,
    elements_idx: u32,
): bool {
    return c.StoreRef32(bounds, index, cell_size, cage.OffElements, elements_idx)
}

/// Reads object word 1 overflow ref32 (bytes 12..15, O11).
export OverflowRef(c: &cage.Cage, bounds: cage.NurseryBounds, index: u32, cell_size: u64): u32 {
    return c.LoadRef32(bounds, index, cell_size, cage.OffOverflow)
}

/// Writes object word 1 overflow ref32 (bytes 12..15, O11).
export SetOverflowRef(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    index: u32,
    cell_size: u64,
    overflow_idx: u32,
): bool {
    return c.StoreRef32(bounds, index, cell_size, cage.OffOverflow, overflow_idx)
}

/// Initializes an inline property Value slot before publication (AL1, O7, V5).
export InitInlineSlot(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    index: u32,
    cell_size: u64,
    internal_words: u32,
    slot_index: u32,
    val: word.Value,
): bool {
    off := InlineSlotOffset(internal_words, slot_index)
    return c.InitValueSlot(bounds, index, cell_size, off, val)
}

/// Loads an inline property Value slot with relaxed 8-byte atomic semantics (O7, O11, V5).
export LoadInlineSlot(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    index: u32,
    cell_size: u64,
    internal_words: u32,
    slot_index: u32,
): word.Value {
    off := InlineSlotOffset(internal_words, slot_index)
    return c.LoadValueSlot(bounds, index, cell_size, off)
}

/// Stores an inline property Value slot with relaxed 8-byte atomic semantics (O7, O11, V5).
export StoreInlineSlot(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    index: u32,
    cell_size: u64,
    internal_words: u32,
    slot_index: u32,
    val: word.Value,
): bool {
    off := InlineSlotOffset(internal_words, slot_index)
    return c.StoreValueSlot(bounds, index, cell_size, off, val)
}
