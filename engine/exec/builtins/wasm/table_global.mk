// `WebAssembly.Table` (`length`, `get`, `set`, `grow`), `WebAssembly.Global` (`value`, `valueOf`),
// and JS <-> WebAssembly value conversion helpers (`ToWasmValFromJs`, `ToJsFromWasmVal`).
// 100% pure safe Mk (zero unsafe); strict CS38 moving-GC rooting throughout.

import oct_base.bits
import builtins.bigint
import builtins.object
import front_wasm = oct_front.wasm
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime
import wasm

/// Fixed byte size of 1-internal-word `InstanceWasmTable` and `InstanceWasmGlobal` cells (16 + 8 = 24).
const WasmSingleWordCellBytes: u64 = cage.ObjectHeaderBytes +% 8

const TableFlagHasMax: u64 = u64(1) << 32
const TableFlagExternRef: u64 = u64(1) << 33

const GlobalFlagMutable: u64 = u64(1) << 8

/// Allocates an `InstanceWasm*` cell with explicit `elements_kind` and prototype from `t[proto_slot]` (or `default_proto`).
AllocWasmCellWithProto(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    proto_slot: u64,
    instance_type: u16,
    internal_words: u8,
    elem_kind: u8,
    default_proto: realm.IntrinsicId,
): bool {
    proto := t.Load(&*env.vs, proto_slot)
    var key := realm.EncodeIntrinsicProto(default_proto)
    var owner: u32 = 0
    if word.IsObject(proto) && proto != env.realm.GetIntrinsic(default_proto) {
        var h := runtime.HeapOf(mut *env.s)
        info := runtime.PrototypeKey(mut h, env.ss, word.RefIndex(t.Load(&*env.vs, proto_slot))) else {
            _ = runtime.InternalIn(env)
            return false
        }
        key = info.key
        if info.private {
            owner = env.realm.AgentId()
        }
    }
    sid := env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(instance_type, key, 0, internal_words, env.realm.Subspace(), owner)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elem_kind, &closure.NoSlots) else {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, out_slot, word.EncodeObjectUnchecked(o.idx))
    return true
}

// ---- `WebAssembly.Table` ----

/// True iff `v` is a `WebAssembly.Table` object (`cell.InstanceWasmTable`).
IsWasmTableObj(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    return env.ss.GetShape(sid).instance_type == cell.InstanceWasmTable
}

/// Checks `v` is a `WebAssembly.Table`, returning its cage index or `none` with `TypeError` pending.
RequireWasmTable(env: mut runtime.Env, v: word.Value, msg: str): ?u32 {
    if !IsWasmTableObj(&*env, v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    return some(word.RefIndex(v))
}

WasmTableElemType(env: &runtime.Env, tbl_idx: u32): front_wasm.RefType {
    meta := env.s.bt.CellLoadValue(env.s.c, tbl_idx, WasmSingleWordCellBytes, cell.OffWasmHandle)
    return if (meta & TableFlagExternRef) != 0 { front_wasm.RefType.ExternRef } else { front_wasm.RefType.FuncRef }
}

WasmTableMax(env: &runtime.Env, tbl_idx: u32): ?u32 {
    meta := env.s.bt.CellLoadValue(env.s.c, tbl_idx, WasmSingleWordCellBytes, cell.OffWasmHandle)
    if (meta & TableFlagHasMax) == 0 {
        return none
    }
    return some(Trunc[u32](meta & 0xFFFF_FFFF))
}

/// Allocates a new `InstanceWasmTable` in `t[out_slot]` initialized to `t[init_slot]` across `initial` elements.
AllocWasmTable(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    proto_slot: u64,
    init_slot: u64,
    elem_type: front_wasm.RefType,
    initial: u32,
    has_max: bool,
    max_len: u32,
): word.Value {
    if initial > wasm.MaxTableSize || (has_max && initial > max_len) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly.Table limits out of range")
    }
    if !AllocWasmCellWithProto(env, t, out_slot, proto_slot, cell.InstanceWasmTable, 1, elements.KindPackedAny, realm.IntrinsicId.WebAssemblyTableProto) {
        return word.Exc
    }
    var meta: u64 = if has_max { u64(max_len) | TableFlagHasMax } else { 0 }
    if elem_type == front_wasm.RefType.ExternRef {
        meta = meta | TableFlagExternRef
    }
    _ = env.s.bt.CellStoreValue(env.s.c, word.RefIndex(t.Load(&*env.vs, out_slot)), WasmSingleWordCellBytes, cell.OffWasmHandle, meta)

    if initial > 0 {
        var h := runtime.HeapOf(mut *env.s)
        sv := elements.NewLatticeStore(mut h, elements.KindPackedAny, initial, initial, 0) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly.Table allocation failed")
        }
        init_v := t.Load(&*env.vs, init_slot)
        var i: u32 = 0
        for i < initial {
            _ = elements.WriteSlot(mut h, &sv, i, init_v, true)
            i = i +% 1
        }
        if !elements.InstallStore(mut h, word.RefIndex(t.Load(&*env.vs, out_slot)), &sv) {
            return runtime.InternalIn(env)
        }
    }
    return t.Load(&*env.vs, out_slot)
}

/// Validates JS value `v` for storage into a table/global of `elem_type`, returning normalized value or `none` (TypeError pending).
ValidateTableElement(env: mut runtime.Env, elem_type: front_wasm.RefType, v: word.Value, allow_undef_default: bool): ?word.Value {
    if elem_type == front_wasm.RefType.ExternRef {
        return some(v)
    }
    if word.IsNull(v) {
        return some(word.Null)
    }
    if allow_undef_default && word.IsUndefined(v) {
        return some(word.Null)
    }
    if IsWasmExportedFunc(&*env, v) {
        return some(v)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly funcref must be null or an exported WebAssembly function")
    return none
}

/// Grows the `InstanceWasmTable` rooted at `t[tbl_slot]` by `delta` elements filled with `t[val_slot]`.
/// Returns `some(old_len)` on success, or `none` on limit/OOM failure without throwing.
GrowWasmTableObj(env: mut runtime.Env, t: &runtime.Temps, tbl_slot: u64, val_slot: u64, delta: u32): ?u32 {
    tbl_idx := word.RefIndex(t.Load(&*env.vs, tbl_slot))
    old_len := AnySlotLen(&*env, tbl_idx)
    if delta > wasm.MaxTableSize || old_len > wasm.MaxTableSize -% delta {
        return none
    }
    new_len := old_len +% delta
    if m := WasmTableMax(&*env, tbl_idx) {
        if new_len > m {
            return none
        }
    }
    if delta == 0 {
        return some(old_len)
    }
    old_store := env.s.bt.CellLoadRef32(env.s.c, tbl_idx, cage.ObjectHeaderBytes, cage.OffElements)
    var old_cap: u32 = 0
    if old_store != 0 {
        old_cap = env.s.bt.CellLoadRef32(env.s.c, old_store, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    }
    if new_len <= old_cap && old_store != 0 {
        var i := old_len
        for i < new_len {
            if !StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, tbl_slot)), i, t.Load(&*env.vs, val_slot)) {
                return none
            }
            i = i +% 1
        }
        st_now := env.s.bt.CellLoadRef32(env.s.c, word.RefIndex(t.Load(&*env.vs, tbl_slot)), cage.ObjectHeaderBytes, cage.OffElements)
        size := elements.LatticeStoreBytes(elements.KindPackedAny, old_cap)
        _ = env.s.bt.CellStoreRef32(env.s.c, st_now, size, elements.OffStoreLength, new_len)
        return some(old_len)
    }
    var new_cap := if old_cap == 0 { new_len } else { old_cap *% 2 }
    if new_cap < new_len {
        new_cap = new_len
    }
    if new_cap > wasm.MaxTableSize {
        new_cap = new_len
    }
    var h := runtime.HeapOf(mut *env.s)
    sv := elements.NewLatticeStore(mut h, elements.KindPackedAny, new_cap, new_len, 0) else {
        return none
    }
    // Reload table & old store after GC allocation (CS38).
    tbl_now := word.RefIndex(t.Load(&*env.vs, tbl_slot))
    old_st2 := h.Blocks().CellLoadRef32(h.Cage(), tbl_now, cage.ObjectHeaderBytes, cage.OffElements)
    if old_st2 != 0 && old_len > 0 {
        old_c2 := h.Blocks().CellLoadRef32(h.Cage(), old_st2, elements.StoreHeaderBytes, elements.OffStoreCapacity)
        old_sz2 := elements.LatticeStoreBytes(elements.KindPackedAny, old_c2)
        var i: u32 = 0
        for i < old_len {
            ev := h.Blocks().CellLoadValue(h.Cage(), old_st2, old_sz2, elements.StoreHeaderBytes +% (u64(i) << 3))
            _ = elements.WriteSlot(mut h, &sv, i, ev, true)
            i = i +% 1
        }
    }
    fill_v := t.Load(&*env.vs, val_slot)
    var j := old_len
    for j < new_len {
        _ = elements.WriteSlot(mut h, &sv, j, fill_v, true)
        j = j +% 1
    }
    var k := new_len
    for k < new_cap {
        _ = elements.WriteSlot(mut h, &sv, k, word.Undefined, true)
        k = k +% 1
    }
    if !elements.InstallStore(mut h, word.RefIndex(t.Load(&*env.vs, tbl_slot)), &sv) {
        return none
    }
    return some(old_len)
}

TableCtorBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Temps: 0 newTarget/proto, 1 descriptor, 2 out table, 3 init value, 4 str scratch.
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly.Table must be invoked with 'new'")
    }
    desc := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(desc) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly.Table descriptor must be an object")
    }
    t.Store(mut *env.vs, 0, nt)
    t.Store(mut *env.vs, 1, desc)
    t.Store(mut *env.vs, 3, runtime.Arg(&*env, fp, 1))

    elem_w := GetNamedProp(env, t, 1, "element")
    if word.IsSentinel(elem_w) {
        return elem_w
    }
    t.Store(mut *env.vs, 4, elem_w)
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    alloc := sc.Alloc()
    var elem_bytes := CopyJsStringUtf8(env, t, 4, alloc) else {
        return word.Exc
    }
    defer elem_bytes.Free(alloc)
    elem_str := str.From(elem_bytes.Items()) else { "" }
    elem_type := if elem_str == "anyfunc" || elem_str == "funcref" {
        front_wasm.RefType.FuncRef
    } else if elem_str == "externref" {
        front_wasm.RefType.ExternRef
    } else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly.Table element must be 'anyfunc', 'funcref', or 'externref'")
    }

    init_w := GetNamedProp(env, t, 1, "initial")
    if word.IsSentinel(init_w) {
        return init_w
    }
    if word.IsUndefined(init_w) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly.Table descriptor requires 'initial'")
    }
    initial := ToEnforceRangeU32(env, init_w, "WebAssembly.Table initial must be a valid u32") else {
        return word.Exc
    }

    max_w := GetNamedProp(env, t, 1, "maximum")
    if word.IsSentinel(max_w) {
        return max_w
    }
    var has_max := false
    var max_len: u32 = 0
    if !word.IsUndefined(max_w) {
        has_max = true
        max_len = ToEnforceRangeU32(env, max_w, "WebAssembly.Table maximum must be a valid u32") else {
            return word.Exc
        }
    }

    argc := runtime.ArgCount(&*env, fp)
    val_norm := ValidateTableElement(env, elem_type, t.Load(&*env.vs, 3), argc < 2 || word.IsUndefined(t.Load(&*env.vs, 3))) else {
        return word.Exc
    }
    t.Store(mut *env.vs, 3, val_norm)

    proto := runtime.IntrinsicConstructorPrototype(env, t.Load(&*env.vs, 0), realm.IntrinsicId.WebAssemblyTable, realm.IntrinsicId.WebAssemblyTableProto)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, 0, proto)
    return AllocWasmTable(env, t, 2, 0, 3, elem_type, initial, has_max, max_len)
}

/// The native of `new WebAssembly.Table(descriptor[, value])`.
export WebAssemblyTableConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 5, TableCtorBody)
}

/// The getter of `WebAssembly.Table.prototype.length`.
export WebAssemblyTableLengthGetter(env: mut runtime.Env, fp: u64): word.Value {
    tbl_idx := RequireWasmTable(env, runtime.ThisArg(&*env, fp), "get WebAssembly.Table.prototype.length called on incompatible receiver") else {
        return word.Exc
    }
    return value.FromNumber(Cast[f64](AnySlotLen(&*env, tbl_idx)))
}

TableGetBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    _ = RequireWasmTable(env, t.Load(&*env.vs, 0), "WebAssembly.Table.prototype.get called on incompatible receiver") else {
        return word.Exc
    }
    idx := ToEnforceRangeU32(env, runtime.Arg(&*env, fp, 0), "WebAssembly.Table.prototype.get index must be a valid u32") else {
        return word.Exc
    }
    tbl_idx := word.RefIndex(t.Load(&*env.vs, 0))
    if idx >= AnySlotLen(&*env, tbl_idx) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly.Table.prototype.get index out of bounds")
    }
    return LoadAnySlot(&*env, tbl_idx, idx)
}

/// The native of `WebAssembly.Table.prototype.get(index)`.
export WebAssemblyTableGet(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 1, TableGetBody)
}

TableSetBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 1))
    tbl_idx0 := RequireWasmTable(env, t.Load(&*env.vs, 0), "WebAssembly.Table.prototype.set called on incompatible receiver") else {
        return word.Exc
    }
    elem_type := WasmTableElemType(&*env, tbl_idx0)
    idx_w := runtime.Arg(&*env, fp, 0)
    idx := ToEnforceRangeU32(env, idx_w, "WebAssembly.Table.prototype.set index must be a valid u32") else {
        return word.Exc
    }
    argc := runtime.ArgCount(&*env, fp)
    val_norm := ValidateTableElement(env, elem_type, t.Load(&*env.vs, 1), argc < 2 || word.IsUndefined(t.Load(&*env.vs, 1))) else {
        return word.Exc
    }
    tbl_idx := word.RefIndex(t.Load(&*env.vs, 0))
    if idx >= AnySlotLen(&*env, tbl_idx) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly.Table.prototype.set index out of bounds")
    }
    _ = StoreAnySlot(env, tbl_idx, idx, val_norm)
    return word.Undefined
}

/// The native of `WebAssembly.Table.prototype.set(index[, value])`.
export WebAssemblyTableSet(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 2, TableSetBody)
}

TableGrowBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 1))
    tbl_idx0 := RequireWasmTable(env, t.Load(&*env.vs, 0), "WebAssembly.Table.prototype.grow called on incompatible receiver") else {
        return word.Exc
    }
    elem_type := WasmTableElemType(&*env, tbl_idx0)
    delta_w := runtime.Arg(&*env, fp, 0)
    delta := ToEnforceRangeU32(env, delta_w, "WebAssembly.Table.prototype.grow delta must be a valid u32") else {
        return word.Exc
    }
    argc := runtime.ArgCount(&*env, fp)
    val_norm := ValidateTableElement(env, elem_type, t.Load(&*env.vs, 1), argc < 2 || word.IsUndefined(t.Load(&*env.vs, 1))) else {
        return word.Exc
    }
    t.Store(mut *env.vs, 1, val_norm)
    old_len := GrowWasmTableObj(env, t, 0, 1, delta) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly.Table.prototype.grow failed")
    }
    return value.FromNumber(Cast[f64](old_len))
}

/// The native of `WebAssembly.Table.prototype.grow(delta[, value])`.
export WebAssemblyTableGrow(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 2, TableGrowBody)
}

// ---- `WebAssembly.Global` ----

/// True iff `v` is a `WebAssembly.Global` object (`cell.InstanceWasmGlobal`).
IsWasmGlobalObj(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    return env.ss.GetShape(sid).instance_type == cell.InstanceWasmGlobal
}

/// Checks `v` is a `WebAssembly.Global`, returning its cage index or `none` with `TypeError` pending.
RequireWasmGlobal(env: mut runtime.Env, v: word.Value, msg: str): ?u32 {
    if !IsWasmGlobalObj(&*env, v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    return some(word.RefIndex(v))
}

WasmGlobalTypeOf(env: &runtime.Env, glob_idx: u32): front_wasm.GlobalType {
    meta := env.s.bt.CellLoadValue(env.s.c, glob_idx, WasmSingleWordCellBytes, cell.OffWasmHandle)
    vt := front_wasm.ValType.FromByte(Trunc[u8](meta & 0xFF)) else { front_wasm.ValType.I32 }
    return front_wasm.GlobalType(val_type: vt, mutable: (meta & GlobalFlagMutable) != 0)
}

/// Writes scalar/vector `(lo, hi)` bits into the 4-slot `LayoutAnyStore` of `InstanceWasmGlobal` `glob_idx`.
StoreGlobalBits(env: mut runtime.Env, glob_idx: u32, lo: u64, hi: u64) {
    _ = StoreAnySlot(env, glob_idx, 0, word.BoxInt32(Trunc[i32](Trunc[u32](lo & 0xFFFF_FFFF))))
    _ = StoreAnySlot(env, glob_idx, 1, word.BoxInt32(Trunc[i32](Trunc[u32](lo >> 32))))
    _ = StoreAnySlot(env, glob_idx, 2, word.BoxInt32(Trunc[i32](Trunc[u32](hi & 0xFFFF_FFFF))))
    _ = StoreAnySlot(env, glob_idx, 3, word.BoxInt32(Trunc[i32](Trunc[u32](hi >> 32))))
}

/// Reads scalar/vector `(lo, hi)` bits from the 4-slot `LayoutAnyStore` of `InstanceWasmGlobal` `glob_idx`.
LoadGlobalBits(env: &runtime.Env, glob_idx: u32): (lo: u64, hi: u64) {
    w0 := u64(Trunc[u32](word.UnboxInt32(LoadAnySlot(env, glob_idx, 0))))
    w1 := u64(Trunc[u32](word.UnboxInt32(LoadAnySlot(env, glob_idx, 1))))
    w2 := u64(Trunc[u32](word.UnboxInt32(LoadAnySlot(env, glob_idx, 2))))
    w3 := u64(Trunc[u32](word.UnboxInt32(LoadAnySlot(env, glob_idx, 3))))
    return (lo: w0 | (w1 << 32), hi: w2 | (w3 << 32))
}

/// Allocates an `InstanceWasmGlobal` in `t[out_slot]` with prototype `t[proto_slot]` (or `%WebAssembly.Global.prototype%`).
/// For ref globals, `t[ref_slot]` supplies the initial traced JS value; for numeric/v128 globals, `(lo, hi)` is stored bit-exact.
AllocWasmGlobal(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    proto_slot: u64,
    ref_slot: u64,
    gt: front_wasm.GlobalType,
    lo: u64,
    hi: u64,
): word.Value {
    if !AllocWasmCellWithProto(env, t, out_slot, proto_slot, cell.InstanceWasmGlobal, 1, elements.KindPackedAny, realm.IntrinsicId.WebAssemblyGlobalProto) {
        return word.Exc
    }
    var meta := u64(gt.val_type.ToByte())
    if gt.mutable {
        meta = meta | GlobalFlagMutable
    }
    _ = env.s.bt.CellStoreValue(env.s.c, word.RefIndex(t.Load(&*env.vs, out_slot)), WasmSingleWordCellBytes, cell.OffWasmHandle, meta)

    var h := runtime.HeapOf(mut *env.s)
    sv := elements.NewLatticeStore(mut h, elements.KindPackedAny, 4, 4, 0) else {
        return runtime.InternalIn(env)
    }
    for k in 0..4 {
        _ = elements.WriteSlot(mut h, &sv, Trunc[u32](k), word.Undefined, true)
    }
    if !elements.InstallStore(mut h, word.RefIndex(t.Load(&*env.vs, out_slot)), &sv) {
        return runtime.InternalIn(env)
    }
    if gt.val_type.IsRef() {
        _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, out_slot)), 0, t.Load(&*env.vs, ref_slot))
    } else {
        StoreGlobalBits(env, word.RefIndex(t.Load(&*env.vs, out_slot)), lo, hi)
    }
    return t.Load(&*env.vs, out_slot)
}

/// Converts a JS value in `t[val_slot]` to scalar `(lo, hi)` (or stores validated ref into `t[val_slot]`) for `vt`.
/// Rejects `v128` with `TypeError`. Returns `none` with an exception pending on failure.
ConvertJsToWasmScalarOrRef(env: mut runtime.Env, t: &runtime.Temps, val_slot: u64, vt: front_wasm.ValType): ?(lo: u64, hi: u64) {
    v := t.Load(&*env.vs, val_slot)
    match vt {
        .I32 {
            n := object.ToNumber(env, v) else { return none }
            return some((lo: u64(Trunc[u32](bits.ToInt32(n))), hi: 0))
        }
        .I64 {
            i := bigint.ToBigInt64(env, v) else { return none }
            return some((lo: Trunc[u64](i), hi: 0))
        }
        .F32 {
            n := object.ToNumber(env, v) else { return none }
            f := Cast[f32](n)
            return some((lo: u64(f.Bits()), hi: 0))
        }
        .F64 {
            n := object.ToNumber(env, v) else { return none }
            return some((lo: n.Bits(), hi: 0))
        }
        .FuncRef {
            nv := ValidateTableElement(env, front_wasm.RefType.FuncRef, v, false) else { return none }
            t.Store(mut *env.vs, val_slot, nv)
            return some((lo: 0, hi: 0))
        }
        .ExternRef {
            return some((lo: 0, hi: 0))
        }
        .V128 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "v128 values cannot cross the JavaScript/WebAssembly boundary")
            return none
        }
    }
}

/// Converts a non-ref `WasmVal` scalar (`i32`/`i64`/`f32`/`f64`) to its JS `word.Value` representation.
ScalarBitsToJs(env: mut runtime.Env, vt: front_wasm.ValType, lo: u64): word.Value {
    return match vt {
        .I32 { word.BoxInt32(Trunc[i32](Trunc[u32](lo))) }
        .I64 { bigint.FromInt64(env, Trunc[i64](lo)) }
        .F32 { value.FromNumber(Cast[f64](f32.FromBits(Trunc[u32](lo)))) }
        .F64 { value.FromNumber(f64.FromBits(lo)) }
        _ { runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "v128 values cannot cross the JavaScript/WebAssembly boundary") }
    }
}

GlobalCtorBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Temps: 0 newTarget/proto, 1 descriptor, 2 init val, 3 out global, 4 str scratch.
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly.Global must be invoked with 'new'")
    }
    desc := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(desc) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly.Global descriptor must be an object")
    }
    t.Store(mut *env.vs, 0, nt)
    t.Store(mut *env.vs, 1, desc)
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))

    val_type_w := GetNamedProp(env, t, 1, "value")
    if word.IsSentinel(val_type_w) {
        return val_type_w
    }
    t.Store(mut *env.vs, 4, val_type_w)
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    alloc := sc.Alloc()
    var vt_bytes := CopyJsStringUtf8(env, t, 4, alloc) else {
        return word.Exc
    }
    defer vt_bytes.Free(alloc)
    vt_str := str.From(vt_bytes.Items()) else { "" }
    vt := if vt_str == "i32" {
        front_wasm.ValType.I32
    } else if vt_str == "i64" {
        front_wasm.ValType.I64
    } else if vt_str == "f32" {
        front_wasm.ValType.F32
    } else if vt_str == "f64" {
        front_wasm.ValType.F64
    } else if vt_str == "anyfunc" || vt_str == "funcref" {
        front_wasm.ValType.FuncRef
    } else if vt_str == "externref" {
        front_wasm.ValType.ExternRef
    } else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Invalid WebAssembly.Global value type")
    }

    mut_w := GetNamedProp(env, t, 1, "mutable")
    if word.IsSentinel(mut_w) {
        return mut_w
    }
    mut_b := runtime.ToBoolean(env, mut_w)
    is_mut := mut_b == word.True

    var lo: u64 = 0
    var hi: u64 = 0
    argc := runtime.ArgCount(&*env, fp)
    if argc < 2 || word.IsUndefined(t.Load(&*env.vs, 2)) {
        if vt == front_wasm.ValType.FuncRef {
            t.Store(mut *env.vs, 2, word.Null)
        } else if vt == front_wasm.ValType.ExternRef {
            t.Store(mut *env.vs, 2, word.Undefined)
        }
    } else {
        pair := ConvertJsToWasmScalarOrRef(env, t, 2, vt) else {
            return word.Exc
        }
        lo = pair.lo
        hi = pair.hi
    }

    proto := runtime.IntrinsicConstructorPrototype(env, t.Load(&*env.vs, 0), realm.IntrinsicId.WebAssemblyGlobal, realm.IntrinsicId.WebAssemblyGlobalProto)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, 0, proto)
    return AllocWasmGlobal(env, t, 3, 0, 2, front_wasm.GlobalType(val_type: vt, mutable: is_mut), lo, hi)
}

/// The native of `new WebAssembly.Global(descriptor[, value])`.
export WebAssemblyGlobalConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 5, GlobalCtorBody)
}

ReadGlobalValueJs(env: mut runtime.Env, fp: u64, err_msg: str): word.Value {
    glob_idx := RequireWasmGlobal(env, runtime.ThisArg(&*env, fp), err_msg) else {
        return word.Exc
    }
    gt := WasmGlobalTypeOf(&*env, glob_idx)
    if gt.val_type.IsRef() {
        return LoadAnySlot(&*env, glob_idx, 0)
    }
    bits := LoadGlobalBits(&*env, glob_idx)
    return ScalarBitsToJs(env, gt.val_type, bits.lo)
}

/// The getter of `WebAssembly.Global.prototype.value`.
export WebAssemblyGlobalValueGetter(env: mut runtime.Env, fp: u64): word.Value {
    return ReadGlobalValueJs(env, fp, "get WebAssembly.Global.prototype.value called on incompatible receiver")
}

GlobalValueSetBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    glob_idx0 := RequireWasmGlobal(env, t.Load(&*env.vs, 0), "set WebAssembly.Global.prototype.value called on incompatible receiver") else {
        return word.Exc
    }
    gt := WasmGlobalTypeOf(&*env, glob_idx0)
    if !gt.mutable {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot set value of immutable WebAssembly.Global")
    }
    if gt.val_type == front_wasm.ValType.V128 {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot set v128 WebAssembly.Global from JavaScript")
    }
    pair := ConvertJsToWasmScalarOrRef(env, t, 1, gt.val_type) else {
        return word.Exc
    }
    if gt.val_type.IsRef() {
        _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 0)), 0, t.Load(&*env.vs, 1))
    } else {
        StoreGlobalBits(env, word.RefIndex(t.Load(&*env.vs, 0)), pair.lo, pair.hi)
    }
    return word.Undefined
}

/// The setter of `WebAssembly.Global.prototype.value`.
export WebAssemblyGlobalValueSetter(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 2, GlobalValueSetBody)
}

/// The native of `WebAssembly.Global.prototype.valueOf()`.
export WebAssemblyGlobalValueOf(env: mut runtime.Env, fp: u64): word.Value {
    return ReadGlobalValueJs(env, fp, "WebAssembly.Global.prototype.valueOf called on incompatible receiver")
}
