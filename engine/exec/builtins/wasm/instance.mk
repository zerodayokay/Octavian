// `WebAssembly.Instance` constructor, `.exports` getter, Exported Wasm Function wrappers & dispatch.
// 100% pure safe Mk (zero unsafe); strict CS38 moving-GC rooting across every JS/GC boundary.

import front_wasm = oct_front.wasm
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import runtime
import wasm

/// Fixed byte size of an `InstanceWasmInstance` cell with 0 inline property slots (16 + 16 = 32).
const WasmInstanceCellBytes: u64 = cage.ObjectHeaderBytes +% 16

// Internal `LayoutAnyStore` slots on `InstanceWasmInstance.OffElements`.
const InstSlotModule: u32 = 0
const InstSlotFuncs: u32 = 1
const InstSlotMems: u32 = 2
const InstSlotTables: u32 = 3
const InstSlotGlobals: u32 = 4
const InstSlotElems: u32 = 5
const InstSlotDataDropped: u32 = 6
const InstSlotImportFuncs: u32 = 7
const InstSlotCount: u32 = 8

/// True iff `v` is a `WebAssembly.Instance` object (`cell.InstanceWasmInstance`).
IsWasmInstanceObj(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    return env.ss.GetShape(sid).instance_type == cell.InstanceWasmInstance
}

/// Checks `v` is a `WebAssembly.Instance`, returning its cage index or `none` with `TypeError` pending.
RequireWasmInstance(env: mut runtime.Env, v: word.Value, msg: str): ?u32 {
    if !IsWasmInstanceObj(&*env, v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    return some(word.RefIndex(v))
}

/// Decodes a WebAssembly Exported Function (`InstanceMethodFunction` with 2 captures: `(inst_obj, func_idx)`).
DecodeExportedWasmFn(env: &runtime.Env, v: word.Value): ?(inst_obj: word.Value, func_idx: u32) {
    if !word.IsObject(v) {
        return none
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    if env.ss.GetShape(sid).instance_type != cell.InstanceMethodFunction {
        return none
    }
    k := env.s.bt.CellLoadRef32(env.s.c, idx, closure.OffHomeObject, closure.OffCaptureCount)
    if k != 2 {
        return none
    }
    size := closure.CaptureOffset(2)
    cap0 := env.s.bt.CellLoadValue(env.s.c, idx, size, closure.OffFirstCapture)
    if !IsWasmInstanceObj(env, cap0) {
        return none
    }
    cap1 := env.s.bt.CellLoadValue(env.s.c, idx, size, closure.OffFirstCapture +% 8)
    if !word.IsInt32(cap1) {
        return none
    }
    return some((inst_obj: cap0, func_idx: Trunc[u32](word.UnboxInt32(cap1))))
}

/// True iff `v` is a WebAssembly Exported Function created by `WebAssembly.Instance`.
IsWasmExportedFunc(env: &runtime.Env, v: word.Value): bool {
    return DecodeExportedWasmFn(env, v).IsSome()
}

/// Formats non-negative `n` as ASCII decimal into `buf`, returning the populated subslice.
FormatU32Decimal(n: u32, buf: mut [16]u8): []u8 from buf {
    if n == 0 {
        buf[0] = 0x30
        return buf[0..1]
    }
    var tmp: [16]u8 = [0; 16]
    var len := 0
    var x := n
    for x > 0 {
        tmp[len] = 0x30 + Trunc[u8](x % 10)
        x = x / 10
        len += 1
    }
    for i in 0..len {
        buf[i] = tmp[len - 1 - i]
    }
    return buf[0..len]
}

/// Resolves the `NativeTable` function index of `WebAssemblyInstanceConstructor` (used by exported Wasm functions).
ResolveWasmExportFnIndex(env: &runtime.Env, fallback_fn_idx: u32): ?u32 {
    if fallback_fn_idx != 0 {
        return some(fallback_fn_idx)
    }
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.WebAssemblyInstance)
    if word.IsObject(ctor) {
        c_idx := word.RefIndex(ctor)
        return some(env.s.bt.CellLoadRef32(env.s.c, c_idx, closure.OffHomeObject, closure.OffFunctionIndex))
    }
    return none
}

/// Allocates a non-constructible WebAssembly Exported Function for `(t[inst_slot], func_idx)` with own `length` and `name`.
AllocExportedWasmFunc(
    env: mut runtime.Env,
    t: &runtime.Temps,
    inst_slot: u64,
    func_idx: u32,
    param_count: u32,
    native_fn_idx: u32,
): ?word.Value {
    var name_buf: [16]u8 = [0; 16]
    name_bytes := FormatU32Decimal(func_idx, mut name_buf)
    name_atom := env.s.InternBytes(env.atoms, name_bytes) else {
        _ = runtime.InternalIn(env)
        return none
    }
    root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(
        cell.InstanceMethodFunction,
        realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto),
        2,
        Trunc[u8](closure.FunctionInternalWords(2)),
        env.realm.Subspace(),
        0,
    )) else {
        _ = runtime.InternalIn(env)
        return none
    }
    with_len := env.ss.AddDataProperty(root, env.names.length, shape.AttrConfigurable) else {
        _ = runtime.InternalIn(env)
        return none
    }
    sid := env.ss.AddDataProperty(with_len, env.names.name, shape.AttrConfigurable) else {
        _ = runtime.InternalIn(env)
        return none
    }
    rec := env.ss.GetShape(sid)
    caps: [2]word.Value = [t.Load(&*env.vs, inst_slot), word.BoxInt32(Trunc[i32](func_idx))]
    var h := runtime.HeapOf(mut *env.s)
    f := closure.NewFunction(mut h, sid, &rec, native_fn_idx, word.Undefined, &caps) else {
        _ = runtime.InternalIn(env)
        return none
    }
    size := closure.FunctionCellSize(2, 2)
    words := closure.FunctionInternalWords(2)
    _ = h.InitValue(f, size, cell.InlineSlotOffset(words, 0), word.BoxInt32(Trunc[i32](param_count)))
    _ = h.InitValue(f, size, cell.InlineSlotOffset(words, 1), word.EncodeStringUnchecked(name_atom))
    return some(word.EncodeObjectUnchecked(f))
}

/// Checks whether Exported Wasm Function `fn_w` matches `want_ft` (decodes callee module cleanly on scratch).
ExportedFuncMatchesSig(env: &runtime.Env, alloc: &Alloc, fn_w: word.Value, want_ft: &front_wasm.FuncType): bool {
    dec := DecodeExportedWasmFn(env, fn_w) else {
        return false
    }
    mod_w := LoadAnySlot(env, word.RefIndex(dec.inst_obj), InstSlotModule)
    if !IsWasmModuleObj(env, mod_w) {
        return false
    }
    var bytes := ReadWasmModuleBytes(env, alloc, word.RefIndex(mod_w)) else {
        return false
    }
    defer bytes.Free(alloc)
    var m := front_wasm.DecodeModule(alloc, bytes.Items()) else {
        return false
    }
    defer m.Free(alloc)
    ft := m.FuncTypeOf(dec.func_idx) else {
        return false
    }
    return wasm.FuncTypesEqual(ft, want_ft)
}

// ---- `WebAssembly.Instance` Instantiation ----

/// Instantiates the `WebAssembly.Module` rooted at `outer_t[mod_slot]` with `outer_t[import_slot]` and `outer_t[nt_slot]`.
InstantiateModuleObj(
    env: mut runtime.Env,
    outer_t: &runtime.Temps,
    mod_slot: u64,
    import_slot: u64,
    nt_slot: u64,
    ctor_fn_idx: u32,
): word.Value {
    // Temps:
    // 0: inst_obj, 1: import_obj, 2: new_target/proto, 3: funcs_holder, 4: mems_holder,
    // 5: tables_holder, 6: globals_holder, 7: elems_holder, 8: data_dropped_holder,
    // 9: ref_tbl_holder, 10: exports_obj, 11: tmp0, 12: tmp1, 13: tmp2, 14: import_funcs_holder.
    t := runtime.ReserveTop(env, 15) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 1, outer_t.Load(&*env.vs, import_slot))
    t.Store(mut *env.vs, 2, outer_t.Load(&*env.vs, nt_slot))

    _ = RequireWasmModule(env, outer_t.Load(&*env.vs, mod_slot), "WebAssembly.Instance requires a WebAssembly.Module") else {
        return word.Exc
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    alloc := sc.Alloc()
    var bytes := ReadWasmModuleBytes(&*env, alloc, word.RefIndex(outer_t.Load(&*env.vs, mod_slot))) else {
        return runtime.InternalIn(env)
    }
    defer bytes.Free(alloc)
    var m := front_wasm.DecodeModule(alloc, bytes.Items()) else {
        return runtime.InternalIn(env)
    }
    defer m.Free(alloc)

    if m.imports.Len() > 0 && !word.IsObject(t.Load(&*env.vs, 1)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly.Instance requires an importObject")
    }

    native_fn_idx := ResolveWasmExportFnIndex(&*env, ctor_fn_idx) else {
        return runtime.InternalIn(env)
    }

    // Allocate instance cell + all GC-traced internal holder tables upfront.
    nt := t.Load(&*env.vs, 2)
    proto := if word.IsObject(nt) {
        runtime.IntrinsicConstructorPrototype(env, nt, realm.IntrinsicId.WebAssemblyInstance, realm.IntrinsicId.WebAssemblyInstanceProto)
    } else {
        word.Undefined
    }
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, 2, proto)
    if !AllocWasmCellWithProto(env, &t, 0, 2, cell.InstanceWasmInstance, 2, elements.KindPackedAny, realm.IntrinsicId.WebAssemblyInstanceProto) {
        return word.Exc
    }
    _ = env.s.bt.CellStoreValue(env.s.c, word.RefIndex(t.Load(&*env.vs, 0)), WasmInstanceCellBytes, cell.OffWasmHandle, 0)
    var h0 := runtime.HeapOf(mut *env.s)
    _ = h0.StoreValue(word.RefIndex(t.Load(&*env.vs, 0)), WasmInstanceCellBytes, cell.OffWasmRefSlot, word.Undefined)

    fh := AllocAnyHolder(env, m.TotalFuncs()) else { return word.Exc }
    t.Store(mut *env.vs, 3, fh)
    mh := AllocAnyHolder(env, m.TotalMemories()) else { return word.Exc }
    t.Store(mut *env.vs, 4, mh)
    th := AllocAnyHolder(env, m.TotalTables()) else { return word.Exc }
    t.Store(mut *env.vs, 5, th)
    gh := AllocAnyHolder(env, m.TotalGlobals()) else { return word.Exc }
    t.Store(mut *env.vs, 6, gh)
    eh := AllocAnyHolder(env, Trunc[u32](m.elements.Len())) else { return word.Exc }
    t.Store(mut *env.vs, 7, eh)
    dh := AllocAnyHolder(env, Trunc[u32](m.data_segments.Len())) else { return word.Exc }
    t.Store(mut *env.vs, 8, dh)
    rh := AllocAnyHolder(env, 0) else { return word.Exc }
    t.Store(mut *env.vs, 9, rh)
    ifh := AllocAnyHolder(env, m.num_imported_funcs) else { return word.Exc }
    t.Store(mut *env.vs, 14, ifh)

    // Install the 8-slot internal state store onto `inst_obj`.
    var h_inst := runtime.HeapOf(mut *env.s)
    sv := elements.NewLatticeStore(mut h_inst, elements.KindPackedAny, InstSlotCount, InstSlotCount, 0) else {
        return runtime.InternalIn(env)
    }
    _ = elements.WriteSlot(mut h_inst, &sv, InstSlotModule, outer_t.Load(&*env.vs, mod_slot), true)
    _ = elements.WriteSlot(mut h_inst, &sv, InstSlotFuncs, t.Load(&*env.vs, 3), true)
    _ = elements.WriteSlot(mut h_inst, &sv, InstSlotMems, t.Load(&*env.vs, 4), true)
    _ = elements.WriteSlot(mut h_inst, &sv, InstSlotTables, t.Load(&*env.vs, 5), true)
    _ = elements.WriteSlot(mut h_inst, &sv, InstSlotGlobals, t.Load(&*env.vs, 6), true)
    _ = elements.WriteSlot(mut h_inst, &sv, InstSlotElems, t.Load(&*env.vs, 7), true)
    _ = elements.WriteSlot(mut h_inst, &sv, InstSlotDataDropped, t.Load(&*env.vs, 8), true)
    _ = elements.WriteSlot(mut h_inst, &sv, InstSlotImportFuncs, t.Load(&*env.vs, 14), true)
    if !elements.InstallStore(mut h_inst, word.RefIndex(t.Load(&*env.vs, 0)), &sv) {
        return runtime.InternalIn(env)
    }

    // 1. Resolve and validate all imports in declaration order.
    var imp_fi: u32 = 0
    var imp_ti: u32 = 0
    var imp_mi: u32 = 0
    var imp_gi: u32 = 0
    for i in 0..m.imports.Len() {
        imp := &m.imports[i]
        mod_ns := GetNamedProp(env, &t, 1, imp.module_name.Str())
        if word.IsSentinel(mod_ns) {
            return mod_ns
        }
        if !word.IsObject(mod_ns) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly import module is not an object")
        }
        t.Store(mut *env.vs, 11, mod_ns)
        val := GetNamedProp(env, &t, 11, imp.name.Str())
        if word.IsSentinel(val) {
            return val
        }
        t.Store(mut *env.vs, 12, val)
        match imp.desc {
            .Func(type_idx) {
                if !runtime.IsCallable(env, t.Load(&*env.vs, 12)) {
                    return ThrowLinkError(env, "WebAssembly function import must be callable")
                }
                v_fn := t.Load(&*env.vs, 12)
                is_exported := IsWasmExportedFunc(&*env, v_fn)
                if is_exported {
                    if !ExportedFuncMatchesSig(&*env, alloc, t.Load(&*env.vs, 12), &m.types[Cast[int](type_idx)]) {
                        return ThrowLinkError(env, "WebAssembly imported function signature mismatch")
                    }
                }
                _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 14)), imp_fi, t.Load(&*env.vs, 12))
                if is_exported {
                    // Preserve JS function identity when re-exporting an already-exported Wasm function.
                    _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 3)), imp_fi, t.Load(&*env.vs, 12))
                } else {
                    pn := Trunc[u32](m.types[Cast[int](type_idx)].params.Len())
                    fw := AllocExportedWasmFunc(env, &t, 0, imp_fi, pn, native_fn_idx) else {
                        return word.Exc
                    }
                    t.Store(mut *env.vs, 13, fw)
                    _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 3)), imp_fi, t.Load(&*env.vs, 13))
                }
                imp_fi = imp_fi +% 1
            }
            .Table(table: tt) {
                v := t.Load(&*env.vs, 12)
                if !IsWasmTableObj(&*env, v) {
                    return ThrowLinkError(env, "WebAssembly table import must be a WebAssembly.Table")
                }
                ti := word.RefIndex(v)
                if WasmTableElemType(&*env, ti) != tt.elem_type || !wasm.LimitsMatch(AnySlotLen(&*env, ti), WasmTableMax(&*env, ti), tt.limits) {
                    return ThrowLinkError(env, "WebAssembly table import type or limits mismatch")
                }
                _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 5)), imp_ti, t.Load(&*env.vs, 12))
                imp_ti = imp_ti +% 1
            }
            .Memory(mem: mt) {
                v := t.Load(&*env.vs, 12)
                if !IsWasmMemoryObj(&*env, v) {
                    return ThrowLinkError(env, "WebAssembly memory import must be a WebAssembly.Memory")
                }
                mi := word.RefIndex(v)
                if !wasm.LimitsMatch(WasmMemPages(&*env, mi), WasmMemMax(&*env, mi), mt.limits) {
                    return ThrowLinkError(env, "WebAssembly memory import limits mismatch")
                }
                _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 4)), imp_mi, t.Load(&*env.vs, 12))
                imp_mi = imp_mi +% 1
            }
            .Global(global: gt) {
                v := t.Load(&*env.vs, 12)
                if IsWasmGlobalObj(&*env, v) {
                    got_gt := WasmGlobalTypeOf(&*env, word.RefIndex(v))
                    if got_gt.val_type != gt.val_type || got_gt.mutable != gt.mutable {
                        return ThrowLinkError(env, "WebAssembly global import type or mutability mismatch")
                    }
                    _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 6)), imp_gi, t.Load(&*env.vs, 12))
                } else {
                    v2 := t.Load(&*env.vs, 12)
                    if gt.mutable || gt.val_type == front_wasm.ValType.V128 {
                        return ThrowLinkError(env, "WebAssembly mutable global import must be a WebAssembly.Global")
                    }
                    if gt.val_type == front_wasm.ValType.I64 {
                        if !word.IsBigInt(v2) {
                            return ThrowLinkError(env, "WebAssembly i64 global import must be a BigInt")
                        }
                    } else if gt.val_type == front_wasm.ValType.I32 || gt.val_type == front_wasm.ValType.F32 || gt.val_type == front_wasm.ValType.F64 {
                        if !word.IsNumber(v2) {
                            return ThrowLinkError(env, "WebAssembly numeric global import must be a Number")
                        }
                    } else if gt.val_type == front_wasm.ValType.FuncRef {
                        if !word.IsNull(v2) && !IsWasmExportedFunc(&*env, v2) {
                            return ThrowLinkError(env, "WebAssembly funcref global import must be null or an exported function")
                        }
                    }
                    pair := ConvertJsToWasmScalarOrRef(env, &t, 12, gt.val_type) else {
                        return word.Exc
                    }
                    t.Store(mut *env.vs, 11, word.Undefined)
                    gw := AllocWasmGlobal(env, &t, 13, 11, 12, gt, pair.lo, pair.hi)
                    if word.IsSentinel(gw) {
                        return gw
                    }
                    _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 6)), imp_gi, t.Load(&*env.vs, 13))
                }
                imp_gi = imp_gi +% 1
            }
        }
    }

    // 2. Allocate Exported Wasm Function wrappers for all defined functions.
    for def_i in 0..m.func_type_indices.Len() {
        fidx := m.num_imported_funcs +% Trunc[u32](def_i)
        ti := m.func_type_indices[def_i]
        pn := Trunc[u32](m.types[Cast[int](ti)].params.Len())
        fw := AllocExportedWasmFunc(env, &t, 0, fidx, pn, native_fn_idx) else {
            return word.Exc
        }
        t.Store(mut *env.vs, 13, fw)
        _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 3)), fidx, t.Load(&*env.vs, 13))
    }

    // 3. Allocate defined tables.
    for ti in 0..m.tables.Len() {
        tt := m.tables[ti]
        t.Store(mut *env.vs, 11, word.Undefined)
        t.Store(mut *env.vs, 12, word.Null)
        has_max := tt.limits.max.IsSome()
        max_v := tt.limits.max else { u32(0) }
        tw := AllocWasmTable(env, &t, 13, 11, 12, tt.elem_type, tt.limits.min, has_max, max_v)
        if word.IsSentinel(tw) {
            return tw
        }
        _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 5)), m.num_imported_tables +% Trunc[u32](ti), t.Load(&*env.vs, 13))
    }

    // 4. Allocate defined memories.
    for mi in 0..m.memories.Len() {
        mt := m.memories[mi]
        t.Store(mut *env.vs, 11, word.Undefined)
        has_max := mt.limits.max.IsSome()
        max_v := mt.limits.max else { u32(0) }
        mw := AllocWasmMemory(env, &t, 13, 11, 12, mt.limits.min, has_max, max_v, false)
        if word.IsSentinel(mw) {
            return mw
        }
        _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 4)), m.num_imported_memories +% Trunc[u32](mi), t.Load(&*env.vs, 13))
    }

    // 5. Evaluate and allocate defined globals.
    for gi in 0..m.globals.Len() {
        gd := &m.globals[gi]
        var cctx := JsConstEvalCtx(env: mut *env, t: &t, globals_slot: 6, funcs_slot: 3, ref_tbl_slot: 9, tmp_slot: 11)
        val := wasm.EvalConstExpr(alloc, mut cctx, &gd.init) else {
            return runtime.InternalIn(env)
        }
        if gd.global_type.val_type.IsRef() {
            rv := if val.IsNullRef() {
                word.Null
            } else {
                LoadAnySlot(&*env, word.RefIndex(t.Load(&*env.vs, 9)), Trunc[u32](val.lo -% 1))
            }
            t.Store(mut *env.vs, 12, rv)
        } else {
            t.Store(mut *env.vs, 12, word.Undefined)
        }
        t.Store(mut *env.vs, 11, word.Undefined)
        gw := AllocWasmGlobal(env, &t, 13, 11, 12, gd.global_type, val.lo, val.hi)
        if word.IsSentinel(gw) {
            return gw
        }
        _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 6)), m.num_imported_globals +% Trunc[u32](gi), t.Load(&*env.vs, 13))
    }

    // 6. Evaluate all element segments (Core 2.0 4.5.3).
    for ei in 0..m.elements.Len() {
        seg := &m.elements[ei]
        if seg.mode == front_wasm.ElemModeKind.Declarative {
            _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 7)), Trunc[u32](ei), word.Undefined)
            continue
        }
        seg_h := AllocAnyHolder(env, Trunc[u32](seg.init_exprs.Len())) else { return word.Exc }
        t.Store(mut *env.vs, 13, seg_h)
        for j in 0..seg.init_exprs.Len() {
            var cctx := JsConstEvalCtx(env: mut *env, t: &t, globals_slot: 6, funcs_slot: 3, ref_tbl_slot: 9, tmp_slot: 11)
            ev := wasm.EvalConstExpr(alloc, mut cctx, &seg.init_exprs[j]) else {
                return runtime.InternalIn(env)
            }
            rv := if ev.IsNullRef() {
                word.Null
            } else {
                LoadAnySlot(&*env, word.RefIndex(t.Load(&*env.vs, 9)), Trunc[u32](ev.lo -% 1))
            }
            t.Store(mut *env.vs, 12, rv)
            _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 13)), Trunc[u32](j), t.Load(&*env.vs, 12))
        }
        _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 7)), Trunc[u32](ei), t.Load(&*env.vs, 13))
    }
    for di in 0..m.data_segments.Len() {
        _ = StoreAnySlot(env, word.RefIndex(t.Load(&*env.vs, 8)), Trunc[u32](di), word.False)
    }

    // 7. Apply active element segments (`table.init` + `elem.drop`).
    for ei in 0..m.elements.Len() {
        seg := &m.elements[ei]
        if seg.mode == front_wasm.ElemModeKind.Active {
            var cctx := JsConstEvalCtx(env: mut *env, t: &t, globals_slot: 6, funcs_slot: 3, ref_tbl_slot: 9, tmp_slot: 11)
            off := (wasm.EvalConstExpr(alloc, mut cctx, &seg.offset_expr) else { return runtime.InternalIn(env) }).AsU32()
            var host := JsWasmHost(env: mut *env, t: &t, inst_slot: 0, ref_tbl_slot: 9, tmp_slot: 11, mod: &m)
            if !host.TableInit(1, seg.table_idx, Trunc[u32](ei), off, 0, Trunc[u32](seg.init_exprs.Len())) {
                return ThrowRuntimeError(env, wasm.WasmTrap.OutOfBoundsTable.Message())
            }
            host.ElemDrop(1, Trunc[u32](ei))
        }
    }

    // 8. Apply active data segments (`memory.init` + `data.drop`).
    for di in 0..m.data_segments.Len() {
        seg := &m.data_segments[di]
        if seg.mode == front_wasm.DataModeKind.Active {
            var cctx := JsConstEvalCtx(env: mut *env, t: &t, globals_slot: 6, funcs_slot: 3, ref_tbl_slot: 9, tmp_slot: 11)
            off := u64((wasm.EvalConstExpr(alloc, mut cctx, &seg.offset_expr) else { return runtime.InternalIn(env) }).AsU32())
            var host := JsWasmHost(env: mut *env, t: &t, inst_slot: 0, ref_tbl_slot: 9, tmp_slot: 11, mod: &m)
            if !host.MemInit(1, seg.mem_idx, Trunc[u32](di), off, 0, Cast[u64](seg.data.Len())) {
                return ThrowRuntimeError(env, wasm.WasmTrap.OutOfBoundsMemory.Message())
            }
            host.DataDrop(1, Trunc[u32](di))
        }
    }

    // 9. Build frozen null-prototype `.exports` object and store in `OffWasmRefSlot`.
    ex_sid := env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 4, 0, env.realm.Subspace(), 0)) else {
        return runtime.InternalIn(env)
    }
    ex_rec := env.ss.GetShape(ex_sid)
    var h_ex := runtime.HeapOf(mut *env.s)
    ex_o := closure.NewObjectCell(mut h_ex, ex_sid, &ex_rec, elements.KindPackedInt32, &closure.NoSlots) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, 10, word.EncodeObjectUnchecked(ex_o.idx))
    for i in 0..m.exports.Len() {
        ex := &m.exports[i]
        ev := match ex.kind {
            .Func { LoadAnySlot(&*env, word.RefIndex(t.Load(&*env.vs, 3)), ex.index) }
            .Table { LoadAnySlot(&*env, word.RefIndex(t.Load(&*env.vs, 5)), ex.index) }
            .Memory { LoadAnySlot(&*env, word.RefIndex(t.Load(&*env.vs, 4)), ex.index) }
            .Global { LoadAnySlot(&*env, word.RefIndex(t.Load(&*env.vs, 6)), ex.index) }
        }
        t.Store(mut *env.vs, 12, ev)
        if !DefineDataProp(env, &t, 10, ex.name.Str(), 12, shape.AttrEnumerable) {
            return word.Exc
        }
    }
    _ = runtime.PreventExtensions(env, word.RefIndex(t.Load(&*env.vs, 10)))
    var h_set := runtime.HeapOf(mut *env.s)
    _ = h_set.StoreValue(word.RefIndex(t.Load(&*env.vs, 0)), WasmInstanceCellBytes, cell.OffWasmRefSlot, t.Load(&*env.vs, 10))

    // 10. Invoke start function if present.
    if start_idx := m.start_func {
        var empty_args: [0]wasm.WasmVal = []
        var empty_res: [0]wasm.WasmVal = []
        if trap := CallWasmExportDirect(env, &t, 9, 0, start_idx, &empty_args, mut empty_res, 0) {
            return ThrowWasmTrap(env, trap)
        }
    }

    return t.Load(&*env.vs, 0)
}

// ---- Exported Wasm Function Call Entry ----

WebAssemblyExportedCallBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Temps: 0 inst_obj, 1 ref_tbl_holder, 2 tmp_val, 3 result_arr, 4 elem_tmp.
    if !word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly exported function is not a constructor")
    }
    callee := runtime.CalleeArg(&*env, fp)
    dec := DecodeExportedWasmFn(&*env, callee) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, 0, dec.inst_obj)
    func_idx := dec.func_idx

    rh := AllocAnyHolder(env, 0) else { return word.Exc }
    t.Store(mut *env.vs, 1, rh)

    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    alloc := sc.Alloc()
    mod_w := LoadAnySlot(&*env, word.RefIndex(t.Load(&*env.vs, 0)), InstSlotModule)
    if !IsWasmModuleObj(&*env, mod_w) {
        return runtime.InternalIn(env)
    }
    var bytes := ReadWasmModuleBytes(&*env, alloc, word.RefIndex(mod_w)) else {
        return runtime.InternalIn(env)
    }
    defer bytes.Free(alloc)
    var m := front_wasm.DecodeModule(alloc, bytes.Items()) else {
        return runtime.InternalIn(env)
    }
    defer m.Free(alloc)

    ft := m.FuncTypeOf(func_idx) else {
        return runtime.InternalIn(env)
    }
    for pt in ft.params.Items() {
        if pt == front_wasm.ValType.V128 {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "v128 values cannot cross the JavaScript/WebAssembly boundary")
        }
    }
    for rt in ft.results.Items() {
        if rt == front_wasm.ValType.V128 {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "v128 values cannot cross the JavaScript/WebAssembly boundary")
        }
    }

    // Convert JS call arguments to WebAssembly values.
    pn := ft.params.Len()
    rn := ft.results.Len()
    var wargs := HeapList[wasm.WasmVal].New(alloc)
    defer wargs.Free(alloc)
    wargs.Reserve(alloc, pn) else {
        return runtime.InternalIn(env)
    }
    for i in 0..pn {
        pt := ft.params[i]
        t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, Trunc[u32](i)))
        pair := ConvertJsToWasmScalarOrRef(env, t, 2, pt) else {
            return word.Exc
        }
        wv := if pt.IsRef() {
            rv := t.Load(&*env.vs, 2)
            if word.IsNull(rv) {
                if pt == front_wasm.ValType.ExternRef { wasm.WasmVal.NullExternRef() } else { wasm.WasmVal.NullFuncRef() }
            } else {
                slot := PushAnySlot(env, t, 1, 2) else { return word.Exc }
                h := u64(slot) +% 1
                if pt == front_wasm.ValType.ExternRef { wasm.WasmVal.ExternRef(h) } else { wasm.WasmVal.FuncRef(h) }
            }
        } else {
            wasm.WasmVal(kind: pt, lo: pair.lo, hi: pair.hi)
        }
        wargs.Push(alloc, wv) else {
            return runtime.InternalIn(env)
        }
    }

    var wres := HeapList[wasm.WasmVal].New(alloc)
    defer wres.Free(alloc)
    wres.Reserve(alloc, rn) else {
        return runtime.InternalIn(env)
    }
    for i in 0..rn {
        wres.Push(alloc, wasm.WasmVal.DefaultFor(ft.results[i])) else {
            return runtime.InternalIn(env)
        }
    }

    // Execute Wasm function via Tier 0 `WasmInterp` over `JsWasmHost`.
    if func_idx < m.num_imported_funcs {
        var host := JsWasmHost(env: mut *env, t: t, inst_slot: 0, ref_tbl_slot: 1, tmp_slot: 2, mod: &m)
        if trap := host.InvokeExternal(alloc, (u64(1) << 63) | u64(func_idx), wargs.Items(), wres.ItemsMut(), 0) {
            return ThrowWasmTrap(env, trap)
        }
    } else {
        var cmaps := wasm.BuildModuleControlMaps(alloc, &m) else {
            return runtime.InternalIn(env)
        }
        defer cmaps.Free(alloc)
        def_idx := func_idx -% m.num_imported_funcs
        ti := m.FuncTypeIdxOf(func_idx) else {
            return runtime.InternalIn(env)
        }
        var host := JsWasmHost(env: mut *env, t: t, inst_slot: 0, ref_tbl_slot: 1, tmp_slot: 2, mod: &m)
        if trap := wasm.ExecDefinedFunc(alloc, mut host, 1, &m, cmaps.Items(), def_idx, ti, wargs.Items(), wres.ItemsMut(), 0) {
            return ThrowWasmTrap(env, trap)
        }
    }

    // Convert WebAssembly result(s) back to JS.
    if rn == 0 {
        return word.Undefined
    }
    if rn == 1 {
        rt := ft.results[0]
        rv := wres[0]
        if rt.IsRef() {
            if rv.IsNullRef() {
                return word.Null
            }
            return LoadAnySlot(&*env, word.RefIndex(t.Load(&*env.vs, 1)), Trunc[u32](rv.lo -% 1))
        }
        return ScalarBitsToJs(env, rt, rv.lo)
    }
    arr := runtime.NewArrayIn(env)
    if word.IsSentinel(arr) {
        return arr
    }
    t.Store(mut *env.vs, 3, arr)
    for i in 0..rn {
        rt := ft.results[i]
        rv := wres[i]
        js_v := if rt.IsRef() {
            if rv.IsNullRef() {
                word.Null
            } else {
                LoadAnySlot(&*env, word.RefIndex(t.Load(&*env.vs, 1)), Trunc[u32](rv.lo -% 1))
            }
        } else {
            ScalarBitsToJs(env, rt, rv.lo)
        }
        if word.IsSentinel(js_v) {
            return js_v
        }
        t.Store(mut *env.vs, 4, js_v)
        if !DefineArrayElem(env, t, 3, Trunc[u32](i), 4) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, 3)
}

InstanceCtorBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly.Instance must be invoked with 'new'")
    }
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 1))
    t.Store(mut *env.vs, 2, nt)
    callee := runtime.CalleeArg(&*env, fp)
    ctor_fn_idx := if word.IsObject(callee) {
        env.s.bt.CellLoadRef32(env.s.c, word.RefIndex(callee), closure.OffHomeObject, closure.OffFunctionIndex)
    } else {
        u32(0)
    }
    return InstantiateModuleObj(env, t, 0, 1, 2, ctor_fn_idx)
}

/// The native of `new WebAssembly.Instance(module[, importObject])` (and exported Wasm function calls when captured).
export WebAssemblyInstanceConstructor(env: mut runtime.Env, fp: u64): word.Value {
    callee := runtime.CalleeArg(&*env, fp)
    if word.IsObject(callee) {
        idx := word.RefIndex(callee)
        sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
        if env.ss.GetShape(sid).instance_type == cell.InstanceMethodFunction {
            if env.s.bt.CellLoadRef32(env.s.c, idx, closure.OffHomeObject, closure.OffCaptureCount) == 2 {
                argc := runtime.ArgCount(&*env, fp)
                return runtime.WithTemps(env, fp, argc, 5, WebAssemblyExportedCallBody)
            }
        }
    }
    return runtime.WithTemps(env, fp, 2, 3, InstanceCtorBody)
}

/// The getter of `WebAssembly.Instance.prototype.exports`.
export WebAssemblyInstanceExportsGetter(env: mut runtime.Env, fp: u64): word.Value {
    inst_idx := RequireWasmInstance(env, runtime.ThisArg(&*env, fp), "get WebAssembly.Instance.prototype.exports called on incompatible receiver") else {
        return word.Exc
    }
    return env.s.bt.CellLoadValue(env.s.c, inst_idx, WasmInstanceCellBytes, cell.OffWasmRefSlot)
}
