// Why: functions sent across agents must capture only shareable immutable values and compile without lexical heap cells.
// What: IsolatedStats, Isolated, and IsolatedWithSource, plus own-property/capture validation and isolated cell allocation helpers.
// How: validates function kind and own properties (length/name/prototype only), unwraps and shares captures, recompiles non-isolated bytecode with ImportCell indirection when source is available, caches per agent, and publishes with GcPublic | GcPinned.

import oct_front.lumen
import oct_front.prism
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import runtime

/// Telemetry returned by `IsolatedWithSource`.
export struct IsolatedStats {
    export already_isolated: bool
    export cache_hit: bool
    export recompiled: bool
    export capture_count: u32
}

const IsoSlotFn: u64 = 0
const IsoSlotLength: u64 = 1
const IsoSlotName: u64 = 2
const IsoSlotProto: u64 = 3
const IsoSlotCapsList: u64 = 4
const IsoSlotBuilt: u64 = 5
const IsoTempSlots: u64 = 6

IsoClosureInstanceType(kind: lumen.FunctionKind): ?u16 {
    return match kind {
        lumen.FunctionKind.Normal { some(cell.InstanceFunction) }
        lumen.FunctionKind.Arrow { some(cell.InstanceArrowFunction) }
        lumen.FunctionKind.Method { some(cell.InstanceMethodFunction) }
        lumen.FunctionKind.Getter { some(cell.InstanceMethodFunction) }
        lumen.FunctionKind.Setter { some(cell.InstanceMethodFunction) }
        lumen.FunctionKind.Generator { some(cell.InstanceMethodFunction) }
        lumen.FunctionKind.Async { some(cell.InstanceMethodFunction) }
        lumen.FunctionKind.AsyncGenerator { some(cell.InstanceMethodFunction) }
        lumen.FunctionKind.AsyncArrow { some(cell.InstanceArrowFunction) }
        _ { none }
    }
}

IsoHasPrototype(kind: lumen.FunctionKind): bool {
    return match kind {
        lumen.FunctionKind.Normal { true }
        lumen.FunctionKind.Generator { true }
        lumen.FunctionKind.Async { true }
        lumen.FunctionKind.AsyncGenerator { true }
        _ { false }
    }
}

/// Checks whether an own key atom/word on a candidate `isolated(f)` function is one of `length`, `name`, `prototype`.
IsAllowedFnOwnKey(names: &runtime.Names, cl: string.Cells, key_val: word.Value): bool {
    if !word.IsString(key_val) {
        return false
    }
    atom := cl.Resolve(word.RefIndex(key_val)).idx
    return atom == names.length || atom == names.name || atom == names.prototype
}

/// Throws `TypeError` naming a disallowed own property key on `f`.
ThrowDisallowedOwnProp(env: mut runtime.Env, key_val: word.Value): word.Value {
    t := runtime.ReserveTopWith(env, [key_val][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    var msg := List[u8].New(env.scratch)
    _ = msg.Extend("isolated: function has disallowed own property ".AsBytes()) else {}
    kv := t.Load(&*env.vs, 0)
    if word.IsString(kv) {
        AppendStringPreview(env.s.Cells(), word.RefIndex(kv), mut msg)
    } else {
        _ = msg.Extend("[Symbol]".AsBytes()) else {}
    }
    s := str.From(msg.Items()) else { "isolated: function has disallowed own property" }
    t.Store(mut *env.vs, 0, runtime.ThrowIn(env, runtime.ErrorKind.TypeError, s))
    _ = msg.Done()
    return t.Load(&*env.vs, 0)
}

ScanFnOwnProperties(
    env: mut runtime.Env,
    t: &runtime.Temps,
    has_len: mut bool,
    has_name: mut bool,
    bad_key: mut word.Value,
    has_accessor: mut bool,
): bool {
    *bad_key = word.Undefined
    *has_accessor = false
    var oh := runtime.HeapOf(mut *env.s)
    cl := prop.CellsOf(&oh)
    f_idx := word.RefIndex(t.Load(&*env.vs, IsoSlotFn))
    sid := oh.ShapeId(f_idx)
    rec := env.ss.GetShape(sid)
    if (rec.flags & shape.ShapeFlagDictionary) != 0 {
        ov := oh.LoadU32(f_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        if ov != 0 {
            tv := elements.ViewTable(&oh, ov)
            used := elements.TableUsed(&oh, &tv)
            var pi: u32 = 0
            for pi < used {
                if te := elements.TableEntryAt(&oh, &tv, pi) {
                    if !IsAllowedFnOwnKey(&env.names, cl, te.key) {
                        *bad_key = te.key
                        return false
                    }
                    if (te.prop.attrs & shape.AttrAccessor) != 0 {
                        *has_accessor = true
                        return false
                    }
                    atom := cl.Resolve(word.RefIndex(te.key)).idx
                    if atom == env.names.length {
                        t.Store(mut *env.vs, IsoSlotLength, te.prop.value)
                        *has_len = true
                    } else if atom == env.names.name {
                        t.Store(mut *env.vs, IsoSlotName, te.prop.value)
                        *has_name = true
                    }
                }
                pi = pi +% 1
            }
        }
        return true
    }

    osz := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    ov := oh.LoadU32(f_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
    var ov_size: u64 = 0
    if ov != 0 {
        ov_size = cell.OverflowCellSize(oh.LoadU32(ov, cell.OverflowHeaderBytes, cell.OffOverflowCap))
    }
    ks := prop.CellKeys(secret: oh.Secret())
    var di: u32 = 0
    for di < u32(rec.prop_count) {
        d := rec.descriptors.At(di)
        attrs := shape.DescriptorAttrs(d)
        key_val := ks.Word(cl, shape.DescriptorKey(d))
        if !IsAllowedFnOwnKey(&env.names, cl, key_val) {
            *bad_key = key_val
            return false
        }
        if (attrs & shape.AttrAccessor) != 0 {
            *has_accessor = true
            return false
        }
        slot := shape.DescriptorSlot(d)
        loc := shape.ResolveSlot(&rec, slot)
        val := if loc.is_inline {
            oh.LoadValue(f_idx, osz, loc.inline_byte_offset)
        } else {
            oh.LoadValue(ov, ov_size, cell.OverflowSlotOffset(loc.overflow_slot_index))
        }
        atom := cl.Resolve(word.RefIndex(key_val)).idx
        if atom == env.names.length {
            t.Store(mut *env.vs, IsoSlotLength, val)
            *has_len = true
        } else if atom == env.names.name {
            t.Store(mut *env.vs, IsoSlotName, val)
            *has_name = true
        }
        di = di +% 1
    }
    return true
}

/// Reads and validates own properties of `f`, recording optional `length`/`name` slots in `t`.
/// Rejects any own property other than `length`, `name`, and `prototype`, and rejects accessor properties (`04 4`).
CheckFnOwnProperties(
    env: mut runtime.Env,
    t: &runtime.Temps,
    has_len: mut bool,
    has_name: mut bool,
): bool {
    var bad_key := word.Undefined
    var has_accessor := false
    if ScanFnOwnProperties(env, t, mut *has_len, mut *has_name, mut bad_key, mut has_accessor) {
        return true
    }
    if has_accessor {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: function has accessor property")
        return false
    }
    _ = ThrowDisallowedOwnProp(env, bad_key)
    return false
}

/// Precompiled `isolated(f)` entry point requiring `FlagIsolated` bytecode.
export Isolated(env: mut runtime.Env, f: word.Value): word.Value {
    var stats := IsolatedStats(already_isolated: false, cache_hit: false, recompiled: false, capture_count: 0)
    no_imports: [0]lumen.ImportBindingMapEntry = []
    return IsolatedWithSource(env, f, none, none, 0, no_imports[..], mut stats)
}

ValidateAndGetOrigFnIndex(env: mut runtime.Env, t: &runtime.Temps): ?u32 {
    var oh := runtime.HeapOf(mut *env.s)
    f_idx := word.RefIndex(t.Load(&*env.vs, IsoSlotFn))
    sid := oh.ShapeId(f_idx)
    rec := env.ss.GetShape(sid)
    inst := rec.instance_type
    if inst == cell.InstanceProxy {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: Proxy cannot be isolated")
        return none
    }
    if inst == cell.InstanceBoundFunction {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: bound function cannot be isolated")
        return none
    }
    if !cell.IsFunctionType(inst) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: argument is not a function")
        return none
    }
    if rec.realm_subspace != 0 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: function created in secondary realm subspace")
        return none
    }
    if (rec.flags & shape.ShapeFlagHasPrivate) != 0 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: function has private elements")
        return none
    }
    sv := elements.ReadStore(&oh, f_idx)
    has_dict_elems := sv.idx != 0 && sv.kind == elements.KindDictionary && elements.TableLive(&oh, &elements.ViewTable(&oh, sv.idx)) != 0
    if (sv.idx != 0 && sv.len != 0) || has_dict_elems {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: function has own indexed properties")
        return none
    }
    return some(closure.FunctionIndex(&oh, f_idx))
}

LoadAndUnwrapCapture(env: mut runtime.Env, t: &runtime.Temps, j: u32): ?word.Value {
    var oh_cur := runtime.HeapOf(mut *env.s)
    f_cur := word.RefIndex(t.Load(&*env.vs, IsoSlotFn))
    orig_k := closure.CaptureCount(&oh_cur, f_cur)
    if j >= orig_k {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: capture layout mismatch")
        return none
    }
    raw := closure.LoadCapture(&oh_cur, f_cur, orig_k, j)
    if word.IsObject(raw) {
        raw_idx := word.RefIndex(raw)
        if oh_cur.ShapeId(raw_idx) == closure.CellLayout {
            return some(closure.LoadCell(&oh_cur, raw_idx))
        }
    }
    return some(raw)
}

AllocIsolatedCell(
    env: mut runtime.Env,
    t: &runtime.Temps,
    fsid: u32,
    frec: &trusted.ShapeRecord,
    iso_fn_idx: u32,
    iso_k: int,
    needs_proto: bool,
): ?word.Value {
    f_size := closure.FunctionCellSize(Trunc[u32](iso_k), u32(frec.inline_cap))
    var init_caps: [64]word.Value = [word.Undefined; 64]
    var fh := runtime.HeapOf(mut *env.s)
    new_idx := closure.NewFunction(mut fh, fsid, frec, iso_fn_idx, word.Undefined, init_caps[0..iso_k]) else {
        _ = runtime.InternalIn(env)
        return none
    }
    // Reload all rooted values AFTER NewFunction and initialize slots before any allocation (BR4, CS38).
    var fh2 := runtime.HeapOf(mut *env.s)
    _ = fh2.InitValue(new_idx, f_size, cell.InlineSlotOffset(u32(frec.internal_words), 0), t.Load(&*env.vs, IsoSlotLength))
    _ = fh2.InitValue(new_idx, f_size, cell.InlineSlotOffset(u32(frec.internal_words), 1), t.Load(&*env.vs, IsoSlotName))
    if needs_proto {
        _ = fh2.InitValue(new_idx, f_size, cell.InlineSlotOffset(u32(frec.internal_words), 2), t.Load(&*env.vs, IsoSlotProto))
    }
    for j in 0..iso_k {
        t.Store(mut *env.vs, IsoSlotBuilt, runtime.ItemIn(env, t, IsoSlotCapsList, Trunc[u32](j)))
        var fh3 := runtime.HeapOf(mut *env.s)
        if !closure.InitCapture(mut fh3, new_idx, f_size, Trunc[u32](j), t.Load(&*env.vs, IsoSlotBuilt)) {
            _ = runtime.InternalIn(env)
            return none
        }
    }
    w := word.EncodeObject(new_idx) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(w)
}

/// Full `isolated(f)` implementation:
/// when `unit_opt` and `code_opt` are supplied and `f`'s bytecode was not already compiled with `FlagIsolated`,
/// runs `prism.CheckIsolatedBody` and recompiles once via `runtime.CompileIsolatedBody` with `ImportCell` indirection.
export IsolatedWithSource(
    env: mut runtime.Env,
    f: word.Value,
    code_opt: ?&runtime.ScriptCode,
    unit_opt: ?&prism.ParseUnit,
    body_id: u32,
    imports: []lumen.ImportBindingMapEntry,
    stats: mut IsolatedStats,
): word.Value {
    if !word.IsObject(f) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: argument is not a function")
    }
    t := runtime.ReserveTopWith(env, [f, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    f_idx0 := word.RefIndex(t.Load(&*env.vs, IsoSlotFn))
    gc0 := env.s.bt.CellLoadGc(env.s.c, f_idx0, cage.CellHeaderBytes)
    if (gc0 & cage.GcPublic) != 0 {
        var oh0 := runtime.HeapOf(mut *env.s)
        pub_idx0 := word.RefIndex(t.Load(&*env.vs, IsoSlotFn))
        sid0 := oh0.ShapeId(pub_idx0)
        rec0 := env.ss.GetShape(sid0)
        if cell.IsFunctionType(rec0.instance_type) {
            fn_idx0 := closure.FunctionIndex(&oh0, pub_idx0)
            if img0 := env.code.States().Verified(fn_idx0) {
                if (lumen.ImageFlags(img0.Bytes()) & lumen.FlagIsolated) != 0 {
                    stats.already_isolated = true
                    stats.capture_count = closure.CaptureCount(&oh0, word.RefIndex(t.Load(&*env.vs, IsoSlotFn)))
                    return t.Load(&*env.vs, IsoSlotFn)
                }
            }
        }
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: non-isolated object cannot be isolated")
    }

    if cached := runtime.LookupIsolatedCache(&*env, t.Load(&*env.vs, IsoSlotFn)) {
        runtime.RecordIsolatedCacheHit(env)
        stats.cache_hit = true
        return cached
    }

    // 1. Validate object type, subspace, privacy, elements, and own properties before any allocations.
    orig_fn_idx := ValidateAndGetOrigFnIndex(env, &t) else {
        return word.Exc
    }

    var has_own_len := false
    var has_own_name := false
    if !CheckFnOwnProperties(env, &t, mut has_own_len, mut has_own_name) {
        return word.Exc
    }

    orig_img := env.code.States().Verified(orig_fn_idx) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: built-in or uncompiled function cannot be isolated")
    }
    orig_bytes := orig_img.Bytes()
    orig_info := lumen.ImageFunction(orig_bytes) else {
        return runtime.InternalIn(env)
    }
    if IsoClosureInstanceType(orig_info.kind).IsNone() {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: class constructor or non-function body cannot be isolated")
    }

    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()

    // 2. Run Prism's static check when ParseUnit is available, and recompile with `FlagIsolated` + `ImportCell` if needed.
    orig_flags := lumen.ImageFlags(orig_bytes)
    var iso_fn_idx := orig_fn_idx
    if unit := unit_opt {
        _ = prism.CheckIsolatedBody(&sc, unit, body_id) else err {
            reason := match err {
                OutOfMemory { "out of memory during isolated analysis" }
                prism.IsolatedRejected(diag) { diag.FormatReason(&sc, &unit.atoms) else { "isolated check failed" } }
            }
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, reason)
        }
        if (orig_flags & lumen.FlagIsolated) == 0 {
            code := code_opt else {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: missing ScriptCode for recompilation")
            }
            iso_fn_idx = runtime.CompileIsolatedBody(env, code, &sc, unit, body_id, imports) else {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: failed to compile isolated bytecode")
            }
            stats.recompiled = true
        }
    } else if (orig_flags & lumen.FlagIsolated) == 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: function is not compiled with FlagIsolated")
    }

    var is_import_cap: [64]bool = [false; 64]
    var iso_inst: u16 = 0
    var iso_kind := lumen.FunctionKind.Normal
    var iso_len: u16 = 0
    var iso_name_atom: u32 = lumen.ImageNoAtom
    var iso_k := 0
    if img_iso := env.code.States().Verified(iso_fn_idx) {
        iso_bytes := img_iso.Bytes()
        iso_info := lumen.ImageFunction(iso_bytes) else {
            return runtime.InternalIn(env)
        }
        iso_kind = iso_info.kind
        iso_len = iso_info.length
        iso_name_atom = iso_info.name_atom
        iso_inst = IsoClosureInstanceType(iso_info.kind) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: invalid function kind")
        }
        iso_k = lumen.ImageCaptureCount(iso_bytes)
        if iso_k < 0 || iso_k > Cast[int](closure.MaxInlineCaptures) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: too many captured bindings")
        }
        for j in 0..iso_k {
            cap_desc := lumen.ImageCapture(iso_bytes, j) else {
                return runtime.InternalIn(env)
            }
            is_import_cap[j] = cap_desc.kind == lumen.CaptureKind.ImportCell
        }
    } else {
        return runtime.InternalIn(env)
    }
    stats.capture_count = Trunc[u32](Cast[u64](iso_k))

    // 3. Validate, unwrap (`const`/`fn`/`class` Cell -> value, refusing TDZ), and share every captured binding.
    if !runtime.NewListIn(env, &t, IsoSlotCapsList) {
        return word.Exc
    }
    for j in 0..iso_k {
        if is_import_cap[j] {
            if !runtime.SetItemIn(env, &t, IsoSlotCapsList, Trunc[u32](j), word.Undefined) {
                return word.Exc
            }
            continue
        }
        cap_val := LoadAndUnwrapCapture(env, &t, Trunc[u32](j)) else {
            return word.Exc
        }
        if closure.IsTdz(cap_val) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: captured const binding is uninitialized (TDZ)")
        }
        shared_cap := ShareValue(env, cap_val)
        if word.IsSentinel(shared_cap) {
            return word.Exc
        }
        if !runtime.SetItemIn(env, &t, IsoSlotCapsList, Trunc[u32](j), shared_cap) {
            return word.Exc
        }
    }

    // 4. Share `length`, `name`, and build replacement frozen shared empty `prototype` (`04 4`).
    if !has_own_len {
        t.Store(mut *env.vs, IsoSlotLength, word.BoxInt32(Cast[i32](iso_len)))
    } else {
        sl := ShareValue(env, t.Load(&*env.vs, IsoSlotLength))
        if word.IsSentinel(sl) {
            return word.Exc
        }
        t.Store(mut *env.vs, IsoSlotLength, sl)
    }

    if !has_own_name {
        if iso_name_atom != lumen.ImageNoAtom {
            t.Store(mut *env.vs, IsoSlotName, word.EncodeStringUnchecked(iso_name_atom))
        } else {
            empty_s := env.s.NewFlat("".AsBytes()) else {
                return runtime.InternalIn(env)
            }
            t.Store(mut *env.vs, IsoSlotName, word.EncodeStringUnchecked(empty_s))
        }
    }
    sn := ShareValue(env, t.Load(&*env.vs, IsoSlotName))
    if word.IsSentinel(sn) {
        return word.Exc
    }
    t.Store(mut *env.vs, IsoSlotName, sn)

    needs_proto := IsoHasPrototype(iso_kind)
    if needs_proto {
        psid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 0, 0, 0)) else {
            return runtime.InternalIn(env)
        }
        prec := env.ss.GetShape(psid)
        var ph := runtime.HeapOf(mut *env.s)
        p_cell := closure.NewObjectCell(mut ph, psid, &prec, elements.KindPackedInt32, closure.NoSlots[..]) else {
            return runtime.InternalIn(env)
        }
        p_word := word.EncodeObject(p_cell.idx) else {
            return runtime.InternalIn(env)
        }
        shared_p := ShareValue(env, p_word)
        if word.IsSentinel(shared_p) {
            return word.Exc
        }
        t.Store(mut *env.vs, IsoSlotProto, shared_p)
    }

    // 5. Build frozen cluster shape (`owner = 0, subspace = 0`) and allocate the public isolated function cell.
    inline_cap: u8 = 4
    fn_words := closure.FunctionInternalWords(Trunc[u32](iso_k))
    var fsid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(iso_inst, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), inline_cap, Trunc[u8](fn_words), 0, 0)) else {
        return runtime.InternalIn(env)
    }
    fsid = env.ss.AddDataProperty(fsid, env.names.length, shape.AttrConfigurable) else {
        return runtime.InternalIn(env)
    }
    fsid = env.ss.AddDataProperty(fsid, env.names.name, shape.AttrConfigurable) else {
        return runtime.InternalIn(env)
    }
    if needs_proto {
        fsid = env.ss.AddDataProperty(fsid, env.names.prototype, shape.AttrConfigurable) else {
            return runtime.InternalIn(env)
        }
    }
    fsid = env.ss.Transition(none, fsid, trusted.ShapeEdge(kind: shape.EdgeFreeze, attrs: 0, key: 0), false) else {
        return runtime.InternalIn(env)
    }
    frec := env.ss.GetShape(fsid)
    f_built := AllocIsolatedCell(env, &t, fsid, &frec, iso_fn_idx, iso_k, needs_proto) else {
        return word.Exc
    }
    t.Store(mut *env.vs, IsoSlotBuilt, f_built)

    pub_fn := PublishIsolatedCell(env, t.Load(&*env.vs, IsoSlotBuilt))
    if word.IsSentinel(pub_fn) {
        return pub_fn
    }
    t.Store(mut *env.vs, IsoSlotBuilt, pub_fn)
    runtime.StoreIsolatedCache(env, t.Load(&*env.vs, IsoSlotFn), t.Load(&*env.vs, IsoSlotBuilt))
    return t.Load(&*env.vs, IsoSlotBuilt)
}
