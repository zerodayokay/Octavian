// Why: ES modules require cyclic linking, live export bindings via closure cells,
// `import.meta`, and Module Namespace Exotic Objects.
// What: internal module linking, evaluation, and InstanceModuleNamespace exotic object ops.
// How: pre-registers module records and namespaces to break cyclic graphs, backs exports
// with shared closure.Cell bindings, and roots exports in JobQueue pins.

import oct_front.lumen
import oct_front.prism
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape

//
// `InstanceModuleNamespace` layout (cell.mk:331, 2 fixed internal words, 32 bytes):
//   - word 0 (`+16`, raw):    `MagicModuleNsHigh | u64(module_id)`
//   - word 1 (`+24`, ref_lo): low 32 bits = `entries_cl` CaptureList cage index (or 0); high 32 = 0.
// `entries_cl` holds sorted pairs `[export_name_str_w, live_cell_or_val_w, ...]`.
//
// Per-module state record (`mod_rec`, 5-slot CaptureList stored in `InternalRegistry` under `"__mod_<fn_index>"`
// for every function compiled in the module unit, plus `"__modid_<mod_id>"` when host-assigned):
//   - 0 (`ModSlotId`):        boxed module_id (or root fn_index)
//   - 1 (`ModSlotCells`):     CaptureList of `module_var_count` `closure.Cell`s (live bindings)
//   - 2 (`ModSlotMeta`):      cached `null`-proto `import.meta` object (or `word.Undefined`)
//   - 3 (`ModSlotNamespace`): `InstanceModuleNamespace` exotic object
//   - 4 (`ModSlotFlags`):     CaptureList of `module_var_count` boxed i32 flags (bit 0 = is_const, bit 1 = is_import)

const MagicModuleNsHigh: u64 = 0x4F43_4D4E_0000_0000
const MagicModuleNsMask: u64 = 0xFFFF_FFFF_0000_0000
const OffModNsHeader: u64 = 16
const OffModNsEntries: u64 = 24
const ModNsCellBytes: u64 = 32

const ModRecLen: u32 = 5
const ModSlotId: u32 = 0
const ModSlotCells: u32 = 1
const ModSlotMeta: u32 = 2
const ModSlotNamespace: u32 = 3
const ModSlotFlags: u32 = 4

const ModFlagConst: i32 = 1
const ModFlagImport: i32 = 2

// Returns true when `obj_idx` is a live `InstanceModuleNamespace` cell created by `AllocModuleNamespace`.
IsModuleNamespaceObj(env: &Env, obj_idx: u32): bool {
    if LookShape(env, obj_idx).instance_type != cell.InstanceModuleNamespace {
        return false
    }
    hdr := env.s.bt.CellLoadValue(env.s.c, obj_idx, ModNsCellBytes, OffModNsHeader)
    return (hdr & MagicModuleNsMask) == MagicModuleNsHigh
}

// Returns the `entries_cl` CaptureList cage index of `InstanceModuleNamespace` `ns_idx`, or 0.
ModuleNsEntriesIdx(env: &Env, ns_idx: u32): u32 {
    return env.s.bt.CellLoadRef32(env.s.c, ns_idx, ModNsCellBytes, OffModNsEntries)
}

// Finds exported entry index `k` (in `0..pair_count-1`) for string atom `atom` on `ns_idx`.
FindModuleNsEntry(env: &Env, ns_idx: u32, atom: u32): ?u32 {
    e_idx := ModuleNsEntriesIdx(env, ns_idx)
    if e_idx == 0 {
        return none
    }
    n := CaptureListLenIn(env, e_idx)
    target := word.EncodeStringUnchecked(atom)
    var i: u32 = 0
    for i +% 1 < n {
        if CaptureListAtIn(env, e_idx, n, i) == target {
            return some(i)
        }
        i = i +% 2
    }
    return none
}

// Returns the raw live `closure.Cell` (or direct value) for exported `atom` on `ns_idx` (for live import sharing!).
ModuleNsRawBinding(env: &Env, ns_idx: u32, atom: u32): ?word.Value {
    pos := FindModuleNsEntry(env, ns_idx, atom) else {
        return none
    }
    e_idx := ModuleNsEntriesIdx(env, ns_idx)
    n := CaptureListLenIn(env, e_idx)
    return some(CaptureListAtIn(env, e_idx, n, pos +% 1))
}

// Reads a binding slot from `entries_cl`: dereferences `closure.Cell` and enforces TDZ ReferenceError!
ReadModuleBindingValue(env: mut Env, raw_w: word.Value): word.Value {
    if word.IsObject(raw_w) {
        idx := word.RefIndex(raw_w)
        if env.s.bt.CellLoadShapeId(env.s.c, idx, closure.CellBytes) == closure.CellLayout {
            v := env.s.bt.CellLoadValue(env.s.c, idx, closure.CellBytes, closure.OffCellValue)
            if closure.IsTdz(v) {
                return ThrowIn(env, ErrorKind.ReferenceError, "Cannot access module export before initialization")
            }
            return v
        }
    }
    if closure.IsTdz(raw_w) {
        return ThrowIn(env, ErrorKind.ReferenceError, "Cannot access module export before initialization")
    }
    return raw_w
}

// ECMA-262 10.4.6.4 [[GetOwnProperty]] on `InstanceModuleNamespace`.
ModuleNsGetOwnProperty(env: mut Env, ns_idx: u32, key: prop.PropertyKey): ProxyOwnProp {
    match key {
        .Named(k) {
            if word.IsSymbol(k.word) {
                if env.names.to_string_tag != 0 && k.Index() == env.names.to_string_tag {
                    tag := EvalAtom(env, "Module")
                    if word.IsSentinel(tag) {
                        return ProxyOwnProp(outcome: if tag == word.Term { ProxyOwnOutcome.Term } else { ProxyOwnOutcome.Exc }, desc: EmptyProxyDesc)
                    }
                    return ProxyOwnProp(
                        outcome: ProxyOwnOutcome.Found,
                        desc: PropertyDescriptor(
                            present: DescValue | DescWritable | DescEnumerable | DescConfigurable,
                            attrs: 0,
                            value: tag,
                            get: word.Undefined,
                            set: word.Undefined,
                        ),
                    )
                }
                return ProxyOwnProp(outcome: ProxyOwnOutcome.Absent, desc: EmptyProxyDesc)
            }
            if word.IsString(k.word) {
                raw := ModuleNsRawBinding(&*env, ns_idx, k.Index()) else {
                    return ProxyOwnProp(outcome: ProxyOwnOutcome.Absent, desc: EmptyProxyDesc)
                }
                val := ReadModuleBindingValue(env, raw)
                if word.IsSentinel(val) {
                    return ProxyOwnProp(outcome: if val == word.Term { ProxyOwnOutcome.Term } else { ProxyOwnOutcome.Exc }, desc: EmptyProxyDesc)
                }
                return ProxyOwnProp(
                    outcome: ProxyOwnOutcome.Found,
                    desc: PropertyDescriptor(
                        present: DescValue | DescWritable | DescEnumerable | DescConfigurable,
                        attrs: shape.AttrWritable | shape.AttrEnumerable,
                        value: val,
                        get: word.Undefined,
                        set: word.Undefined,
                    ),
                )
            }
            return ProxyOwnProp(outcome: ProxyOwnOutcome.Absent, desc: EmptyProxyDesc)
        }
        .Index(i) {
            // Numeric string exports (rare) can still exist as string atoms.
            var sc := env.scratch.Sub() else {
                return ProxyOwnProp(outcome: ProxyOwnOutcome.Absent, desc: EmptyProxyDesc)
            }
            defer sc.Free()
            s := sc.Fmt("{n}", (n: i)) else {
                return ProxyOwnProp(outcome: ProxyOwnOutcome.Absent, desc: EmptyProxyDesc)
            }
            atom := env.s.InternBytes(env.atoms, s.AsBytes()) else {
                return ProxyOwnProp(outcome: ProxyOwnOutcome.Absent, desc: EmptyProxyDesc)
            }
            raw := ModuleNsRawBinding(&*env, ns_idx, atom) else {
                return ProxyOwnProp(outcome: ProxyOwnOutcome.Absent, desc: EmptyProxyDesc)
            }
            val := ReadModuleBindingValue(env, raw)
            if word.IsSentinel(val) {
                return ProxyOwnProp(outcome: if val == word.Term { ProxyOwnOutcome.Term } else { ProxyOwnOutcome.Exc }, desc: EmptyProxyDesc)
            }
            return ProxyOwnProp(
                outcome: ProxyOwnOutcome.Found,
                desc: PropertyDescriptor(
                    present: DescValue | DescWritable | DescEnumerable | DescConfigurable,
                    attrs: shape.AttrWritable | shape.AttrEnumerable,
                    value: val,
                    get: word.Undefined,
                    set: word.Undefined,
                ),
            )
        }
    }
}

// ECMA-262 10.4.6.7 [[HasProperty]] on `InstanceModuleNamespace`.
ModuleNsHasProperty(env: mut Env, ns_idx: u32, key: prop.PropertyKey): bool {
    match key {
        .Named(k) {
            if word.IsSymbol(k.word) {
                return env.names.to_string_tag != 0 && k.Index() == env.names.to_string_tag
            }
            if word.IsString(k.word) {
                return FindModuleNsEntry(&*env, ns_idx, k.Index()).IsSome()
            }
            return false
        }
        .Index(i) {
            var sc := env.scratch.Sub() else {
                return false
            }
            defer sc.Free()
            s := sc.Fmt("{n}", (n: i)) else {
                return false
            }
            atom := env.s.InternBytes(env.atoms, s.AsBytes()) else {
                return false
            }
            return FindModuleNsEntry(&*env, ns_idx, atom).IsSome()
        }
    }
}

// ECMA-262 10.4.6.8 [[Get]] on `InstanceModuleNamespace`.
ModuleNsGetProperty(env: mut Env, ns_idx: u32, key: prop.PropertyKey): word.Value {
    own := ModuleNsGetOwnProperty(env, ns_idx, key)
    return match own.outcome {
        .Found { own.desc.value }
        .Absent { word.Undefined }
        .Exc { word.Exc }
        .Term { word.Term }
    }
}

// ECMA-262 10.4.6.10 [[Delete]] on `InstanceModuleNamespace`: false iff exported or @@toStringTag.
ModuleNsDeleteProperty(env: mut Env, ns_idx: u32, key: prop.PropertyKey): bool {
    return !ModuleNsHasProperty(env, ns_idx, key)
}

// ECMA-262 10.4.6.11 [[OwnPropertyKeys]] on `InstanceModuleNamespace`: sorted export names, then @@toStringTag.
ModuleNsOwnKeys(env: mut Env, ns_idx: u32, names: mut List[word.Value]): OutOfMemory!void {
    e_idx := ModuleNsEntriesIdx(&*env, ns_idx)
    if e_idx != 0 {
        n := CaptureListLenIn(&*env, e_idx)
        var i: u32 = 0
        for i +% 1 < n {
            try names.Push(CaptureListAtIn(&*env, e_idx, n, i))
            i = i +% 2
        }
    }
    if env.names.to_string_tag != 0 {
        try names.Push(word.EncodeSymbolUnchecked(env.names.to_string_tag))
    }
}

// Lexicographic byte comparison of two interned string atoms (ECMA-262 10.4.6 ModuleNamespaceCreate sorting).
CompareAtomBytes(env: mut Env, a: u32, b: u32): i32 {
    if a == b {
        return 0
    }
    fa := env.s.Flatten(a) else {
        return 0
    }
    fb := env.s.Flatten(b) else {
        return 0
    }
    cl := env.s.Cells()
    sa := cl.SpanOf(fa) else {
        return 0
    }
    sb := cl.SpanOf(fb) else {
        return 0
    }
    var sc := env.scratch.Sub() else {
        return 0
    }
    defer sc.Free()
    ba := sc.Slice[u8](Cast[int](sa.len)) else {
        return 0
    }
    bb := sc.Slice[u8](Cast[int](sb.len)) else {
        return 0
    }
    cl.ReadBytes(sa.idx, sa.size, sa.off, mut ba[..])
    cl.ReadBytes(sb.idx, sb.size, sb.off, mut bb[..])
    min_len := if ba.Len() < bb.Len() { ba.Len() } else { bb.Len() }
    for i in 0..min_len {
        if ba[i] < bb[i] {
            return -1
        }
        if ba[i] > bb[i] {
            return 1
        }
    }
    return if ba.Len() < bb.Len() { -1 } else if ba.Len() > bb.Len() { 1 } else { 0 }
}

// Allocates a non-extensible `null`-prototype `InstanceModuleNamespace` exotic object with `entries_cl` rooted in `t[entries_slot]`.
AllocModuleNamespace(env: mut Env, mod_id: u32, t: &Temps, entries_slot: u64): word.Value {
    key := shape.MakeRootShapeKey(cell.InstanceModuleNamespace, word.Null, 0, 2, env.realm.Subspace(), 0)
    sid := env.ss.GetOrCreateRootShape(none, key) else err {
        return Fault(env, err)
    }
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedAny, closure.NoSlots[..]) else err {
        return Fault(env, err)
    }
    e_w := t.Load(&*env.vs, entries_slot)
    e_ref := if word.IsObject(e_w) { word.RefIndex(e_w) } else { u32(0) }
    if !h.StoreRaw64(o.idx, o.size, OffModNsHeader, MagicModuleNsHigh | u64(mod_id)) ||
        !h.StoreRaw32(o.idx, o.size, OffModNsEntries +% 4, 0) ||
        !h.InitRef32(o.idx, o.size, OffModNsEntries, e_ref) {
        return InternalIn(env)
    }
    // Module namespace objects are always non-extensible (ECMA-262 10.4.6.2).
    prop.SetIntegrity(mut h, env.ss, env.agent, o.idx, shape.EdgePreventExtensions) else err {
        return Fault(env, err)
    }
    return word.EncodeObjectUnchecked(o.idx)
}

// Looks up the module state CaptureList (`mod_rec`) for the function running in frame `fp`.
// Stored as a boxed `JobQueue` pin index in `InternalRegistry` (so no `InstanceCaptureList` sits in `Place.Slot`, HV1).
FindFrameModuleRec(env: mut Env, fp: u64): ?word.Value {
    fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    var sc := env.scratch.Sub() else {
        return none
    }
    defer sc.Free()
    key := RealmCacheKey(&sc, "__mod_", fn_idx) else {
        return none
    }
    v := InternalRegGetBytes(env, key)
    if word.IsInt32(v) {
        raw := word.UnboxInt32(v)
        if raw >= 0 {
            mr := GetPinnedJobRoot(&*env, Trunc[u32](raw))
            if word.IsObject(mr) {
                return some(mr)
            }
        }
    }
    if word.IsObject(v) {
        return some(v)
    }
    return none
}

// `Op.LdModuleVar d, idx`: reads live module variable cell `idx` (enforcing TDZ ReferenceError).
LdModuleVarAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    slot := Trunc[u32](x.ins.operands[1].val)
    mod_rec := FindFrameModuleRec(env, fp) else {
        return InternalIn(env)
    }
    cells_w := CaptureListAtIn(&*env, word.RefIndex(mod_rec), ModRecLen, ModSlotCells)
    if !word.IsObject(cells_w) {
        return InternalIn(env)
    }
    c_idx := word.RefIndex(cells_w)
    n := CaptureListLenIn(&*env, c_idx)
    if slot >= n {
        return InternalIn(env)
    }
    cell_w := CaptureListAtIn(&*env, c_idx, n, slot)
    return ReadModuleBindingValue(env, cell_w)
}

// `Op.StModuleVar s, idx`: stores value in register `op0` into live module variable cell `op1`.
StModuleVarAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    val := In(&*env, fp, x, 0)
    slot := Trunc[u32](x.ins.operands[1].val)
    init_st := [val, word.Undefined]
    t := ReserveTopWith(env, init_st[..]) else {
        return word.Exc
    }
    defer Release(env, t)
    mod_rec := FindFrameModuleRec(env, fp) else {
        return InternalIn(env)
    }
    cells_w := CaptureListAtIn(&*env, word.RefIndex(mod_rec), ModRecLen, ModSlotCells)
    if !word.IsObject(cells_w) {
        return InternalIn(env)
    }
    c_idx := word.RefIndex(cells_w)
    n := CaptureListLenIn(&*env, c_idx)
    if slot >= n {
        return InternalIn(env)
    }
    cell_w := CaptureListAtIn(&*env, c_idx, n, slot)
    if !word.IsObject(cell_w) {
        return InternalIn(env)
    }
    t.Store(mut *env.vs, 1, cell_w)
    var h := HeapOf(mut *env.s)
    if !closure.StoreCell(mut h, word.RefIndex(t.Load(&*env.vs, 1)), t.Load(&*env.vs, 0)) {
        return InternalIn(env)
    }
    return word.Undefined
}

// `Op.ImportMeta d`: returns the cached `null`-proto `import.meta` object for the active module (ECMA-262 13.3.12.1).
ImportMetaAt(env: mut Env, fp: u64): word.Value {
    mod_rec := FindFrameModuleRec(env, fp) else {
        // Fallback for non-registered test frame: fresh null-proto object.
        return NewOrdinaryObjectWithNull(env, word.Null, realm.IntrinsicId.ObjectProto) else err {
            Fault(env, err)
        }
    }
    t := ReserveTopWith(env, [mod_rec, word.Undefined][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    existing := CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 0)), ModRecLen, ModSlotMeta)
    if word.IsObject(existing) {
        return existing
    }
    meta := NewOrdinaryObjectWithNull(env, word.Null, realm.IntrinsicId.ObjectProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 1, meta)
    mod_id_w := CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 0)), ModRecLen, ModSlotId)
    mod_id := Trunc[u32](UnboxU64Num(mod_id_w))
    if mh := env.module_hooks {
        if init_fn := mh.init_import_meta {
            st := init_fn(mh.host, mh.ctx, env, mod_id, t.Load(&*env.vs, 1))
            if st == HostModuleStatus.Terminate {
                return word.Term
            }
            if st == HostModuleStatus.Throw {
                MaterializePendingError(env)
                return word.Exc
            }
        }
    }
    var h := HeapOf(mut *env.s)
    mr_idx := word.RefIndex(t.Load(&*env.vs, 0))
    _ = h.StoreValue(mr_idx, closure.CaptureListBytes(ModRecLen), closure.OffCaptureListWords +% (u64(ModSlotMeta) << 3), t.Load(&*env.vs, 1))
    return t.Load(&*env.vs, 1)
}

// Initializes a compiled ES Module (`cm`): allocates live `closure.Cell`s for every module variable,
// links imports via `ResolveModuleNamespace`, constructs its sorted `InstanceModuleNamespace` exotic object,
// and registers the module record under every function index in `made_fns` (and `mod_id` if non-zero).
// Returns the `InstanceModuleNamespace` word (or sentinel on throw/OOM).
InitCompiledModule(env: mut Env, cm: &lumen.CompiledModule, made_fns: []u32, mod_id: u32): word.Value {
    n_vars := cm.module_var_count
    // Temps: 0=cells_cl, 1=flags_cl, 2=entries_cl, 3=ns_obj, 4=mod_rec, 5=req_ns_arr, 6=scratch, 7=scratch2.
    t := ReserveTop(env, 8) else {
        return word.Exc
    }
    defer Release(env, t)

    // 1. Allocate `cells_cl` and `flags_cl` (`CaptureList`s of length `n_vars`).
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    if n_vars > 0 {
        undefs := sc.Slice[word.Value](Cast[int](n_vars)) else {
            return Fault(env, OutOfMemory)
        }
        for i in 0..Cast[int](n_vars) {
            undefs[i] = word.Undefined
        }
        var h1 := HeapOf(mut *env.s)
        c_cl := closure.NewCaptureList(mut h1, undefs[..]) else err {
            return Fault(env, err)
        }
        t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(c_cl))
        var h2 := HeapOf(mut *env.s)
        f_cl := closure.NewCaptureList(mut h2, undefs[..]) else err {
            return Fault(env, err)
        }
        t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(f_cl))
        for i in 0..Cast[int](n_vars) {
            var init_v := word.Undefined
            var fl: i32 = 0
            if i < cm.module_vars.Len() {
                mv := cm.module_vars[i]
                if mv.has_tdz || mv.is_import {
                    init_v = closure.TdzSpecial
                }
                if mv.is_const {
                    fl = fl | ModFlagConst
                }
                if mv.is_import {
                    fl = fl | ModFlagImport
                }
            }
            var hc := HeapOf(mut *env.s)
            c := closure.NewCell(mut hc, init_v) else err {
                return Fault(env, err)
            }
            off := closure.OffCaptureListWords +% (u64(Cast[u64](i)) << 3)
            _ = hc.StoreValue(word.RefIndex(t.Load(&*env.vs, 0)), closure.CaptureListBytes(n_vars), off, closure.CellCapture(c))
            _ = hc.StoreValue(word.RefIndex(t.Load(&*env.vs, 1)), closure.CaptureListBytes(n_vars), off, word.BoxInt32(fl))
        }
    } else {
        var empty_w: [0]word.Value = []
        var h1 := HeapOf(mut *env.s)
        c_cl := closure.NewCaptureList(mut h1, empty_w[..]) else err {
            return Fault(env, err)
        }
        t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(c_cl))
        t.Store(mut *env.vs, 1, t.Load(&*env.vs, 0))
    }

    // 1.5. Pre-allocate and publish `InstanceModuleNamespace` with live local export cells BEFORE resolving
    // `cm.requests` so cyclic module graphs (`A -> B -> A`) share live `closure.Cell`s without infinite recursion.
    var linked_ok := false
    defer {
        if !linked_ok && mod_id != 0 {
            ClearModIdCache(env, mod_id)
        }
    }
    if mod_id != 0 {
        pre_n := cm.local_exports.Len()
        pre_undef := sc.Slice[word.Value](pre_n * 2) else {
            return Fault(env, OutOfMemory)
        }
        for i in 0..(pre_n * 2) {
            pre_undef[i] = word.Undefined
        }
        var hp := HeapOf(mut *env.s)
        pre_entries := closure.NewCaptureList(mut hp, pre_undef[..]) else err {
            return Fault(env, err)
        }
        c_idx_now := word.RefIndex(t.Load(&*env.vs, 0))
        pbytes := closure.CaptureListBytes(Trunc[u32](Cast[u64](pre_n * 2)))
        for i in 0..pre_n {
            le := cm.local_exports[i]
            off_k := closure.OffCaptureListWords +% (u64(Cast[u64](i * 2)) << 3)
            off_v := off_k +% 8
            cell_w := if le.local_slot < n_vars {
                closure.LoadCaptureListAt(&hp, c_idx_now, n_vars, le.local_slot)
            } else {
                word.Undefined
            }
            _ = hp.StoreValue(pre_entries, pbytes, off_k, word.EncodeStringUnchecked(le.export_atom))
            _ = hp.StoreValue(pre_entries, pbytes, off_v, cell_w)
        }
        t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(pre_entries))
        pre_ns := AllocModuleNamespace(env, mod_id, &t, 2)
        if word.IsSentinel(pre_ns) {
            return pre_ns
        }
        t.Store(mut *env.vs, 3, pre_ns)
        if key := RealmCacheKey(&sc, "__modid_", mod_id) {
            r := InternalRegSetBytes(env, key, t.Load(&*env.vs, 3))
            if word.IsSentinel(r) {
                return r
            }
        }
    }

    // 2. Resolve each requested module specifier once into `t[5]` (`req_ns_arr`).
    n_req := cm.requests.Len()
    if n_req > 0 {
        rarr := NewArrayIn(env)
        if word.IsSentinel(rarr) {
            return rarr
        }
        t.Store(mut *env.vs, 5, rarr)
        for ri in 0..n_req {
            spec_str := str.From(cm.requests[ri].specifier) else {
                return ThrowIn(env, ErrorKind.SyntaxError, "Invalid UTF-8 module specifier")
            }
            ns := ResolveModuleNamespaceFrom(env, mod_id, spec_str)
            if word.IsSentinel(ns) {
                return ns
            }
            t.Store(mut *env.vs, 6, ns)
            _ = StoreArrayElemIn(env, word.RefIndex(t.Load(&*env.vs, 5)), Trunc[u32](Cast[u64](ri)), t.Load(&*env.vs, 6))
        }
    }

    // 3. Link `cm.imports` into `cells_cl[imp.local_slot]` (sharing live `closure.Cell` whenever exporter is `InstanceModuleNamespace`).
    for imp in cm.imports {
        if imp.local_slot >= n_vars || Cast[int](imp.request_index) >= n_req {
            continue
        }
        ns_w := ReadArrayElemIn(env, word.RefIndex(t.Load(&*env.vs, 5)), imp.request_index)
        if !word.IsObject(ns_w) {
            return ThrowIn(env, ErrorKind.SyntaxError, "Imported module did not resolve to an object")
        }
        t.Store(mut *env.vs, 6, ns_w)
        if imp.is_namespace {
            c_idx := word.RefIndex(t.Load(&*env.vs, 0))
            cell_w := CaptureListAtIn(&*env, c_idx, n_vars, imp.local_slot)
            t.Store(mut *env.vs, 7, cell_w)
            var h := HeapOf(mut *env.s)
            _ = closure.StoreCell(mut h, word.RefIndex(t.Load(&*env.vs, 7)), t.Load(&*env.vs, 6))
        } else {
            imp_atom := if imp.is_default {
                env.s.InternBytes(env.atoms, "default".AsBytes()) else { return Fault(env, OutOfMemory) }
            } else {
                imp.import_atom
            }
            ns_idx := word.RefIndex(t.Load(&*env.vs, 6))
            if IsModuleNamespaceObj(&*env, ns_idx) {
                raw := ModuleNsRawBinding(&*env, ns_idx, imp_atom) else {
                    return ThrowIn(env, ErrorKind.SyntaxError, "Requested module does not provide the requested export")
                }
                t.Store(mut *env.vs, 7, raw)
                off := closure.OffCaptureListWords +% (u64(imp.local_slot) << 3)
                var h := HeapOf(mut *env.s)
                raw_now := t.Load(&*env.vs, 7)
                if word.IsObject(raw_now) && h.ShapeId(word.RefIndex(raw_now)) == closure.CellLayout {
                    // Share live cell directly!
                    _ = h.StoreValue(word.RefIndex(t.Load(&*env.vs, 0)), closure.CaptureListBytes(n_vars), off, raw_now)
                } else {
                    cell_w := closure.LoadCaptureListAt(&h, word.RefIndex(t.Load(&*env.vs, 0)), n_vars, imp.local_slot)
                    _ = closure.StoreCell(mut h, word.RefIndex(cell_w), t.Load(&*env.vs, 7))
                }
            } else {
                v := GenericGetNamed(env, t.Load(&*env.vs, 6), imp_atom)
                if word.IsSentinel(v) {
                    return v
                }
                t.Store(mut *env.vs, 7, v)
                c_idx := word.RefIndex(t.Load(&*env.vs, 0))
                cell_w := CaptureListAtIn(&*env, c_idx, n_vars, imp.local_slot)
                t.Store(mut *env.vs, 6, cell_w)
                var h := HeapOf(mut *env.s)
                _ = closure.StoreCell(mut h, word.RefIndex(t.Load(&*env.vs, 6)), t.Load(&*env.vs, 7))
            }
        }
    }

    // 4. Collect exports (local + indirect + star), deduplicate, and sort lexicographically by name.
    // Root each binding via generation-tagged `JobQueue` pins (NOT a JS Array `Place.Element`!) so `closure.Cell`
    // bindings stay 100% HV1-clean (`NonObjectRef`) across every safepoint and collection.
    var exp_atoms := List[u32].New(&sc)
    var exp_pins := List[ModExportPin].New(&sc)
    defer {
        for ep in exp_pins.Items() {
            _ = UnpinJobRootGen(env, ep.h)
        }
        _ = exp_pins.Done()
        _ = exp_atoms.Done()
    }
    for le in cm.local_exports {
        if le.local_slot < n_vars {
            cell_w := CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 0)), n_vars, le.local_slot)
            if !HasU32(&exp_atoms, le.export_atom) {
                t.Store(mut *env.vs, 7, cell_w)
                if !PushModExportPin(env, &t, 7, mut exp_pins) {
                    return Fault(env, OutOfMemory)
                }
                exp_atoms.Push(le.export_atom) else { return Fault(env, OutOfMemory) }
            }
        }
    }
    for ie in cm.indirect_exports {
        if Cast[int](ie.request_index) < n_req && !HasU32(&exp_atoms, ie.export_atom) {
            ns_w := ReadArrayElemIn(env, word.RefIndex(t.Load(&*env.vs, 5)), ie.request_index)
            if word.IsObject(ns_w) {
                t.Store(mut *env.vs, 6, ns_w)
                ns_idx := word.RefIndex(t.Load(&*env.vs, 6))
                var bound := word.Undefined
                if IsModuleNamespaceObj(&*env, ns_idx) {
                    bound = ModuleNsRawBinding(&*env, ns_idx, ie.import_atom) else {
                        return ThrowIn(env, ErrorKind.SyntaxError, "Re-exported binding not found in target module")
                    }
                } else {
                    v := GenericGetNamed(env, t.Load(&*env.vs, 6), ie.import_atom)
                    if word.IsSentinel(v) {
                        return v
                    }
                    bound = v
                }
                t.Store(mut *env.vs, 7, bound)
                if !PushModExportPin(env, &t, 7, mut exp_pins) {
                    return Fault(env, OutOfMemory)
                }
                exp_atoms.Push(ie.export_atom) else { return Fault(env, OutOfMemory) }
            }
        }
    }
    default_atom := env.s.InternBytes(env.atoms, "default".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    for se in cm.star_exports {
        if Cast[int](se.request_index) >= n_req {
            continue
        }
        ns_w := ReadArrayElemIn(env, word.RefIndex(t.Load(&*env.vs, 5)), se.request_index)
        if !word.IsObject(ns_w) {
            continue
        }
        t.Store(mut *env.vs, 6, ns_w)
        if se.as_atom != lumen.ImageNoAtom && se.as_atom != 0 {
            if !HasU32(&exp_atoms, se.as_atom) {
                if !PushModExportPin(env, &t, 6, mut exp_pins) {
                    return Fault(env, OutOfMemory)
                }
                exp_atoms.Push(se.as_atom) else { return Fault(env, OutOfMemory) }
            }
            continue
        }
        // Bare `export * from "..."`: copy all non-"default" exports from target namespace.
        ns_idx := word.RefIndex(t.Load(&*env.vs, 6))
        if IsModuleNamespaceObj(&*env, ns_idx) {
            e_idx := ModuleNsEntriesIdx(&*env, ns_idx)
            if e_idx != 0 {
                en := CaptureListLenIn(&*env, e_idx)
                var j: u32 = 0
                for j +% 1 < en {
                    name_w := CaptureListAtIn(&*env, e_idx, en, j)
                    if word.IsString(name_w) {
                        na := word.RefIndex(name_w)
                        if na != default_atom && !HasU32(&exp_atoms, na) {
                            val_w := CaptureListAtIn(&*env, e_idx, en, j +% 1)
                            t.Store(mut *env.vs, 7, val_w)
                            if !PushModExportPin(env, &t, 7, mut exp_pins) {
                                return Fault(env, OutOfMemory)
                            }
                            exp_atoms.Push(na) else { return Fault(env, OutOfMemory) }
                        }
                    }
                    j = j +% 2
                }
            }
        }
    }

    // Build sorted `entries_cl` (`2 * exp_count` slots).
    exp_cnt := exp_atoms.Len()
    order := sc.Slice[int](exp_cnt) else {
        return Fault(env, OutOfMemory)
    }
    for i in 0..exp_cnt {
        order[i] = i
    }
    // Insertion sort on indices by UTF-8 export name (stable & exact).
    for i in 1..exp_cnt {
        cur := order[i]
        cur_atom := exp_atoms.Items()[cur]
        var j := i
        for j > 0 && CompareAtomBytes(env, exp_atoms.Items()[order[j - 1]], cur_atom) > 0 {
            order[j] = order[j - 1]
            j -= 1
        }
        order[j] = cur
    }
    entries_len := Trunc[u32](Cast[u64](exp_cnt * 2))
    undef_e := sc.Slice[word.Value](exp_cnt * 2) else {
        return Fault(env, OutOfMemory)
    }
    for i in 0..(exp_cnt * 2) {
        undef_e[i] = word.Undefined
    }
    var he := HeapOf(mut *env.s)
    entries_cl := closure.NewCaptureList(mut he, undef_e[..]) else err {
        return Fault(env, err)
    }
    // Fill `entries_cl` from rooted `exp_pins` without allocating (`env.jobs` is disjoint from `env.s`).
    ebytes := closure.CaptureListBytes(entries_len)
    pin_items := exp_pins.Items()
    for i in 0..exp_cnt {
        orig := order[i]
        off_k := closure.OffCaptureListWords +% (u64(Cast[u64](i * 2)) << 3)
        off_v := off_k +% 8
        val := ReadPinnedFromQueue(&*env.jobs, pin_items[orig].h)
        _ = he.StoreValue(entries_cl, ebytes, off_v, val)
        _ = he.StoreValue(entries_cl, ebytes, off_k, word.EncodeStringUnchecked(exp_atoms.Items()[orig]))
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(entries_cl))

    effective_id := if mod_id != 0 { mod_id } else { cm.root_fn }
    if mod_id != 0 {
        // Update the pre-registered `InstanceModuleNamespace` in place with the final sorted `entries_cl`.
        var hu := HeapOf(mut *env.s)
        if !hu.StoreRef32(word.RefIndex(t.Load(&*env.vs, 3)), ModNsCellBytes, OffModNsEntries, word.RefIndex(t.Load(&*env.vs, 2))) {
            return InternalIn(env)
        }
    } else {
        ns_obj := AllocModuleNamespace(env, effective_id, &t, 2)
        if word.IsSentinel(ns_obj) {
            return ns_obj
        }
        t.Store(mut *env.vs, 3, ns_obj)
    }

    // 5. Build `mod_rec` (`[id, cells_cl, Undefined, ns_obj, flags_cl]`) and register under every compiled fn_index!
    var hm := HeapOf(mut *env.s)
    var mr_items: [5]word.Value = [
        BoxU64Num(u64(effective_id)),
        t.Load(&*env.vs, 0),
        word.Undefined,
        t.Load(&*env.vs, 3),
        t.Load(&*env.vs, 1),
    ]
    mr_cl := closure.NewCaptureList(mut hm, mr_items[..]) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 4, word.EncodeObjectUnchecked(mr_cl))
    mr_pin := PinModRecTemp(env, &t, 4) else {
        return Fault(env, OutOfMemory)
    }
    mr_pin_w := word.BoxInt32(Cast[i32](mr_pin))
    for fi in made_fns {
        if key := RealmCacheKey(&sc, "__mod_", fi) {
            r := InternalRegSetBytes(env, key, mr_pin_w)
            if word.IsSentinel(r) {
                return r
            }
        }
    }
    linked_ok = true
    return t.Load(&*env.vs, 3)
}

// Pins a module record `CaptureList` from `t[slot]` into `env.jobs` (HV1-clean: avoids storing internal CaptureList in `Place.Slot`).
PinModRecTemp(env: mut Env, t: &Temps, slot: u64): ?u32 {
    return PinJobRoot(env, t.Load(&*env.vs, slot))
}

// Nominal wrapper around a generation-tagged `JobQueue` pin handle (distinct from `word.Value` for CS38).
struct ModExportPin {
    h: u64
}

// Pins a module export binding from `t[slot]` into `env.jobs` (HV1-clean alternative to JS Array).
PinModExportSlot(env: mut Env, t: &Temps, slot: u64): ?u64 {
    return PinJobRootGen(env, t.Load(&*env.vs, slot))
}

// Pins a module export binding from `t[slot]` into `env.jobs` and appends its handle to `pins`.
PushModExportPin(env: mut Env, t: &Temps, slot: u64, pins: mut List[ModExportPin]): bool {
    ep := PinModExportSlot(env, t, slot) else {
        return false
    }
    pins.Push(ModExportPin(h: ep)) else {
        _ = UnpinJobRootGen(env, ep)
        return false
    }
    return true
}

// Reads a generation-tagged pinned root directly from `jobs` (disjoint from `env.s`).
ReadPinnedFromQueue(jobs: &JobQueue, handle: u64): word.Value {
    slot_gen := Trunc[u32](handle >> 32)
    idx := Trunc[u32](handle)
    at := Cast[int](idx)
    if slot_gen == 0 || at < 0 || at >= jobs.pinned_roots.Len() || at >= jobs.pinned_active.Len() || at >= jobs.pinned_gens.Len() {
        return word.Undefined
    }
    if !jobs.pinned_active.Items()[at] || jobs.pinned_gens.Items()[at] != slot_gen {
        return word.Undefined
    }
    return jobs.pinned_roots.Items()[at]
}

// Clears a pre-registered `"__modid_<mod_id>"` cache entry on link/eval failure while preserving pending exceptions.
ClearModIdCache(env: mut Env, mod_id: u32) {
    if mod_id == 0 {
        return
    }
    var sc := env.scratch.Sub() else { return }
    defer sc.Free()
    t := ReserveTopWith(env, [env.s.agent_cx.pending][..]) else { return }
    env.s.agent_cx.pending = word.Undefined
    defer {
        env.s.agent_cx.pending = t.Load(&*env.vs, 0)
        Release(env, t)
    }
    if key := RealmCacheKey(&sc, "__modid_", mod_id) {
        _ = InternalRegSetBytes(env, key, word.Undefined)
    }
}

HasU32(xs: &List[u32], needle: u32): bool {
    for x in xs.Items() {
        if x == needle {
            return true
        }
    }
    return false
}

StoreArrayElemIn(env: mut Env, arr_idx: u32, i: u32, val: word.Value): bool {
    init_sa := [word.EncodeObjectUnchecked(arr_idx), val]
    t := ReserveTopWith(env, init_sa[..]) else {
        return false
    }
    defer Release(env, t)
    var h := HeapOf(mut *env.s)
    return exotic.ArraySetIndex(mut h, word.RefIndex(t.Load(&*env.vs, 0)), i, t.Load(&*env.vs, 1), true) else {
        false
    }
}

// Loads, compiles, links, evaluates, and caches a host-provided ES module (`HostModuleHooks.load_module`)
// by its canonical `mod_id`, returning its `InstanceModuleNamespace` exotic object.
LoadAndEvalHostModule(env: mut Env, mod_id: u32): word.Value {
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    if key := RealmCacheKey(&sc, "__modid_", mod_id) {
        cached := InternalRegGetBytes(env, key)
        if word.IsSentinel(cached) || word.IsObject(cached) {
            return cached
        }
    }
    mh := env.module_hooks else {
        return ThrowIn(env, ErrorKind.TypeError, "Module loader hook is not installed")
    }
    load_fn := mh.load_module else {
        return ThrowIn(env, ErrorKind.TypeError, "Host load_module hook is not installed")
    }
    var src_buf := List[u8].New(&sc)
    defer {
        _ = src_buf.Done()
    }
    var mod_kind: u8 = HostModuleKindJs
    st := load_fn(mh.host, mh.ctx, env, mod_id, mut src_buf, mut mod_kind)
    if st == HostModuleStatus.Terminate {
        return word.Term
    }
    if st == HostModuleStatus.Throw {
        MaterializePendingError(env)
        return word.Exc
    }
    if st != HostModuleStatus.Ok {
        return ThrowIn(env, ErrorKind.TypeError, "Failed to load module source")
    }
    hs := env.script else {
        return ThrowIn(env, ErrorKind.TypeError, "Script compiler is not configured on this agent")
    }
    text := str.From(src_buf.Items()) else {
        return ThrowIn(env, ErrorKind.SyntaxError, "Module source is not valid UTF-8")
    }
    if mod_kind == HostModuleKindJson {
        // JSON module: evaluate `(<json>)` and wrap as default export on a ModuleNamespace!
        wrapped := sc.Fmt("export default ({j});", (j: text)) else {
            return Fault(env, OutOfMemory)
        }
        return CompileAndEvalModuleWithId(env, &hs.code, &sc, "<json-module>", wrapped, prism.SourceKind.Module, mod_id)
    }
    sk := if mod_kind == HostModuleKindTs { prism.SourceKind.TypeScriptModule } else { prism.SourceKind.Module }
    return CompileAndEvalModuleWithId(env, &hs.code, &sc, "<module>", text, sk, mod_id)
}

// Compiles, links, registers under `mod_id` (for circular imports!), evaluates, and returns the ModuleNamespace.
CompileAndEvalModuleWithId(
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    name: str,
    text: str,
    kind: prism.SourceKind,
    mod_id: u32,
): word.Value {
    parse_opts := ScriptParseOptions(&*env)
    unit := ParseSourceChecked(env, a, name, text, kind, prism.ParseGoal.ModuleGoal, &parse_opts) else err {
        return match err {
            ScriptThrow(phase: _) { word.Exc }
            ScriptTerminated { word.Term }
            OutOfMemory { Fault(env, OutOfMemory) }
            _ { InternalIn(env) }
        }
    }
    map := InternUnit(env, a, &unit) else {
        return Fault(env, OutOfMemory)
    }
    res := CompileModuleIn(env, code, a, &unit, &map, text, mod_id) else err {
        return match err {
            ScriptThrow(phase: _) { word.Exc }
            ScriptTerminated { word.Term }
            OutOfMemory { Fault(env, OutOfMemory) }
            _ { InternalIn(env) }
        }
    }
    t := ReserveTopWith(env, [res.ns][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    ev := RunScript(env, res.fn_index, true) else err {
        ClearModIdCache(env, mod_id)
        return match err {
            ScriptThrow(phase) {
                if phase == Phase.Runtime {
                    env.jobs.mod_link_runtime_throw = true
                }
                word.Exc
            }
            ScriptTerminated { word.Term }
            OutOfMemory { Fault(env, OutOfMemory) }
            _ { InternalIn(env) }
        }
    }
    _ = ev
    return t.Load(&*env.vs, 0)
}
