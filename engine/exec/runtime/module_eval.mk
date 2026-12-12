// Why: ES modules require cyclic linking, live export bindings via closure cells,
// `import.meta`, and Module Namespace Exotic Objects.
// What: internal module linking, evaluation, and InstanceModuleNamespace exotic object ops.
// How: allocates unexposed module records for graph linking, backs exports
// with shared closure.Cell bindings, and roots exports in JobQueue pins.

import oct_front.lumen
import oct_front.prism
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape

//
// `InstanceModuleNamespace` layout (cell.mk:331, 2 fixed internal words, 32 bytes):
//   - word 0 (`+16`, raw):    `MagicModuleNsHigh | u64(module_id)`
//   - word 1 (`+24`, ref_lo): low 32 bits = `entries_cl` CaptureList cage index (or 0); high 32 = 0.
// `entries_cl` holds sorted pairs `[export_name_str_w, live_cell_or_val_w, ...]`.
//
// Per-module state record (`mod_rec`, CaptureList stored in `InternalRegistry` under `"__mod_<fn_index>"`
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

/// Required capture-list length of a linked source module, also checked on app restore.
export const ModRecLen: u32 = 13
const ModSlotId: u32 = 0
const ModSlotCells: u32 = 1
const ModSlotMeta: u32 = 2
const ModSlotNamespace: u32 = 3
const ModSlotFlags: u32 = 4
// The instantiation prefix preserves its only live frame value here.
const ModSlotBodyPc: u32 = 5
const ModSlotEnvReg: u32 = 6
const ModSlotEnv: u32 = 7
const ModSlotCompletion: u32 = 8
const ModSlotPending: u32 = 9
const ModSlotCycleRoot: u32 = 10
// On a synchronous throw, the completion slot stores the exact thrown value.
const ModSlotStatus: u32 = 11
const ModuleLinked: word.Value = word.Undefined
const ModuleStarted: word.Value = word.False
const ModuleFailed: word.Value = word.True
// Strong only while an await continuation is actively running.
const ModSlotActiveAwait: u32 = 12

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
    // Namespace creation orders the key/value pairs by UTF-16 code units.
    // A comparison of pinned atom spans needs neither flattening nor scratch.
    var low: u32 = 0
    var high := n / 2
    for low < high {
        mid := low + (high - low) / 2
        name := word.RefIndex(CaptureListAtIn(env, e_idx, n, mid * 2))
        if name == atom {
            return some(mid * 2)
        }
        if FlatLess(env, name, atom) == word.True {
            low = mid + 1
        } else {
            high = mid
        }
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

// Allocates a non-extensible `null`-prototype `InstanceModuleNamespace` exotic object with `entries_cl` rooted in `t[entries_slot]`.
AllocModuleNamespace(env: mut Env, mod_id: u32, t: &Temps, entries_slot: u64): word.Value {
    key := shape.MakeRootShapeKey(cell.InstanceModuleNamespace, word.Null, 0, 2, env.realm.Subspace(), 0)
    sid := env.ss.GetOrCreateRootShape(none, key) else err {
        return Fault(env, err)
    }
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedAny, &closure.NoSlots) else err {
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
FindFrameModuleRec(env: mut Env, fp: u64): ?word.Value {
    return FindModuleRecForFn(env, stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord)))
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
    t := ReserveTopWith(env, &init_st) else {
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
    t := ReserveTopWith(env, &[mod_rec, word.Undefined]) else {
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

// Allocate one namespace and a stable set of cells per source module.
// Neither the namespace nor the record is visible to scripts until linked.
AllocateModuleRecord(env: mut Env, cm: &lumen.CompiledModule, mod_id: u32): word.Value {
    n_vars := cm.module_var_count
    // Keep live cells, flags, the empty entry list and namespace rooted.
    t := ReserveTop(env, 4) else {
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
            if !hc.StoreValue(word.RefIndex(t.Load(&*env.vs, 0)), closure.CaptureListBytes(n_vars), off, closure.CellCapture(c)) ||
                !hc.StoreValue(word.RefIndex(t.Load(&*env.vs, 1)), closure.CaptureListBytes(n_vars), off, word.BoxInt32(fl)) {
                return InternalIn(env)
            }
        }
    } else {
        var empty_w: [0]word.Value = []
        var h1 := HeapOf(mut *env.s)
        c_cl := closure.NewCaptureList(mut h1, &empty_w) else err {
            return Fault(env, err)
        }
        t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(c_cl))
        t.Store(mut *env.vs, 1, t.Load(&*env.vs, 0))
    }

    var empty: [0]word.Value = []
    var he := HeapOf(mut *env.s)
    entries := closure.NewCaptureList(mut he, &empty) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(entries))
    effective_id := if mod_id != 0 { mod_id } else { cm.root_fn }
    ns := AllocModuleNamespace(env, effective_id, &t, 2)
    if word.IsSentinel(ns) {
        return ns
    }
    t.Store(mut *env.vs, 3, ns)
    // 5. The graph publishes this record only after resolving all declarations.
    // B-4: store real host `mod_id` (`0` for anonymous modules, never `cm.root_fn`) so anonymous modules cannot spoof host `referrer_id`.
    var hm := HeapOf(mut *env.s)
    var mr_items: [13]word.Value = [
        BoxU64Num(u64(mod_id)),
        t.Load(&*env.vs, 0),
        word.Undefined,
        t.Load(&*env.vs, 3),
        t.Load(&*env.vs, 1),
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.BoxInt32(0),
        word.Undefined,
        ModuleLinked,
        word.Undefined,
    ]
    mr_cl := closure.NewCaptureList(mut hm, &mr_items) else err {
        return Fault(env, err)
    }
    return word.EncodeObjectUnchecked(mr_cl)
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
    t := ReserveTopWith(env, &[env.s.agent_cx.pending]) else { return }
    env.s.agent_cx.pending = word.Undefined
    defer {
        env.s.agent_cx.pending = t.Load(&*env.vs, 0)
        Release(env, t)
    }
    if key := RealmCacheKey(&sc, "__modid_", mod_id) {
        _ = InternalRegSetBytes(env, key, word.Undefined)
    }
}

// Loads, compiles, links, evaluates, and caches a host-provided ES module (`HostModuleHooks.load_module`)
// by its canonical `mod_id`, returning its `InstanceModuleNamespace` exotic object.
LoadHostModule(env: mut Env, mod_id: u32, staging: ?mut LinkGraph): word.Value {
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    if key := RealmCacheKey(&sc, "__modid_", mod_id) {
        cached := InternalRegGetBytes(env, key)
        if word.IsSentinel(cached) || word.IsObject(cached) {
            return cached
        }
        if word.IsInt32(cached) {
            mr := GetPinnedJobRoot(&*env, Trunc[u32](word.UnboxInt32(cached)))
            if word.IsObject(mr) {
                if staging.IsNone() {
                    if reason := CachedModuleError(&*env, mr) {
                        env.s.agent_cx.pending = reason
                        return word.Exc
                    }
                }
                return CaptureListAtIn(&*env, word.RefIndex(mr), ModRecLen, ModSlotNamespace)
            }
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
    if mod_kind == HostModuleKindLuma {
        build := DefaultCacheBuildId()
        return LoadAndEvalLumaHostModule(env, &hs.code, &sc, src_buf.Items(), &build, mod_id, staging)
    }
    text := str.From(src_buf.Items()) else {
        return ThrowIn(env, ErrorKind.SyntaxError, "Module source is not valid UTF-8")
    }
    if mod_kind == HostModuleKindJson {
        return LoadAndEvalJsonHostModule(env, &sc, src_buf.Items(), mod_id)
    }
    sk := if mod_kind == HostModuleKindTsx {
        prism.SourceKind.TsxModule
    } else if mod_kind == HostModuleKindTs {
        prism.SourceKind.TypeScriptModule
    } else {
        prism.SourceKind.Module
    }
    return CompileAndEvalModuleWithId(env, &hs.code, &sc, "<module>", text, sk, mod_id, staging)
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
    staging: ?mut LinkGraph,
): word.Value {
    parse_opts := ScriptParseOptionsIn(a, &*env) else {
        return Fault(env, OutOfMemory)
    }
    unit := ParseModuleSourceChecked(env, a, name, text, kind, &parse_opts, mod_id) else err {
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
    if graph := staging {
        built := CompileModuleCode(mut *env.code, code, a, &unit, &map, name, text, mut *env.jobs) else err {
            return ModuleLoadFailure(env, err)
        }
        return graph.Stage(env, &built.cm, built.made, mod_id)
    }
    res := CompileModuleIn(env, code, a, &unit, &map, name, text, mod_id) else err {
        return match err {
            ScriptThrow(phase: _) { word.Exc }
            ScriptTerminated { word.Term }
            OutOfMemory { Fault(env, OutOfMemory) }
            _ { InternalIn(env) }
        }
    }
    t := ReserveTopWith(env, &[res.ns]) else {
        return word.Exc
    }
    defer Release(env, t)
    ev := StartModule(env, res.fn_index, false) else err {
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
