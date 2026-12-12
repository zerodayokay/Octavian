// Why: global identifier lookups, stores, typeof, delete, and `globalThis` resolve
// across script lexical scope, global property cells, and prototype chains.
// What: OffGlobalRealmId, GlobalObjectCellSize, GlobalObjectRealmId,
// InvalidateGlobalIcForAtom, SyncEnvGlobalObject, EnsureGlobalObject, GlobalObjectOf,
// GenericGetGlobal, GenericTypeOfGlobal, GenericDeleteGlobal, and GenericSetGlobal.
// How: maintains a pinned InstanceGlobalObject cell per realm and invalidates monomorphic
// global ICs via per-realm epoch bumps when definitions change.

import oct_heap.cage
import oct_heap.halo
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.shape
import oct_platform.vm

const NoEpoch: u64 = 0

/// Byte offset of owning `realm_id` on an `InstanceGlobalObject` heap cell (internal word 0, `FieldKindRaw`).
export const OffGlobalRealmId: u64 = cage.ObjectHeaderBytes

/// Fixed byte size of an `InstanceGlobalObject` cell (`16 + 1 * 8 = 24`, 0 inline slots).
export const GlobalObjectCellSize: u64 = 24

/// Returns the owning `realm_id` stored in `InstanceGlobalObject` cell `obj_idx`.
export GlobalObjectRealmId(env: &Env, obj_idx: u32): u32 {
    return env.s.bt.CellLoadRef32(env.s.c, obj_idx, GlobalObjectCellSize, OffGlobalRealmId)
}

/// Invalidates cached `RayIcCache.globals` entries matching `(realm_id, atom)` whenever a global property is deleted
/// or redefined (e.g. converted into an accessor or non-writable property).
export InvalidateGlobalIcForAtom(env: mut Env, realm_id: u32, atom: u32) {
    entries := env.jobs.ray_ic.globals.ItemsMut()
    for i in 0..entries.Len() {
        if entries[i].valid && entries[i].realm_id == realm_id && entries[i].key_atom == atom {
            entries[i].valid = false
        }
    }
}

/// Finds an already-pinned `InstanceGlobalObject` cell for `realm_id` in `env.jobs.pinned_roots`, or `none`.
FindPinnedGlobalObject(env: &Env, realm_id: u32): ?word.Value {
    items := env.jobs.pinned_roots.Items()
    for i in 0..items.Len() {
        w := items[i]
        if !word.IsObject(w) {
            continue
        }
        idx := word.RefIndex(w)
        rec := LookShape(env, idx)
        if rec.instance_type == cell.InstanceGlobalObject && GlobalObjectRealmId(env, idx) == realm_id {
            return some(w)
        }
    }
    return none
}

/// Returns true when interned atom `atom` spells `"globalThis"` (pure read, zero allocations).
IsGlobalThisAtom(env: &Env, atom: u32): bool {
    cl := env.s.Cells()
    span := cl.SpanOf(atom) else {
        return false
    }
    if span.len != 10 {
        return false
    }
    var buf: [10]u8 = [0; 10]
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[0..10])
    target := "globalThis".AsBytes()
    for i in 0..10 {
        if buf[i] != target[i] {
            return false
        }
    }
    return true
}

/// Synchronizes `env.global_object` to match the currently active `env.realm.Id()` (without allocating if absent).
export SyncEnvGlobalObject(env: mut Env) {
    rid := env.realm.Id()
    if word.IsObject(env.global_object) {
        idx := word.RefIndex(env.global_object)
        if env.s.bt.CheckCellAccess(idx, 0, 8, cage.ObjectHeaderBytes) == cage.Hv4Status.Ok {
            if LookShape(&*env, idx).instance_type == cell.InstanceGlobalObject && GlobalObjectRealmId(&*env, idx) == rid {
                return
            }
        }
    }
    if found := FindPinnedGlobalObject(&*env, rid) {
        env.global_object = found
        return
    }
    env.global_object = word.Undefined
}

/// Ensures the active realm has its backing `InstanceGlobalObject` heap cell pinned, cached in `env.global_object`,
/// and exposed as configurable writable non-enumerable `globalThis` (ECMA-262 19.1.1).
export EnsureGlobalObject(env: mut Env): word.Value {
    rid := env.realm.Id()
    if word.IsObject(env.global_object) {
        idx := word.RefIndex(env.global_object)
        if env.s.bt.CheckCellAccess(idx, 0, 8, cage.ObjectHeaderBytes) == cage.Hv4Status.Ok {
            it := LookShape(&*env, idx).instance_type
            if it != cell.InstanceGlobalObject || GlobalObjectRealmId(&*env, idx) == rid {
                return env.global_object
            }
        }
    }
    if found := FindPinnedGlobalObject(&*env, rid) {
        env.global_object = found
        return found
    }
    gt_exist := env.s.InternBytes(env.atoms, "globalThis".AsBytes()) else { u32(0) }
    if gt_exist != 0 {
        if cell_ref := env.realm.GlobalObject().GetGlobalPropertyCell(gt_exist) {
            if word.IsObject(cell_ref.cell.val) {
                idx := word.RefIndex(cell_ref.cell.val)
                if env.s.bt.CheckCellAccess(idx, 0, 8, cage.ObjectHeaderBytes) == cage.Hv4Status.Ok &&
                    LookShape(&*env, idx).instance_type == cell.InstanceGlobalObject &&
                    GlobalObjectRealmId(&*env, idx) == rid {
                    env.global_object = cell_ref.cell.val
                    _ = PinJobRoot(env, cell_ref.cell.val)
                    return cell_ref.cell.val
                }
            }
        }
    }
    sid := env.realm.GlobalShapeId()
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else err {
        return Fault(env, err)
    }
    if !h.StoreRaw64(o.idx, o.size, OffGlobalRealmId, u64(rid)) {
        return InternalIn(env)
    }
    gw := word.EncodeObject(o.idx) else {
        return InternalIn(env)
    }
    env.global_object = gw
    _ = PinJobRoot(env, gw)
    // Install `globalThis` (ECMA-262 19.1.1: writable, configurable, non-enumerable) if not already defined.
    gt_atom := env.s.InternBytes(env.atoms, "globalThis".AsBytes()) else {
        return env.global_object
    }
    if env.realm.GlobalObject().GetGlobalPropertyCell(gt_atom).IsNone() {
        gval := env.global_object
        young := halo.NamesNursery(&*env.s.bt, gval)
        obj_shape := CellShapeOf(&*env, gval)
        if def := env.realm.DefineGlobalProperty(gt_atom, gval, shape.AttrWritable | shape.AttrConfigurable, obj_shape, NoEpoch) else { none } {
            if young {
                env.trusted_rem.Add(RangeGlobalDict, def.slot)
            }
        }
    }
    return env.global_object
}

/// Returns the active realm's backing `GlobalObject` word, lazily creating & installing `globalThis` if needed.
export GlobalObjectOf(env: mut Env): word.Value {
    g := EnsureGlobalObject(env)
    return if word.IsSentinel(g) { word.Undefined } else { g }
}

/// Runs `GlobalObject` exotic lookup/mutation on `target_realm_id`, switching `env.realm` temporarily if cross-realm.
SwitchToGlobalRealm(env: mut Env, target_realm_id: u32): ?u32 {
    if target_realm_id == env.realm.Id() || !env.realm.HasRealm(target_realm_id) {
        return none
    }
    if env.realm.Subspace() == 0 {
        AttachPrimaryRealm(env)
    }
    prev := env.realm.SwitchActiveRealm(target_realm_id) else {
        return none
    }
    env.s.agent_cx.realm = Trunc[uint](env.realm.RecordAddr())
    return some(prev)
}

RestoreFromGlobalRealm(env: mut Env, prev_opt: ?u32) {
    if prev := prev_opt {
        if env.realm.Id() != prev {
            _ = env.realm.SwitchActiveRealm(prev)
            env.s.agent_cx.realm = Trunc[uint](env.realm.RecordAddr())
        }
    }
}

/// Own named property lookup on an `InstanceGlobalObject` cell (`global_dict` for String keys; shape/dict for Symbols).
GlobalOwnNamed(env: mut Env, obj_idx: u32, k: prop.PropKey): ?elements.Property {
    if !word.IsString(k.word) {
        return none
    }
    rid := GlobalObjectRealmId(&*env, obj_idx)
    prev := SwitchToGlobalRealm(env, rid)
    defer RestoreFromGlobalRealm(env, prev)
    found := env.realm.GlobalObject().GetGlobalPropertyCell(k.Index()) else {
        return none
    }
    return some(elements.Property(value: found.cell.val, attrs: found.cell.attrs))
}

/// Defines or updates an own String-keyed property in `global_dict` of an `InstanceGlobalObject` cell.
/// Return a boxed boolean so a failed stack reservation can propagate its pending exception.
GlobalDefineStringProp(env: mut Env, obj_idx: u32, atom: u32, val: word.Value, attrs: u8): vm.Error!word.Value {
    init_vals := [word.EncodeObjectUnchecked(obj_idx), val]
    t := ReserveTopWith(env, &init_vals) else {
        return FailSentinel(&*env)
    }
    defer Release(env, t)
    rid := GlobalObjectRealmId(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    prev := SwitchToGlobalRealm(env, rid)
    defer RestoreFromGlobalRealm(env, prev)
    v := t.Load(&*env.vs, 1)
    young := halo.NamesNursery(&*env.s.bt, v)
    obj_shape := CellShapeOf(&*env, v)
    def := try env.realm.DefineGlobalProperty(atom, v, attrs, obj_shape, NoEpoch)
    got := def else {
        return word.False
    }
    if young {
        env.trusted_rem.Add(RangeGlobalDict, got.slot)
    }
    InvalidateGlobalIcForAtom(env, env.realm.Id(), atom)
    return word.True
}

/// Deletes an own String-keyed property from `global_dict` of an `InstanceGlobalObject` cell.
GlobalDeleteStringProp(env: mut Env, obj_idx: u32, atom: u32): bool {
    rid := GlobalObjectRealmId(&*env, obj_idx)
    prev := SwitchToGlobalRealm(env, rid)
    defer RestoreFromGlobalRealm(env, prev)
    found := env.realm.GlobalObject().GetGlobalPropertyCell(atom) else {
        return true
    }
    if (found.cell.attrs & shape.AttrConfigurable) == 0 {
        return false
    }
    ok := env.realm.DeleteGlobalProperty(atom, NoEpoch)
    if ok {
        InvalidateGlobalIcForAtom(env, env.realm.Id(), atom)
    }
    return ok
}

/// Appends all live own String keys from `global_dict` of an `InstanceGlobalObject` cell in creation order.
GlobalAppendStringKeys(env: mut Env, obj_idx: u32, names: mut List[word.Value]): OutOfMemory!void {
    rid := GlobalObjectRealmId(&*env, obj_idx)
    prev := SwitchToGlobalRealm(env, rid)
    defer RestoreFromGlobalRealm(env, prev)
    dict := env.realm.GlobalObject().Dict()
    n := dict.Len()
    var slot: u32 = 0
    for slot < n {
        if c := dict.ReadAt(slot) {
            if !c.deleted && c.key != 0 {
                try names.Push(AtomWord(c.key))
            }
        }
        slot = slot +% 1
    }
}

/// Syncs `GlobalObject.extensible` when `PreventExtensions` runs on an `InstanceGlobalObject` cell.
GlobalMarkNonExtensible(env: mut Env, obj_idx: u32) {
    rid := GlobalObjectRealmId(&*env, obj_idx)
    prev := SwitchToGlobalRealm(env, rid)
    defer RestoreFromGlobalRealm(env, prev)
    env.realm.GlobalObjectMut().PreventExtensions()
}

/// Syncs `GlobalObject.host_proto` when `SetPrototypeOf` runs on an `InstanceGlobalObject` cell.
GlobalSyncPrototype(env: mut Env, obj_idx: u32, new_proto_key: u64) {
    rid := GlobalObjectRealmId(&*env, obj_idx)
    prev := SwitchToGlobalRealm(env, rid)
    defer RestoreFromGlobalRealm(env, prev)
    _ = env.realm.GlobalObjectMut().SetPrototype(env.ss, env.agent, new_proto_key) else {}
}

/// The global object's prototype, an object, or none (EX8: the shape of the global object names it).
GlobalProto(env: mut Env): vm.Error!?u32 {
    if word.IsObject(env.global_object) {
        g_idx := word.RefIndex(env.global_object)
        if env.s.bt.CheckCellAccess(g_idx, 0, 8, cage.ObjectHeaderBytes) == cage.Hv4Status.Ok {
            if LookShape(&*env, g_idx).instance_type == cell.InstanceGlobalObject && GlobalObjectRealmId(&*env, g_idx) == env.realm.Id() {
                rec := LookShape(&*env, g_idx)
                p := try ResolveProtoIn(&*env, &rec)
                if !word.IsObject(p) {
                    return none
                }
                return some(word.RefIndex(p))
            }
        }
    }
    rec := env.ss.GetShape(env.realm.GlobalShapeId())
    p := try ResolveProtoIn(&*env, &rec)
    if !word.IsObject(p) {
        return none
    }
    return some(word.RefIndex(p))
}

/// The value of global name `atom`, or none when no binding and no property on the global object's chain has it.
GlobalLookup(env: mut Env, atom: u32): vm.Error!?word.Value {
    // Lazily materialize `globalThis` if accessed directly without RunScript.
    if !word.IsObject(env.global_object) && IsGlobalThisAtom(&*env, atom) {
        _ = EnsureGlobalObject(env)
    }
    // ECMA-262 9.1.1.4.6 GetBindingValue: the declarative record (the script scope) first, then the object record.
    r := env.realm.GetGlobalBinding(atom)
    if r.status == exotic.GlobalReadStatus.Ok {
        if r.binding == exotic.GlobalBindingKind.GlobalProperty {
            if c := env.realm.GlobalObject().ReadGlobalCellAt(r.slot) {
                if (c.attrs & shape.AttrAccessor) != 0 {
                    var h := HeapOf(mut *env.s)
                    getter := prop.PairGetter(&h, c.val)
                    if word.IsUndefined(getter) {
                        return some(word.Undefined)
                    }
                    init_g := [getter]
                    tg := ReserveTopWith(env, &init_g) else {
                        return some(FailSentinel(&*env))
                    }
                    defer Release(env, tg)
                    recv := GlobalObjectOf(env)
                    return some(CallFunction(env, tg.Load(&*env.vs, 0), recv, &NoArgs))
                }
            }
        }
        return some(r.val)
    }
    if r.status == exotic.GlobalReadStatus.TdzReferenceError {
        // 9.1.1.1.6 step 2: an uninitialized binding throws a ReferenceError.
        return some(ThrowNamed(env, ErrorKind.ReferenceError, atom, " is not initialized"))
    }
    // A name the global object's own cells lack may be on its prototype chain (9.1.1.2.6 HasBinding is HasProperty).
    proto := try GlobalProto(env) else {
        return none
    }
    recv := GlobalObjectOf(env)
    return try Lookup(env, proto, NamedKey(env, atom), recv)
}

/// The generic global get (`GetGlobal`'s fallback): the value of global name `atom`, or a ReferenceError when there
/// is no such binding (ECMA-262 6.2.5.5 GetValue step 3.a: an unresolvable reference).
export GenericGetGlobal(env: mut Env, atom: u32): word.Value {
    v := GlobalLookup(env, atom) else err {
        return Fault(env, err)
    }
    return v else {
        ThrowNamed(env, ErrorKind.ReferenceError, atom, " is not defined")
    }
}

/// The generic `typeof` of a global name: its value, `undefined` (not an error) when it is unresolvable (ECMA-262
/// 13.5.3.1 step 2.a); an uninitialized binding still throws.
export GenericTypeOfGlobal(env: mut Env, atom: u32): word.Value {
    v := GlobalLookup(env, atom) else err {
        return Fault(env, err)
    }
    return v else {
        word.Undefined
    }
}

/// ECMA-262 13.5.1.2 `delete ident` on the global environment (`DeleteGlobal`).
export GenericDeleteGlobal(env: mut Env, atom: u32): word.Value {
    if !word.IsObject(env.global_object) && IsGlobalThisAtom(&*env, atom) {
        _ = EnsureGlobalObject(env)
    }
    // Script lexical bindings (`let`/`const`/`class`) are non-deletable (9.1.1.1.7 returns false).
    if env.realm.GlobalObject().ScriptScope().Lookup(atom).IsSome() {
        return word.False
    }
    // Own property on global object: delete if configurable; absent returns true (10.1.10.1).
    if g := env.realm.GlobalObject().GetGlobalPropertyCell(atom) {
        if (g.cell.attrs & shape.AttrConfigurable) == 0 {
            return word.False
        }
        ok := env.realm.DeleteGlobalProperty(atom, NoEpoch)
        if ok {
            InvalidateGlobalIcForAtom(env, env.realm.Id(), atom)
        }
        return word.BoxBool(ok)
    }
    return word.True
}

/// The generic global set (`SetGlobal`'s fallback, PutValue on a global reference): writes `v` into global name
/// `atom`'s cell, generalizing its VC7 state (Constant, ConstantType, Mutable) and breaking its validity cell as it
/// goes. A const, a non-writable property, an uninitialized binding and, in strict code, a missing name throw; a sloppy
/// write to a missing name creates the global property (ECMA-262 6.2.5.6 step 2.b). Returns `v` or a sentinel.
export GenericSetGlobal(env: mut Env, atom: u32, v: word.Value, strict: bool): word.Value {
    return SetGlobalIn(env, atom, v, strict) else err {
        Fault(env, err)
    }
}

/// VC7's constant-type state records an object value's shape: `v`'s shape id, 0 for a primitive.
CellShapeOf(env: &Env, v: word.Value): u32 {
    if !word.IsObject(v) {
        return 0
    }
    return env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(v), cage.ObjectHeaderBytes)
}

SetGlobalIn(env: mut Env, atom: u32, v: word.Value, strict: bool): vm.Error!word.Value {
    t := ReserveTopWith(env, &[v]) else {
        return FailSentinel(&*env)
    }
    defer Release(env, t)
    return try SetGlobalRooted(env, &t, atom, strict)
}

SetGlobalRooted(env: mut Env, t: &Temps, atom: u32, strict: bool): vm.Error!word.Value {
    if !word.IsObject(env.global_object) && IsGlobalThisAtom(&*env, atom) {
        _ = EnsureGlobalObject(env)
    }
    // 1. Check script lexical scope first (9.1.1.4.5).
    if env.realm.GlobalObject().ScriptScope().Lookup(atom).IsSome() {
        val := t.Load(&*env.vs, 0)
        young := halo.NamesNursery(&*env.s.bt, val)
        obj_shape := CellShapeOf(&*env, val)
        w := try env.realm.SetGlobalBinding(atom, val, obj_shape, false, NoEpoch)
        return match w.status {
            exotic.GlobalWriteStatus.Ok {
                if young {
                    RememberGlobalWrite(mut *env.trusted_rem, w)
                }
                t.Load(&*env.vs, 0)
            }
            exotic.GlobalWriteStatus.TdzReferenceError {
                ThrowNamed(env, ErrorKind.ReferenceError, atom, " is not initialized")
            }
            exotic.GlobalWriteStatus.ReadOnlyTypeError {
                ThrowNamed(env, ErrorKind.TypeError, atom, " is read-only")
            }
            exotic.GlobalWriteStatus.Missing {
                ThrowNamed(env, ErrorKind.ReferenceError, atom, " is not defined")
            }
        }
    }
    // 2. Check own property in global_dict (including accessor properties).
    if g := env.realm.GlobalObject().GetGlobalPropertyCell(atom) {
        if (g.cell.attrs & shape.AttrAccessor) != 0 {
            var h := HeapOf(mut *env.s)
            setter := prop.PairSetter(&h, g.cell.val)
            if word.IsUndefined(setter) {
                if strict {
                    return ThrowNamed(env, ErrorKind.TypeError, atom, " has only a getter")
                }
                return t.Load(&*env.vs, 0)
            }
            init_s := [setter]
            ts := ReserveTopWith(env, &init_s) else {
                return FailSentinel(&*env)
            }
            defer Release(env, ts)
            recv := GlobalObjectOf(env)
            args := [t.Load(&*env.vs, 0)]
            r := CallFunction(env, ts.Load(&*env.vs, 0), recv, &args)
            if word.IsSentinel(r) {
                return r
            }
            return t.Load(&*env.vs, 0)
        }
        val := t.Load(&*env.vs, 0)
        young := halo.NamesNursery(&*env.s.bt, val)
        obj_shape := CellShapeOf(&*env, val)
        w := try env.realm.SetGlobalBinding(atom, val, obj_shape, false, NoEpoch)
        if w.status == exotic.GlobalWriteStatus.Ok {
            if young {
                RememberGlobalWrite(mut *env.trusted_rem, w)
            }
            return t.Load(&*env.vs, 0)
        }
        if strict {
            return ThrowNamed(env, ErrorKind.TypeError, atom, " is read-only")
        }
        return t.Load(&*env.vs, 0)
    }
    // 3. Not an own global property: check prototype chain (9.1.1.4.2 HasBinding -> HasProperty -> [[Set]]).
    if proto := try GlobalProto(env) {
        key := NamedKey(env, atom)
        has_proto := try HasIn(env, proto, key)
        if word.IsSentinel(has_proto) {
            return has_proto
        }
        if has_proto == word.True {
            recv := GlobalObjectOf(env)
            ok := try SetIn(env, proto, key, t.Load(&*env.vs, 0), recv)
            if word.IsSentinel(ok) {
                return ok
            }
            if ok == word.False && strict {
                return ThrowNamed(env, ErrorKind.TypeError, atom, " is read-only")
            }
            return t.Load(&*env.vs, 0)
        }
    }
    // 4. Unresolvable global reference (6.2.5.6 step 2.b): strict throws ReferenceError, sloppy creates own property.
    if strict {
        return ThrowNamed(env, ErrorKind.ReferenceError, atom, " is not defined")
    }
    val := t.Load(&*env.vs, 0)
    young := halo.NamesNursery(&*env.s.bt, val)
    obj_shape := CellShapeOf(&*env, val)
    w := try env.realm.SetGlobalBinding(atom, val, obj_shape, true, NoEpoch)
    if w.status == exotic.GlobalWriteStatus.Ok && young {
        RememberGlobalWrite(mut *env.trusted_rem, w)
    }
    return t.Load(&*env.vs, 0)
}

/// Registers a successful write to a global cell naming a nursery cell (CT6.3a).
RememberGlobalWrite(remembered: mut halo.TrustedRemembered, w: exotic.GlobalWriteResult) {
    r := if w.binding == exotic.GlobalBindingKind.ScriptLexical { RangeScriptScope } else { RangeGlobalDict }
    remembered.Add(r, w.slot)
}
