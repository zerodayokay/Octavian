// Why: Dense indexed appends can reuse spare capacity if the write cannot invoke user code.
// What: ProtosElementFree and TryAppendElement guard array builtins and keyed stores.
// How: Read the live prototype chain and both lengths, then publish one barriered slot without allocating.

import ic
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import oct_object.shape

/// Walk the live prototype chain. Indexed setters and proxies must remain
/// observable even if they were added after this store site warmed up.
export ProtosElementFree(env: &Env, obj: u32): bool {
    hdr := env.s.bt.ReadCell(env.s.c, obj, cage.ObjectHeaderBytes) else {
        return false
    }
    rec := env.ss.GetShape(hdr.U32(cage.OffShapeId))
    return ProtosFromShape(env, &rec)
}

ProtosFromShape(env: &Env, first: &trusted.ShapeRecord): bool {
    var rec := *first
    for {
        if rec.instance_type == cell.InstanceProxy {
            // A Proxy receiver's [[GetPrototypeOf]] is a trap: the generic path runs it.
            return false
        }
        p := ResolveProtoParts(&*env.realm, &*env.jobs, &rec) else {
            // A prototype no realm resolves takes the generic path, which reports it.
            return false
        }
        if !word.IsObject(p) {
            return !word.IsSentinel(p)
        }
        cur := word.RefIndex(p)
        ph := env.s.bt.ReadCell(env.s.c, cur, cage.ObjectHeaderBytes) else {
            return false
        }
        rec = env.ss.GetShape(ph.U32(cage.OffShapeId))
        kind := ph.U8(cage.OffAux8) & cage.KindMask
        if rec.instance_type == cell.InstanceProxy || !elements.IsLatticeKind(kind) ||
            (rec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagIntegerIndexed)) != 0 {
            return false
        }
        store := ph.U32(cage.OffElements)
        if store != 0 {
            header := env.s.bt.ReadCell(env.s.c, store, elements.StoreHeaderBytes) else {
                return false
            }
            if header.U32(elements.OffStoreLength) != 0 {
                return false
            }
        }
    }
}

// ECMA-262 10.4.2.1 Array [[DefineOwnProperty]] and 10.1.9.2 OrdinarySetWithOwnDescriptor.
// The IC matched a writable, plain array shape and a value that fits the dense element kind.
// Length may be read-only, the receiver may have been sealed, or the prototypes may have
// gained an indexed setter since the site warmed. Adding a slot must recheck all three.
TryAppendElement(env: mut Env, obj: u32, sid: u32, idx: u32, val: word.Value): bool {
    return AppendDense(env, obj, sid, some(idx), val).IsSome()
}

/// ECMA-262 Array.prototype.push with one value. A miss leaves the receiver
/// unchanged so the builtin can perform a growing, widening or exotic write.
export TryPushElement(env: mut Env, receiver: word.Value, val: word.Value): ?u32 {
    if !word.IsObject(receiver) || word.IsSentinel(val) || word.IsInternalSpecial(val) {
        return none
    }
    obj := word.RefIndex(receiver)
    hdr := env.s.bt.ReadCell(env.s.c, obj, cage.ObjectHeaderBytes) else { return none }
    return AppendDense(env, obj, hdr.U32(cage.OffShapeId), none, val)
}

AppendDense(env: mut Env, obj: u32, sid: u32, expected: ?u32, val: word.Value): ?u32 {
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceArray || !shape.LengthWritable(rec.flags) ||
        (rec.flags & (shape.ShapeFlagExtensible | shape.ShapeFlagIsPrototype | shape.ShapeFlagHasWatched)) != shape.ShapeFlagExtensible {
        return none
    }
    if !ProtosFromShape(&*env, &rec) { return none }
    return AppendToStore(mut HeapOf(mut *env.s), obj, expected, val)
}

// No script or allocation occurs while a raw slot value and the checked view are live.
AppendToStore(h: mut elements.ObjectHeap, obj: u32, expected: ?u32, val: word.Value): ?u32 {
    idx := elements.ArrayLength(&*h, obj)
    if key := expected {
        if key != idx { return none }
    }
    var sv := elements.ReadStore(&*h, obj)
    if !elements.IsLatticeKind(sv.kind) || sv.len != idx || sv.start >= sv.cap || idx >= sv.cap -% sv.start {
        return none
    }
    current := elements.CellOf(sv.kind)
    if elements.JoinCell(current, elements.CellFor(val)) != current { return none }
    // WriteSlot updates the presence bitmap of a holey Int32 store and applies
    // normal overwrite barriers to all reference-bearing slots, including after shift.
    if !elements.WriteSlot(h, &sv, sv.start +% idx, val, false) { return none }
    length := idx +% 1
    if !elements.SetStoreLength(&*h, mut sv, length) || !elements.SetArrayLengthField(h, obj, length) {
        return none
    }
    return some(length)
}

// A successful append tells the optimizing compiler to expect a write at
// length. Record only immutable shapes, never addresses. The compiler must
// guard both live prototype shapes and both element stores on every hit.
ObservePackedAppend(env: mut Env, slot: int, sid: u32, kind: u8) {
    if kind != elements.KindPackedInt32 || env.realm.SecondaryRealmCount() != 0 { return }
    site := &env.jobs.ray_ic.keyed.Items()[slot]
    if site.count != 1 || site.append_array_proto != 0 || site.entries[0].shape_id != sid { return }
    hint := PackedHint(&*env, sid, kind) else { return }
    env.jobs.ray_ic.keyed.ItemsMut()[slot].append_array_proto = hint.array_proto
    env.jobs.ray_ic.keyed.ItemsMut()[slot].append_object_proto = hint.object_proto
}

/// Sample the receiver after the ordinary builtin has finished. A shape
/// mismatch in optimized code returns to generic execution before writing.
export ObservePush(env: mut Env, obj: u32) {
    hdr := env.s.bt.ReadCell(env.s.c, obj, cage.ObjectHeaderBytes) else { return }
    sid := hdr.U32(cage.OffShapeId)
    kind := hdr.U8(cage.OffAux8) & cage.KindMask
    if h := env.jobs.ray_ic.push {
        if h.realm_id == env.realm.Id() && h.sid == sid && h.kind == kind { return }
    }
    if kind != elements.KindPackedInt32 && kind != elements.KindPackedRef32 && kind != elements.KindPackedAny { return }
    if env.realm.SecondaryRealmCount() != 0 { return }
    env.jobs.ray_ic.push = PackedHint(&*env, sid, kind)
}

PackedHint(env: &Env, sid: u32, kind: u8): ?ic.PackedPush {
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceArray || !shape.LengthWritable(rec.flags) ||
        (rec.flags & (shape.ShapeFlagExtensible | shape.ShapeFlagIsPrototype | shape.ShapeFlagHasWatched)) != shape.ShapeFlagExtensible ||
        rec.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto) ||
        rec.realm_subspace != env.realm.Subspace() { return none }
    a := EmptyIndexPrototype(env, realm.IntrinsicId.ArrayProto, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else { return none }
    o := EmptyIndexPrototype(env, realm.IntrinsicId.ObjectProto, realm.ProtoNull) else { return none }
    return some(ic.PackedPush(realm_id: env.realm.Id(), sid: sid, array_proto: a, object_proto: o, kind: kind))
}

EmptyIndexPrototype(env: &Env, id: realm.IntrinsicId, expected: u64): ?u32 {
    p := env.realm.GetIntrinsic(id)
    if !word.IsObject(p) { return none }
    hdr := env.s.bt.ReadCell(env.s.c, word.RefIndex(p), cage.ObjectHeaderBytes) else { return none }
    sid := hdr.U32(cage.OffShapeId)
    rec := env.ss.GetShape(sid)
    if rec.prototype != expected || !IsPlainRayIcShape(&rec) ||
        rec.instance_type == cell.InstanceProxy || hdr.U32(cage.OffElements) != 0 ||
        !elements.IsLatticeKind(hdr.U8(cage.OffAux8) & cage.KindMask) { return none }
    return some(sid)
}
