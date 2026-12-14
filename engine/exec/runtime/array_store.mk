// Why: Dense indexed appends can reuse spare capacity if the write cannot invoke user code.
// What: ProtosElementFree and TryAppendElement guard array builtins and keyed stores.
// How: Read the live prototype chain and both lengths, then publish one barriered slot without allocating.

import ic
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import oct_object.shape

IsEmptyProtoCell(env: &Env, proto: word.Value, expected_sid: u32): bool {
    if !word.IsObject(proto) {
        return false
    }
    hdr := env.s.bt.ReadCell(env.s.c, word.RefIndex(proto), cage.ObjectHeaderBytes) else {
        return false
    }
    return hdr.U32(cage.OffShapeId) == expected_sid &&
        hdr.U32(cage.OffElements) == 0 &&
        elements.IsLatticeKind(hdr.U8(cage.OffAux8) & cage.KindMask)
}

FastArrayProtosEmpty(env: &Env): bool {
    if !BuiltinShapesValid(env) {
        return false
    }
    proof := env.jobs.builtin_shapes.array_proto
    if proof.array_proto_sid == 0 {
        return false
    }
    return IsEmptyProtoCell(env, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayProto), proof.array_proto_sid) &&
        IsEmptyProtoCell(env, env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto), proof.object_proto_sid)
}

/// Walk the live prototype chain. Indexed setters and proxies must remain
/// observable even if they were added after this store site warmed up.
export ProtosElementFree(env: &Env, obj: u32): bool {
    hdr := env.s.bt.ReadCell(env.s.c, obj, cage.ObjectHeaderBytes) else {
        return false
    }
    rec := env.ss.GetShape(hdr.U32(cage.OffShapeId))
    if rec.instance_type == cell.InstanceArray &&
        rec.prototype == realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto) &&
        rec.realm_subspace == env.realm.Subspace() &&
        FastArrayProtosEmpty(env) {
        return true
    }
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
    if !EnsureArrayProtoProofIn(env.s.c, &*env.s.bt, env.ss, &*env.realm, env.cycle.PublicShapeEpoch(), mut env.jobs.builtin_shapes) {
        return false
    }
    oh := env.s.bt.ReadCell(env.s.c, obj, elements.ArrayLengthEnd) else { return false }
    if oh.U32(cage.OffShapeId) != sid {
        return false
    }
    return AppendDense(env, obj, &oh, some(idx), val).IsSome()
}

/// ECMA-262 Array.prototype.push with one value. A miss leaves the receiver
/// unchanged so the builtin can perform a growing, widening or exotic write.
/// Appends `val` to a fast plain dense array when its backing store already has room and needs no widening.
/// Returns the new array length, or `none` (leaving the heap unchanged) when growth, widening, or slow checks are needed.
export TryPushElement(env: mut Env, receiver: word.Value, val: word.Value): ?u32 {
    if !word.IsObject(receiver) || word.IsSentinel(val) || word.IsInternalSpecial(val) {
        return none
    }
    if !EnsureArrayProtoProofIn(env.s.c, &*env.s.bt, env.ss, &*env.realm, env.cycle.PublicShapeEpoch(), mut env.jobs.builtin_shapes) {
        return none
    }
    obj := word.RefIndex(receiver)
    oh := env.s.bt.ReadCell(env.s.c, obj, elements.ArrayLengthEnd) else { return none }
    return AppendDense(env, obj, &oh, none, val)
}

/// Checks without allocating or modifying the heap whether `receiver` is a fast plain array under 2^32 - 1 elements.
CanPushElementGrow(env: &Env, receiver: word.Value, val: word.Value): bool {
    if !word.IsObject(receiver) || word.IsSentinel(val) || word.IsInternalSpecial(val) {
        return false
    }
    obj := word.RefIndex(receiver)
    oh := env.s.bt.ReadCell(env.s.c, obj, elements.ArrayLengthEnd) else { return false }
    rec := env.ss.GetShape(oh.U32(cage.OffShapeId))
    kind := oh.U8(cage.OffAux8) & cage.KindMask
    if rec.instance_type != cell.InstanceArray || !elements.IsLatticeKind(kind) || !shape.LengthWritable(rec.flags) ||
        (rec.flags & (shape.ShapeFlagExtensible | shape.ShapeFlagIsPrototype | shape.ShapeFlagHasWatched)) != shape.ShapeFlagExtensible {
        return false
    }
    fast_protos := rec.prototype == realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto) &&
        rec.realm_subspace == env.realm.Subspace() &&
        FastArrayProtosEmpty(env)
    if !fast_protos && !ProtosFromShape(env, &rec) {
        return false
    }
    return u64(elements.DecodeArrayLength(oh.Value(elements.OffArrayLength))) < MaxArrayPushIndex
}

/// Pushes `val` onto a fast plain array when the non-allocating fast path missed because the array is empty (`[]`),
/// full (`idx >= cap`), or needs kind widening (`Int32 -> Ref32/Double/Any`). Returns the boxed new length (or a
/// sentinel on OOM/internal error), or `none` with zero side effects when the receiver or prototypes require the full
/// generic `Array.prototype.push` path.
export TryPushElementGrow(env: mut Env, receiver: word.Value, val: word.Value): ?word.Value {
    if !EnsureArrayProtoProofIn(env.s.c, &*env.s.bt, env.ss, &*env.realm, env.cycle.PublicShapeEpoch(), mut env.jobs.builtin_shapes) {
        return none
    }
    if !CanPushElementGrow(&*env, receiver, val) {
        return none
    }
    t := ReserveTopWith(env, &[receiver, val]) else {
        return some(word.Exc)
    }
    defer Release(env, t)
    var h := HeapOf(mut *env.s)
    cur_obj := word.RefIndex(t.Load(&*env.vs, 0))
    cur_len := elements.ArrayLength(&h, cur_obj)
    _ = elements.SetElement(mut h, cur_obj, cur_len, t.Load(&*env.vs, 1)) else {
        return some(InternalIn(env))
    }
    next_len := cur_len +% 1
    if !elements.SetArrayLengthField(mut h, word.RefIndex(t.Load(&*env.vs, 0)), next_len) {
        return some(InternalIn(env))
    }
    ObservePush(env, word.RefIndex(t.Load(&*env.vs, 0)))
    return some(if u64(next_len) <= PushInt32Max {
        word.BoxInt32(Cast[i32](next_len))
    } else {
        word.Box(Cast[f64](next_len))
    })
}

const MaxArrayPushIndex: u64 = 0xFFFF_FFFF
const PushInt32Max: u64 = 0x7FFF_FFFF

AppendDense(env: mut Env, obj: u32, oh: &trusted.CellReader, expected: ?u32, val: word.Value): ?u32 {
    rec := env.ss.GetShape(oh.U32(cage.OffShapeId))
    if rec.instance_type != cell.InstanceArray || !shape.LengthWritable(rec.flags) ||
        (rec.flags & (shape.ShapeFlagExtensible | shape.ShapeFlagIsPrototype | shape.ShapeFlagHasWatched)) != shape.ShapeFlagExtensible {
        return none
    }
    fast_protos := rec.prototype == realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto) &&
        rec.realm_subspace == env.realm.Subspace() &&
        FastArrayProtosEmpty(&*env)
    if !fast_protos && !ProtosFromShape(&*env, &rec) {
        return none
    }
    return AppendToStore(env.s.c, mut *env.s.bt, mut *env.s.agent_cx, mut *env.s.bctx, obj, oh, expected, val)
}

// No script or allocation occurs while a raw slot value and the checked view are live.
AppendToStore(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    agent: mut cx.Cx,
    bctx: mut barrier.BarrierContext,
    obj: u32,
    oh: &trusted.CellReader,
    expected: ?u32,
    val: word.Value,
): ?u32 {
    idx := elements.DecodeArrayLength(oh.Value(elements.OffArrayLength))
    if key := expected {
        if key != idx { return none }
    }
    kind := oh.U8(cage.OffAux8) & cage.KindMask
    store_idx := oh.U32(cage.OffElements)
    if store_idx == 0 || !elements.IsLatticeKind(kind) {
        return none
    }
    sh := bt.ReadCell(c, store_idx, elements.StoreHeaderBytes) else { return none }
    sv := elements.LatticeView(&sh, store_idx, kind)
    if sv.len != idx || sv.start >= sv.cap || idx >= sv.cap -% sv.start {
        return none
    }
    current := elements.CellOf(sv.kind)
    if elements.JoinCell(current, elements.CellFor(val)) != current { return none }
    slot := sv.start +% idx
    width: u64 = if current == elements.CellAny || current == elements.CellDouble { 8 } else { 4 }
    off := elements.StoreHeaderBytes +% width *% u64(slot)
    var wrote := false
    if current == elements.CellAny {
        wrote = barrier.WriteBarrierValue(c, bt, bctx, agent, sv.idx, sv.size, off, val)
    } else if current == elements.CellDouble {
        d_bits := if word.IsInt32(val) {
            word.Box(f64(word.UnboxInt32(val)))
        } else {
            d := word.UnboxDouble(val)
            if d != d { word.CanonicalNaN } else { val }
        }
        wrote = bt.CellStoreValue(c, sv.idx, sv.size, off, d_bits)
    } else if current == elements.CellRef32 {
        wrote = barrier.WriteBarrierRef32(c, bt, bctx, agent, sv.idx, sv.size, off, word.RefIndex(val))
    } else {
        wrote = bt.CellStoreRef32(c, sv.idx, sv.size, off, Trunc[u32](val))
        if wrote && sv.kind == elements.KindHoleyInt32 {
            bm_off := elements.StoreHeaderBytes +% 4 *% u64(sv.cap) +% 4 *% u64(slot >> 5)
            old_bm := bt.CellLoadRef32(c, sv.idx, sv.size, bm_off)
            wrote = bt.CellStoreRef32(c, sv.idx, sv.size, bm_off, old_bm | (u32(1) << (slot & 31)))
        }
    }
    if !wrote { return none }
    length := idx +% 1
    len_w := if u64(length) <= PushInt32Max { word.BoxInt32(Cast[i32](length)) } else { word.Box(f64(length)) }
    if !bt.CellStoreRef32(c, sv.idx, sv.size, elements.OffStoreLength, length) ||
        !bt.CellStoreValue(c, obj, elements.ArrayLengthEnd, elements.OffArrayLength, len_w) {
        return none
    }
    return some(length)
}

// A successful append tells the optimizing compiler to expect a write at
// length. Record only immutable shapes, never addresses. The compiler must
// guard both live prototype shapes and both element stores on every hit.
ObservePackedAppend(env: mut Env, slot: int, sid: u32, kind: u8) {
    if (kind != elements.KindPackedInt32 && kind != elements.KindPackedRef32 && kind != elements.KindPackedAny) ||
        env.realm.SecondaryRealmCount() != 0 { return }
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
