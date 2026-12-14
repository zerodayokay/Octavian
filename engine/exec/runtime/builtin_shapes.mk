// Why: Empty arrays, iterator results, promises and reaction records have fixed layouts.
// What: Cache their public shape ids for the active realm.
// How: Drop the ids on realm switches or public collection phase changes.
// The sweeping phase cannot reuse an id from a previous lookup.

import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_platform.vm

struct ArrayProtoProof {
    array_proto_sid: u32
    object_proto_sid: u32
}

const NoArrayProtoProof: ArrayProtoProof = ArrayProtoProof(array_proto_sid: 0, object_proto_sid: 0)

struct BuiltinShapes {
    realm_id: u32
    subspace: u16
    epoch: u32
    array: u32
    iter_result: u32
    promise: u32
    promise_locations: PromiseLocations
    handlers: [2]HandlerProof
    no_then: NoThenShapes
    reaction: u32
    array_proto: ArrayProtoProof
}

const EmptyBuiltinShapes: BuiltinShapes = BuiltinShapes(
    handlers: [NoHandlerProof; 2],
    realm_id: realm.InvalidRealmId, subspace: 0, epoch: halo.PublicShapeEpochUncacheable,
    array: 0, iter_result: 0, promise: 0, promise_locations: NoPromiseLocations, no_then: NoThenProof, reaction: 0,
    array_proto: NoArrayProtoProof,
)

BuiltinShapes.Prepare(mut self, id: u32, subspace: u16, epoch: u32): bool {
    if epoch == halo.PublicShapeEpochUncacheable {
        *self = EmptyBuiltinShapes
        return false
    }
    if self.epoch != epoch || self.realm_id != id || self.subspace != subspace {
        *self = EmptyBuiltinShapes
        self.epoch = epoch
        self.realm_id = id
        self.subspace = subspace
    }
    return true
}

/// Returns or caches the current realm's empty plain-Array root shape.
export EmptyArrayShape(env: mut Env): vm.Error!u32 {
    cache := env.jobs.builtin_shapes.Prepare(env.realm.Id(), env.realm.Subspace(), env.cycle.PublicShapeEpoch())
    if cache && env.jobs.builtin_shapes.array != 0 { return env.jobs.builtin_shapes.array }
    sid := try env.ss.GetOrCreateRootShape(none, ArrayRootKey(&*env))
    if cache { env.jobs.builtin_shapes.array = sid }
    return sid
}

BuiltinShapesValid(env: &Env): bool {
    shapes := &env.jobs.builtin_shapes
    return shapes.epoch != halo.PublicShapeEpochUncacheable && shapes.epoch == env.cycle.PublicShapeEpoch() &&
        shapes.realm_id == env.realm.Id() && shapes.subspace == env.realm.Subspace()
}

EnsureArrayProtoProof(env: mut Env): bool {
    return EnsureArrayProtoProofIn(env.s.c, &*env.s.bt, env.ss, &*env.realm, env.cycle.PublicShapeEpoch(), mut env.jobs.builtin_shapes)
}

EnsureArrayProtoProofIn(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    ss: &shape.ShapeSpace,
    rlm: &realm.Realm,
    epoch: u32,
    bs: mut BuiltinShapes,
): bool {
    if !bs.Prepare(rlm.Id(), rlm.Subspace(), epoch) {
        return false
    }
    if bs.array_proto.array_proto_sid != 0 {
        return true
    }
    ap := rlm.GetIntrinsic(realm.IntrinsicId.ArrayProto)
    op := rlm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    if !word.IsObject(ap) || !word.IsObject(op) {
        return false
    }
    ap_hdr := bt.ReadCell(c, word.RefIndex(ap), cage.ObjectHeaderBytes) else { return false }
    op_hdr := bt.ReadCell(c, word.RefIndex(op), cage.ObjectHeaderBytes) else { return false }
    ap_sid := ap_hdr.U32(cage.OffShapeId)
    op_sid := op_hdr.U32(cage.OffShapeId)
    if ap_sid == 0 || op_sid == 0 {
        return false
    }
    ap_rec := ss.GetShape(ap_sid)
    op_rec := ss.GetShape(op_sid)
    if ap_rec.instance_type == cell.InstanceProxy ||
        (ap_rec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagIntegerIndexed)) != 0 ||
        ap_rec.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto) ||
        ap_rec.realm_subspace != rlm.Subspace() ||
        !elements.IsLatticeKind(ap_hdr.U8(cage.OffAux8) & cage.KindMask) {
        return false
    }
    if op_rec.instance_type == cell.InstanceProxy ||
        (op_rec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagIntegerIndexed)) != 0 ||
        op_rec.prototype != realm.ProtoNull ||
        !elements.IsLatticeKind(op_hdr.U8(cage.OffAux8) & cage.KindMask) {
        return false
    }
    bs.array_proto = ArrayProtoProof(array_proto_sid: ap_sid, object_proto_sid: op_sid)
    return true
}

IterResultShape(env: mut Env): vm.Error!u32 {
    cache := env.jobs.builtin_shapes.Prepare(env.realm.Id(), env.realm.Subspace(), env.cycle.PublicShapeEpoch())
    if cache && env.jobs.builtin_shapes.iter_result != 0 { return env.jobs.builtin_shapes.iter_result }
    proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
    key := shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 2, 0, env.realm.Subspace(), 0)
    root := try env.ss.GetOrCreateRootShape(none, key)
    value := try env.ss.AddDataProperty(root, env.names.iter_value, shape.AttrDefaultData)
    sid := try env.ss.AddDataProperty(value, env.names.iter_done, shape.AttrDefaultData)
    if cache { env.jobs.builtin_shapes.iter_result = sid }
    return sid
}
