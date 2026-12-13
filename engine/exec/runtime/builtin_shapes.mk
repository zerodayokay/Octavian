// Why: Empty arrays, iterator results, promises and reaction records have fixed layouts.
// What: Cache their public shape ids for the active realm.
// How: Drop the ids on realm switches or public collection phase changes.
// The sweeping phase cannot reuse an id from a previous lookup.

import oct_heap.halo
import oct_object.cell
import oct_object.realm
import oct_object.shape
import oct_platform.vm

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
}

const EmptyBuiltinShapes: BuiltinShapes = BuiltinShapes(
    handlers: [NoHandlerProof; 2],
    realm_id: realm.InvalidRealmId, subspace: 0, epoch: halo.PublicShapeEpochUncacheable,
    array: 0, iter_result: 0, promise: 0, promise_locations: NoPromiseLocations, no_then: NoThenProof, reaction: 0,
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

EmptyArrayShape(env: mut Env): vm.Error!u32 {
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
