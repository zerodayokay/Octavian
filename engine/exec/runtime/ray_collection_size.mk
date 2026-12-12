// Size is an accessor, so an unchanged shape does not prove the getter
// is unchanged. Check the function on every hit before reading the count.

import ic
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell

/// The collection's first internal word starts with a traced table index.
export const OffCollectionTable: u64 = cage.ObjectHeaderBytes
/// The ordered table's first overflow slot holds its live count.
export const CollectionLiveSlot: u32 = 0

/// Native getter identities installed in this cluster.
export struct SizeGetters {
    /// Map.prototype.size
    export map_get: u32
    /// Set.prototype.size
    export set_get: u32
}

SizeGetterId(jobs: &JobQueue, instance: u16): ?u32 {
    getters := jobs.size_getters else { return none }
    if instance == cell.InstanceMap { return some(getters.map_get) }
    if instance == cell.InstanceSet { return some(getters.set_get) }
    return none
}

FastCollectionSize(env: &Env, receiver: &trusted.CellReader, e: &ic.PropIcEntry): ?word.Value {
    if e.proto_version != env.realm.ProtoVersion() || e.holder_hops != 1 { return none }
    instance := env.ss.GetShape(e.shape_id).instance_type
    want := SizeGetterId(&*env.jobs, instance) else { return none }
    holder := WalkGuardedProtos(env, e.shape_id, 1, &e.proto_shapes) else { return none }
    rec := env.ss.GetShape(e.proto_shapes[0])
    if !MatchesIntrinsicGetter(env.s.Cells(), env.ss, holder.idx, &rec, e.overflow_idx, want) {
        return none
    }

    // Fresh maps and sets have no backing store until the first insertion.
    obj := receiver.Resize(cell.ObjectCellSize(u32(cell.CollectionWords), 0)) else { return none }
    table := obj.U32(OffCollectionTable)
    if table == 0 { return some(word.BoxInt32(0)) }
    data := env.s.bt.ReadCell(env.s.c, table, cell.OverflowCellSize(CollectionLiveSlot + 1)) else { return none }
    if data.U32(cage.OffShapeId) != cell.InternalShapeOverflowStore { return none }
    return some(word.BoxInt32(Trunc[i32](data.U32(cell.OverflowSlotOffset(CollectionLiveSlot)))))
}
