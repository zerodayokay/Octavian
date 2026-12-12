// Why: Binary loops repeatedly read length and offset through a native getter.
// What: Cache a guarded path to four standard TypedArray accessors.
// How: Verify the original getter function as well as the prototype path.
// Always witness the current buffer so resize and detachment stay visible.

import ic
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.shape
import oct_object.string
import oct_object.value

/// Cluster function indices of standard TypedArray accessors.
export struct ViewGetters {
    /// get length
    export length: u32
    /// get byteLength
    export byte_length: u32
    /// get byteOffset
    export byte_offset: u32
    /// get buffer
    export buffer: u32
}

ViewGetterId(jobs: &JobQueue, names: &Names, atom: u32): ?u32 {
    getters := jobs.view_getters else { return none }
    if atom == names.length { return some(getters.length) }
    if atom == names.byte_length { return some(getters.byte_length) }
    if atom == names.byte_offset { return some(getters.byte_offset) }
    if atom == names.buffer { return some(getters.buffer) }
    return none
}

MatchesIntrinsicGetter(
    cells: string.Cells, ss: &shape.ShapeSpace, holder: u32, rec: &trusted.ShapeRecord,
    slot: u32, expected: u32,
): bool {
    getter := PrototypeAccessor(cells, holder, rec, slot, false) else { return false }
    return MatchesGetterHeader(ss, &getter, expected)
}

MatchesGetterHeader(ss: &shape.ShapeSpace, getter: &trusted.CellReader, expected: u32): bool {
    fn_rec := ss.Table().Ref(getter.U32(cage.OffShapeId)).Header()
    if !fn_rec.IsValid() || !cell.IsFunctionType(fn_rec.instance_type) {
        return false
    }
    fn_cell := getter.Resize(closure.OffCaptureCount) else { return false }
    return fn_cell.U32(closure.OffFunctionIndex) == expected
}

FastViewGetter(env: &Env, obj: u32, atom: u32, e: &ic.PropIcEntry): ?word.Value {
    if e.proto_version != env.realm.ProtoVersion() {
        return none
    }
    want := ViewGetterId(&*env.jobs, &env.names, atom) else { return none }
    hops := int(e.holder_hops)
    holder := WalkGuardedProtos(env, e.shape_id, hops, &e.proto_shapes) else { return none }
    rec := env.ss.GetShape(e.proto_shapes[hops - 1])
    if !MatchesIntrinsicGetter(env.s.Cells(), env.ss, holder.idx, &rec, e.overflow_idx, want) {
        return none
    }
    if atom == env.names.buffer {
        return some(env.s.bt.CellLoadValue(env.s.c, obj, TypedArrayCellBytes, OffTaBuffer))
    }
    instance := env.ss.Table().Ref(e.shape_id).Header().instance_type
    w := MakeTypedArrayWitness(env, obj, instance)
    if atom == env.names.byte_offset {
        return some(if TaWitnessOutOfBounds(&w) { word.BoxInt32(0) } else { value.FromNumber(Cast[f64](w.byte_offset)) })
    }
    length := TaWitnessLength(&w)
    n := if atom == env.names.length { length } else { length << ElemShift(instance) }
    return some(value.FromNumber(Cast[f64](n)))
}
