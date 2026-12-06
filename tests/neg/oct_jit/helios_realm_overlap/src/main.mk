import oct_heap.trusted
import oct_jit.rt
import oct_object.realm

/// Distinct tables cannot acquire overlapping stage loans to the same real Realm.
export Overlap(a: &Arena, first_code: mut trusted.CodeTable, other_code: mut trusted.CodeTable,
    target: mut realm.Realm, index: u32, image: trusted.ImageRef) {
    first := rt.StageHeliosRealmDep(a, mut *first_code, mut *target, index, image) else { return }
    other := rt.StageHeliosRealmDep(a, mut *other_code, mut *target, index, image) else {
        _ = first.Close(0)
        return
    }
    _ = other.Close(0)
    _ = first.Close(0)
}
