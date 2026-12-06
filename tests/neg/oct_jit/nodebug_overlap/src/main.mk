import oct_heap.trusted
import oct_jit.rt

/// A pending J32 stage keeps exclusive custody of its table through Close.
export Overlap(a: &Arena, table: mut trusted.CodeTable, index: u32, image: trusted.ImageRef) {
    first := rt.StageNoDebug(a, mut *table, index, image, 7) else { return }
    second := rt.StageNoDebug(a, mut *table, index, image, 7) else {
        _ = first.Close(0)
        return
    }
    _ = second.Close(0)
    _ = first.Close(0)
}
