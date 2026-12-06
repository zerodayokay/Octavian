// Why: publishing a compiled CodeRecord into the runtime requires encoding its trusted image and
// allocating its unverified code-table slot atomically.
//
// What: MakeFunction.
//
// How: serializes rec via WriteImage into the temporary arena and allocates the Ray function entry and
// matching state record in trusted storage; failures leave nothing allocated.

import oct_heap.trusted

/// Makes `rec`'s function: encodes its image into `a`, then allocates in `code_table`
/// its Ray-kind function entry with A and R and, at the same index, its function state record naming a copy of the
/// image in `store`, the cluster's trusted space. The record starts unverified; lumen/verify's VerifyAndPublish
/// sets its verified bit. Returns the function index, which frame cell 1 and every closure of the function hold. The
/// generator creates every code record's function here; on failure nothing stays allocated in `store`.
export MakeFunction(
    code_table: mut trusted.CodeTable,
    store: &trusted.ClusterTrustedAlloc,
    a: &Arena,
    rec: &CodeRecord,
): LumenError!u32 {
    image := try WriteImage(a, rec)
    return try code_table.AllocLumenFunction(store, image, rec.param_count, rec.reg_count)
}
