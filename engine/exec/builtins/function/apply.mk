// Why: Function.prototype.apply on a dense Array need not re-enter [[Get]] or
// construct a second array for a large list already held by the caller.
// What: TryArrayApply and its checked, script-free dense element copy.
// How: Validate an ordinary array's full storage window after LengthOfArrayLike.
// Any missing entry discards the copy before script can observe it. The generic
// path then processes every getter, inherited index and proxy trap in order.

import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.elements
import runtime

// ECMA-262 7.3.19 CreateListFromArrayLike (sec-createlistfromarraylike)
TryArrayApply(env: mut runtime.Env, fp: u64, n: int): ?word.Value {
    if !HasArrayWindow(env, fp, n) {
        return none
    }
    if n <= MaxStackArgs {
        var buf: [MaxStackArgs]word.Value = [word.Undefined; MaxStackArgs]
        return CopyAndCall(env, fp, mut buf[..n])
    }
    var sc := env.scratch.Sub() else { return some(runtime.InternalIn(env)) }
    defer sc.Free()
    buf := sc.Slice[word.Value](n) else {
        return some(runtime.InternalIn(env))
    }
    return CopyAndCall(env, fp, mut buf[..])
}

// The receiver stays in argument 1 of this native. Reject dictionary elements
// (indexed accessors) and every exotic receiver before interpreting its store.
HasArrayWindow(env: mut runtime.Env, fp: u64, n: int): bool {
    var h := runtime.HeapOf(mut *env.s)
    a := word.RefIndex(env.vs.ReadFrameCell(fp, stack.CellArgsBase +% 1))
    if env.ss.GetShape(h.ShapeId(a)).instance_type != cell.InstanceArray ||
        !elements.IsLatticeKind(h.Kind(a)) || u64(elements.ArrayLength(&h, a)) != Cast[u64](n) {
        return false
    }
    sv := elements.ReadStore(&h, a)
    return sv.idx != 0 && u64(sv.len) >= Cast[u64](n) && sv.start <= sv.cap && sv.len <= sv.cap -% sv.start
}

CopyAndCall(env: mut runtime.Env, fp: u64, buf: mut []word.Value): ?word.Value {
    // Mk scratch allocation never enters script. Read the current store and do
    // no allocating work between the first loaded word and CallWith.
    var h := runtime.HeapOf(mut *env.s)
    a := word.RefIndex(env.vs.ReadFrameCell(fp, stack.CellArgsBase +% 1))
    sv := elements.ReadStore(&h, a)
    reader := env.s.bt.ReadCell(env.s.c, sv.idx, sv.size) else { return none }
    for i in 0..buf.Len() {
        v := elements.ReadStoreSlot(&reader, &sv, sv.start +% Trunc[u32](Cast[u64](i))) else {
            return none
        }
        buf[i] = v
    }
    return some(CallWith(env, fp, buf[..]))
}
