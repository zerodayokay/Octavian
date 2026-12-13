// Why: Plain dense arrays expose their own indexed values without observable iteration.
// What: Guard Array.from and numeric view input, and fill writable array windows.
// How: Re-read live stores after allocation. Keep holes, inherited setters and custom
// iterators on the ordinary path, and publish changed slots through the GC barriers.

import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.prop
import oct_object.realm
import runtime

// The object at %ArrayIteratorPrototype% is ordinary. Looking up its own
// descriptor cannot invoke an accessor. Reading next through [[Get]] could
// expose the iterator itself, even if the getter returns the native method.
/// Checks the identity of the method and the original Array iterator next data property.
export DefaultArrayIterator(env: mut runtime.Env, t: &runtime.Temps, method_slot: u64): bool {
    method := t.Load(&*env.vs, method_slot)
    if !word.IsObject(method) || method != env.realm.GetIntrinsic(realm.IntrinsicId.ArrayProtoValues) {
        return false
    }
    proto := env.realm.GetIntrinsic(realm.IntrinsicId.ArrayIteratorProto)
    if !word.IsObject(proto) {
        return false
    }
    key := prop.AtomPropertyKey(env.s.Cells(), env.names.iter_next)
    d := (runtime.GetOwnProperty(env, word.RefIndex(proto), key) else { none }) else {
        return false
    }
    return runtime.IsDataDescriptor(&d) && word.IsObject(d.value) &&
        d.value == env.realm.GetIntrinsic(realm.IntrinsicId.ArrayIteratorNext)
}

/// Finds a complete, script-free array window. In numeric mode every item
/// must also be a Number so ToNumber cannot change a later item. The
/// returned view expires at the next allocation or call to script.
export DenseInput(env: mut runtime.Env, t: &runtime.Temps, src_slot: u64, numbers_only: bool): ?elements.StoreView {
    var h := runtime.HeapOf(mut *env.s)
    src := t.Load(&*env.vs, src_slot)
    if !word.IsObject(src) {
        return none
    }
    obj := word.RefIndex(src)
    if env.ss.GetShape(h.ShapeId(obj)).instance_type != cell.InstanceArray || !elements.IsLatticeKind(h.Kind(obj)) {
        return none
    }
    len := elements.ArrayLength(&h, obj)
    sv := elements.ReadStore(&h, obj)
    if sv.idx == 0 || sv.len != len || sv.start > sv.cap || sv.len > sv.cap -% sv.start {
        return none
    }
    if elements.IsHoley(sv.kind) || (numbers_only && sv.kind != elements.KindPackedInt32 && sv.kind != elements.KindPackedDouble) {
        reader := env.s.bt.ReadCell(env.s.c, sv.idx, sv.size) else { return none }
        for i in 0..len {
            if (u64(i) & PollMask) == PollMask && runtime.TermPending(&*env) {
                return none
            }
            v := elements.ReadStoreSlot(&reader, &sv, sv.start +% i) else { return none }
            if numbers_only && !word.IsNumber(v) {
                return none
            }
        }
    }
    return some(sv)
}

// ECMA-262 23.1.2.1 Array.from (sec-array.from)
// The result is a fresh intrinsic array. It cannot alias the source or
// expose an iterator to user code. Packed stores have no inherited reads.
CopyDenseInput(env: mut runtime.Env, t: &runtime.Temps, method_slot: u64): ?word.Value {
    if !DefaultArrayIterator(env, t, method_slot) {
        return none
    }
    input := DenseInput(env, t, TmpO, false) else { return none }
    // Keep only the scalar facts across allocation. Every destination slot
    // starts as a hole so termination between batches leaves a valid store.
    count := input.len
    kind := elements.KindOf(elements.CellOf(input.kind), false)
    var h := runtime.HeapOf(mut *env.s)
    var dst := elements.NewLatticeStore(mut h, kind, count, 0, 0) else err {
        return some(runtime.Fault(env, err))
    }
    source := word.RefIndex(t.Load(&*env.vs, TmpO))
    actual := elements.ReadStore(&h, source)
    reader := env.s.bt.ReadCell(env.s.c, actual.idx, actual.size) else {
        return some(runtime.InternalIn(env))
    }
    var start: u32 = 0
    for start < count {
        if runtime.TermPending(&*env) {
            return some(word.Term)
        }
        stop := BatchEnd(start, count)
        var out := runtime.HeapOf(mut *env.s)
        if elements.CopyDenseRange(mut out, &actual, &dst, start, stop) {
            start = stop
            continue
        }
        for i in start..stop {
            item := elements.ReadStoreSlot(&reader, &actual, actual.start +% i) else {
                return some(runtime.InternalIn(env))
            }
            if !elements.WriteSlot(mut out, &dst, i, item, false) {
                return some(runtime.InternalIn(env))
            }
        }
        start = stop
    }
    var done := runtime.HeapOf(mut *env.s)
    if !elements.SetStoreLength(&done, mut dst, count) ||
        !elements.InstallStore(mut done, word.RefIndex(t.Load(&*env.vs, TmpA)), &dst) ||
        !elements.SetArrayLengthField(mut done, word.RefIndex(t.Load(&*env.vs, TmpA)), count) {
        return some(runtime.InternalIn(env))
    }
    return some(t.Load(&*env.vs, TmpA))
}

BatchEnd(start: u32, end: u32): u32 {
    batch := Trunc[u32](PollMask +% 1)
    return if end -% start > batch { start +% batch } else { end }
}

// ECMA-262 23.1.3.7 Array.prototype.fill (sec-array.prototype.fill)
// Check after both index conversions. Either one may have shortened or
// frozen the receiver or installed a setter on its prototype chain.
FillDense(env: mut runtime.Env, fp: u64, t: &runtime.Temps, first: u64, end: u64): ?word.Value {
    arr := FastPlain(env, t.Load(&*env.vs, TmpO)) else { return none }
    if end > u64(ArrayLen(env, arr)) {
        return none
    }
    from := Trunc[u32](first)
    limit := Trunc[u32](end)
    var h := runtime.HeapOf(mut *env.s)
    obj := word.RefIndex(t.Load(&*env.vs, TmpO))
    var sv := elements.ReadStore(&h, obj)
    // ArrayFill reserves all three argument slots, including missing ones.
    item := env.vs.ReadFrameCell(fp, stack.CellArgsBase)
    plan := elements.PlanFill(&sv, from, limit, item) else { return none }
    if plan.kind != sv.kind || plan.cap != sv.cap || limit > sv.cap -% sv.start {
        sv = elements.AllocGrowth(mut h, &plan) else err {
            return some(runtime.Fault(env, err))
        }
        elements.InstallGrowth(mut h, word.RefIndex(t.Load(&*env.vs, TmpO)), &sv, plan.keep) else err {
            return some(runtime.Fault(env, err))
        }
    }
    // Match SetIndex's poll before each index whose low bits equal PollMask.
    // The first batch may be short when the range starts mid-interval.
    mask := Trunc[u32](PollMask)
    var start := from
    for start < limit {
        next_poll := start | mask
        if start == next_poll && runtime.TermPending(&*env) {
            return some(word.Term)
        }
        stop := if next_poll == start || next_poll >= limit { BatchEnd(start, limit) } else { next_poll }
        var out := runtime.HeapOf(mut *env.s)
        val := env.vs.ReadFrameCell(fp, stack.CellArgsBase)
        if !elements.FillSlots(mut out, &sv, sv.start +% start, sv.start +% stop, val) {
            return some(runtime.InternalIn(env))
        }
        if stop > sv.len && !elements.SetStoreLength(&out, mut sv, stop) {
            return some(runtime.InternalIn(env))
        }
        start = stop
    }
    return some(t.Load(&*env.vs, TmpO))
}
