// Why: bound function exotic objects store their target function, bound this receiver, and bound argument tuple in fixed internal slots.
// What: OffBoundTarget, OffBoundThis, OffBoundArgs, BoundFunctionCreate, BoundTarget, BoundThis, and BoundArguments.
// How: allocates an InstanceBoundFunction cell with three internal words and freezes any bound arguments inside an Any elements store referenced by the low half of word 4.

import cell
import closure
import elements
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm

// Bound function exotic objects (ECMA-262 10.4.1): three internal words holding the
// target function (a value), the bound `this` (a value) and the bound arguments (the low half a `ref32` to a frozen
// Any store, 0 for none; the high half raw, 0); `name` and `length` are ordinary properties defined by `bind`.

/// Byte offset of [[BoundTargetFunction]].
export const OffBoundTarget: u64 = 16

/// Byte offset of [[BoundThis]].
export const OffBoundThis: u64 = 24

/// Byte offset of [[BoundArguments]]' store reference.
export const OffBoundArgs: u64 = 32

/// Bytes of a bound function up to the end of its internal words.
const BoundFixedEnd: u64 = 40

/// ECMA-262 10.4.1.3 BoundFunctionCreate (esid sec-boundfunctioncreate), its object side: a bound function of shape
/// `shape_id` (record `rec`: the bound function instance type, whose prototype is the target's [[GetPrototypeOf]](),
/// step 1, and whose flags carry [[Construct]] when the target is a constructor, step 6), over `target`, `bound_this`
/// and `args`.
export BoundFunctionCreate(
    h: mut elements.ObjectHeap,
    shape_id: u32,
    rec: &trusted.ShapeRecord,
    target: word.Value,
    bound_this: word.Value,
    args: []word.Value,
): vm.Error!u32 {
    if rec.instance_type != cell.InstanceBoundFunction || rec.internal_words != 3 || !word.IsObject(target) || !IsVisibleValue(bound_this) {
        fail vm.RangeError
    }
    target_r := elements.PushWordRoot(h.root_scope, target)
    defer target_r.Pop()
    this_r := elements.PushWordRoot(h.root_scope, bound_this)
    defer this_r.Pop()
    // 9 (first, so no allocation falls between the object's allocation and its internal words, AL7). Set
    // obj.[[BoundArguments]] to boundArgs: a frozen Any store, written once here.
    store := try NewAnyStore(h, args)
    // 2-6. Let obj be MakeBasicObject(internalSlotsList) with [[Call]] and, for a constructor target, [[Construct]],
    // and [[Prototype]] proto: the instance type and the shape.
    o := try closure.NewObjectCell(h, shape_id, rec, elements.KindPackedAny, &closure.NoSlots)
    // 7. Set obj.[[BoundTargetFunction]] to targetFunction. 8. Set obj.[[BoundThis]] to boundThis.
    if !h.InitValue(o.idx, o.size, OffBoundTarget, target_r.Get()) || !h.InitValue(o.idx, o.size, OffBoundThis, this_r.Get()) {
        fail vm.RangeError
    }
    // 9. The store's reference in the low half, the raw high half 0.
    if !h.InitRef32(o.idx, o.size, OffBoundArgs, store) || !h.StoreRaw32(o.idx, o.size, OffBoundArgs +% 4, 0) {
        fail vm.RangeError
    }
    // 10. Return obj.
    return o.idx
}

/// Attach a freshly filled [[BoundArguments]] store to an unpublished empty bound
/// function shell. Both the shell and the argument frame may have moved during
/// allocation of the store, so the caller re-reads them from traced roots first.
export InstallBoundArguments(h: mut elements.ObjectHeap, f: u32, store: &elements.StoreView): vm.Error!void {
    if store.kind != elements.KindPackedAny || store.start != 0 || store.len != store.cap ||
        h.LoadU32(f, BoundFixedEnd, OffBoundArgs) != 0 ||
        !h.StoreRef32(f, BoundFixedEnd, OffBoundArgs, store.idx) {
        fail vm.RangeError
    }
}

/// Returns bound function `f`'s [[BoundTargetFunction]].
export BoundTarget(h: &elements.ObjectHeap, f: u32): word.Value {
    return h.LoadValue(f, OffBoundThis, OffBoundTarget)
}

/// Returns bound function `f`'s [[BoundThis]].
export BoundThis(h: &elements.ObjectHeap, f: u32): word.Value {
    return h.LoadValue(f, OffBoundArgs, OffBoundThis)
}

/// Returns bound function `f`'s [[BoundArguments]] as a view of its Any store (empty for none), so a call reads each
/// argument with one slot load (`elements.ReadSlot`).
export BoundArguments(h: &elements.ObjectHeap, f: u32): elements.StoreView {
    return AnyStoreView(h, h.LoadU32(f, BoundFixedEnd, OffBoundArgs))
}
