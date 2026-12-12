// Why: IteratorStepValue can consume the builtin result before it escapes to script.
// What: Wire non-allocating Array, Map and Set steps into the cluster's native table.
// How: Match the captured method by identity in the current realm, then check the receiver.

import builtins.collections
import builtins.typedarray
import oct_heap.trusted
import oct_heap.word
import oct_object.realm
import oct_platform.vm
import runtime

/// Register all native functions and enable direct iteration for this cluster.
export RegisterNatives(ct: mut trusted.CodeTable, fns: []runtime.NativeFn): vm.Error!runtime.NativeTable from fns {
    var table := try runtime.RegisterNatives(ct, fns)
    table.iterator_step = some(StepIntrinsic)
    return table
}

StepIntrinsic(env: mut runtime.Env, iter: word.Value, next: word.Value): ?runtime.IteratorItem {
    if next == env.realm.GetIntrinsic(realm.IntrinsicId.ArrayIteratorNext) {
        return typedarray.StepArray(env, iter)
    }
    if next == env.realm.GetIntrinsic(realm.IntrinsicId.MapIteratorNext) {
        return collections.StepCollection(env, iter, true)
    }
    if next == env.realm.GetIntrinsic(realm.IntrinsicId.SetIteratorNext) {
        return collections.StepCollection(env, iter, false)
    }
    return none
}
