// Why: Promise builtins package needs a layer witness and shared receiver check for static and prototype entrypoints.
//
// What: Layer and ThisObject.
//
// How: Delegates promise mechanics to oct_exec.runtime so builtins, module evaluation, and Await share one implementation.

import builtins
import builtins.object
import oct_heap.word
import oct_object.realm
import runtime

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer() + object.Layer() + word.Layer() + realm.Layer() + runtime.Layer()
}

/// The `this` value of the native frame at `fp`, when it is an object; none otherwise (the caller throws the
/// TypeError of its step 2: "If C is not an Object, throw a TypeError exception").
ThisObject(env: &runtime.Env, fp: u64): ?word.Value {
    this := runtime.ThisArg(env, fp)
    return if word.IsObject(this) { some(this) } else { none }
}
