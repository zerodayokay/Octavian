// Why: Root module of the Explicit Resource Management builtins (`SuppressedError`, `DisposableStack`, `AsyncDisposableStack`, and Clause 7.5 operations).
// What: `Layer`.
// How: Re-exports `builtins.Layer` dependency witness while sibling files hold `seam.mk` lookups, `state.mk` cell layouts/write barriers, `ops.mk` LIFO disposal state machines, and constructor/prototype natives.

import builtins
import builtins.errors
import builtins.object
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_platform.vm
import runtime

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer() + errors.Layer() + object.Layer() + word.Layer() + cell.Layer() + closure.Layer() + elements.Layer() + prop.Layer() + realm.Layer() + shape.Layer() + vm.Layer() + runtime.Layer()
}
