// Why: Provide the package root and dependency-layer witness for the Iterator and Iterator Helpers builtin family (ECMA-262 27.1.2-27.1.3).
// What: `Layer`.
// How: Aggregates the constructor, `%Iterator.prototype%` helpers and consumers, `%IteratorHelperPrototype%`, `%WrapForValidIteratorPrototype%`, state layout, and Clause 7.4 protocol operations.

import builtins
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer() + word.Layer() + cell.Layer() + closure.Layer() + elements.Layer() + prop.Layer() + realm.Layer() + shape.Layer() + value.Layer() + runtime.Layer()
}
