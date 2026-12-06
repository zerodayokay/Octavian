// Why: callers need a single root module for tier policy, hotness state, and code GC bookkeeping.
//
// What: Layer, which chains workspace dependency checks for the tier package.
//
// How: sums 1 with the Layer witnesses of layout, vm, tuning, and trusted.

import layout
import oct_heap.trusted
import oct_platform.vm
import tuning

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + layout.Layer() + vm.Layer() + tuning.Layer() + trusted.Layer()
}
