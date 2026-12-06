// Why: checking verifier callers need a package root witness for workspace dependency ordering.
//
// What: Layer, which chains dependency checks for the verify package.
//
// How: sums 1 with the Layer witnesses of helios, helios_ir, helios_x64, layout, stack, word, and verify_rel.

import helios
import helios_ir
import helios_x64
import layout
import oct_heap.stack
import oct_heap.word
import verify_rel

/// Stub layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + helios.Layer() + helios_ir.Layer() + helios_x64.Layer() + layout.Layer() + stack.Layer() + word.Layer() + verify_rel.Layer()
}
