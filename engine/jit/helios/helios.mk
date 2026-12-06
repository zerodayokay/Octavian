// Why: Defines the package root and dependency-layer witness for `oct_jit.helios`.
// What: `Layer`.
// How: Aggregates `Layer()` calls across all lower-layer IR, frontend, heap, object, runtime, tuning, and verification dependencies.

import helios_gen
import helios_ir
import layout
import masm
import oct_exec.rt
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.stack
import oct_heap.word
import oct_object.protector
import tuning
import verify_rel

/// Stub layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + helios_gen.Layer() + helios_ir.Layer() + layout.Layer() + masm.Layer() + rt.Layer() + lumen.Layer() + ops.Layer() + sem.Layer() + stack.Layer() + word.Layer() + protector.Layer() + tuning.Layer() + verify_rel.Layer()
}
