// Why: workspace layer verification requires a root module witness for helios_x64.
// What: Layer(), anchoring helios_x64 above its JIT, platform, and masm dependencies.
// How: imports lower-layer modules and returns 1 plus the sum of their Layer() witnesses.

import helios
import helios_ir
import layout
import oct_base.hash
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.elements
import oct_platform.cpu
import masm
import masm_x64
import verify_rel

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + helios.Layer() + helios_ir.Layer() + layout.Layer() + hash.Layer() + lumen.Layer() + ops.Layer() + sem.Layer() + stack.Layer() + trusted.Layer() + word.Layer() + elements.Layer() + cpu.Layer() + masm.Layer() + masm_x64.Layer() + verify_rel.Layer()
}
