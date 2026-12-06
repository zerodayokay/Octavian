// Why: Exposes the `oct_jit.glint` baseline JIT module and verifies layer ordering across its dependencies.
// What: `Layer` witness summing dependencies across `glint_gen`, `icc`, `layout`, `oct_exec.rt`, `oct_front`, `oct_platform.cpu`, and `masm`.
// How: Imports the generated opcode emitters, IC compiler, layout constants, and macro-assembler used by the Glint compile driver.

import glint_gen
import icc
import layout
import oct_exec.rt
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_platform.cpu
import masm

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + glint_gen.Layer() + icc.Layer() + layout.Layer() + rt.Layer() + lumen.Layer() + ops.Layer() + sem.Layer() + cpu.Layer() + masm.Layer()
}
