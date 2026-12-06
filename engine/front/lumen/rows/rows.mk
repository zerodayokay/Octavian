// Why: Lumen's assembler, verifier, and disassembler need a compile-time generated operand-row table
// derived directly from Spectrum.
//
// What: generated OpRows, RowCount, RowOf, and Layer declarations emitted by gens.Rows.
//
// How: invokes the compile-time generator gens.Rows over spectrum.ops.Op and spectrum.ops.OpSpecs.

import spectrum.gens
import spectrum.ops

gen gens.Rows(ops.Op, ops.OpSpecs) fuel gens.RowsFuel
