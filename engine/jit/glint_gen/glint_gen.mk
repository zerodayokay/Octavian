// Why: Generates Glint Tier 1 native x86-64 emitters from Spectrum operation definitions at compile time.
// What: Compile-time `gen gens.GlintControl(...)` invocation producing `LookupGlintEmitter` and per-opcode emitter functions.
// How: Drives `oct_front.spectrum.gens.GlintControl` over `masm.Glint`, `Operands`, `Gpr`, and `Cond` within `gens.GlintFuel`.

import oct_front.spectrum.gens
import masm

gen gens.GlintControl(masm.Glint, masm.Operands, masm.Gpr, masm.Cond) fuel gens.GlintFuel
