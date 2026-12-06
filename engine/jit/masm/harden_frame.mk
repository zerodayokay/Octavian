// Why: Helios frame emission requires an encoder buffer with the one-way frame-manipulation guard enabled from creation.
// What: `HeliosFrameCode`.
// How: Constructs and returns `masm_x64.Asm.NewGuardedFrame(a, features)`.

import oct_platform.cpu
import masm_x64

/// Creates the guarded code buffer shared by Frame and the Helios selector.
export HeliosFrameCode(a: &Arena, features: cpu.FeatureSet): masm_x64.Asm {
    return masm_x64.Asm.NewGuardedFrame(a, features)
}
