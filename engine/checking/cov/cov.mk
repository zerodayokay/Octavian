// Why: coverage builds need a Ray dispatch table that records per-case hits in a generated-only leaf module.
// What: generated RayCoverage dispatch loop and CovOpBase/CovSpectrumCases coverage id tables.
// How: emits gen gens.RayCoverage over rt.Rt and runtime.RayRt with RayDispatchFuel.

import oct_exec.rt
import oct_exec.runtime
import oct_front.spectrum.gens

gen gens.RayCoverage(rt.Rt, runtime.RayRt) fuel gens.RayDispatchFuel
