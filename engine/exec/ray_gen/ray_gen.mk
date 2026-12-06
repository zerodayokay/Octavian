// Why: Ray's bytecode opcode arms and dispatch loops are generated from Spectrum specifications rather than maintained by hand.
// What: compile-time gen invocations for gens.Ray groups 1..9, gens.RayDispatchDefault, and gens.RayDispatchEnv.
// How: binds rt.Rt, runtime.RayRt, runtime.Env, and runtime.RayEnvOps to Spectrum's generators under RayFuel and RayDispatchFuel.

import oct_front.spectrum.gens
import rt
import runtime

gen gens.Ray(rt.Rt, 1) fuel gens.RayFuel
gen gens.Ray(rt.Rt, 2) fuel gens.RayFuel
gen gens.Ray(rt.Rt, 3) fuel gens.RayFuel
gen gens.Ray(rt.Rt, 4) fuel gens.RayFuel
gen gens.Ray(rt.Rt, 5) fuel gens.RayFuel
gen gens.Ray(rt.Rt, 6) fuel gens.RayFuel
gen gens.Ray(rt.Rt, 7) fuel gens.RayFuel
gen gens.Ray(rt.Rt, 8) fuel gens.RayFuel
gen gens.Ray(rt.Rt, 9) fuel gens.RayFuel
gen gens.RayDispatchDefault(rt.Rt, runtime.RayRt) fuel gens.RayDispatchFuel
gen gens.RayDispatchEnv(rt.Rt, runtime.RayRt, runtime.Env, runtime.RayEnvOps) fuel gens.RayDispatchFuel
