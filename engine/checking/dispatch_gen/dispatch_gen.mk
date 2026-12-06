// Why: checking builds need non-default Ray dispatch shapes and a fallback-only loop isolated in a gen-only leaf.
// What: DispatchSentinel, OtherShapeLoops, and generated RunFrameFallbackOnly and RayDispatchShape/Alias loops.
// How: invokes spectrum.gens generators for fallback-only execution and shapes S, T4, T4p, and T6.

import oct_exec.ray
import oct_exec.rt
import oct_exec.runtime
import oct_front.spectrum.gens

gen gens.RayFallbackOnly(rt.Rt, runtime.RayRt) fuel gens.RayDispatchFuel

// The dispatch shapes oct_front.tuning's constant does not name:
// `RunFrameS` (0, match loop) is generated directly; `RunFrameT4p` (2) and `RunFrameT6` (3) are deduplicated aliases
// delegating to ray_gen's shipping `$pnone` threaded `become` loop (`DefaultDispatchId == DispatchT4`).
gen gens.RayDispatchShape(rt.Rt, runtime.RayRt, 0) fuel gens.RayDispatchFuel
gen gens.RayDispatchShape(rt.Rt, runtime.RayRt, 1) fuel gens.RayDispatchFuel
gen gens.RayDispatchAlias(ray.DefaultLoop, 2) fuel gens.RayDispatchFuel
gen gens.RayDispatchAlias(ray.DefaultLoop, 3) fuel gens.RayDispatchFuel
gen gens.RayShapeLoops(ray.FrameLoop) fuel gens.RayDispatchFuel

/// W5's sentinel: a string of this checking-only module that `octavian_check` carries and `octavian` must not,
/// which oct_ci's binary scan looks for.
export const DispatchSentinel: str = "OCT_CHECKING_DISPATCH_W5_RAY_FALLBACK_ONLY"

/// RayShapeLoops's `OtherShapeLoop`, which the gen emits private, as a value oct_checking.dispatch's ShapeLoop calls.
export const OtherShapeLoops: fn(int): ?ray.FrameLoop = OtherShapeLoop
