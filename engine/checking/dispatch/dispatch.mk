// Why: checking binaries and fuzz targets need one entry module to select Ray fallback-only or alternate dispatch shapes.
// What: Layer, RunFrameFallbackOnly, and ShapeLoop.
// How: re-exports dispatch_gen.RunFrameFallbackOnly and maps tuning dispatch ids to either ray_gen.RunFrame or dispatch_gen.OtherShapeLoops.

import dispatch_gen
import oct_exec.ray
import oct_exec.ray_gen
import oct_front.tuning

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + dispatch_gen.Layer()
}

/// The `--fallback-only` frame loop, dispatch_gen's, re-exported so the checking bins and the targets
/// name one module for Ray's checking-only loops.
export const RunFrameFallbackOnly: ray.FrameLoop = dispatch_gen.RunFrameFallbackOnly

/// The frame loop of dispatch shape `id`, one of oct_front.tuning's ids: ray_gen's `RunFrame` for the
/// default shape, dispatch_gen's `RunFrame<shape>` for the others; none for another id. The checking bins'
/// `--dispatch=match|t4|t4p|t6` picks one.
export ShapeLoop(id: int): ?ray.FrameLoop {
    if id == tuning.DefaultDispatchId {
        return some(ray_gen.RunFrame)
    }
    return dispatch_gen.OtherShapeLoops(id)
}
