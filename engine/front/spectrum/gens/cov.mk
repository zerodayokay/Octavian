// Why: fuzzing and semantic coverage tracking need an instrumented Ray frame loop that records every
// executed Spectrum case.
//
// What: CovSpectrumLimit, CovOpBase, CovSpectrumCases, and RayCoverage.
//
// How: assigns stable compile-time coverage IDs per op case below CovSpectrumLimit and emits
// RunFrameCov with coverage hooks into oct_checking.cov.

import spectrum.ops
import spectrum.sem
import tuning

/// The first id past Spectrum's cases: the runtime's slow-path ids start here, so the two ranges never meet. The
/// generator fails a build whose case count reaches it.
export const CovSpectrumLimit: int = 4096

// True iff step `op` ends a case: the case answered (its value, its jump taken or not, or its throw).
IsCaseEnd(op: sem.StepOp): bool {
    return op == sem.StepOp.ReturnVal || op == sem.StepOp.JumpRel || op == sem.StepOp.ThrowVal
}

// The coverage loop's mark of case id `id`: `cov`'s `Cov(cx, id)` (oct_exec.runtime's RayRt.Cov).
CovMark(cov: Code, id: int): Code {
    return quote { $cov.Cov(h.Cx(), $(id)) }
}

// Emits the id table: `CovOpBase`, each op's first case id by opcode (`bases`, in `ops.AllOps` order), and
// `CovSpectrumCases`, the case count; false, with the build failed, when the count reaches CovSpectrumLimit.
EmitCovTable(g: mut Gen, bases: Code, count: int): bool {
    if count >= CovSpectrumLimit {
        g.Fail("Spectrum's case count reaches CovSpectrumLimit, where the runtime's coverage ids start: raise the limit")
        return false
    }
    g.Emit(quote {
        /// Op `o`'s first coverage id, by opcode: its case `i` is `CovOpBase[o] + i`.
        export const CovOpBase: [$(ops.OpCount)]u32 = [$bases]

        /// The number of Spectrum case ids, [0, CovSpectrumCases).
        export const CovSpectrumCases: u32 = $(count)
    })
    return true
}

/// Emits `RunFrameCov`, the coverage Ray frame loop with RunFrame's signature and every Spectrum
/// case marking its id through `ray_rt.Cov(cx, id)` once its guards passed, and the id table. oct_checking.cov holds
/// its gen line and `octavian_fuzz` installs the loop.
export RayCoverage(g: mut Gen, rt: Type, ray_rt: Type) {
    shape := ShapeOf(&*g, tuning.DispatchS) else {
        return
    }
    EmitLayer(g)
    var lg := NewLoopGen(rt, ray_rt, shape, false, true)
    lg.has_cov = true
    lg.cov = ray_rt.Name()
    EmitRunFrame(g, rt, &lg, "RunFrameCov")
}
