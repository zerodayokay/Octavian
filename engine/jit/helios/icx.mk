// Why: Plans and emits inline-cache stub dispatches and shared receiver preludes during Spectrum lowering.
// What: `LowMaxInlineStubs` and internal chain planning, stub validation, parameter resolution, and prelude emission helpers (`LowPlanChain`, `LowStubFit`, `LowEmitPrelude`).
// How: Inlines up to `LowMaxInlineStubs` valid non-exotic stubs with unbroken validity cells (emitting direct checks for a single stub or branched dispatches/probe fallback for longer chains) and hoists a shared receiver tag guard and shape load before multi-pick dispatches.

import helios_ir
import layout
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.sem
import oct_heap.cage

/// Maximum IC chain length inlined as a dispatch; longer chains fall back to a table probe.
export const LowMaxInlineStubs: int = 4

// What a chain's stub becomes.
enum LowStubUse {
    // Inlined.
    Inline
    // Left out: a validity cell it guards has broken, so it can never match.
    Drop
    // The site is generic.
    Refuse
}

// Plans IC site `head` of `rows`: the stubs to inline in chain order, the probe, or the generic path.
LowPlanChain[S: LowSource, V: ValidityCells](st: mut LowState, src: &S, b: &Builder, cells: &V, rows: &LowRows, head: u32): layout.CompileError!LowPlan {
    kind := rows.ic_kind
    if head == ic.MegamorphicStub {
        return LowPlan.Probe
    }
    if !ic.IsStubIndex(head) {
        // The chain is empty: the site missed and attached nothing.
        return LowPlan.Generic
    }
    first := src.Record(kind, head)
    if first.kind != kind {
        return LowPlan.Generic
    }
    if int(first.chain_len) > LowMaxInlineStubs {
        return LowPlan.Probe
    }
    var idx := head
    var seen := 0
    var brand := false
    for ic.IsStubIndex(idx) {
        if seen == LowMaxInlineStubs {
            // A chain longer than its head's count indicates a corrupted link (records are immutable).
            return LowPlan.Probe
        }
        rec := if seen == 0 { first } else { src.Record(kind, idx) }
        c := int(rec.case_id)
        if rec.kind != kind || c >= rows.cases.Len() || !rows.cases[c].is_ic || !LowCaseOk(&*st, rows, c, true) {
            return LowPlan.Generic
        }
        fit := LowStubFit(&*st, src, cells, rows, c, &rec)
        if fit.use == LowStubUse.Refuse {
            return LowPlan.Generic
        }
        if fit.use == LowStubUse.Inline {
            st.picks.Push(LowPick(case: Trunc[u16](c), stub: rec)) else { fail LowOom() }
            brand = brand || fit.brand
        }
        idx = rec.next
        seen += 1
    }
    if st.picks.Len() == 0 {
        return LowPlan.Generic
    }
    st.tail_generic = b.SiteHolds(st.miss)
    st.checks = st.picks.Len() == 1 && !st.tail_generic
    if brand && (!st.checks || b.SiteHolds(helios_ir.CheckKind.BrandRange)) {
        // OCT: a brand range has no branch form (see the file comment).
        return LowPlan.Generic
    }
    return LowPlan.Picks
}

// How a stub fits, and whether its case tests a brand range.
struct LowFit {
    use: LowStubUse
    brand: bool
}

// Whether stub `rec` of case `c` is inlined: refused when its param count does not match its case's (reading past
// params would read 0, an offset into the cell header) or it would shape-check a shape with the exotic-get flag;
// dropped when a validity cell it guards has broken (invalidations are permanent). O(the case's steps).
LowStubFit[S: LowSource, V: ValidityCells](st: &LowState, src: &S, cells: &V, rows: &LowRows, c: int, rec: &ic.StubRecord): LowFit {
    var fit := LowFit(use: LowStubUse.Inline, brand: false)
    r := LowCaseSteps(st, c) else { return LowFit(use: LowStubUse.Refuse, brand: false) }
    if int(rec.param_count) > ic.MaxStubParams || st.spans[c].params != u32(rec.param_count) {
        return LowFit(use: LowStubUse.Refuse, brand: false)
    }
    for k in r[0]..r[1] {
        s := &rows.steps[k]
        match s.op {
            .GuardShape | .GuardSame {
                if s.args[1].is_param && src.Exotic(Trunc[u32](LowParamOf(st, rec, s.args[1]))) {
                    return LowFit(use: LowStubUse.Refuse, brand: false)
                }
            }
            .GuardValid {
                if !cells.Holds(Assumption(cluster: false, cell: Trunc[u32](LowParamOf(st, rec, s.args[0])))) {
                    fit.use = LowStubUse.Drop
                }
            }
            .GuardBrandRange {
                fit.brand = true
            }
            _ {}
        }
    }
    return fit
}

// The value record `rec` holds for param `v` (a `ParamStep`'s result): its ordinal's param. O(1).
LowParamOf(st: &LowState, rec: &ic.StubRecord, v: sem.Val): u64 {
    return rec.Param(st.ordinals[int(v.def_step)])
}

// ---- The prelude ----

// The shared receiver test of a shape dispatch. When the picks are branches
// and every pick's case begins with the same tag guard of the same operand, that guard is made once before them, its
// failure going to the tail, and when a pick compares the shape of the guarded object, the shape word is loaded once
// after it (`st.pre_node`, `st.pre_shape`). Each pick then skips the guard and reads both (`LowEmitCase`,
// `LowShapeNode`); every pick's entry is reached from the prelude, so its nodes dominate every pick.
LowEmitPrelude(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, rows: &LowRows, ins: &lumen.DecodedInstr): layout.CompileError!void {
    if st.checks || st.picks.Len() < 2 {
        return
    }
    r0 := LowCaseSteps(&*st, int(st.picks[0].case)) else { fail LowBad() }
    first := &rows.steps[r0[0]]
    if !LowIsTagGuard(first.op) || !first.args[0].is_operand {
        return
    }
    var shape := false
    for p in st.picks.Items() {
        r := LowCaseSteps(&*st, int(p.case)) else { fail LowBad() }
        s := &rows.steps[r[0]]
        if s.op != first.op || !s.args[0].is_operand || s.args[0].operand != first.args[0].operand {
            return
        }
        shape = shape || LowTestsShapeOf(rows, r, s.result.id)
    }
    // The guard's failure is the tail's, as after the last pick.
    st.last = true
    try LowEmitGuard(st, b, g, ins, first)
    st.last = false
    st.pre_node = st.vals[int(first.result.id)].node
    if shape {
        st.pre_shape = try LowLoadField(g, b.Block(), st.pre_node, cage.OffShapeId, helios_ir.Rep.Int32)
    }
}

// True for the tag guards with a payload (`LowTagGuard`'s with an unbox).
LowIsTagGuard(op: sem.StepOp): bool {
    return match op {
        .GuardInt32 | .GuardDouble | .GuardNumber | .GuardString | .GuardObject | .GuardSymbol | .GuardBigInt | .GuardBool { true }
        _ { false }
    }
}

// True when a step of `r` compares the shape of value `id` with a param (a shape guard of it, or `GuardSame` on
// its `LoadShape`).
LowTestsShapeOf(rows: &LowRows, r: [2]int, id: u16): bool {
    for k in r[0]..r[1] {
        s := &rows.steps[k]
        if s.op == sem.StepOp.GuardShape && s.args[0].id == id {
            return true
        }
        if s.op == sem.StepOp.GuardSame && s.args[1].is_param && !s.args[0].is_operand {
            d := int(s.args[0].def_step)
            if d < rows.steps.Len() && rows.steps[d].op == sem.StepOp.LoadShape && rows.steps[d].args[0].id == id {
                return true
            }
        }
    }
    return false
}
