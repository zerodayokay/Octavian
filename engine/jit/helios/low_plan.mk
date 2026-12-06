// Why: Before lowering a Spectrum case into Helios IR, the builder must know whether every step can lower without leaving partial side effects.
// What: LowSpan, LowNoSpan, LowIndexSteps, LowCaseSteps, LowCaseOk, LowStepOk, LowNodes, LowNode, LowIsShape, LowIsParam, LowSameTy, and LowRtIndex.
// How: Indexes each operation's recorded cases and admits a case whole only when all steps are known ops, read only instruction operands or prior steps or IC params, and allow at most one trailing call as the case result.

import layout
import oct_front.spectrum.sem

// The steps of one case in `rows.steps`, `lo..hi` (a definition records a case's steps contiguously), and how many of
// them are params. `lo` is `LowNoSpan` for a case with no step.
struct LowSpan {
    lo: u32
    hi: u32
    params: u32
    // A step of another case lies between two of this one's: the case is refused.
    broken: bool
}

// `LowSpan.lo` of a case with no step.
const LowNoSpan: u32 = 0xFFFF_FFFF

// One pass over `rows`' steps (per bytecode): each case's span into `st.spans`, and each param step's ordinal in its
// case (a stub's params are its case's `Param`s in record order) into `st.ordinals`. O(steps).
LowIndexSteps(st: mut LowState, rows: &LowRows): layout.CompileError!void {
    st.spans.Clear()
    st.spans.Resize(rows.cases.Len(), LowSpan(lo: LowNoSpan, hi: 0, params: 0, broken: false)) else { fail LowOom() }
    st.ordinals.Clear()
    st.ordinals.Resize(rows.steps.Len(), 0) else { fail LowOom() }
    for k, s in rows.steps {
        c := int(s.case_id)
        if c >= st.spans.Len() {
            continue
        }
        var sp := st.spans[c]
        if sp.lo == LowNoSpan {
            sp.lo = Trunc[u32](k)
        } else if int(sp.hi) != k {
            sp.broken = true
        }
        sp.hi = Trunc[u32](k + 1)
        if s.op == sem.StepOp.ParamStep {
            // A case of more than 255 params has no record (`ic.MaxStubParams`), so the truncation never decides.
            st.ordinals[k] = Trunc[u8](sp.params)
            sp.params += 1
        }
        st.spans[c] = sp
    }
}

// The bounds of case `c`'s steps in `rows.steps`, or none (no such case, no step, or not contiguous). O(1).
LowCaseSteps(st: &LowState, c: int): ?[2]int {
    if c < 0 || c >= st.spans.Len() {
        return none
    }
    sp := st.spans[c]
    if sp.lo == LowNoSpan || sp.broken {
        return none
    }
    return some([int(sp.lo), int(sp.hi)])
}

// True when every step of case `c` of `rows` lowers (see the file comment); `ic` for an IC stub's case, whose
// params are constants. O(the case's steps).
LowCaseOk(st: &LowState, rows: &LowRows, c: int, ic: bool): bool {
    r := LowCaseSteps(st, c) else { return false }
    for k in r[0]..r[1] {
        s := &rows.steps[k]
        if !LowStepOk(rows, s, ic) {
            return false
        }
        if s.op == sem.StepOp.CallRuntime || s.op == sem.StepOp.CallJs {
            // The call is the case's result: the next step returns it, and is the last.
            if k + 2 != r[1] || rows.steps[k + 1].op != sem.StepOp.ReturnVal || rows.steps[k + 1].args[0].id != s.result.id {
                return false
            }
        }
    }
    return rows.steps[r[1] - 1].op == sem.StepOp.ReturnVal
}

// True when step `s` has its Helios form here (the file comment's rules).
LowStepOk(rows: &LowRows, s: &sem.Step, ic: bool): bool {
    n := int(s.arg_count)
    c := s.case_id
    return match s.op {
        .GuardShape | .LoadSlot | .LoadOverflow | .LoadMember | .SetShape {
            ic && LowNode(rows, s.args[0], c) && LowIsParam(rows, s.args[1], c)
        }
        .StoreSlot | .StoreOverflow | .StoreMember {
            ic && LowNode(rows, s.args[0], c) && LowIsParam(rows, s.args[1], c) && LowNode(rows, s.args[2], c)
        }
        .GuardSame {
            if s.args[1].is_param {
                ic && LowIsShape(rows, s.args[0], c) && LowIsParam(rows, s.args[1], c)
            } else {
                LowNodes(rows, s, n) && LowSameTy(s.args[0].ty)
            }
        }
        .GuardBrandRange { ic && LowIsShape(rows, s.args[0], c) && LowIsParam(rows, s.args[1], c) && LowIsParam(rows, s.args[2], c) }
        .GuardValid { ic && LowIsParam(rows, s.args[0], c) }
        .AllocArray { ic && LowIsParam(rows, s.args[0], c) && LowNode(rows, s.args[1], c) }
        .AttachStep | .ParamStep { ic }
        .CallRuntime { LowRtIndex(s.name).IsSome() && LowNodes(rows, s, n) }
        .LoadLength { (s.args[0].ty == sem.SemType.Str || s.args[0].ty == sem.SemType.Elems) && LowNode(rows, s.args[0], c) }
        .ConstVal | .ThrowVal | .JumpRel | .GuardElemsKind | .LoadProtoOf | .LoadProtoHops | .LoadElem | .StoreElem | .LoadDictVersion | .LoadCodeIndex | .StrIsAscii | .Intrinsic | .ValidityCell | .AllocObject | .Branch | .LoopBegin | .LoopExitIf | .LoopNext | .LoopEnd { false }
        _ { LowNodes(rows, s, n) }
    }
}

// True when the first `n` operands of `s` are node values.
LowNodes(rows: &LowRows, s: &sem.Step, n: int): bool {
    for i in 0..n {
        if !LowNode(rows, s.args[i], s.case_id) {
            return false
        }
    }
    return true
}

// True when value `v` is read as a node by a step of case `c`: a register or immediate operand of the instruction,
// or the value of an earlier step of `c` that has one (not an attach step's, which runs only at attach time). A value
// of another case would not dominate the use.
LowNode(rows: &LowRows, v: sem.Val, c: u16): bool {
    if v.is_param {
        return false
    }
    if v.is_operand {
        if int(v.operand) >= 5 {
            return false
        }
        k := rows.meta.operands[int(v.operand)]
        return k == sem.OperandKind.Reg || k == sem.OperandKind.Imm
    }
    d := int(v.def_step)
    return d < rows.steps.Len() && rows.steps[d].case_id == c && rows.steps[d].op != sem.StepOp.AttachStep
}

// True when value `v` is a shape a `LoadShape` step of case `c` loaded.
LowIsShape(rows: &LowRows, v: sem.Val, c: u16): bool {
    d := int(v.def_step)
    return !v.is_operand && !v.is_param && d < rows.steps.Len() && rows.steps[d].case_id == c && rows.steps[d].op == sem.StepOp.LoadShape
}

// True when value `v` is a stub param a `ParamStep` of case `c` recorded (read as a constant).
LowIsParam(rows: &LowRows, v: sem.Val, c: u16): bool {
    d := int(v.def_step)
    return v.is_param && d < rows.steps.Len() && rows.steps[d].case_id == c && rows.steps[d].op == sem.StepOp.ParamStep
}

// True for the types `GuardSame` compares here: value words, int32s and shapes, booleans.
LowSameTy(ty: sem.SemType): bool {
    return ty == sem.SemType.Value || ty == sem.SemType.Int32 || ty == sem.SemType.Shape || ty == sem.SemType.Bool
}

// The index of runtime function `name` in `sem.RtEffects`, the `CallRuntime` immediate, or none. O(table).
LowRtIndex(name: str): ?u64 {
    for i, r in sem.RtEffects {
        if r.name == name {
            return some(Cast[u64](i))
        }
    }
    return none
}
