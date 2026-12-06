// Why: Verifies that every generated `SemData` table matches live `sem.Sem` recording output across all Spectrum opcodes.
// What: `HeliosSameVal`, `HeliosMatchesRecording`, and the 58-opcode verification test covering arithmetic, compare, property IC, control/moves, and call groups.
// How: Rebuilds each opcode dynamically with `oct_front.spectrum.build.Build` and compares case counts, step sequences, effects, value types, and peak value IDs against the generated constants.

import oct_front.spectrum.build
import oct_front.spectrum.ops
import oct_front.spectrum.sem

HeliosSameVal(v: sem.Val, w: sem.Val): bool {
    return v.id == w.id && v.ty == w.ty && v.is_operand == w.is_operand && v.is_param == w.is_param &&
        v.operand == w.operand && v.def_step == w.def_step
}

HeliosMatchesRecording(a: &Arena, op: ops.Op, cases: []sem.CaseRec, steps: []sem.Step, effects: u32, nvals: int): bool {
    var s := sem.Sem.New(a)
    build.Build(mut s, op)
    if s.Failed() || s.CaseCount() != cases.Len() || s.StepCount() != steps.Len() || s.TotalEffects() != effects {
        return false
    }
    want_cases := s.Cases()
    for i in 0..cases.Len() {
        c := &cases[i]
        w := &want_cases[i]
        if c.name != w.name || c.is_ic != w.is_ic || c.feedback != w.feedback || c.effects != w.effects ||
            c.has_effect != w.has_effect || c.last_collect_step != w.last_collect_step || c.terminated != w.terminated {
            return false
        }
    }
    want_steps := s.Steps()
    var top := 0
    for i in 0..steps.Len() {
        st := &steps[i]
        w := &want_steps[i]
        if st.case_id != w.case_id || st.op != w.op || st.arg_count != w.arg_count || st.name != w.name ||
            st.imm != w.imm || st.effects != w.effects || !HeliosSameVal(st.result, w.result) {
            return false
        }
        if int(w.result.id) > top {
            top = int(w.result.id)
        }
        for j in 0..st.args.Len() {
            if !HeliosSameVal(st.args[j], w.args[j]) {
                return false
            }
            if j < int(w.arg_count) && int(w.args[j].id) > top {
                top = int(w.args[j].id)
            }
        }
    }
    return nvals == top + 1
}

test "Helios generated SemData rows cover all 58 non-stub Spectrum ops accurately" (sys: &System) {
    a := sys.arena
    // Group 1: Arith (25 ops)
    Assert(HeliosMatchesRecording(a, ops.Op.Add, AddCases, AddSteps, AddEffects, AddValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Sub, SubCases, SubSteps, SubEffects, SubValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Mul, MulCases, MulSteps, MulEffects, MulValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Div, DivCases, DivSteps, DivEffects, DivValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Mod, ModCases, ModSteps, ModEffects, ModValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Exp, ExpCases, ExpSteps, ExpEffects, ExpValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.BitAnd, BitAndCases, BitAndSteps, BitAndEffects, BitAndValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.BitOr, BitOrCases, BitOrSteps, BitOrEffects, BitOrValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.BitXor, BitXorCases, BitXorSteps, BitXorEffects, BitXorValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Shl, ShlCases, ShlSteps, ShlEffects, ShlValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Sar, SarCases, SarSteps, SarEffects, SarValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Shr, ShrCases, ShrSteps, ShrEffects, ShrValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Neg, NegCases, NegSteps, NegEffects, NegValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.BitNot, BitNotCases, BitNotSteps, BitNotEffects, BitNotValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Inc, IncCases, IncSteps, IncEffects, IncValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Dec, DecCases, DecSteps, DecEffects, DecValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.ToNumber, ToNumberCases, ToNumberSteps, ToNumberEffects, ToNumberValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.ToNumeric, ToNumericCases, ToNumericSteps, ToNumericEffects, ToNumericValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.ToString, ToStringCases, ToStringSteps, ToStringEffects, ToStringValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.ToPropertyKey, ToPropertyKeyCases, ToPropertyKeySteps, ToPropertyKeyEffects, ToPropertyKeyValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Not, NotCases, NotSteps, NotEffects, NotValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.TypeOf, TypeOfCases, TypeOfSteps, TypeOfEffects, TypeOfValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.AddImm, AddImmCases, AddImmSteps, AddImmEffects, AddImmValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.SubImm, SubImmCases, SubImmSteps, SubImmEffects, SubImmValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.ToObject, ToObjectCases, ToObjectSteps, ToObjectEffects, ToObjectValueCount))
    // Group 2: Compare (10 ops)
    Assert(HeliosMatchesRecording(a, ops.Op.Eq, EqCases, EqSteps, EqEffects, EqValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.StrictEq, StrictEqCases, StrictEqSteps, StrictEqEffects, StrictEqValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Ne, NeCases, NeSteps, NeEffects, NeValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.StrictNe, StrictNeCases, StrictNeSteps, StrictNeEffects, StrictNeValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Lt, LtCases, LtSteps, LtEffects, LtValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Le, LeCases, LeSteps, LeEffects, LeValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Gt, GtCases, GtSteps, GtEffects, GtValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Ge, GeCases, GeSteps, GeEffects, GeValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.IsUndefOrNull, IsUndefOrNullCases, IsUndefOrNullSteps, IsUndefOrNullEffects, IsUndefOrNullValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.IsUndef, IsUndefCases, IsUndefSteps, IsUndefEffects, IsUndefValueCount))
    // Group 3: Property IC ops (6 ops)
    Assert(HeliosMatchesRecording(a, ops.Op.GetNamed, GetNamedCases, GetNamedSteps, GetNamedEffects, GetNamedValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.SetNamed, SetNamedCases, SetNamedSteps, SetNamedEffects, SetNamedValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.GetKeyed, GetKeyedCases, GetKeyedSteps, GetKeyedEffects, GetKeyedValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.SetKeyed, SetKeyedCases, SetKeyedSteps, SetKeyedEffects, SetKeyedValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.HasKeyed, HasKeyedCases, HasKeyedSteps, HasKeyedEffects, HasKeyedValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.GetNamedOpt, GetNamedOptCases, GetNamedOptSteps, GetNamedOptEffects, GetNamedOptValueCount))
    // Group 4: Control & moves (16 ops)
    Assert(HeliosMatchesRecording(a, ops.Op.Jmp, JmpCases, JmpSteps, JmpEffects, JmpValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.JmpTrue, JmpTrueCases, JmpTrueSteps, JmpTrueEffects, JmpTrueValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.JmpFalse, JmpFalseCases, JmpFalseSteps, JmpFalseEffects, JmpFalseValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.JmpNullish, JmpNullishCases, JmpNullishSteps, JmpNullishEffects, JmpNullishValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.JmpUndef, JmpUndefCases, JmpUndefSteps, JmpUndefEffects, JmpUndefValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Return, ReturnCases, ReturnSteps, ReturnEffects, ReturnValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Throw, ThrowCases, ThrowSteps, ThrowEffects, ThrowValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.LdConst, LdConstCases, LdConstSteps, LdConstEffects, LdConstValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Mov, MovCases, MovSteps, MovEffects, MovValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.LdUndef, LdUndefCases, LdUndefSteps, LdUndefEffects, LdUndefValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.LdNull, LdNullCases, LdNullSteps, LdNullEffects, LdNullValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.LdTrue, LdTrueCases, LdTrueSteps, LdTrueEffects, LdTrueValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.LdFalse, LdFalseCases, LdFalseSteps, LdFalseEffects, LdFalseValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.LdInt, LdIntCases, LdIntSteps, LdIntEffects, LdIntValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.Loop, LoopCases, LoopSteps, LoopEffects, LoopValueCount))
    Assert(HeliosMatchesRecording(a, ops.Op.ReThrow, ReThrowCases, ReThrowSteps, ReThrowEffects, ReThrowValueCount))
    // Group 5: Call (1 op)
    Assert(HeliosMatchesRecording(a, ops.Op.LdCallee, LdCalleeCases, LdCalleeSteps, LdCalleeEffects, LdCalleeValueCount))
}
