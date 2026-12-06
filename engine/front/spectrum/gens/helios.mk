// Why: the Helios optimizing JIT needs static compile-time Sem case/step tables and aggregate effect
// masks per opcode.
//
// What: HeliosFuel and SemData.
//
// How: runs spectrum.build.Build at compile time per opcode group and emits static CaseRec slices,
// Step slices, value counts, and combined effect masks.

import spectrum.ops
import spectrum.sem

/// Fuel for each Helios SemData and Effects gen line.
export const HeliosFuel: int = 120_000_000

HeliosVal(v: sem.Val): Code {
    ty := match v.ty {
        .Value { quote { sem.SemType.Value } }
        .Int32 { quote { sem.SemType.Int32 } }
        .Double { quote { sem.SemType.Double } }
        .Bool { quote { sem.SemType.Bool } }
        .Obj { quote { sem.SemType.Obj } }
        .Str { quote { sem.SemType.Str } }
        .Sym { quote { sem.SemType.Sym } }
        .Big { quote { sem.SemType.Big } }
        .Shape { quote { sem.SemType.Shape } }
        .Elems { quote { sem.SemType.Elems } }
        .Word { quote { sem.SemType.Word } }
        .IcParam { quote { sem.SemType.IcParam } }
    }
    return quote {
        sem.Val(id: $(v.id), ty: $ty, is_operand: $(v.is_operand),
            is_param: $(v.is_param), operand: $(v.operand), def_step: $(v.def_step))
    }
}

HeliosStepOp(op: sem.StepOp): Code {
    return match op {
        .GuardInt32 { quote { sem.StepOp.GuardInt32 } }
        .GuardDouble { quote { sem.StepOp.GuardDouble } }
        .GuardNumber { quote { sem.StepOp.GuardNumber } }
        .GuardString { quote { sem.StepOp.GuardString } }
        .GuardObject { quote { sem.StepOp.GuardObject } }
        .GuardSymbol { quote { sem.StepOp.GuardSymbol } }
        .GuardBigInt { quote { sem.StepOp.GuardBigInt } }
        .GuardShape { quote { sem.StepOp.GuardShape } }
        .GuardElemsKind { quote { sem.StepOp.GuardElemsKind } }
        .GuardBrandRange { quote { sem.StepOp.GuardBrandRange } }
        .GuardInBounds { quote { sem.StepOp.GuardInBounds } }
        .GuardValid { quote { sem.StepOp.GuardValid } }
        .GuardTrue { quote { sem.StepOp.GuardTrue } }
        .GuardFalse { quote { sem.StepOp.GuardFalse } }
        .GuardNullish { quote { sem.StepOp.GuardNullish } }
        .GuardSame { quote { sem.StepOp.GuardSame } }
        .GuardUndefined { quote { sem.StepOp.GuardUndefined } }
        .GuardNull { quote { sem.StepOp.GuardNull } }
        .GuardBool { quote { sem.StepOp.GuardBool } }
        .AddOverflow { quote { sem.StepOp.AddOverflow } }
        .SubOverflow { quote { sem.StepOp.SubOverflow } }
        .MulOverflow { quote { sem.StepOp.MulOverflow } }
        .DivExact { quote { sem.StepOp.DivExact } }
        .ModInt { quote { sem.StepOp.ModInt } }
        .NegOverflow { quote { sem.StepOp.NegOverflow } }
        .BitAnd { quote { sem.StepOp.BitAnd } }
        .BitOr { quote { sem.StepOp.BitOr } }
        .BitXor { quote { sem.StepOp.BitXor } }
        .Shl { quote { sem.StepOp.Shl } }
        .Sar { quote { sem.StepOp.Sar } }
        .Shr { quote { sem.StepOp.Shr } }
        .BitNot { quote { sem.StepOp.BitNot } }
        .IncOverflow { quote { sem.StepOp.IncOverflow } }
        .DecOverflow { quote { sem.StepOp.DecOverflow } }
        .CmpEqI { quote { sem.StepOp.CmpEqI } }
        .CmpNeI { quote { sem.StepOp.CmpNeI } }
        .CmpLtI { quote { sem.StepOp.CmpLtI } }
        .CmpLeI { quote { sem.StepOp.CmpLeI } }
        .CmpGtI { quote { sem.StepOp.CmpGtI } }
        .CmpGeI { quote { sem.StepOp.CmpGeI } }
        .AddF { quote { sem.StepOp.AddF } }
        .SubF { quote { sem.StepOp.SubF } }
        .MulF { quote { sem.StepOp.MulF } }
        .DivF { quote { sem.StepOp.DivF } }
        .ModF { quote { sem.StepOp.ModF } }
        .ExpF { quote { sem.StepOp.ExpF } }
        .NegF { quote { sem.StepOp.NegF } }
        .IncF { quote { sem.StepOp.IncF } }
        .DecF { quote { sem.StepOp.DecF } }
        .CmpEqF { quote { sem.StepOp.CmpEqF } }
        .CmpNeF { quote { sem.StepOp.CmpNeF } }
        .CmpLtF { quote { sem.StepOp.CmpLtF } }
        .CmpLeF { quote { sem.StepOp.CmpLeF } }
        .CmpGtF { quote { sem.StepOp.CmpGtF } }
        .CmpGeF { quote { sem.StepOp.CmpGeF } }
        .CmpEqB { quote { sem.StepOp.CmpEqB } }
        .CmpNeB { quote { sem.StepOp.CmpNeB } }
        .NotBool { quote { sem.StepOp.NotBool } }
        .ToInt32F { quote { sem.StepOp.ToInt32F } }
        .Int32ToF { quote { sem.StepOp.Int32ToF } }
        .BoxInt32 { quote { sem.StepOp.BoxInt32 } }
        .BoxUint32 { quote { sem.StepOp.BoxUint32 } }
        .BoxDouble { quote { sem.StepOp.BoxDouble } }
        .BoxBool { quote { sem.StepOp.BoxBool } }
        .BoxObj { quote { sem.StepOp.BoxObj } }
        .BoxStr { quote { sem.StepOp.BoxStr } }
        .BoxSym { quote { sem.StepOp.BoxSym } }
        .BoxBig { quote { sem.StepOp.BoxBig } }
        .Undefined { quote { sem.StepOp.Undefined } }
        .Null { quote { sem.StepOp.Null } }
        .TrueVal { quote { sem.StepOp.TrueVal } }
        .FalseVal { quote { sem.StepOp.FalseVal } }
        .ConstVal { quote { sem.StepOp.ConstVal } }
        .MovVal { quote { sem.StepOp.MovVal } }
        .ToBoolVal { quote { sem.StepOp.ToBoolVal } }
        .TypeOfVal { quote { sem.StepOp.TypeOfVal } }
        .LoadShape { quote { sem.StepOp.LoadShape } }
        .LoadProtoOf { quote { sem.StepOp.LoadProtoOf } }
        .LoadProtoHops { quote { sem.StepOp.LoadProtoHops } }
        .LoadSlot { quote { sem.StepOp.LoadSlot } }
        .LoadOverflow { quote { sem.StepOp.LoadOverflow } }
        .LoadElems { quote { sem.StepOp.LoadElems } }
        .LoadLength { quote { sem.StepOp.LoadLength } }
        .LoadElem { quote { sem.StepOp.LoadElem } }
        .LoadDictVersion { quote { sem.StepOp.LoadDictVersion } }
        .LoadCodeIndex { quote { sem.StepOp.LoadCodeIndex } }
        .LoadCallee { quote { sem.StepOp.LoadCallee } }
        .LoadMember { quote { sem.StepOp.LoadMember } }
        .StoreSlot { quote { sem.StepOp.StoreSlot } }
        .StoreOverflow { quote { sem.StepOp.StoreOverflow } }
        .StoreElem { quote { sem.StepOp.StoreElem } }
        .SetShape { quote { sem.StepOp.SetShape } }
        .StoreMember { quote { sem.StepOp.StoreMember } }
        .AllocObject { quote { sem.StepOp.AllocObject } }
        .AllocArray { quote { sem.StepOp.AllocArray } }
        .AllocCell { quote { sem.StepOp.AllocCell } }
        .StrLen16 { quote { sem.StepOp.StrLen16 } }
        .StrByteAt { quote { sem.StepOp.StrByteAt } }
        .StrIsAscii { quote { sem.StepOp.StrIsAscii } }
        .Intrinsic { quote { sem.StepOp.Intrinsic } }
        .ValidityCell { quote { sem.StepOp.ValidityCell } }
        .AttachStep { quote { sem.StepOp.AttachStep } }
        .ParamStep { quote { sem.StepOp.ParamStep } }
        .CallRuntime { quote { sem.StepOp.CallRuntime } }
        .CallJs { quote { sem.StepOp.CallJs } }
        .Branch { quote { sem.StepOp.Branch } }
        .LoopBegin { quote { sem.StepOp.LoopBegin } }
        .LoopExitIf { quote { sem.StepOp.LoopExitIf } }
        .LoopNext { quote { sem.StepOp.LoopNext } }
        .LoopEnd { quote { sem.StepOp.LoopEnd } }
        .ReturnVal { quote { sem.StepOp.ReturnVal } }
        .JumpRel { quote { sem.StepOp.JumpRel } }
        .ThrowVal { quote { sem.StepOp.ThrowVal } }
    }
}

HeliosStep(g: &Gen, st: &sem.Step): Code {
    op := HeliosStepOp(st.op)
    result := HeliosVal(st.result)
    a0 := HeliosVal(st.args[0])
    a1 := HeliosVal(st.args[1])
    a2 := HeliosVal(st.args[2])
    a3 := HeliosVal(st.args[3])
    name := g.Str(st.name)
    return quote {
        sem.Step(case_id: $(st.case_id), op: $op, result: $result,
            args: [$a0, $a1, $a2, $a3], arg_count: $(st.arg_count), name: $name,
            imm: $(st.imm), effects: $(st.effects))
    }
}

HeliosCase(g: &Gen, c: &sem.CaseRec): Code {
    name := g.Str(c.name)
    return quote {
        sem.CaseRec(name: $name, is_ic: $(c.is_ic), feedback: $(c.feedback), has_effect: $(c.has_effect),
            last_collect_step: $(c.last_collect_step), effects: $(c.effects), terminated: $(c.terminated))
    }
}

HeliosRows(g: mut Gen, a: &Arena, op: ops.Op, s: &sem.Sem) {
    name := ops.OpName(op)
    cases_name := g.Ident(Join2(a, name, "Cases"))
    steps_name := g.Ident(Join2(a, name, "Steps"))
    effects_name := g.Ident(Join2(a, name, "Effects"))
    nvals_name := g.Ident(Join2(a, name, "ValueCount"))
    cases := s.Cases()
    steps := s.Steps()
    effects := s.TotalEffects()
    if op == ops.Op.Return {
        // The Helios driver owns frame termination and inlined return edges.
        row := ops.OpMetaOf(op)
        if cases.Len() != 1 || cases[0].feedback != sem.FbNone || steps.Len() != 1 ||
            steps[0].op != sem.StepOp.ReturnVal || steps[0].arg_count != 1 ||
            !steps[0].args[0].is_operand || steps[0].args[0].operand != 0 ||
            row.operand_count != 1 || row.operands[0] != sem.OperandKind.Reg || row.write_mask != 0 ||
            effects != sem.EffPure {
            g.Fail("Helios frame termination requires Return of its single register operand")
            return
        }
    }
    var case_code := quote {}
    for i in 0..cases.Len() {
        c := HeliosCase(&*g, &cases[i])
        case_code = if i == 0 { c } else { case_code.Then(quote { , $c }) }
    }
    var step_code := quote {}
    var top := 0
    for i in 0..steps.Len() {
        st := &steps[i]
        if int(st.result.id) > top {
            top = int(st.result.id)
        }
        for j in 0..int(st.arg_count) {
            if int(st.args[j].id) > top {
                top = int(st.args[j].id)
            }
        }
        code := HeliosStep(&*g, st)
        step_code = if i == 0 { code } else { step_code.Then(quote { , $code }) }
    }
    g.Emit(quote {
        /// The definition's cases in order, including each case's effects.
        export const $cases_name: []sem.CaseRec = [$case_code]
        /// The definition's recorded steps, including guards, typed values and effects.
        export const $steps_name: []sem.Step = [$step_code]
        /// The union of the definition's case and fallback effects.
        export const $effects_name: u32 = $(effects)
        /// One past the highest value id a step reads or defines.
        export const $nvals_name: int = $(top + 1)
    })
}

/// Emits the Helios SemData and Effects rows for every non-stub Spectrum op in `group` (`O12A`).
export SemData(g: mut Gen, group: int) {
    // INVARIANT X4: EvalArena runs only inside compile-time generators.
    a := EvalArena()
    var s := sem.Sem.New(a)
    var s2 := sem.Sem.New(a)
    for op in ops.AllOps {
        if ops.OpGroup(op) != group {
            continue
        }
        if !CheckDefCore(g, op, mut s, mut s2) {
            return
        }
        if s.CaseCount() == 0 {
            continue
        }
        HeliosRows(g, a, op, &s)
    }
    if group == ops.GroupControl {
        EmitLayer(g)
    }
}
