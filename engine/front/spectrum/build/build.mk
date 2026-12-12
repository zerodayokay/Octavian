// Why: Spectrum consumers need a single exhaustive dispatcher mapping every Op variant to its Sem
// definition.
//
// What: Layer and Build.
//
// How: matches every ops.Op variant exhaustively to call the corresponding definition builder in
// spectrum.defs.*.

import spectrum.defs.arith
import spectrum.defs.builtins
import spectrum.defs.call
import spectrum.defs.compare
import spectrum.defs.control
import spectrum.defs.generator
import spectrum.defs.iteration
import spectrum.defs.module
import spectrum.defs.object
import spectrum.defs.property
import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + arith.Layer() + builtins.Layer() + call.Layer() + compare.Layer() + control.Layer() + generator.Layer() + iteration.Layer() + module.Layer() + object.Layer() + property.Layer()
}

/// Exhaustive dispatch from Op to its Spectrum definition.
export Build(s: mut sem.Sem, op: ops.Op) {
    match op {
        // defs/arith (25)
        ops.Op.Add { arith.Add(s) }
        ops.Op.Sub { arith.Sub(s) }
        ops.Op.Mul { arith.Mul(s) }
        ops.Op.Div { arith.Div(s) }
        ops.Op.Mod { arith.Mod(s) }
        ops.Op.Exp { arith.Exp(s) }
        ops.Op.BitAnd { arith.BitAnd(s) }
        ops.Op.BitOr { arith.BitOr(s) }
        ops.Op.BitXor { arith.BitXor(s) }
        ops.Op.Shl { arith.Shl(s) }
        ops.Op.Sar { arith.Sar(s) }
        ops.Op.Shr { arith.Shr(s) }
        ops.Op.Neg { arith.Neg(s) }
        ops.Op.BitNot { arith.BitNot(s) }
        ops.Op.Inc { arith.Inc(s) }
        ops.Op.Dec { arith.Dec(s) }
        ops.Op.ToNumber { arith.ToNumber(s) }
        ops.Op.ToNumeric { arith.ToNumeric(s) }
        ops.Op.ToString { arith.ToString(s) }
        ops.Op.ToPropertyKey { arith.ToPropertyKey(s) }
        ops.Op.Not { arith.Not(s) }
        ops.Op.TypeOf { arith.TypeOf(s) }
        ops.Op.AddImm { arith.AddImm(s) }
        ops.Op.SubImm { arith.SubImm(s) }
        ops.Op.ToObject { arith.ToObject(s) }

        // defs/compare (10)
        ops.Op.Eq { compare.Eq(s) }
        ops.Op.StrictEq { compare.StrictEq(s) }
        ops.Op.Ne { compare.Ne(s) }
        ops.Op.StrictNe { compare.StrictNe(s) }
        ops.Op.Lt { compare.Lt(s) }
        ops.Op.Le { compare.Le(s) }
        ops.Op.Gt { compare.Gt(s) }
        ops.Op.Ge { compare.Ge(s) }
        ops.Op.IsUndefOrNull { compare.IsUndefOrNull(s) }
        ops.Op.IsUndef { compare.IsUndef(s) }

        // defs/property (32)
        ops.Op.GetNamed { property.GetNamed(s) }
        ops.Op.SetNamed { property.SetNamed(s) }
        ops.Op.GetKeyed { property.GetKeyed(s) }
        ops.Op.SetKeyed { property.SetKeyed(s) }
        ops.Op.HasKeyed { property.HasKeyed(s) }
        ops.Op.DeleteKeyed { property.DeleteKeyed(s) }
        ops.Op.InstanceOf { property.InstanceOf(s) }
        ops.Op.In { property.In(s) }
        ops.Op.GetNamedOpt { property.GetNamedOpt(s) }
        ops.Op.DefineNamed { property.DefineNamed(s) }
        ops.Op.DefineKeyed { property.DefineKeyed(s) }
        ops.Op.DeleteNamed { property.DeleteNamed(s) }
        ops.Op.GetPrivate { property.GetPrivate(s) }
        ops.Op.SetPrivate { property.SetPrivate(s) }
        ops.Op.DefinePrivate { property.DefinePrivate(s) }
        ops.Op.HasPrivate { property.HasPrivate(s) }
        ops.Op.NewPrivateName { property.NewPrivateName(s) }
        ops.Op.LdSuperBase { property.LdSuperBase(s) }
        ops.Op.LdSuperConstructor { call.LdSuperConstructor(s) }
        ops.Op.GetSuper { property.GetSuper(s) }
        ops.Op.SetSuper { property.SetSuper(s) }
        ops.Op.GetSuperKeyed { property.GetSuperKeyed(s) }
        ops.Op.SetSuperKeyed { property.SetSuperKeyed(s) }
        ops.Op.GetGlobal { property.GetGlobal(s) }
        ops.Op.SetGlobal { property.SetGlobal(s) }
        ops.Op.TypeOfGlobal { property.TypeOfGlobal(s) }
        ops.Op.DeclareGlobals { property.DeclareGlobals(s) }
        ops.Op.LdName { property.LdName(s) }
        ops.Op.TypeOfName { property.TypeOfName(s) }
        ops.Op.DeleteName { property.DeleteName(s) }
        ops.Op.StName { property.StName(s) }
        ops.Op.PushWith { property.PushWith(s) }
        ops.Op.PushEvalScope { property.PushEvalScope(s) }
        ops.Op.PushStaticScope { property.PushStaticScope(s) }
        ops.Op.InitGlobalLexical { property.InitGlobalLexical(s) }
        ops.Op.DeleteGlobal { property.DeleteGlobal(s) }
        ops.Op.ResolveName { property.ResolveName(s) }
        ops.Op.LdResolvedName { property.LdResolvedName(s) }
        ops.Op.StResolvedName { property.StResolvedName(s) }
        ops.Op.InitEvalFunction { property.InitEvalFunction(s) }
        ops.Op.WithBaseObject { property.WithBaseObject(s) }

        // defs/control (29)
        ops.Op.Jmp { control.Jmp(s) }
        ops.Op.JmpTrue { control.JmpTrue(s) }
        ops.Op.JmpFalse { control.JmpFalse(s) }
        ops.Op.JmpNullish { control.JmpNullish(s) }
        ops.Op.Return { control.Return(s) }
        ops.Op.Throw { control.Throw(s) }
        ops.Op.LdConst { control.LdConst(s) }
        ops.Op.Mov { control.Mov(s) }
        ops.Op.LdUndef { control.LdUndef(s) }
        ops.Op.LdNull { control.LdNull(s) }
        ops.Op.LdTrue { control.LdTrue(s) }
        ops.Op.LdFalse { control.LdFalse(s) }
        ops.Op.LdHole { control.LdHole(s) }
        ops.Op.LdInt { control.LdInt(s) }
        ops.Op.JmpUndef { control.JmpUndef(s) }
        ops.Op.Loop { control.Loop(s) }
        ops.Op.SwitchInt { control.SwitchInt(s) }
        ops.Op.SwitchStr { control.SwitchStr(s) }
        ops.Op.ReThrow { control.ReThrow(s) }
        ops.Op.GetPending { control.GetPending(s) }
        ops.Op.SwitchCompletion { control.SwitchCompletion(s) }
        ops.Op.AddDisposable { control.AddDisposable(s) }
        ops.Op.DisposeResources { control.DisposeResources(s) }
        ops.Op.ThrowConstAssign { control.ThrowConstAssign(s) }
        ops.Op.ThrowTypeError { control.ThrowTypeError(s) }
        ops.Op.ThrowReferenceError { control.ThrowReferenceError(s) }
        ops.Op.Debugger { control.Debugger(s) }
        ops.Op.Break { control.Break(s) }
        ops.Op.Nop { control.Nop(s) }

        // defs/call (26)
        ops.Op.LdCapture { call.LdCapture(s) }
        ops.Op.LdCell { call.LdCell(s) }
        ops.Op.StCell { call.StCell(s) }
        ops.Op.LdCellChecked { call.LdCellChecked(s) }
        ops.Op.StCellChecked { call.StCellChecked(s) }
        ops.Op.NewCell { call.NewCell(s) }
        ops.Op.LdLocalCell { call.LdLocalCell(s) }
        ops.Op.StLocalCell { call.StLocalCell(s) }
        ops.Op.CheckTdz { call.CheckTdz(s) }
        ops.Op.CreateClosure { call.CreateClosure(s) }
        ops.Op.CreateArgs { call.CreateArgs(s) }
        ops.Op.CreateRest { call.CreateRest(s) }
        ops.Op.BindThis { call.BindThis(s) }
        ops.Op.CoerceThis { call.CoerceThis(s) }
        ops.Op.Call { call.Call(s) }
        ops.Op.CallUndefThis { call.CallUndefThis(s) }
        ops.Op.CallSpread { call.CallSpread(s) }
        ops.Op.New { call.New(s) }
        ops.Op.NewSpread { call.NewSpread(s) }
        ops.Op.SuperCall { call.SuperCall(s) }
        ops.Op.SuperCallSpread { call.SuperCallSpread(s) }
        ops.Op.CallIntrinsic { call.CallIntrinsic(s) }
        ops.Op.CallRuntime { call.CallRuntime(s) }
        ops.Op.LdCallee { call.LdCallee(s) }
        ops.Op.LdLocalCellChecked { call.LdLocalCellChecked(s) }
        ops.Op.StLocalCellChecked { call.StLocalCellChecked(s) }
        ops.Op.LdNewTarget { call.LdNewTarget(s) }
        ops.Op.CallEval { call.CallEval(s) }
        ops.Op.CallEvalSpread { call.CallEvalSpread(s) }

        // defs/object (15)
        ops.Op.NewObject { object.NewObject(s) }
        ops.Op.NewArray { object.NewArray(s) }
        ops.Op.NewArrayFromRun { object.NewArrayFromRun(s) }
        ops.Op.SpreadInto { object.SpreadInto(s) }
        ops.Op.CopyDataProps { object.CopyDataProps(s) }
        ops.Op.NewRegExp { object.NewRegExp(s) }
        ops.Op.GetTemplateObject { object.GetTemplateObject(s) }
        ops.Op.CreateClass { object.CreateClass(s) }
        ops.Op.DefineMethod { object.DefineMethod(s) }
        ops.Op.DefineGetter { object.DefineGetter(s) }
        ops.Op.DefineSetter { object.DefineSetter(s) }
        ops.Op.SetFunctionName { object.SetFunctionName(s) }
        ops.Op.CreateSharedStruct { object.CreateSharedStruct(s) }
        ops.Op.NewSharedStruct { object.NewSharedStruct(s) }
        ops.Op.SetProtoLiteral { object.SetProtoLiteral(s) }

        // defs/iteration (7)
        ops.Op.GetIterator { iteration.GetIterator(s) }
        ops.Op.GetAsyncIterator { iteration.GetAsyncIterator(s) }
        ops.Op.CheckIterResult { iteration.CheckIterResult(s) }
        ops.Op.IterNext { iteration.IterNext(s) }
        ops.Op.IterClose { iteration.IterClose(s) }
        ops.Op.IterCloseQuiet { iteration.IterCloseQuiet(s) }
        ops.Op.ForInPrepare { iteration.ForInPrepare(s) }
        ops.Op.ForInNext { iteration.ForInNext(s) }

        // defs/generator (6)
        ops.Op.GenStart { generator.GenStart(s) }
        ops.Op.YieldResult { generator.YieldResult(s) }
        ops.Op.Yield { generator.Yield(s) }
        ops.Op.Await { generator.Await(s) }
        ops.Op.GenResumeMode { generator.GenResumeMode(s) }
        ops.Op.AsyncReturn { generator.AsyncReturn(s) }
        ops.Op.AsyncThrow { generator.AsyncThrow(s) }

        // defs/module (4)
        ops.Op.LdModuleVar { module.LdModuleVar(s) }
        ops.Op.StModuleVar { module.StModuleVar(s) }
        ops.Op.ModuleBody { module.ModuleBody(s) }
        ops.Op.ImportMeta { module.ImportMeta(s) }
        ops.Op.DynamicImport { module.DynamicImport(s) }
    }
}
