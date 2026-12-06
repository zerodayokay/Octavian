// Why: opcode definitions need strongly typed step-builder methods so invalid operand types, arities,
// or effect rules fail immediately at record time.
//
// What: Sem typed recorder methods (Guard*, AddI/SubI/MulI/..., Cmp*, Box*/Unbox*, Load*/Store*,
// Alloc*, CallJs, IcAttach, Param, CallRuntime, Jump, Return, Throw, Step).
//
// How: checks operand SemTypes with ExpectType, computes result types and effect masks, validates Jump
// targets and RtEffects lookups, and records steps via Sem.Record.

/// Guards that v is Int32 and returns unboxed Int32.
export Sem.GuardInt32(mut self, c: Case, v: Val): Val {
    self.ExpectType(v, SemType.Value, "X2 violation: GuardInt32 requires Value operand")
    a := [v]
    return self.Record(c, StepOp.GuardInt32, SemType.Int32, a[..], "", 0, EffPure, false)
}

/// Guards that v is Double and returns unboxed Double.
export Sem.GuardDouble(mut self, c: Case, v: Val): Val {
    self.ExpectType(v, SemType.Value, "X2 violation: GuardDouble requires Value operand")
    a := [v]
    return self.Record(c, StepOp.GuardDouble, SemType.Double, a[..], "", 0, EffPure, false)
}

/// Guards that v is Int32 or Double and returns Double.
export Sem.GuardNumber(mut self, c: Case, v: Val): Val {
    self.ExpectType(v, SemType.Value, "X2 violation: GuardNumber requires Value operand")
    a := [v]
    return self.Record(c, StepOp.GuardNumber, SemType.Double, a[..], "", 0, EffPure, false)
}

/// Guards that v is String and returns Str cage index.
export Sem.GuardString(mut self, c: Case, v: Val): Val {
    self.ExpectType(v, SemType.Value, "X2 violation: GuardString requires Value operand")
    a := [v]
    return self.Record(c, StepOp.GuardString, SemType.Str, a[..], "", 0, EffPure, false)
}

/// Guards that v is Object and returns Obj cage index.
export Sem.GuardObject(mut self, c: Case, v: Val): Val {
    self.ExpectType(v, SemType.Value, "X2 violation: GuardObject requires Value operand")
    a := [v]
    return self.Record(c, StepOp.GuardObject, SemType.Obj, a[..], "", 0, EffPure, false)
}

/// Guards that v is Symbol and returns Sym cage index.
export Sem.GuardSymbol(mut self, c: Case, v: Val): Val {
    self.ExpectType(v, SemType.Value, "X2 violation: GuardSymbol requires Value operand")
    a := [v]
    return self.Record(c, StepOp.GuardSymbol, SemType.Sym, a[..], "", 0, EffPure, false)
}

/// Guards that v is BigInt and returns Big cage index.
export Sem.GuardBigInt(mut self, c: Case, v: Val): Val {
    self.ExpectType(v, SemType.Value, "X2 violation: GuardBigInt requires Value operand")
    a := [v]
    return self.Record(c, StepOp.GuardBigInt, SemType.Big, a[..], "", 0, EffPure, false)
}

/// Guards that object o has shape id shape.
export Sem.GuardShape(mut self, c: Case, o: Val, shape: Val): Val {
    self.ExpectType(o, SemType.Obj, "X2 violation: GuardShape requires Obj receiver")
    if shape.ty != SemType.Shape && shape.ty != SemType.IcParam {
        self.SetError("X2 violation: GuardShape requires Shape or IcParam shape operand")
    }
    a := [o, shape]
    return self.Record(c, StepOp.GuardShape, SemType.Obj, a[..], "", 0, EffReads, false)
}

/// Guards that object o has an elements kind matching kinds mask.
export Sem.GuardElemsKind(mut self, c: Case, o: Val, kinds: Val): Val {
    self.ExpectType(o, SemType.Obj, "X2 violation: GuardElemsKind requires Obj receiver")
    if kinds.ty != SemType.Word && kinds.ty != SemType.IcParam {
        self.SetError("X2 violation: GuardElemsKind requires Word or IcParam kinds operand")
    }
    a := [o, kinds]
    return self.Record(c, StepOp.GuardElemsKind, SemType.Obj, a[..], "", 0, EffReads, false)
}

/// Guards that shape lies in BrandSlot native class range [lo, hi].
export Sem.GuardBrandRange(mut self, c: Case, shape: Val, lo: Val, hi: Val): Val {
    if shape.ty != SemType.Shape {
        self.SetError("X2 violation: GuardBrandRange requires Shape operand")
    }
    if lo.ty != SemType.IcParam && lo.ty != SemType.Word {
        self.SetError("X2 violation: GuardBrandRange requires IcParam or Word lo operand")
    }
    if hi.ty != SemType.IcParam && hi.ty != SemType.Word {
        self.SetError("X2 violation: GuardBrandRange requires IcParam or Word hi operand")
    }
    a := [shape, lo, hi]
    return self.Record(c, StepOp.GuardBrandRange, SemType.Bool, a[..], "", 0, EffPure, false)
}

/// Guards that index idx is in bounds of length len.
export Sem.GuardInBounds(mut self, c: Case, idx: Val, len: Val): Val {
    self.ExpectType(idx, SemType.Int32, "X2 violation: GuardInBounds requires Int32 index")
    self.ExpectType(len, SemType.Int32, "X2 violation: GuardInBounds requires Int32 length")
    a := [idx, len]
    return self.Record(c, StepOp.GuardInBounds, SemType.Int32, a[..], "", 0, EffPure, false)
}

/// Guards that realm validity cell is intact.
export Sem.GuardValid(mut self, c: Case, sel: RealmSel, cell: Val) {
    if cell.ty != SemType.Shape && cell.ty != SemType.IcParam && cell.ty != SemType.Word {
        self.SetError("X2 violation: GuardValid requires Shape, IcParam, or Word cell operand")
    }
    a := [cell]
    s_imm: i64 = if sel == RealmSel.Current { 0 } else { 1 }
    _ = self.Record(c, StepOp.GuardValid, SemType.Bool, a[..], "", s_imm, EffReads, false)
}

/// Guards that boolean condition b is true.
export Sem.GuardTrue(mut self, c: Case, b: Val) {
    self.ExpectType(b, SemType.Bool, "X2 violation: GuardTrue requires Bool operand")
    a := [b]
    _ = self.Record(c, StepOp.GuardTrue, SemType.Bool, a[..], "", 0, EffPure, false)
}

/// Guards that boolean condition b is false.
export Sem.GuardFalse(mut self, c: Case, b: Val) {
    self.ExpectType(b, SemType.Bool, "X2 violation: GuardFalse requires Bool operand")
    a := [b]
    _ = self.Record(c, StepOp.GuardFalse, SemType.Bool, a[..], "", 0, EffPure, false)
}

/// Guards that value v is undefined.
export Sem.GuardUndefined(mut self, c: Case, v: Val) {
    self.ExpectType(v, SemType.Value, "X2 violation: GuardUndefined requires Value operand")
    a := [v]
    _ = self.Record(c, StepOp.GuardUndefined, SemType.Bool, a[..], "", 0, EffPure, false)
}

/// Guards that value v is null.
export Sem.GuardNull(mut self, c: Case, v: Val) {
    self.ExpectType(v, SemType.Value, "X2 violation: GuardNull requires Value operand")
    a := [v]
    _ = self.Record(c, StepOp.GuardNull, SemType.Bool, a[..], "", 0, EffPure, false)
}

/// Guards that value v is undefined or null.
export Sem.GuardNullish(mut self, c: Case, v: Val) {
    self.ExpectType(v, SemType.Value, "X2 violation: GuardNullish requires Value operand")
    a := [v]
    _ = self.Record(c, StepOp.GuardNullish, SemType.Bool, a[..], "", 0, EffPure, false)
}

/// Guards that a and b are identical.
export Sem.GuardSame(mut self, c: Case, a: Val, b: Val) {
    if a.ty != b.ty {
        self.SetError("X2 violation: GuardSame requires matching operand types")
    }
    args := [a, b]
    _ = self.Record(c, StepOp.GuardSame, SemType.Bool, args[..], "", 0, EffPure, false)
}

/// Guards that v is a boolean Value word.
export Sem.GuardBool(mut self, c: Case, v: Val): Val {
    self.ExpectType(v, SemType.Value, "X2 violation: GuardBool requires Value operand")
    a := [v]
    return self.Record(c, StepOp.GuardBool, SemType.Bool, a[..], "", 0, EffPure, false)
}

/// Records an Int32 overflow-checked or bitwise binary step (validating Int32 binary family).
export Sem.BinInt32(mut self, c: Case, op: StepOp, a: Val, b: Val): Val {
    ok := match op {
        StepOp.AddOverflow { true }
        StepOp.SubOverflow { true }
        StepOp.MulOverflow { true }
        StepOp.DivExact { true }
        StepOp.ModInt { true }
        StepOp.BitAnd { true }
        StepOp.BitOr { true }
        StepOp.BitXor { true }
        StepOp.Shl { true }
        StepOp.Sar { true }
        StepOp.Shr { true }
        _ { false }
    }
    if !ok {
        self.SetError("X2 violation: StepOp is not a binary Int32 operation")
    }
    self.ExpectType(a, SemType.Int32, "X2 violation: BinInt32 requires Int32 lhs")
    self.ExpectType(b, SemType.Int32, "X2 violation: BinInt32 requires Int32 rhs")
    args := [a, b]
    return self.Record(c, op, SemType.Int32, args[..], "", 0, EffPure, false)
}

/// Records an Int32 unary step (validating Int32 unary family).
export Sem.UnInt32(mut self, c: Case, op: StepOp, a: Val): Val {
    ok := match op {
        StepOp.NegOverflow { true }
        StepOp.BitNot { true }
        StepOp.IncOverflow { true }
        StepOp.DecOverflow { true }
        _ { false }
    }
    if !ok {
        self.SetError("X2 violation: StepOp is not a unary Int32 operation")
    }
    self.ExpectType(a, SemType.Int32, "X2 violation: UnInt32 requires Int32 operand")
    args := [a]
    return self.Record(c, op, SemType.Int32, args[..], "", 0, EffPure, false)
}

/// Records an Int32 comparison step producing Bool (validating Int32 comparison family).
export Sem.CmpInt32(mut self, c: Case, op: StepOp, a: Val, b: Val): Val {
    ok := match op {
        StepOp.CmpEqI { true }
        StepOp.CmpNeI { true }
        StepOp.CmpLtI { true }
        StepOp.CmpLeI { true }
        StepOp.CmpGtI { true }
        StepOp.CmpGeI { true }
        _ { false }
    }
    if !ok {
        self.SetError("X2 violation: StepOp is not an Int32 comparison")
    }
    self.ExpectType(a, SemType.Int32, "X2 violation: CmpInt32 requires Int32 lhs")
    self.ExpectType(b, SemType.Int32, "X2 violation: CmpInt32 requires Int32 rhs")
    args := [a, b]
    return self.Record(c, op, SemType.Bool, args[..], "", 0, EffPure, false)
}

/// Records a Double binary step (validating Double binary family).
export Sem.BinDouble(mut self, c: Case, op: StepOp, a: Val, b: Val): Val {
    ok := match op {
        StepOp.AddF { true }
        StepOp.SubF { true }
        StepOp.MulF { true }
        StepOp.DivF { true }
        StepOp.ModF { true }
        StepOp.ExpF { true }
        _ { false }
    }
    if !ok {
        self.SetError("X2 violation: StepOp is not a binary Double operation")
    }
    self.ExpectType(a, SemType.Double, "X2 violation: BinDouble requires Double lhs")
    self.ExpectType(b, SemType.Double, "X2 violation: BinDouble requires Double rhs")
    args := [a, b]
    return self.Record(c, op, SemType.Double, args[..], "", 0, EffPure, false)
}

/// Records a Double unary step (validating Double unary family).
export Sem.UnDouble(mut self, c: Case, op: StepOp, a: Val): Val {
    ok := match op {
        StepOp.NegF { true }
        StepOp.IncF { true }
        StepOp.DecF { true }
        _ { false }
    }
    if !ok {
        self.SetError("X2 violation: StepOp is not a unary Double operation")
    }
    self.ExpectType(a, SemType.Double, "X2 violation: UnDouble requires Double operand")
    args := [a]
    return self.Record(c, op, SemType.Double, args[..], "", 0, EffPure, false)
}

/// Records a Double comparison step producing Bool (validating Double comparison family).
export Sem.CmpDouble(mut self, c: Case, op: StepOp, a: Val, b: Val): Val {
    ok := match op {
        StepOp.CmpEqF { true }
        StepOp.CmpNeF { true }
        StepOp.CmpLtF { true }
        StepOp.CmpLeF { true }
        StepOp.CmpGtF { true }
        StepOp.CmpGeF { true }
        _ { false }
    }
    if !ok {
        self.SetError("X2 violation: StepOp is not a Double comparison")
    }
    self.ExpectType(a, SemType.Double, "X2 violation: CmpDouble requires Double lhs")
    self.ExpectType(b, SemType.Double, "X2 violation: CmpDouble requires Double rhs")
    args := [a, b]
    return self.Record(c, op, SemType.Bool, args[..], "", 0, EffPure, false)
}

/// Records a Bool comparison step (CmpEqB / CmpNeB) producing Bool.
export Sem.CmpBool(mut self, c: Case, op: StepOp, a: Val, b: Val): Val {
    if op != StepOp.CmpEqB && op != StepOp.CmpNeB {
        self.SetError("X2 violation: StepOp is not a Bool comparison")
    }
    self.ExpectType(a, SemType.Bool, "X2 violation: CmpBool requires Bool lhs")
    self.ExpectType(b, SemType.Bool, "X2 violation: CmpBool requires Bool rhs")
    args := [a, b]
    return self.Record(c, op, SemType.Bool, args[..], "", 0, EffPure, false)
}

/// Negates a Bool value (logical NOT).
export Sem.NotBool(mut self, c: Case, a: Val): Val {
    self.ExpectType(a, SemType.Bool, "X2 violation: NotBool requires Bool operand")
    args := [a]
    return self.Record(c, StepOp.NotBool, SemType.Bool, args[..], "", 0, EffPure, false)
}

/// Converts Double to Int32 using modular ToInt32F.
export Sem.ToInt32F(mut self, c: Case, a: Val): Val {
    self.ExpectType(a, SemType.Double, "X2 violation: ToInt32F requires Double operand")
    args := [a]
    return self.Record(c, StepOp.ToInt32F, SemType.Int32, args[..], "", 0, EffPure, false)
}

/// Widens Int32 to Double.
export Sem.Int32ToF(mut self, c: Case, a: Val): Val {
    self.ExpectType(a, SemType.Int32, "X2 violation: Int32ToF requires Int32 operand")
    args := [a]
    return self.Record(c, StepOp.Int32ToF, SemType.Double, args[..], "", 0, EffPure, false)
}

/// Boxes an Int32 into a Value word.
export Sem.BoxInt32(mut self, c: Case, a: Val): Val {
    self.ExpectType(a, SemType.Int32, "X2 violation: BoxInt32 requires Int32 operand")
    args := [a]
    return self.Record(c, StepOp.BoxInt32, SemType.Value, args[..], "", 0, EffPure, false)
}

/// Boxes a u32 Word into a Value word (Int32 if <= MAX_I32, else Double).
export Sem.BoxUint32(mut self, c: Case, a: Val): Val {
    self.ExpectType(a, SemType.Word, "X2 violation: BoxUint32 requires Word operand")
    args := [a]
    return self.Record(c, StepOp.BoxUint32, SemType.Value, args[..], "", 0, EffPure, false)
}

/// Boxes a Double into a Value word (canonicalizing NaN per V1).
export Sem.BoxDouble(mut self, c: Case, a: Val): Val {
    self.ExpectType(a, SemType.Double, "X2 violation: BoxDouble requires Double operand")
    args := [a]
    return self.Record(c, StepOp.BoxDouble, SemType.Value, args[..], "", 0, EffPure, false)
}

/// Boxes a Bool into a True/False Value word.
export Sem.BoxBool(mut self, c: Case, a: Val): Val {
    self.ExpectType(a, SemType.Bool, "X2 violation: BoxBool requires Bool operand")
    args := [a]
    return self.Record(c, StepOp.BoxBool, SemType.Value, args[..], "", 0, EffPure, false)
}

/// Boxes an Obj cage index into an Object Value word.
export Sem.BoxObj(mut self, c: Case, a: Val): Val {
    self.ExpectType(a, SemType.Obj, "X2 violation: BoxObj requires Obj operand")
    args := [a]
    return self.Record(c, StepOp.BoxObj, SemType.Value, args[..], "", 0, EffPure, false)
}

/// Boxes a Str cage index into a String Value word.
export Sem.BoxStr(mut self, c: Case, a: Val): Val {
    self.ExpectType(a, SemType.Str, "X2 violation: BoxStr requires Str operand")
    args := [a]
    return self.Record(c, StepOp.BoxStr, SemType.Value, args[..], "", 0, EffPure, false)
}

/// Boxes a Sym cage index into a Symbol Value word.
export Sem.BoxSym(mut self, c: Case, a: Val): Val {
    self.ExpectType(a, SemType.Sym, "X2 violation: BoxSym requires Sym operand")
    args := [a]
    return self.Record(c, StepOp.BoxSym, SemType.Value, args[..], "", 0, EffPure, false)
}

/// Boxes a Big cage index into a BigInt Value word.
export Sem.BoxBig(mut self, c: Case, a: Val): Val {
    self.ExpectType(a, SemType.Big, "X2 violation: BoxBig requires Big operand")
    args := [a]
    return self.Record(c, StepOp.BoxBig, SemType.Value, args[..], "", 0, EffPure, false)
}

/// Produces a Value constant or special step (Undefined, Null, TrueVal, FalseVal, ConstVal, MovVal, TypeOfVal).
export Sem.ValueStep(mut self, c: Case, op: StepOp, args: []Val): Val {
    match op {
        StepOp.Undefined {
            _ = self.ExpectArgs(args, 0, "X2 violation: Undefined takes 0 arguments")
        }
        StepOp.Null {
            _ = self.ExpectArgs(args, 0, "X2 violation: Null takes 0 arguments")
        }
        StepOp.TrueVal {
            _ = self.ExpectArgs(args, 0, "X2 violation: TrueVal takes 0 arguments")
        }
        StepOp.FalseVal {
            _ = self.ExpectArgs(args, 0, "X2 violation: FalseVal takes 0 arguments")
        }
        StepOp.ConstVal {
            if self.ExpectArgs(args, 1, "X2 violation: ConstVal requires 1 Value argument") {
                self.ExpectType(args[0], SemType.Value, "X2 violation: ConstVal requires Value argument")
            }
        }
        StepOp.MovVal {
            if self.ExpectArgs(args, 1, "X2 violation: MovVal requires 1 Value argument") {
                self.ExpectType(args[0], SemType.Value, "X2 violation: MovVal requires Value argument")
            }
        }
        StepOp.TypeOfVal {
            if self.ExpectArgs(args, 1, "X2 violation: TypeOfVal requires 1 Value argument") {
                self.ExpectType(args[0], SemType.Value, "X2 violation: TypeOfVal requires Value argument")
            }
        }
        _ {
            self.SetError("X2 violation: StepOp is not a ValueStep")
        }
    }
    return self.Record(c, op, SemType.Value, args, "", 0, EffPure, false)
}

/// Computes ToBoolean on a Value word, producing Bool (fails case on ReadCell).
export Sem.ToBool(mut self, c: Case, v: Val): Val {
    self.ExpectType(v, SemType.Value, "X2 violation: ToBool requires Value operand")
    args := [v]
    return self.Record(c, StepOp.ToBoolVal, SemType.Bool, args[..], "", 0, EffPure, false)
}

/// Loads an object's shape id.
export Sem.LoadShape(mut self, c: Case, o: Val): Val {
    self.ExpectType(o, SemType.Obj, "X2 violation: LoadShape requires Obj receiver")
    args := [o]
    return self.Record(c, StepOp.LoadShape, SemType.Shape, args[..], "", 0, EffReads, false)
}

/// Loads the prototype object of shape resolved in the current realm (S3).
export Sem.LoadProtoOf(mut self, c: Case, shape: Val): Val {
    if shape.ty != SemType.Shape && shape.ty != SemType.IcParam {
        self.SetError("X2 violation: LoadProtoOf requires Shape or IcParam")
    }
    args := [shape]
    return self.Record(c, StepOp.LoadProtoOf, SemType.Obj, args[..], "", 0, EffReads, false)
}

/// Walks d prototype hops from guarded receiver shape to holder object.
export Sem.LoadProtoHops(mut self, c: Case, shape: Val, hops: Val): Val {
    if shape.ty != SemType.Shape && shape.ty != SemType.IcParam {
        self.SetError("X2 violation: LoadProtoHops requires Shape or IcParam")
    }
    if hops.ty != SemType.IcParam && hops.ty != SemType.Word {
        self.SetError("X2 violation: LoadProtoHops requires IcParam or Word hop count")
    }
    args := [shape, hops]
    return self.Record(c, StepOp.LoadProtoHops, SemType.Obj, args[..], "", 0, EffReads, false)
}

/// Loads an object's inline slot at offset off.
export Sem.LoadSlot(mut self, c: Case, o: Val, off: Val): Val {
    self.ExpectType(o, SemType.Obj, "X2 violation: LoadSlot requires Obj receiver")
    if off.ty != SemType.IcParam && off.ty != SemType.Word {
        self.SetError("X2 violation: LoadSlot requires IcParam or Word offset")
    }
    args := [o, off]
    return self.Record(c, StepOp.LoadSlot, SemType.Value, args[..], "", 0, EffReads, false)
}

/// Loads an object's overflow slot at offset off.
export Sem.LoadOverflow(mut self, c: Case, o: Val, off: Val): Val {
    self.ExpectType(o, SemType.Obj, "X2 violation: LoadOverflow requires Obj receiver")
    if off.ty != SemType.IcParam && off.ty != SemType.Word {
        self.SetError("X2 violation: LoadOverflow requires IcParam or Word offset")
    }
    args := [o, off]
    return self.Record(c, StepOp.LoadOverflow, SemType.Value, args[..], "", 0, EffReads, false)
}

/// Stores v into an object's inline slot at offset off.
export Sem.StoreSlot(mut self, c: Case, o: Val, off: Val, v: Val): Val {
    self.ExpectType(o, SemType.Obj, "X2 violation: StoreSlot requires Obj receiver")
    if off.ty != SemType.IcParam && off.ty != SemType.Word {
        self.SetError("X2 violation: StoreSlot requires IcParam or Word offset")
    }
    self.ExpectType(v, SemType.Value, "X2 violation: StoreSlot requires Value payload")
    args := [o, off, v]
    return self.Record(c, StepOp.StoreSlot, SemType.Value, args[..], "", 0, EffWrites, false)
}

/// Stores v into an object's overflow slot at offset off.
export Sem.StoreOverflow(mut self, c: Case, o: Val, off: Val, v: Val): Val {
    self.ExpectType(o, SemType.Obj, "X2 violation: StoreOverflow requires Obj receiver")
    if off.ty != SemType.IcParam && off.ty != SemType.Word {
        self.SetError("X2 violation: StoreOverflow requires IcParam or Word offset")
    }
    self.ExpectType(v, SemType.Value, "X2 violation: StoreOverflow requires Value payload")
    args := [o, off, v]
    return self.Record(c, StepOp.StoreOverflow, SemType.Value, args[..], "", 0, EffWrites, false)
}

/// Updates an object's shape id after an add-property transition.
export Sem.SetShape(mut self, c: Case, o: Val, shape: Val): Val {
    self.ExpectType(o, SemType.Obj, "X2 violation: SetShape requires Obj receiver")
    if shape.ty != SemType.Shape && shape.ty != SemType.IcParam {
        self.SetError("X2 violation: SetShape requires Shape or IcParam")
    }
    args := [o, shape]
    return self.Record(c, StepOp.SetShape, SemType.Obj, args[..], "", 0, EffWrites, false)
}

/// Loads an object's elements storage.
export Sem.LoadElems(mut self, c: Case, o: Val): Val {
    self.ExpectType(o, SemType.Obj, "X2 violation: LoadElems requires Obj receiver")
    args := [o]
    return self.Record(c, StepOp.LoadElems, SemType.Elems, args[..], "", 0, EffReads, false)
}

/// Loads the length of elements or string.
export Sem.LoadLength(mut self, c: Case, e: Val): Val {
    if e.ty != SemType.Elems && e.ty != SemType.Str {
        self.SetError("X2 violation: LoadLength requires Elems or Str operand")
    }
    args := [e]
    return self.Record(c, StepOp.LoadLength, SemType.Int32, args[..], "", 0, EffReads, false)
}

/// Loads a dense element at index idx.
export Sem.LoadElem(mut self, c: Case, e: Val, idx: Val): Val {
    self.ExpectType(e, SemType.Elems, "X2 violation: LoadElem requires Elems receiver")
    self.ExpectType(idx, SemType.Int32, "X2 violation: LoadElem requires Int32 index")
    args := [e, idx]
    return self.Record(c, StepOp.LoadElem, SemType.Value, args[..], "", 0, EffReads, false)
}

/// Stores a dense element v at index idx.
export Sem.StoreElem(mut self, c: Case, e: Val, idx: Val, v: Val): Val {
    self.ExpectType(e, SemType.Elems, "X2 violation: StoreElem requires Elems receiver")
    self.ExpectType(idx, SemType.Int32, "X2 violation: StoreElem requires Int32 index")
    self.ExpectType(v, SemType.Value, "X2 violation: StoreElem requires Value payload")
    args := [e, idx, v]
    return self.Record(c, StepOp.StoreElem, SemType.Value, args[..], "", 0, EffWrites, false)
}

/// Loads a dictionary shape's version word (S7).
export Sem.LoadDictVersion(mut self, c: Case, o: Val): Val {
    self.ExpectType(o, SemType.Obj, "X2 violation: LoadDictVersion requires Obj receiver")
    args := [o]
    return self.Record(c, StepOp.LoadDictVersion, SemType.Word, args[..], "", 0, EffReads, false)
}

/// Loads a function object's code-table index.
export Sem.LoadCodeIndex(mut self, c: Case, fn_obj: Val): Val {
    self.ExpectType(fn_obj, SemType.Obj, "X2 violation: LoadCodeIndex requires Obj function operand")
    args := [fn_obj]
    return self.Record(c, StepOp.LoadCodeIndex, SemType.Word, args[..], "", 0, EffReads, false)
}

/// Loads the running function object (frame cell 5): a Value, always a function, never the hole.
export Sem.LoadCallee(mut self, c: Case): Val {
    var empty: [0]Val = []
    return self.Record(c, StepOp.LoadCallee, SemType.Value, empty[..], "", 0, EffReads, false)
}

/// Loads a BrandSlot native member word at byte offset.
export Sem.LoadMember(mut self, c: Case, o: Val, off: Val): Val {
    self.ExpectType(o, SemType.Obj, "X2 violation: LoadMember requires Obj receiver")
    if off.ty != SemType.IcParam && off.ty != SemType.Word {
        self.SetError("X2 violation: LoadMember requires IcParam or Word offset")
    }
    args := [o, off]
    return self.Record(c, StepOp.LoadMember, SemType.Value, args[..], "", 0, EffReads, false)
}

/// Stores v into a BrandSlot native member word at byte offset with barrier.
export Sem.StoreMember(mut self, c: Case, o: Val, off: Val, v: Val): Val {
    self.ExpectType(o, SemType.Obj, "X2 violation: StoreMember requires Obj receiver")
    if off.ty != SemType.IcParam && off.ty != SemType.Word {
        self.SetError("X2 violation: StoreMember requires IcParam or Word offset")
    }
    self.ExpectType(v, SemType.Value, "X2 violation: StoreMember requires Value payload")
    args := [o, off, v]
    return self.Record(c, StepOp.StoreMember, SemType.Value, args[..], "", 0, EffWrites, false)
}

/// Allocates an ordinary object with shape and inline capacity (EffAlloc | EffMayCollect).
export Sem.AllocObject(mut self, c: Case, shape: Val, cap: Val): Val {
    if shape.ty != SemType.Shape && shape.ty != SemType.IcParam {
        self.SetError("X2 violation: AllocObject requires Shape or IcParam")
    }
    if cap.ty != SemType.Word && cap.ty != SemType.Int32 {
        self.SetError("X2 violation: AllocObject requires Word or Int32 capacity")
    }
    args := [shape, cap]
    return self.Record(c, StepOp.AllocObject, SemType.Obj, args[..], "", 0, EffAlloc | EffMayCollect, false)
}

/// Allocates an array object with elements kind and length (EffAlloc | EffMayCollect).
export Sem.AllocArray(mut self, c: Case, kind: Val, len: Val): Val {
    if kind.ty != SemType.Word && kind.ty != SemType.Int32 {
        self.SetError("X2 violation: AllocArray requires Word or Int32 kind")
    }
    self.ExpectType(len, SemType.Int32, "X2 violation: AllocArray requires Int32 length")
    args := [kind, len]
    return self.Record(c, StepOp.AllocArray, SemType.Obj, args[..], "", 0, EffAlloc | EffMayCollect, false)
}

/// Allocates a closure cell with initial Value (EffAlloc | EffMayCollect).
export Sem.AllocCell(mut self, c: Case, init_val: Val): Val {
    self.ExpectType(init_val, SemType.Value, "X2 violation: AllocCell requires Value initial payload")
    args := [init_val]
    return self.Record(c, StepOp.AllocCell, SemType.Obj, args[..], "", 0, EffAlloc | EffMayCollect, false)
}

/// Reads the cached UTF-16 length of string s.
export Sem.StrLen16(mut self, c: Case, s: Val): Val {
    self.ExpectType(s, SemType.Str, "X2 violation: StrLen16 requires Str operand")
    args := [s]
    return self.Record(c, StepOp.StrLen16, SemType.Int32, args[..], "", 0, EffReads, false)
}

/// Reads a single byte at index idx of an ASCII string (T1).
export Sem.StrByteAt(mut self, c: Case, s: Val, idx: Val): Val {
    self.ExpectType(s, SemType.Str, "X2 violation: StrByteAt requires Str operand")
    self.ExpectType(idx, SemType.Int32, "X2 violation: StrByteAt requires Int32 index")
    args := [s, idx]
    return self.Record(c, StepOp.StrByteAt, SemType.Int32, args[..], "", 0, EffReads, false)
}

/// Tests whether string s is ASCII-only.
export Sem.StrIsAscii(mut self, c: Case, s: Val): Val {
    self.ExpectType(s, SemType.Str, "X2 violation: StrIsAscii requires Str operand")
    args := [s]
    return self.Record(c, StepOp.StrIsAscii, SemType.Bool, args[..], "", 0, EffReads, false)
}

/// Loads an intrinsic object from cx.realm by intrinsic number.
export Sem.Intrinsic(mut self, c: Case, num: Val): Val {
    if num.ty != SemType.Word && num.ty != SemType.IcParam {
        self.SetError("X2 violation: Intrinsic requires Word or IcParam number")
    }
    args := [num]
    return self.Record(c, StepOp.Intrinsic, SemType.Obj, args[..], "", 0, EffReads, false)
}

/// Loads a realm validity cell word.
export Sem.ValidityCell(mut self, c: Case, cell_id: Val): Val {
    if cell_id.ty != SemType.Word && cell_id.ty != SemType.IcParam {
        self.SetError("X2 violation: ValidityCell requires Word or IcParam id")
    }
    args := [cell_id]
    return self.Record(c, StepOp.ValidityCell, SemType.Word, args[..], "", 0, EffReads, false)
}

/// Invokes a JavaScript callable (EffScript).
export Sem.CallJs(mut self, c: Case, callee: Val, this_val: Val, args: []Val): Val {
    self.ExpectType(callee, SemType.Value, "X2 violation: CallJs requires Value callee")
    self.ExpectType(this_val, SemType.Value, "X2 violation: CallJs requires Value this")
    for a in args {
        self.ExpectType(a, SemType.Value, "X2 violation: CallJs requires Value arguments")
    }
    if args.Len() > 2 {
        self.SetError("X2 violation: CallJs accepts at most 2 arguments")
        return NullVal(SemType.Value, false)
    }
    if args.Len() == 0 {
        call_args := [callee, this_val]
        return self.Record(c, StepOp.CallJs, SemType.Value, call_args[..], "", 0, EffScript, false)
    }
    if args.Len() == 1 {
        call_args := [callee, this_val, args[0]]
        return self.Record(c, StepOp.CallJs, SemType.Value, call_args[..], "", 0, EffScript, false)
    }
    call_args := [callee, this_val, args[0], args[1]]
    return self.Record(c, StepOp.CallJs, SemType.Value, call_args[..], "", 0, EffScript, false)
}

/// Records an attach-time IC probe step.
export Sem.Attach(mut self, c: Case, what: AttachOp, args: []Val): Val {
    if !c.is_ic {
        self.SetError("Attach step allowed only in IcCase")
    }
    imm: i64 = match what {
        AttachOp.LookupOwn { 0 }
        AttachOp.RequireInlineData { 1 }
        AttachOp.ShapeOf { 2 }
        AttachOp.SlotOffset { 3 }
        AttachOp.RequireDenseElems { 4 }
        AttachOp.ElemsKindOf { 5 }
        AttachOp.LookupProto { 6 }
        AttachOp.RequireAbsent { 7 }
    }
    return self.Record(c, StepOp.AttachStep, SemType.Word, args, "", imm, EffPure, false)
}

/// Captures an attach-time value as an IC stub parameter constant (rejects reference types).
export Sem.Param(mut self, c: Case, v: Val): Val {
    if IsRefType(v.ty) {
        self.SetError("X14 violation: IC stub Param cannot hold a cage reference")
        return NullVal(SemType.IcParam, true)
    }
    args := [v]
    return self.Record(c, StepOp.ParamStep, SemType.IcParam, args[..], "", 0, EffPure, true)
}

/// Calls a static runtime function on Rt; effects are taken from RtEffects.
export Sem.CallRuntime(mut self, c: Case, name: str into self, args: []Val): Val {
    eff := LookupRtEffects(name) else {
        self.SetError("X2 violation: unknown Rt function in CallRuntime")
        return NullVal(SemType.Value, false)
    }
    return self.Record(c, StepOp.CallRuntime, SemType.Value, args, name, 0, eff, false)
}

Sem.StepBinInt32(mut self, c: Case, op: StepOp, args: []Val): Val {
    if !self.ExpectArgs(args, 2, "X2 violation: binary Int32 step requires 2 arguments") {
        return NullVal(SemType.Int32, false)
    }
    return self.BinInt32(c, op, args[0], args[1])
}

Sem.StepUnInt32(mut self, c: Case, op: StepOp, args: []Val): Val {
    if !self.ExpectArgs(args, 1, "X2 violation: unary Int32 step requires 1 argument") {
        return NullVal(SemType.Int32, false)
    }
    return self.UnInt32(c, op, args[0])
}

Sem.StepCmpInt32(mut self, c: Case, op: StepOp, args: []Val): Val {
    if !self.ExpectArgs(args, 2, "X2 violation: Int32 comparison requires 2 arguments") {
        return NullVal(SemType.Bool, false)
    }
    return self.CmpInt32(c, op, args[0], args[1])
}

Sem.StepBinDouble(mut self, c: Case, op: StepOp, args: []Val): Val {
    if !self.ExpectArgs(args, 2, "X2 violation: binary Double step requires 2 arguments") {
        return NullVal(SemType.Double, false)
    }
    return self.BinDouble(c, op, args[0], args[1])
}

Sem.StepUnDouble(mut self, c: Case, op: StepOp, args: []Val): Val {
    if !self.ExpectArgs(args, 1, "X2 violation: unary Double step requires 1 argument") {
        return NullVal(SemType.Double, false)
    }
    return self.UnDouble(c, op, args[0])
}

Sem.StepCmpDouble(mut self, c: Case, op: StepOp, args: []Val): Val {
    if !self.ExpectArgs(args, 2, "X2 violation: Double comparison requires 2 arguments") {
        return NullVal(SemType.Bool, false)
    }
    return self.CmpDouble(c, op, args[0], args[1])
}

Sem.StepCmpBool(mut self, c: Case, op: StepOp, args: []Val): Val {
    if !self.ExpectArgs(args, 2, "X2 violation: Bool comparison requires 2 arguments") {
        return NullVal(SemType.Bool, false)
    }
    return self.CmpBool(c, op, args[0], args[1])
}

/// Generic typed step dispatcher enforcing arity and SemType checks across StepOp.
export Sem.Step(mut self, c: Case, op: StepOp, args: []Val): Val {
    return match op {
        StepOp.GuardInt32 {
            if !self.ExpectArgs(args, 1, "X2 violation: GuardInt32 requires 1 argument") {
                return NullVal(SemType.Int32, false)
            }
            self.GuardInt32(c, args[0])
        }
        StepOp.GuardDouble {
            if !self.ExpectArgs(args, 1, "X2 violation: GuardDouble requires 1 argument") {
                return NullVal(SemType.Double, false)
            }
            self.GuardDouble(c, args[0])
        }
        StepOp.GuardNumber {
            if !self.ExpectArgs(args, 1, "X2 violation: GuardNumber requires 1 argument") {
                return NullVal(SemType.Double, false)
            }
            self.GuardNumber(c, args[0])
        }
        StepOp.GuardString {
            if !self.ExpectArgs(args, 1, "X2 violation: GuardString requires 1 argument") {
                return NullVal(SemType.Str, false)
            }
            self.GuardString(c, args[0])
        }
        StepOp.GuardObject {
            if !self.ExpectArgs(args, 1, "X2 violation: GuardObject requires 1 argument") {
                return NullVal(SemType.Obj, false)
            }
            self.GuardObject(c, args[0])
        }
        StepOp.GuardSymbol {
            if !self.ExpectArgs(args, 1, "X2 violation: GuardSymbol requires 1 argument") {
                return NullVal(SemType.Sym, false)
            }
            self.GuardSymbol(c, args[0])
        }
        StepOp.GuardBigInt {
            if !self.ExpectArgs(args, 1, "X2 violation: GuardBigInt requires 1 argument") {
                return NullVal(SemType.Big, false)
            }
            self.GuardBigInt(c, args[0])
        }
        StepOp.GuardShape {
            if !self.ExpectArgs(args, 2, "X2 violation: GuardShape requires 2 arguments") {
                return NullVal(SemType.Obj, false)
            }
            self.GuardShape(c, args[0], args[1])
        }
        StepOp.GuardElemsKind {
            if !self.ExpectArgs(args, 2, "X2 violation: GuardElemsKind requires 2 arguments") {
                return NullVal(SemType.Obj, false)
            }
            self.GuardElemsKind(c, args[0], args[1])
        }
        StepOp.GuardBrandRange {
            if !self.ExpectArgs(args, 3, "X2 violation: GuardBrandRange requires 3 arguments") {
                return NullVal(SemType.Bool, false)
            }
            self.GuardBrandRange(c, args[0], args[1], args[2])
        }
        StepOp.GuardInBounds {
            if !self.ExpectArgs(args, 2, "X2 violation: GuardInBounds requires 2 arguments") {
                return NullVal(SemType.Int32, false)
            }
            self.GuardInBounds(c, args[0], args[1])
        }
        StepOp.GuardBool {
            if !self.ExpectArgs(args, 1, "X2 violation: GuardBool requires 1 argument") {
                return NullVal(SemType.Bool, false)
            }
            self.GuardBool(c, args[0])
        }
        StepOp.AddOverflow { self.StepBinInt32(c, op, args) }
        StepOp.SubOverflow { self.StepBinInt32(c, op, args) }
        StepOp.MulOverflow { self.StepBinInt32(c, op, args) }
        StepOp.DivExact { self.StepBinInt32(c, op, args) }
        StepOp.ModInt { self.StepBinInt32(c, op, args) }
        StepOp.BitAnd { self.StepBinInt32(c, op, args) }
        StepOp.BitOr { self.StepBinInt32(c, op, args) }
        StepOp.BitXor { self.StepBinInt32(c, op, args) }
        StepOp.Shl { self.StepBinInt32(c, op, args) }
        StepOp.Sar { self.StepBinInt32(c, op, args) }
        StepOp.Shr { self.StepBinInt32(c, op, args) }
        StepOp.NegOverflow { self.StepUnInt32(c, op, args) }
        StepOp.BitNot { self.StepUnInt32(c, op, args) }
        StepOp.IncOverflow { self.StepUnInt32(c, op, args) }
        StepOp.DecOverflow { self.StepUnInt32(c, op, args) }
        StepOp.CmpEqI { self.StepCmpInt32(c, op, args) }
        StepOp.CmpNeI { self.StepCmpInt32(c, op, args) }
        StepOp.CmpLtI { self.StepCmpInt32(c, op, args) }
        StepOp.CmpLeI { self.StepCmpInt32(c, op, args) }
        StepOp.CmpGtI { self.StepCmpInt32(c, op, args) }
        StepOp.CmpGeI { self.StepCmpInt32(c, op, args) }
        StepOp.AddF { self.StepBinDouble(c, op, args) }
        StepOp.SubF { self.StepBinDouble(c, op, args) }
        StepOp.MulF { self.StepBinDouble(c, op, args) }
        StepOp.DivF { self.StepBinDouble(c, op, args) }
        StepOp.ModF { self.StepBinDouble(c, op, args) }
        StepOp.ExpF { self.StepBinDouble(c, op, args) }
        StepOp.NegF { self.StepUnDouble(c, op, args) }
        StepOp.IncF { self.StepUnDouble(c, op, args) }
        StepOp.DecF { self.StepUnDouble(c, op, args) }
        StepOp.CmpEqF { self.StepCmpDouble(c, op, args) }
        StepOp.CmpNeF { self.StepCmpDouble(c, op, args) }
        StepOp.CmpLtF { self.StepCmpDouble(c, op, args) }
        StepOp.CmpLeF { self.StepCmpDouble(c, op, args) }
        StepOp.CmpGtF { self.StepCmpDouble(c, op, args) }
        StepOp.CmpGeF { self.StepCmpDouble(c, op, args) }
        StepOp.CmpEqB { self.StepCmpBool(c, op, args) }
        StepOp.CmpNeB { self.StepCmpBool(c, op, args) }
        StepOp.NotBool {
            if !self.ExpectArgs(args, 1, "X2 violation: NotBool requires 1 argument") {
                return NullVal(SemType.Bool, false)
            }
            self.NotBool(c, args[0])
        }
        StepOp.ToInt32F {
            if !self.ExpectArgs(args, 1, "X2 violation: ToInt32F requires 1 argument") {
                return NullVal(SemType.Int32, false)
            }
            self.ToInt32F(c, args[0])
        }
        StepOp.Int32ToF {
            if !self.ExpectArgs(args, 1, "X2 violation: Int32ToF requires 1 argument") {
                return NullVal(SemType.Double, false)
            }
            self.Int32ToF(c, args[0])
        }
        StepOp.BoxInt32 {
            if !self.ExpectArgs(args, 1, "X2 violation: BoxInt32 requires 1 argument") {
                return NullVal(SemType.Value, false)
            }
            self.BoxInt32(c, args[0])
        }
        StepOp.BoxUint32 {
            if !self.ExpectArgs(args, 1, "X2 violation: BoxUint32 requires 1 argument") {
                return NullVal(SemType.Value, false)
            }
            self.BoxUint32(c, args[0])
        }
        StepOp.BoxDouble {
            if !self.ExpectArgs(args, 1, "X2 violation: BoxDouble requires 1 argument") {
                return NullVal(SemType.Value, false)
            }
            self.BoxDouble(c, args[0])
        }
        StepOp.BoxBool {
            if !self.ExpectArgs(args, 1, "X2 violation: BoxBool requires 1 argument") {
                return NullVal(SemType.Value, false)
            }
            self.BoxBool(c, args[0])
        }
        StepOp.BoxObj {
            if !self.ExpectArgs(args, 1, "X2 violation: BoxObj requires 1 argument") {
                return NullVal(SemType.Value, false)
            }
            self.BoxObj(c, args[0])
        }
        StepOp.BoxStr {
            if !self.ExpectArgs(args, 1, "X2 violation: BoxStr requires 1 argument") {
                return NullVal(SemType.Value, false)
            }
            self.BoxStr(c, args[0])
        }
        StepOp.BoxSym {
            if !self.ExpectArgs(args, 1, "X2 violation: BoxSym requires 1 argument") {
                return NullVal(SemType.Value, false)
            }
            self.BoxSym(c, args[0])
        }
        StepOp.BoxBig {
            if !self.ExpectArgs(args, 1, "X2 violation: BoxBig requires 1 argument") {
                return NullVal(SemType.Value, false)
            }
            self.BoxBig(c, args[0])
        }
        StepOp.Undefined { self.ValueStep(c, op, args) }
        StepOp.Null { self.ValueStep(c, op, args) }
        StepOp.TrueVal { self.ValueStep(c, op, args) }
        StepOp.FalseVal { self.ValueStep(c, op, args) }
        StepOp.ConstVal { self.ValueStep(c, op, args) }
        StepOp.MovVal { self.ValueStep(c, op, args) }
        StepOp.TypeOfVal { self.ValueStep(c, op, args) }
        StepOp.ToBoolVal {
            if !self.ExpectArgs(args, 1, "X2 violation: ToBoolVal requires 1 argument") {
                return NullVal(SemType.Bool, false)
            }
            self.ToBool(c, args[0])
        }
        StepOp.LoadShape {
            if !self.ExpectArgs(args, 1, "X2 violation: LoadShape requires 1 argument") {
                return NullVal(SemType.Shape, false)
            }
            self.LoadShape(c, args[0])
        }
        StepOp.LoadElems {
            if !self.ExpectArgs(args, 1, "X2 violation: LoadElems requires 1 argument") {
                return NullVal(SemType.Elems, false)
            }
            self.LoadElems(c, args[0])
        }
        StepOp.LoadLength {
            if !self.ExpectArgs(args, 1, "X2 violation: LoadLength requires 1 argument") {
                return NullVal(SemType.Int32, false)
            }
            self.LoadLength(c, args[0])
        }
        StepOp.LoadElem {
            if !self.ExpectArgs(args, 2, "X2 violation: LoadElem requires 2 arguments") {
                return NullVal(SemType.Value, false)
            }
            self.LoadElem(c, args[0], args[1])
        }
        StepOp.StoreElem {
            if !self.ExpectArgs(args, 3, "X2 violation: StoreElem requires 3 arguments") {
                return NullVal(SemType.Value, false)
            }
            self.StoreElem(c, args[0], args[1], args[2])
        }
        _ {
            self.SetError("X2 violation: use dedicated builder method for this StepOp")
            NullVal(SemType.Value, false)
        }
    }
}

/// Terminates a case by returning value v.
export Sem.Return(mut self, c: Case, v: Val) {
    self.ExpectType(v, SemType.Value, "X2 violation: Return requires Value operand")
    args := [v]
    _ = self.Record(c, StepOp.ReturnVal, SemType.Value, args[..], "", 0, EffPure, false)
    cid := Cast[int](c.id)
    if cid >= 0 && cid < self.case_list.Len() {
        cs := self.case_list.ItemsMut()
        cs[cid].terminated = true
    }
}

/// Terminates a case by jumping to the relative target at operand index target.
export Sem.Jump(mut self, c: Case, target: int) {
    if self.meta_set {
        if target < 0 || target >= Cast[int](self.op_meta.operand_count) || self.op_meta.operands[target] != OperandKind.Jump {
            self.SetError("X2 violation: Jump target does not name a Jump operand")
        }
    }
    var empty: [0]Val = []
    _ = self.Record(c, StepOp.JumpRel, SemType.Word, empty[..], "", Cast[i64](target), EffPure, false)
    cid := Cast[int](c.id)
    if cid >= 0 && cid < self.case_list.Len() {
        cs := self.case_list.ItemsMut()
        cs[cid].terminated = true
    }
}

/// Terminates a case by throwing value v (sets cx.pending and returns EXC).
export Sem.Throw(mut self, c: Case, v: Val) {
    self.ExpectType(v, SemType.Value, "X2 violation: Throw requires Value operand")
    args := [v]
    _ = self.Record(c, StepOp.ThrowVal, SemType.Value, args[..], "", 0, EffMayThrow, false)
    cid := Cast[int](c.id)
    if cid >= 0 && cid < self.case_list.Len() {
        cs := self.case_list.ItemsMut()
        cs[cid].terminated = true
    }
}
