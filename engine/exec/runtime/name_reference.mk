// Why: A getter, @@unscopables or the right-hand side can add or delete a
// binding between GetIdentifierReference, GetValue and PutValue.
// What: ResolveName, LdResolvedName, StResolvedName and single-use dynamic
// identifier operations, including a call with a with-object receiver.
// How: Save the exact environment record in the caller's traced register.
// A later read or write consults that record alone. No wrapper is allocated.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.word
import oct_object.prop

// The first two slots contain the current environment and its object or cell.
const BindingOuter: u64 = 2
const BindingValue: u64 = 3

enum BindingBase {
    Global
    Missing
    With
    EvalVars
    Static
}

enum BindingLookup {
    Normal
    Saved
    EvalFunction
}

// No GC words live here. A static binding's cell stays in traced slot one.
struct BindingInfo {
    base: BindingBase
    flags: u8
}

// ECMA-262 9.1.2.1 GetIdentifierReference steps 1-5. A saved reference
// bypasses HasBinding and must never fall through to an outer record.
SelectBinding(env: mut Env, t: &Temps, atom: u32, lookup: BindingLookup, info: mut BindingInfo): word.Value {
    saved := lookup == BindingLookup.Saved
    for word.IsObject(t.Load(&*env.vs, 0)) {
        kind := ReadDynEnvStep(env, t, 0, 1, BindingOuter) else {
            return InternalIn(env)
        }
        match kind {
            .With {
                // Function declarations create a binding in the caller's
                // variable environment without consulting with objects.
                if lookup == BindingLookup.EvalFunction {
                    t.Store(mut *env.vs, 0, t.Load(&*env.vs, BindingOuter))
                    continue
                }
                if !saved {
                    has := WithHasBinding(env, t, 1, atom)
                    if word.IsSentinel(has) {
                        return has
                    }
                    if has != word.True {
                        t.Store(mut *env.vs, 0, t.Load(&*env.vs, BindingOuter))
                        continue
                    }
                }
                info.base = BindingBase.With
                return word.Undefined
            }
            .EvalVars {
                if saved || EvalTableHas(env, t.Load(&*env.vs, 1), atom) {
                    info.base = BindingBase.EvalVars
                    return word.Undefined
                }
            }
            .Static {
                if hit := FindStaticBinding(env, word.RefIndex(t.Load(&*env.vs, 0)), atom) {
                    info.base = BindingBase.Static
                    info.flags = hit.flags
                    t.Store(mut *env.vs, 1, hit.cell_word)
                    return word.Undefined
                }
            }
        }
        if saved {
            return InternalIn(env)
        }
        t.Store(mut *env.vs, 0, t.Load(&*env.vs, BindingOuter))
    }
    if t.Load(&*env.vs, 0) == word.Null {
        info.base = BindingBase.Missing
    }
    return word.Undefined
}

// ECMA-262 9.1.1.4.1 HasBinding. A strict write to an initially
// unresolvable name must throw even when its RHS creates a global.
// Use undefined for the global environment and null for no binding.
GlobalReference(env: mut Env, atom: u32): word.Value {
    if env.realm.GlobalObject().ScriptScope().Lookup(atom).IsSome() ||
        env.realm.GlobalObject().GetGlobalPropertyCell(atom).IsSome() || IsGlobalThisAtom(&*env, atom) {
        return word.Undefined
    }
    proto := GlobalProto(env) else err {
        return Fault(env, err)
    }
    if idx := proto {
        has := ObjectHasProperty(env, idx, prop.AtomPropertyKey(env.s.Cells(), atom))
        if word.IsSentinel(has) {
            return has
        }
        if has == word.True {
            return word.Undefined
        }
    }
    return word.Null
}

// ECMA-262 9.1.1.2.6 GetBindingValue. HasProperty is observable on a
// Proxy even immediately after HasBinding. It does not rerun @@unscopables.
ReadBinding(env: mut Env, t: &Temps, info: &BindingInfo, atom: u32, strict: bool, type_of: bool): word.Value {
    match info.base {
        .Missing { return ThrowNamed(env, ErrorKind.ReferenceError, atom, " is not defined") }
        .Global {
            if type_of {
                return GenericTypeOfGlobal(env, atom)
            }
            return GenericGetGlobal(env, atom)
        }
        .Static { return LoadCellIn(env, t.Load(&*env.vs, 1), (info.flags & lumen.ScopeEntryTdz) != 0) }
        .With {
            has := ObjectHasProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), prop.AtomPropertyKey(env.s.Cells(), atom))
            if word.IsSentinel(has) {
                return has
            }
            if has != word.True {
                if strict {
                    return ThrowNamed(env, ErrorKind.ReferenceError, atom, " is not defined")
                }
                return word.Undefined
            }
        }
        .EvalVars {}
    }
    return GenericGetNamed(env, t.Load(&*env.vs, 1), atom)
}

// ECMA-262 6.2.5.6 PutValue steps 2 and 4, 9.1.1.2.5 SetMutableBinding.
WriteBinding(env: mut Env, t: &Temps, info: &BindingInfo, atom: u32, strict: bool): word.Value {
    match info.base {
        .Missing | .Global {
            if info.base == BindingBase.Missing && strict {
                return ThrowNamed(env, ErrorKind.ReferenceError, atom, " is not defined")
            }
            return GenericSetGlobal(env, atom, t.Load(&*env.vs, BindingValue), strict)
        }
        .Static {
            tdz := (info.flags & lumen.ScopeEntryTdz) != 0
            if tdz {
                checked := LoadCellIn(env, t.Load(&*env.vs, 1), true)
                if word.IsSentinel(checked) {
                    return checked
                }
            }
            if (info.flags & lumen.ScopeEntryFunctionName) != 0 && !strict {
                return t.Load(&*env.vs, BindingValue)
            }
            if (info.flags & (lumen.ScopeEntryConst | lumen.ScopeEntryFunctionName)) != 0 {
                return ThrowIn(env, ErrorKind.TypeError, "Assignment to constant variable.")
            }
            return StoreCellIn(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, BindingValue), tdz)
        }
        .With {
            has := ObjectHasProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), prop.AtomPropertyKey(env.s.Cells(), atom))
            if word.IsSentinel(has) {
                return has
            }
            if has != word.True && strict {
                return ThrowNamed(env, ErrorKind.ReferenceError, atom, " is not defined")
            }
        }
        .EvalVars {}
    }
    return GenericSetNamed(env, t.Load(&*env.vs, 1), atom, t.Load(&*env.vs, BindingValue), strict)
}

// ECMA-262 13.5.1.2 DeleteExpression step 6.
DeleteBinding(env: mut Env, t: &Temps, info: &BindingInfo, atom: u32, strict: bool): word.Value {
    return match info.base {
        .Global | .Missing { GenericDeleteGlobal(env, atom) }
        .Static { word.False }
        .With | .EvalVars { GenericDeleteNamed(env, t.Load(&*env.vs, 1), atom, strict) }
    }
}

// The dispatch loop stores the result in operand zero, except for stores.
DynamicNameAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    op := x.ins.op
    if x.k == NoAtom {
        return InternalIn(env)
    }
    store := op == ops.Op.StName || op == ops.Op.StResolvedName || op == ops.Op.InitEvalFunction
    dyn := In(&*env, fp, x, if store { 0 } else { 1 })
    val := if store { In(&*env, fp, x, 2) } else { word.Undefined }
    t := ReserveTopWith(env, &[dyn, word.Undefined, word.Undefined, val]) else {
        return word.Exc
    }
    defer Release(env, t)
    var info := BindingInfo(base: BindingBase.Global, flags: 0)
    lookup := match op {
        .LdResolvedName | .StResolvedName { BindingLookup.Saved }
        .InitEvalFunction { BindingLookup.EvalFunction }
        _ { BindingLookup.Normal }
    }
    status := SelectBinding(env, &t, x.k, lookup, mut info)
    if word.IsSentinel(status) {
        return status
    }
    if op == ops.Op.ResolveName {
        if info.base == BindingBase.Global {
            return GlobalReference(env, x.k)
        }
        return t.Load(&*env.vs, 0)
    }
    if store {
        return WriteBinding(env, &t, &info, x.k, x.strict)
    }
    if op == ops.Op.DeleteName {
        return DeleteBinding(env, &t, &info, x.k, x.strict)
    }
    type_of := op == ops.Op.TypeOfName
    result := ReadBinding(env, &t, &info, x.k, x.strict, type_of)
    if word.IsSentinel(result) || !type_of {
        return result
    }
    return TypeOfIn(env, result)
}

// ECMA-262 13.3.6.1 EvaluateCall step 4.a. Only a with binding provides this.
WithBaseObjectAt(env: mut Env, fp: u64, x: &Exited): Resume {
    var resume := Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    if x.k == NoAtom {
        resume.raise = InternalIn(env)
        return resume
    }
    initial := [In(&*env, fp, x, 2), word.Undefined, word.Undefined]
    t := ReserveTopWith(env, &initial) else {
        return resume
    }
    defer Release(env, t)
    var info := BindingInfo(base: BindingBase.Global, flags: 0)
    status := SelectBinding(env, &t, x.k, BindingLookup.Normal, mut info)
    if word.IsSentinel(status) {
        resume.raise = status
        return resume
    }
    callee := ReadBinding(env, &t, &info, x.k, x.strict, false)
    if word.IsSentinel(callee) {
        resume.raise = callee
        return resume
    }
    env.vs.WriteReg(fp, Reg(x, 0), callee)
    receiver := if info.base == BindingBase.With { t.Load(&*env.vs, 1) } else { word.Undefined }
    env.vs.WriteReg(fp, Reg(x, 1), receiver)
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}
