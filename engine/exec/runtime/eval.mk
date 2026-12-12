// Why: direct/indirect `eval`, `new Function`, and ShadowRealm evaluation compile and
// execute source strings dynamically while respecting host CSP checks.
// What: HostEnsureCanCompileStrings, PerformEvalIn, PerformEval, ShadowRealmEvalSource,
// CreateDynamicFunction, and DynamicFunctionSource.
// How: queries HostModuleHooks.ensure_can_compile_strings, parses and compiles with
// Prism/Lumen under strict/caller context, and executes verified bytecode.

import oct_front.lumen
import oct_front.prism
import oct_heap.roots
import oct_heap.word
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape

// ECMA-262 19.2.1.2 HostEnsureCanCompileStrings (sec-hostensurecancompilestrings)
/// Invokes `env.module_hooks.ensure_can_compile_strings` when installed; otherwise permits compilation (`word.True`).
export HostEnsureCanCompileStrings(env: mut Env, parameter_strings: []word.Value, body: word.Value, direct: bool): word.Value {
    _ = parameter_strings
    if mh := env.module_hooks {
        if cb := mh.ensure_can_compile_strings {
            st := cb(mh.host, mh.ctx, env, body, direct)
            if st == HostModuleStatus.Throw {
                return word.Exc
            }
            if st == HostModuleStatus.Terminate {
                return word.Term
            }
        }
    }
    return word.True
}

/// Copy a JavaScript source string to stable scratch storage without imposing
/// host UTF-8 constraints on comments, string literals or regexp patterns.
export CopyJsSource(env: mut Env, s_word: word.Value, sc: &Arena): ?[]u8 from sc {
    flat := env.s.Flatten(word.RefIndex(s_word)) else {
        _ = Fault(env, OutOfMemory)
        return none
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        _ = InternalIn(env)
        return none
    }
    raw := sc.Slice[u8](Cast[int](span.len)) else {
        _ = Fault(env, OutOfMemory)
        return none
    }
    if span.len > 0 {
        cl.ReadBytes(span.idx, span.size, span.off, mut raw[..])
    }
    return some(raw[..])
}

// ECMA-262 19.2.1.3 EvalDeclarationInstantiation (sec-evaldeclarationinstantiation) for sloppy eval:
// installs configurable writable `var` / `function` bindings on the target `EvalVars` table (for direct eval
// inside a function) or on the realm's global object (indirect or top-level eval).
InstantiateSloppyEvalVars(env: mut Env, unit: &prism.ParseUnit, map: &lumen.AtomMap, direct: bool, caller_dynenv: word.Value): word.Value {
    if unit.scopes.Len() == 0 {
        return word.Undefined
    }
    decls := unit.scopes[0].decls
    var has_var := false
    for dec in decls {
        if dec.scope_id == 0 && (dec.kind == prism.DeclKind.Var || dec.kind == prism.DeclKind.Function) {
            has_var = true
            break
        }
    }
    if !has_var {
        return word.Undefined
    }
    var target_tbl := word.Undefined
    if direct && word.IsObject(caller_dynenv) {
        chain := ReserveTopWith(env, &[caller_dynenv]) else {
            return word.Exc
        }
        defer Release(env, chain)
        // 3.d. Check all lexical conflicts before installing any var. A
        // with record never participates, even if its object has a trap.
        for dec in decls {
            if dec.scope_id == 0 && (dec.kind == prism.DeclKind.Var || dec.kind == prism.DeclKind.Function) {
                status := CheckEvalDeclaration(env, chain.Load(&*env.vs, 0), map.Of(dec.name_atom))
                if word.IsSentinel(status) {
                    return status
                }
            }
        }
        target_tbl = EnsureNearestEvalVarTable(env, chain.Load(&*env.vs, 0))
        if word.IsSentinel(target_tbl) {
            return target_tbl
        }
    }
    if word.IsObject(target_tbl) {
        t := ReserveTopWith(env, &[target_tbl]) else {
            return word.Exc
        }
        defer Release(env, t)
        for dec in decls {
            if dec.scope_id != 0 || (dec.kind != prism.DeclKind.Var && dec.kind != prism.DeclKind.Function) {
                continue
            }
            atom := map.Of(dec.name_atom)
            if atom == lumen.ImageNoAtom {
                continue
            }
            if !EvalTableHas(env, t.Load(&*env.vs, 0), atom) {
                r := GenericDefineNamed(env, t.Load(&*env.vs, 0), atom, word.Undefined)
                if word.IsSentinel(r) {
                    return r
                }
            }
        }
        return word.Undefined
    }
    // Global target: check lexical conflict, then create configurable writable property if absent (19.2.1.3 step 16).
    for dec in decls {
        if dec.scope_id != 0 || (dec.kind != prism.DeclKind.Var && dec.kind != prism.DeclKind.Function) {
            continue
        }
        atom := map.Of(dec.name_atom)
        if atom == lumen.ImageNoAtom {
            continue
        }
        if env.realm.GlobalObject().ScriptScope().Lookup(atom).IsSome() {
            return ThrowIn(env, ErrorKind.SyntaxError, "Identifier has already been declared")
        }
    }
    g_obj := EnsureGlobalObject(env)
    if word.IsSentinel(g_obj) {
        return g_obj
    }
    gt := ReserveTopWith(env, &[g_obj]) else {
        return word.Exc
    }
    defer Release(env, gt)
    for dec in decls {
        if dec.scope_id != 0 || (dec.kind != prism.DeclKind.Var && dec.kind != prism.DeclKind.Function) {
            continue
        }
        atom := map.Of(dec.name_atom)
        if atom == lumen.ImageNoAtom {
            continue
        }
        pk := prop.AtomPropertyKey(env.s.Cells(), atom)
        own := GetOwnPropertyStatus(env, word.RefIndex(gt.Load(&*env.vs, 0)), pk)
        if own.outcome == ProxyOwnOutcome.Exc {
            return word.Exc
        }
        if own.outcome == ProxyOwnOutcome.Term {
            return word.Term
        }
        if own.outcome != ProxyOwnOutcome.Found {
            desc := PropertyDescriptor(
                present: DescValue | DescWritable | DescEnumerable | DescConfigurable,
                attrs: shape.AttrWritable | shape.AttrEnumerable | shape.AttrConfigurable,
                value: word.Undefined,
                get: word.Undefined,
                set: word.Undefined,
            )
            r := DefineOwnProperty(env, word.RefIndex(gt.Load(&*env.vs, 0)), pk, &desc)
            if word.IsSentinel(r) {
                return r
            }
        }
    }
    return word.Undefined
}

// Pushes and executes a compiled `FunctionKind.Eval` frame with `eval_this` in r0 and `eval_dynenv` in r1.
RunEvalFrame(env: mut Env, fn_index: u32, eval_this: word.Value, eval_dynenv: word.Value, callee: word.Value, target: word.Value): word.Value {
    e := env.code.GetFunction(fn_index) else {
        return InternalIn(env)
    }
    ray := env.ray else {
        return InternalIn(env)
    }
    t := ReserveTopWith(env, &[eval_this, eval_dynenv, callee, target]) else {
        return word.Exc
    }
    defer Release(env, t)
    var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return InternalIn(env)
    }
    fp := h.Cx().vm_sp
    f := CallFrame(
        fn_index: fn_index,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: u32(e.Arity()),
        return_state: 0,
        callee: t.Load(&*env.vs, 2),
        new_target: t.Load(&*env.vs, 3),
        this: if u32(e.Arity()) == lumen.EvalThisCell { word.Undefined } else { t.Load(&*env.vs, 0) },
        realm: h.Cx().realm,
    )
    if PushFrame(mut h, mut *env.vs, &f) != word.Undefined {
        MaterializePendingError(env)
        return word.Exc
    }
    // Deliver caller's DynEnv (or undefined) in parameter register 1 (`gen_body.mk:InitDynEnv`).
    env.vs.WriteReg(fp, 1, t.Load(&*env.vs, 1))
    if u32(e.Arity()) == lumen.EvalThisCell {
        env.vs.WriteReg(fp, lumen.EvalThisCell, t.Load(&*env.vs, 0))
    }
    Prologue(mut *env.vs, fp, e.Arity(), e.Regs(), u32(e.Arity()))
    res := ray.RunIn(env, fp, 0)
    if res == word.Exc {
        MaterializePendingError(env)
        return word.Exc
    }
    return res
}

/// Core `PerformEval` with caller dynamic environment and `this` binding (direct or indirect).
export PerformEvalIn(
    env: mut Env,
    x: word.Value,
    strict_caller: bool,
    direct: bool,
    caller_dynenv: word.Value,
    caller_this: word.Value,
    allow_new_target: bool,
    allow_super_prop: bool,
    allow_super_call: bool,
): word.Value {
    var flags: u16 = 0
    if allow_new_target {
        flags = flags | lumen.FlagEvalNewTarget
    }
    if allow_super_prop {
        flags = flags | lumen.FlagEvalSuperProperty
    }
    if allow_super_call {
        flags = flags | lumen.FlagEvalSuperCall
    }
    return PerformEvalWithContext(env, x, strict_caller, direct, caller_dynenv, caller_this, word.Undefined, word.Undefined, flags, none)
}

// ECMA-262 19.2.1.1 PerformEval (sec-performeval)
// Preserve the entire function environment across the host policy call,
// compilation and execution. A derived receiver is still a cell here.
PerformEvalWithContext(
    env: mut Env, x: word.Value, strict_caller: bool, direct: bool,
    caller_dynenv: word.Value, caller_this: word.Value, callee: word.Value, target: word.Value, flags: u16, caller_fp: ?u64,
): word.Value {
    // 2. If x is not a String, return x.
    if !word.IsString(x) {
        return x
    }
    t := ReserveTopWith(env, &[x, caller_dynenv, caller_this, callee, target]) else {
        return word.Exc
    }
    defer Release(env, t)
    // 5. Perform ? HostEnsureCanCompileStrings(evalRealm, « », x, direct).
    allowed := HostEnsureCanCompileStrings(env, &NoArgs, t.Load(&*env.vs, 0), direct)
    if word.IsSentinel(allowed) {
        return allowed
    }
    hs := env.script else {
        return InternalIn(env)
    }
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    s0 := t.Load(&*env.vs, 0)
    text := CopyJsSource(env, s0, &sc) else {
        return word.Exc
    }
    var parse_opts := ScriptParseOptions(&*env)
    parse_opts.strict = strict_caller
    parse_opts.allow_new_target = direct && (flags & lumen.FlagEvalNewTarget) != 0
    parse_opts.allow_super_prop = direct && (flags & lumen.FlagEvalSuperProperty) != 0
    parse_opts.allow_super_call = direct && (flags & lumen.FlagEvalSuperCall) != 0
    parse_opts.in_class_field_init = direct && (flags & lumen.FlagFieldContext) != 0
    names := EvalPrivateNames(&*env, &sc, caller_fp) else {
        return Fault(env, OutOfMemory)
    }
    unit := ParseBytesWithPrivateNames(env, &sc, "<eval>", text, prism.SourceKind.Script, prism.ParseGoal.EvalGoal, &parse_opts, names) else err {
        return match err {
            ScriptThrow(phase: _) { word.Exc }
            ScriptTerminated { word.Term }
            OutOfMemory { Fault(env, OutOfMemory) }
            _ { InternalIn(env) }
        }
    }
    map := InternUnit(env, &sc, &unit) else {
        return Fault(env, OutOfMemory)
    }
    is_strict_eval := unit.bodies.Len() > 0 && unit.bodies[0].strict
    if !is_strict_eval {
        inst := InstantiateSloppyEvalVars(env, &unit, &map, direct, t.Load(&*env.vs, 1))
        if word.IsSentinel(inst) {
            return inst
        }
    }
    fn_index := Compile(mut *env.code, &hs.code, &sc, &unit, &map, text, mut *env.jobs) else err {
        return match err {
            OutOfMemory { Fault(env, OutOfMemory) }
            _ { InternalIn(env) }
        }
    }
    if fp := caller_fp {
        if names.Len() != 0 {
            wrapper := EvalClosure(env, fp, fn_index, &t, 3)
            if word.IsSentinel(wrapper) {
                return wrapper
            }
            t.Store(mut *env.vs, 3, wrapper)
        }
    }
    var eval_this := word.Undefined
    var eval_dynenv := word.Undefined
    if direct {
        eval_this = t.Load(&*env.vs, 2)
        eval_dynenv = t.Load(&*env.vs, 1)
    } else {
        eval_this = EnsureGlobalObject(env)
        if word.IsSentinel(eval_this) {
            return eval_this
        }
    }
    return RunEvalFrame(env, fn_index, eval_this, eval_dynenv, t.Load(&*env.vs, 3), t.Load(&*env.vs, 4))
}

// ECMA-262 19.2.1.1 PerformEval (sec-performeval)
/// Evaluates `x` as eval code (`x` itself when not a String), indirect when `direct == false`.
export PerformEval(env: mut Env, x: word.Value, strict_caller: bool, direct: bool): word.Value {
    return PerformEvalIn(env, x, strict_caller, direct, word.Undefined, word.Undefined, false, false, false)
}

/// Evaluates `text` in the active realm with a fresh per-evaluation lexical environment (for
/// `ShadowRealm.prototype.evaluate`, TC39 ShadowRealm 3.2.2 steps 5–16), preserving `Parse` vs `Runtime` phase.
export ShadowRealmEvalSource(env: mut Env, code: &ScriptCode, a: &Arena, name: str, text: str): ScriptError!word.Value {
    return try ShadowRealmEvalBytes(env, code, a, name, text.AsBytes())
}

/// Evaluate the canonical WTF-8 form of a JS String in a ShadowRealm.
export ShadowRealmEvalBytes(env: mut Env, code: &ScriptCode, a: &Arena, name: str, text: []u8): ScriptError!word.Value {
    var parse_opts := ScriptParseOptions(&*env)
    parse_opts.strict = false
    unit := try ParseSourceBytesChecked(env, a, name, text, prism.SourceKind.Script, prism.ParseGoal.EvalGoal, &parse_opts)
    map := try InternUnit(env, a, &unit)
    is_strict_eval := unit.bodies.Len() > 0 && unit.bodies[0].strict
    if !is_strict_eval {
        inst := InstantiateSloppyEvalVars(env, &unit, &map, false, word.Undefined)
        if inst == word.Term {
            fail ScriptTerminated
        }
        if inst == word.Exc {
            MaterializePendingError(env)
            fail ScriptThrow(phase: Phase.Runtime)
        }
    }
    fn_index := try Compile(mut *env.code, code, a, &unit, &map, text, mut *env.jobs)
    eval_this := EnsureGlobalObject(env)
    if eval_this == word.Term {
        fail ScriptTerminated
    }
    if eval_this == word.Exc {
        MaterializePendingError(env)
        fail ScriptThrow(phase: Phase.Runtime)
    }
    res := RunEvalFrame(env, fn_index, eval_this, word.Undefined, word.Undefined, word.Undefined)
    if res == word.Term {
        fail ScriptTerminated
    }
    if res == word.Exc {
        MaterializePendingError(env)
        fail ScriptThrow(phase: Phase.Runtime)
    }
    return res
}

// ECMA-262 13.3.6.1 Direct `eval` (`Op.CallEval d, fn, env, args, f` and `Op.CallEvalSpread d, fn, env, arr, f`).
CallEvalAt(env: mut Env, fp: u64, pc: u32, x: &Exited, is_spread: bool): Resume {
    RayRt.Cov(&*env.s.agent_cx, CovCall)
    var sc := env.scratch.Sub() else {
        return Resume(fp: fp, pc: pc, raise: InternalIn(env))
    }
    defer sc.Free()
    var args := List[word.Value].New(&sc)
    defer {
        _ = args.Done()
    }
    init_ev := [In(&*env, fp, x, 1), In(&*env, fp, x, 2)]
    t := ReserveTopWith(env, &init_ev) else {
        return Resume(fp: fp, pc: pc, raise: word.Exc)
    }
    defer Release(env, t)
    if is_spread {
        rd := ReadSpreadArgs(env, In(&*env, fp, x, 3), mut args)
        if word.IsSentinel(rd) {
            return Resume(fp: fp, pc: pc, raise: rd)
        }
    } else {
        o := x.ins.operands[3]
        first := Trunc[u32](o.val)
        cnt := Cast[int](o.count)
        for j in 0..cnt {
            args.Push(env.vs.ReadReg(fp, first +% Trunc[u32](Cast[u64](j)))) else {
                return Resume(fp: fp, pc: pc, raise: Fault(env, OutOfMemory))
            }
        }
    }
    callee_now := t.Load(&*env.vs, 0)
    eval_intr := env.realm.GetIntrinsic(realm.IntrinsicId.Eval)
    if callee_now != eval_intr {
        // Indirect call through local variable named `eval` that does not hold realm %eval%.
        v := Call(env, callee_now, word.Undefined, args.Items())
        return FinishCallAt(env, fp, pc, x, v)
    }
    if args.Len() == 0 {
        return FinishCallAt(env, fp, pc, x, word.Undefined)
    }
    // Direct eval sees the caller's lexical this, super and new.target.
    // Neither a nested eval nor an arrow creates a new function environment.
    ctx := ContextOf(&*env, fp)
    return FinishCallAt(env, fp, pc, x, PerformEvalWithContext(env, args.Items()[0], x.strict, true,
        t.Load(&*env.vs, 1), ReceiverBinding(env, fp, &ctx), LexicalCallee(&*env, fp, &ctx),
        LexicalNewTarget(env, fp, &ctx), ctx.flags, some(fp)))
}

// ECMA-262 20.2.1.1.1 CreateDynamicFunction (sec-createdynamicfunction)
/// Constructs a new function dynamically from `params` and `body` (`new Function(...)`), validating parameter
/// and body syntax separately before compiling and applying `new_target`'s prototype.
export CreateDynamicFunction(env: mut Env, constructor: word.Value, new_target: word.Value, params: []word.Value, body: word.Value): word.Value {
    return CreateDynamicFunctionWithKind(env, constructor, new_target, 0, params, body)
}

/// Like `CreateDynamicFunction`, supporting `dyn_kind`: 0=Function, 1=AsyncFunction, 2=GeneratorFunction, 3=AsyncGeneratorFunction.
CreateDynamicFunctionWithKind(env: mut Env, constructor: word.Value, new_target: word.Value, dyn_kind: i32, params: []word.Value, body: word.Value): word.Value {
    nt := if word.IsUndefined(new_target) { constructor } else { new_target }
    n := Cast[u64](params.Len())
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    // Build initial rooted temp slice [acc, body, nt, ctor, ...params] before ReserveTopWith (CS38).
    init_vals := sc.Slice[word.Value](params.Len() + 4) else {
        return Fault(env, OutOfMemory)
    }
    init_vals[0] = word.Undefined
    init_vals[1] = body
    init_vals[2] = nt
    init_vals[3] = constructor
    for i in 0..params.Len() {
        init_vals[4 + i] = params[i]
    }
    // Temps: 0=acc/P, 1=body, 2=nt, 3=ctor, 4..4+n-1=params.
    t := ReserveTopWith(env, init_vals[..]) else {
        return word.Exc
    }
    defer Release(env, t)
    // 7-8. Convert each parameter string, join with ",", then convert body string.
    empty := EvalAtom(env, "")
    if word.IsSentinel(empty) {
        return empty
    }
    t.Store(mut *env.vs, 0, empty)
    for i in 0..n {
        s := ToString(env, t.Load(&*env.vs, 4 +% i))
        if word.IsSentinel(s) {
            return s
        }
        t.Store(mut *env.vs, 4 +% i, s)
        if i > 0 && !AppendIn(env, &t, EvalAtom(env, ",")) {
            return word.Exc
        }
        if !AppendIn(env, &t, t.Load(&*env.vs, 4 +% i)) {
            return word.Exc
        }
    }
    b := ToString(env, t.Load(&*env.vs, 1))
    if word.IsSentinel(b) {
        return b
    }
    t.Store(mut *env.vs, 1, b)
    // 10. HostEnsureCanCompileStrings.
    allowed := HostEnsureCanCompileStrings(env, &NoArgs, t.Load(&*env.vs, 1), false)
    if word.IsSentinel(allowed) {
        return allowed
    }
    hs := env.script else {
        return InternalIn(env)
    }
    p_w := t.Load(&*env.vs, 0)
    p_str := CopyJsSource(env, p_w, &sc) else {
        return word.Exc
    }
    b_w := t.Load(&*env.vs, 1)
    b_str := CopyJsSource(env, b_w, &sc) else {
        return word.Exc
    }
    parse_opts := ScriptParseOptions(&*env)
    prefix := match dyn_kind {
        1 { "async function" }
        2 { "function*" }
        3 { "async function*" }
        _ { "function" }
    }
    // 14-15. Separately validate FormalParameters and FunctionBody to prevent `)` / `}` breakout attacks.
    param_check := FunctionExpressionBytes(&sc, prefix, p_str, "".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    _ = ParseSourceBytesChecked(env, &sc, "<Function:params>", param_check, prism.SourceKind.Script, prism.ParseGoal.ScriptGoal, &parse_opts) else err {
        return match err {
            ScriptThrow(phase: _) { word.Exc }
            ScriptTerminated { word.Term }
            OutOfMemory { Fault(env, OutOfMemory) }
            _ { InternalIn(env) }
        }
    }
    if dyn_kind == 0 {
        _ = ParseSourceBytesChecked(env, &sc, "<Function:body>", b_str, prism.SourceKind.Script, prism.ParseGoal.FunctionGoal, &parse_opts) else err {
            return match err {
                ScriptThrow(phase: _) { word.Exc }
                ScriptTerminated { word.Term }
                OutOfMemory { Fault(env, OutOfMemory) }
                _ { InternalIn(env) }
            }
        }
    } else {
        body_check := FunctionExpressionBytes(&sc, prefix, "".AsBytes(), b_str) else {
            return Fault(env, OutOfMemory)
        }
        _ = ParseSourceBytesChecked(env, &sc, "<Function:body>", body_check, prism.SourceKind.Script, prism.ParseGoal.ScriptGoal, &parse_opts) else err {
            return match err {
                ScriptThrow(phase: _) { word.Exc }
                ScriptTerminated { word.Term }
                OutOfMemory { Fault(env, OutOfMemory) }
                _ { InternalIn(env) }
            }
        }
    }
    // 13 & 16-31. Compile parenthesized function expression and evaluate to obtain the closure object.
    whole := FunctionExpressionBytes(&sc, prefix, p_str, b_str) else {
        return Fault(env, OutOfMemory)
    }
    fn_val := EvaluateScriptBytes(env, &hs.code, &sc, "<Function>", whole) else err {
        return match err {
            ScriptThrow(phase: _) { word.Exc }
            ScriptTerminated { word.Term }
            OutOfMemory { Fault(env, OutOfMemory) }
            _ { InternalIn(env) }
        }
    }
    t.Store(mut *env.vs, 0, fn_val)
    // 30. GetPrototypeFromConstructor(newTarget, "%Function.prototype%") for subclassing (`class F extends Function`).
    nt_now := t.Load(&*env.vs, 2)
    ctor_now := t.Load(&*env.vs, 3)
    if word.IsObject(nt_now) && nt_now != ctor_now && word.IsObject(t.Load(&*env.vs, 0)) {
        proto := DynamicPrototype(env, &t, 2, dyn_kind)
        if word.IsSentinel(proto) {
            return proto
        }
        if word.IsObject(proto) {
            sp := SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 0)), proto)
            if word.IsSentinel(sp) {
                return sp
            }
        }
    }
    return t.Load(&*env.vs, 0)
}

/// Steps 6 to 13 of CreateDynamicFunction: ToString of each parameter then of the body,
/// HostEnsureCanCompileStrings, and sourceString `"function anonymous(" + P + "\n) {\n" + bodyString + "\n}"`.
export DynamicFunctionSource(env: mut Env, params: []word.Value, body: word.Value): word.Value {
    b_r := elements.PushWordRoot(env.root_scope, body)
    defer b_r.Pop()
    n := Cast[u64](params.Len())
    t := ReserveTop(env, n +% FnSrcParams) else {
        return word.Exc
    }
    t.Store(mut *env.vs, FnSrcBody, b_r.Get())
    for i in 0..params.Len() {
        t.Store(mut *env.vs, FnSrcParams +% Cast[u64](i), params[i])
    }
    defer Release(env, t)
    return FunctionSourceIn(env, &t, n)
}

const FnSrcAcc: u64 = 0
const FnSrcBody: u64 = 1
const FnSrcParams: u64 = 2

FunctionSourceIn(env: mut Env, t: &Temps, n: u64): word.Value {
    empty := EvalAtom(env, "")
    if word.IsSentinel(empty) {
        return empty
    }
    t.Store(mut *env.vs, FnSrcAcc, empty)
    for i in 0..n {
        s := ToString(env, t.Load(&*env.vs, FnSrcParams +% i))
        if word.IsSentinel(s) {
            return s
        }
        t.Store(mut *env.vs, FnSrcParams +% i, s)
        if i > 0 && !AppendIn(env, t, EvalAtom(env, ",")) {
            return word.Exc
        }
        if !AppendIn(env, t, t.Load(&*env.vs, FnSrcParams +% i)) {
            return word.Exc
        }
    }
    b := ToString(env, t.Load(&*env.vs, FnSrcBody))
    if word.IsSentinel(b) {
        return b
    }
    t.Store(mut *env.vs, FnSrcBody, b)
    allowed := HostEnsureCanCompileStrings(env, &NoArgs, b, false)
    if word.IsSentinel(allowed) {
        return allowed
    }
    prefix := EvalAtom(env, "function anonymous(")
    src := EvalJoin(env, prefix, t.Load(&*env.vs, FnSrcAcc))
    if word.IsSentinel(src) {
        return src
    }
    t.Store(mut *env.vs, FnSrcAcc, src)
    if !AppendIn(env, t, EvalAtom(env, "\n) {\n")) || !AppendIn(env, t, t.Load(&*env.vs, FnSrcBody)) || !AppendIn(env, t, EvalAtom(env, "\n}")) {
        return word.Exc
    }
    return t.Load(&*env.vs, FnSrcAcc)
}

AppendIn(env: mut Env, t: &Temps, s: word.Value): bool {
    joined := EvalJoin(env, t.Load(&*env.vs, FnSrcAcc), s)
    if word.IsSentinel(joined) {
        return false
    }
    t.Store(mut *env.vs, FnSrcAcc, joined)
    return true
}

/// The String of atom `text` (interned once), or a sentinel.
EvalAtom(env: mut Env, text: str): word.Value {
    atom := env.s.InternBytes(env.atoms, text.AsBytes()) else {
        return InternalIn(env)
    }
    return word.EncodeStringUnchecked(atom)
}

/// String `a` then String `b` (a rope, T12); a sentinel on either side passes through.
EvalJoin(env: mut Env, a: word.Value, b: word.Value): word.Value {
    if word.IsSentinel(a) || word.IsSentinel(b) {
        return if word.IsSentinel(a) { a } else { b }
    }
    s := env.s.Concat(word.RefIndex(a), word.RefIndex(b)) else {
        return InternalIn(env)
    }
    return word.EncodeStringUnchecked(s)
}
