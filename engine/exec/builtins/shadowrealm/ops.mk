// Why: ShadowRealm instances evaluate code and import module bindings inside an isolated secondary realm with host initialization and dynamic-import hooks.
//
// What: DynamicImportFn, ImportModuleHook, ExecShadowRealmInitFn, ShadowRealmConstructorNative, ShadowRealmConstructorWith, ShadowRealmEvaluateNative, ShadowRealmImportValueNative, and ShadowRealmImportValueWith.
//
// How: Switches env.realm to the secondary realm around script evaluation and module loading, copies source text to a scratch arena before switching, and wraps cross-realm errors.

import builtins.object
import oct_heap.word
import oct_object.prop
import oct_object.realm
import runtime

/// Callback contract for host dynamic module resolution during `ShadowRealm.prototype.importValue`.
/// Receives `(ctx, env, eval_realm_id, specifier_utf8)` with `env.realm` switched to `eval_realm_id`.
/// Returns `(namespace: module_namespace_object, sentinel: word.Undefined)` on success, or
/// `(namespace: word.Undefined, sentinel: word.Exc / word.Term)` on failure.
export type DynamicImportFn = fn(u64, mut runtime.Env, u32, []u8): (namespace: word.Value, sentinel: word.Value)

/// Optional host module loader passed to `ShadowRealmImportValueWith`.
export struct ImportModuleHook {
    export ctx: u64
    export load: DynamicImportFn
}

/// Optional `Env`-level `HostInitializeShadowRealm` test/host callback.
/// Runs with `env.realm` switched to the newly constructed secondary realm.
export type ExecShadowRealmInitFn = fn(u64, mut runtime.Env, u32): word.Value

// Spec (TC39 ShadowRealm Stage 2.7): 4.1.1 ShadowRealm ( ) (esid sec-shadowrealm)
/// Constructor entrypoint `new ShadowRealm()`.
export ShadowRealmConstructorNative(env: mut runtime.Env, fp: u64): word.Value {
    return ShadowRealmConstructorWith(env, fp, none, 0)
}

/// Implementation of `new ShadowRealm()` with an optional `Env`-level initialization hook
/// (invoked after `HostInitializeShadowRealm` on `env.realm`).
export ShadowRealmConstructorWith(
    env: mut runtime.Env,
    fp: u64,
    exec_init: ?ExecShadowRealmInitFn,
    exec_ctx: u64,
): word.Value {
    // Temporaries: 0 = callee (then newTarget), 1 = proto, 2 = O.
    t := runtime.Reserve(env, fp, 0, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))

    callee_w := t.Load(&*env.vs, 0)
    caller_realm_id := GetFunctionRealmId(env, callee_w, env.realm.Id()) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    // 1. If NewTarget is undefined, throw a TypeError exception.
    new_target := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(new_target) {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Constructor ShadowRealm requires 'new'")
    }
    t.Store(mut *env.vs, 0, new_target)

    // 2. Let O be ? OrdinaryCreateFromConstructor(NewTarget, "%ShadowRealm.prototype%", « [[ShadowRealm]], [[ExecutionContext]] »).
    nt0 := t.Load(&*env.vs, 0)
    proto := runtime.GetProperty(env, word.RefIndex(nt0), PrototypePropKey(&*env), nt0)
    if word.IsSentinel(proto) {
        return proto
    }
    if word.IsObject(proto) {
        t.Store(mut *env.vs, 1, proto)
    } else {
        nt1 := t.Load(&*env.vs, 0)
        ctor_realm_id := GetFunctionRealmId(env, nt1, caller_realm_id) else {
            return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
        }
        fallback_proto := env.realm.GetIntrinsicIn(ctor_realm_id, realm.IntrinsicId.ShadowRealmProto) else { word.Undefined }
        t.Store(mut *env.vs, 1, fallback_proto)
    }
    out_obj := CreateShadowRealmInstance(env, &t, 1, realm.InvalidRealmId, 2)
    if word.IsSentinel(out_obj) {
        return out_obj
    }

    // 3. Let callerContext be the running execution context.
    // 4. Let realmRec be CreateRealm().
    // Preserve caller primary intrinsics before leaving subspace 0.
    if env.realm.Subspace() == 0 {
        runtime.AttachPrimaryRealm(env)
    }
    sec_id := env.realm.CreateSecondaryRealm(env.ss, env.agent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), env.s.secret) else err {
        _ = err
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Cannot create secondary ShadowRealm")
    }
    // 5. Set O.[[ShadowRealm]] to realmRec.
    SetShadowRealmInstanceId(env, t.Load(&*env.vs, 2), sec_id)

    // 6-10. Create intrinsics & set realm global object inside the newly created secondary realm.
    prev_realm_id := SwitchEnvRealm(env, sec_id) else {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Failed to switch to secondary ShadowRealm")
    }
    defer RestoreEnvRealm(env, prev_realm_id)

    if install_fn := env.realm.InstallFn() {
        natives_base := env.natives.Index(0)
        length_atom := env.names.length
        name_atom := env.names.name
        wk: [15]u32 = [
            env.names.async_iterator,
            env.names.has_instance,
            env.names.is_concat_spreadable,
            env.names.iterator,
            env.names.match_,
            env.names.match_all,
            env.names.replace,
            env.names.search,
            env.names.species,
            env.names.split,
            env.names.to_primitive,
            env.names.to_string_tag,
            env.names.unscopables,
            env.names.dispose,
            env.names.async_dispose,
        ]
        ss := env.ss
        atoms := env.atoms
        types := env.types
        var ictx := realm.RealmInstallCtx(
            s: mut *env.s,
            ss: ss,
            atoms: atoms,
            types: types,
            natives_base: natives_base,
            length_atom: length_atom,
            name_atom: name_atom,
            well_known: wk,
        )
        install_fn(mut ictx, mut *env.realm) else err {
            _ = err
            RestoreEnvRealm(env, prev_realm_id)
            return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Failed to install intrinsics for ShadowRealm")
        }
    }
    runtime.SyncEnvGlobalObject(env)

    // 11. Perform ? HostInitializeShadowRealm(realmRec, context, O).
    hook_status := env.realm.RunHostInitializeShadowRealm(sec_id)
    if hook_status == realm.HostShadowRealmThrowTypeError {
        RestoreEnvRealm(env, prev_realm_id)
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "HostInitializeShadowRealm rejected realm creation")
    }
    if hook_status == realm.HostShadowRealmOutOfMemory {
        RestoreEnvRealm(env, prev_realm_id)
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Out of memory in HostInitializeShadowRealm")
    }
    if hook_status == realm.HostShadowRealmExc {
        if runtime.TermPending(&*env) {
            RestoreEnvRealm(env, prev_realm_id)
            return word.Term
        }
        env.s.agent_cx.pending = word.Undefined
        RestoreEnvRealm(env, prev_realm_id)
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "HostInitializeShadowRealm threw an exception")
    }
    if init_fn := exec_init {
        init_res := init_fn(exec_ctx, env, sec_id)
        if word.IsSentinel(init_res) {
            if init_res == word.Term || runtime.TermPending(&*env) {
                RestoreEnvRealm(env, prev_realm_id)
                return word.Term
            }
            env.s.agent_cx.pending = word.Undefined
            RestoreEnvRealm(env, prev_realm_id)
            return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "HostInitializeShadowRealm threw an exception")
        }
    }

    // 12. Return O (defer restores caller realm).
    RestoreEnvRealm(env, prev_realm_id)
    return t.Load(&*env.vs, 2)
}

// Spec (TC39 ShadowRealm Stage 2.7): 4.2.1 ShadowRealm.prototype.evaluate ( sourceText ) (esid sec-shadowrealm.prototype.evaluate)
// Spec (TC39 ShadowRealm Stage 2.7): 3.2.2 PerformShadowRealmEval ( sourceText, callerRealm, evalRealm ) (esid sec-performshadowrealmeval)
/// Evaluates `sourceText` in this ShadowRealm's global environment and wraps the return value
/// (`GetWrappedValue`) back across the realm boundary.
export ShadowRealmEvaluateNative(env: mut runtime.Env, fp: u64): word.Value {
    callee_w := runtime.CalleeArg(&*env, fp)
    caller_realm_id := GetFunctionRealmId(env, callee_w, env.realm.Id()) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    // 1. Let O be the this value. 2. Perform ? ValidateShadowRealmObject(O).
    this_w := runtime.ThisArg(&*env, fp)
    eval_realm_id := RequireShadowRealmId(env, this_w, caller_realm_id) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    if !env.realm.HasRealm(eval_realm_id) {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "ShadowRealm internal realm missing")
    }
    // 3. If sourceText is not a String, throw a TypeError exception.
    source_text := runtime.Arg(&*env, fp, 0)
    if !word.IsString(source_text) {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "ShadowRealm.prototype.evaluate requires a string argument")
    }
    // PerformShadowRealmEval step 2: HostEnsureCanCompileStrings(callerRealm, « », sourceText, false).
    no_params: [0]word.Value = []
    allowed := runtime.HostEnsureCanCompileStrings(env, no_params[..], source_text, false)
    if word.IsSentinel(allowed) {
        return allowed
    }
    // Copy source bytes to scratch arena before switching realms and compiling (`ScriptEvaluation`).
    var sc := env.scratch.Sub() else {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Out of scratch memory in ShadowRealm.prototype.evaluate")
    }
    defer sc.Free()
    src_w := runtime.Arg(&*env, fp, 0)
    text := CopyStringText(env, &sc, src_w) else {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Failed to read ShadowRealm sourceText")
    }

    hs := env.script else {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Script compiler is not configured on this agent")
    }

    // Root slot 0 across realm restore before passing result to `GetWrappedValue`.
    t := runtime.Reserve(env, fp, 0, 1) else {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Out of value stack in ShadowRealm.prototype.evaluate")
    }
    defer runtime.Release(env, t)

    prev_realm_id := SwitchEnvRealm(env, eval_realm_id) else {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Cannot enter ShadowRealm")
    }
    defer RestoreEnvRealm(env, prev_realm_id)

    // PerformShadowRealmEval steps 7-17: parse as classic Script with fresh per-eval lexical scope,
    // evaluate in evalRealm, restore callerRealm, and map SyntaxError/TypeError.
    eval_res := runtime.ShadowRealmEvalSource(env, &hs.code, hs.a, "shadowrealm", text) else err {
        RestoreEnvRealm(env, prev_realm_id)
        return match err {
            runtime.ScriptThrow(phase) {
                if runtime.TermPending(&*env) {
                    word.Term
                } else {
                    env.s.agent_cx.pending = word.Undefined
                    match phase {
                        .Parse { ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.SyntaxError, "ShadowRealm.prototype.evaluate failed to parse sourceText") }
                        .Resolution { ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.SyntaxError, "ShadowRealm.prototype.evaluate failed to resolve module") }
                        .Runtime { ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "ShadowRealm.prototype.evaluate threw an uncaught exception") }
                    }
                }
            }
            runtime.ScriptTerminated { word.Term }
            OutOfMemory { ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Out of memory during ShadowRealm.prototype.evaluate") }
            _ { ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "ShadowRealm.prototype.evaluate failed to compile sourceText") }
        }
    }

    t.Store(mut *env.vs, 0, eval_res)
    RestoreEnvRealm(env, prev_realm_id)
    // PerformShadowRealmEval step 17: Return ? GetWrappedValue(callerRealm, result.[[Value]]).
    wrapped_res := t.Load(&*env.vs, 0)
    return GetWrappedValue(env, caller_realm_id, wrapped_res)
}

// Spec (TC39 ShadowRealm Stage 2.7): 4.2.2 ShadowRealm.prototype.importValue ( specifier, exportName )
// (esid sec-shadowrealm.prototype.importvalue)
/// Evaluates `importValue(specifier, exportName)` in this ShadowRealm using the configured
/// host module loader (`none` rejects the returned Promise with a caller-realm `TypeError`).
export ShadowRealmImportValueNative(env: mut runtime.Env, fp: u64): word.Value {
    return ShadowRealmImportValueWith(
        env,
        fp,
        runtime.CalleeArg(&*env, fp),
        runtime.ThisArg(&*env, fp),
        runtime.Arg(&*env, fp, 0),
        runtime.Arg(&*env, fp, 1),
        none,
    )
}

/// Full specification implementation of `ShadowRealm.prototype.importValue` taking an optional
/// `ImportModuleHook`.
export ShadowRealmImportValueWith(
    env: mut runtime.Env,
    fp: u64,
    callee: word.Value,
    this_val: word.Value,
    specifier: word.Value,
    export_name: word.Value,
    loader: ?ImportModuleHook,
): word.Value {
    // Root: 0 = promiseCtor / promiseCapability.[[Promise]], 1 = resolve, 2 = reject,
    //       3 = specifierString, 4 = exportNameString, 5 = namespace / wrapped export,
    //       6 = callee, 7 = this_val.
    t := runtime.ReserveTopWith(env, [word.Undefined, word.Undefined, word.Undefined, specifier, export_name, word.Undefined, callee, this_val][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)

    callee_w := t.Load(&*env.vs, 6)
    caller_realm_id := GetFunctionRealmId(env, callee_w, env.realm.Id()) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    // 1. Let O be the this value. 2. Perform ? ValidateShadowRealmObject(O).
    this_w := t.Load(&*env.vs, 7)
    eval_realm_id := RequireShadowRealmId(env, this_w, caller_realm_id) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    if !env.realm.HasRealm(eval_realm_id) {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "ShadowRealm internal realm missing")
    }

    // 3. Let specifierString be ? ToString(specifier) (synchronous, throws in caller on abrupt completion).
    spec_raw := t.Load(&*env.vs, 3)
    spec_str := runtime.ToString(env, spec_raw)
    if word.IsSentinel(spec_str) {
        return spec_str
    }
    t.Store(mut *env.vs, 3, spec_str)

    // 4. If exportName is not a String, throw a TypeError exception (strictly no ToString coercion!).
    if !word.IsString(t.Load(&*env.vs, 4)) {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "ShadowRealm.prototype.importValue exportName must be a string")
    }

    // Intern export_name atom/key & copy specifier UTF-8 bytes before switching realm.
    var sc := env.scratch.Sub() else {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Out of scratch memory in ShadowRealm.prototype.importValue")
    }
    defer sc.Free()
    spec_w := t.Load(&*env.vs, 3)
    spec_text := CopyStringText(env, &sc, spec_w) else {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Failed to read ShadowRealm importValue specifier")
    }
    exp_w := t.Load(&*env.vs, 4)
    exp_text := CopyStringText(env, &sc, exp_w) else {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Failed to read ShadowRealm importValue exportName")
    }

    // 5-6. ShadowRealmImportValue step 3: Let innerCapability be ! NewPromiseCapability(%Promise%) in callerRealm.
    orig_realm_id := env.realm.Id()
    defer RestoreEnvRealm(env, orig_realm_id)
    _ = SwitchEnvRealm(env, caller_realm_id)

    promise_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    if !word.IsObject(promise_ctor) {
        RestoreEnvRealm(env, orig_realm_id)
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "%Promise% intrinsic unavailable for importValue")
    }
    t.Store(mut *env.vs, 0, promise_ctor)
    made := runtime.NewPromiseCapability(env, &t, 0, false)
    if word.IsSentinel(made) {
        return made
    }

    // Switch into evalRealm and request module namespace object via explicit hook or runtime `env.module_hooks` / `ResolveModuleNamespace`.
    var loaded_ns := word.Undefined
    var loaded_sent := word.Undefined
    if hook := loader {
        _ = SwitchEnvRealm(env, eval_realm_id)
        loaded := hook.load(hook.ctx, env, eval_realm_id, spec_text.AsBytes())
        RestoreEnvRealm(env, caller_realm_id)
        loaded_ns = loaded.namespace
        loaded_sent = loaded.sentinel
    } else if runtime.HasModuleLoader(&*env) {
        _ = SwitchEnvRealm(env, eval_realm_id)
        ns_res := runtime.ResolveModuleNamespace(env, spec_text)
        t.Store(mut *env.vs, 3, ns_res)
        RestoreEnvRealm(env, caller_realm_id)
        ns_after := t.Load(&*env.vs, 3)
        if word.IsSentinel(ns_after) {
            loaded_sent = ns_after
        } else {
            loaded_ns = ns_after
        }
    } else {
        err_obj := MakeErrorObjectInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Module loading is not configured for ShadowRealm.prototype.importValue")
        _ = runtime.CapReject(env, &t, 0, err_obj)
        RestoreEnvRealm(env, orig_realm_id)
        return t.Load(&*env.vs, 0)
    }

    if loaded_sent == word.Term || runtime.TermPending(&*env) {
        RestoreEnvRealm(env, orig_realm_id)
        return word.Term
    }
    if word.IsSentinel(loaded_sent) || !word.IsObject(loaded_ns) {
        env.s.agent_cx.pending = word.Undefined
        err_obj := MakeErrorObjectInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Failed to load module in ShadowRealm.prototype.importValue")
        _ = runtime.CapReject(env, &t, 0, err_obj)
        RestoreEnvRealm(env, orig_realm_id)
        return t.Load(&*env.vs, 0)
    }

    t.Store(mut *env.vs, 5, loaded_ns)
    export_atom := env.s.InternBytes(env.atoms, exp_text.AsBytes()) else {
        err_obj := MakeErrorObjectInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Out of memory interning importValue exportName")
        _ = runtime.CapReject(env, &t, 0, err_obj)
        RestoreEnvRealm(env, orig_realm_id)
        return t.Load(&*env.vs, 0)
    }
    export_key := prop.AtomPropertyKey(env.s.Cells(), export_atom)

    // ShadowRealmImportValue step 10: Check HasOwnProperty(exports, exportNameString) & Get.
    has_own := object.HasOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 5)), export_key)
    if word.IsSentinel(has_own) {
        if has_own == word.Term || runtime.TermPending(&*env) {
            RestoreEnvRealm(env, orig_realm_id)
            return word.Term
        }
        env.s.agent_cx.pending = word.Undefined
        err_obj := MakeErrorObjectInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Failed reading exported binding from module namespace")
        _ = runtime.CapReject(env, &t, 0, err_obj)
        RestoreEnvRealm(env, orig_realm_id)
        return t.Load(&*env.vs, 0)
    }
    if has_own != word.True {
        err_obj := MakeErrorObjectInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Requested export binding does not exist on ShadowRealm module")
        _ = runtime.CapReject(env, &t, 0, err_obj)
        RestoreEnvRealm(env, orig_realm_id)
        return t.Load(&*env.vs, 0)
    }

    ns_idx := word.RefIndex(t.Load(&*env.vs, 5))
    raw_export := runtime.GetProperty(env, ns_idx, export_key, t.Load(&*env.vs, 5))
    if word.IsSentinel(raw_export) {
        if raw_export == word.Term || runtime.TermPending(&*env) {
            RestoreEnvRealm(env, orig_realm_id)
            return word.Term
        }
        env.s.agent_cx.pending = word.Undefined
        err_obj := MakeErrorObjectInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Failed retrieving module export in ShadowRealm.prototype.importValue")
        _ = runtime.CapReject(env, &t, 0, err_obj)
        RestoreEnvRealm(env, orig_realm_id)
        return t.Load(&*env.vs, 0)
    }

    // Wrap exported binding for callerRealm (`GetWrappedValue(callerRealm, f)`).
    t.Store(mut *env.vs, 5, raw_export)
    wrapped := GetWrappedValue(env, caller_realm_id, t.Load(&*env.vs, 5))
    if word.IsSentinel(wrapped) {
        if wrapped == word.Term || runtime.TermPending(&*env) {
            RestoreEnvRealm(env, orig_realm_id)
            return word.Term
        }
        err_val := if word.IsObject(env.s.agent_cx.pending) { env.s.agent_cx.pending } else { MakeErrorObjectInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Exported value cannot cross ShadowRealm boundary") }
        env.s.agent_cx.pending = word.Undefined
        _ = runtime.CapReject(env, &t, 0, err_val)
        RestoreEnvRealm(env, orig_realm_id)
        return t.Load(&*env.vs, 0)
    }

    _ = runtime.CapResolve(env, &t, 0, wrapped)
    RestoreEnvRealm(env, orig_realm_id)
    return t.Load(&*env.vs, 0)
}
