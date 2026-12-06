// Why: Callable values crossing a ShadowRealm boundary must be wrapped in realm-bound exotic functions that sanitize arguments, return values, and thrown errors.
//
// What: WrappedFunctionCreate, GetWrappedValue, and WrappedFunctionCallNative.
//
// How: Switches to the target realm only around the wrapped call, restores the caller realm on all exits, and roots return values before wrapping.

import builtins.object
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime
import std.math

const FnPropAttrs: u8 = shape.AttrConfigurable
const MaxStackWrappedArgs: int = 32

DefineWrappedFnProp(env: mut runtime.Env, f_val: word.Value, key: prop.PropertyKey, v: word.Value): bool {
    return object.DefinePropertyOrThrow(env, word.RefIndex(f_val), key, &runtime.DataDescriptor(v, FnPropAttrs))
}

// Spec (TC39 ShadowRealm Stage 2.7): 7.3.12 CopyNameAndLength (F, Target [ , prefix [ , argCount ] ]) (esid sec-copynameandlength)
/// Copies `length` and `name` from `t[target_slot]` onto wrapped function `t[wf_slot]` (`argCount = 0`).
/// Returns `word.True` on success, or a sentinel (`word.Exc` / `word.Term`) on abrupt completion.
CopyNameAndLength(env: mut runtime.Env, t: &runtime.Temps, wf_slot: u64, target_slot: u64): word.Value {
    length_key := prop.AtomPropertyKey(env.s.Cells(), env.names.length)
    name_key := prop.AtomPropertyKey(env.s.Cells(), env.names.name)

    // 2. Let hasLength be ? HasOwnProperty(Target, "length").
    target0 := t.Load(&*env.vs, target_slot)
    has_len := object.HasOwnProperty(env, word.RefIndex(target0), length_key)
    if word.IsSentinel(has_len) {
        return has_len
    }
    // 3. If hasLength is true, then
    var len_num: f64 = 0.0
    if has_len == word.True {
        // a. Let targetLen be ? Get(Target, "length").
        target1 := t.Load(&*env.vs, target_slot)
        target_len := runtime.GetProperty(env, word.RefIndex(target1), length_key, target1)
        if word.IsSentinel(target_len) {
            return target_len
        }
        // b. If targetLen is a Number, then
        if word.IsNumber(target_len) {
            tl := object.IntegerOrInfinity(value.NumberValue(target_len))
            // i-iii. Clamp +Inf -> +Inf, -Inf -> 0, else max(ToIntegerOrInfinity(targetLen) - 0, 0).
            len_num = math.Max(tl, 0.0)
        }
    }
    // 4. Perform SetFunctionLength(F, L).
    if !DefineWrappedFnProp(env, t.Load(&*env.vs, wf_slot), length_key, value.FromNumber(len_num)) {
        return word.Exc
    }

    // 5. Let targetName be ? Get(Target, "name").
    target2 := t.Load(&*env.vs, target_slot)
    target_name := runtime.GetProperty(env, word.RefIndex(target2), name_key, target2)
    if word.IsSentinel(target_name) {
        return target_name
    }
    // 6. If targetName is not a String, set targetName to the empty String.
    final_name := if word.IsString(target_name) { target_name } else { word.EncodeStringUnchecked(env.names.empty) }
    // 7. Perform SetFunctionName(F, targetName, prefix) (prefix = empty).
    if !DefineWrappedFnProp(env, t.Load(&*env.vs, wf_slot), name_key, final_name) {
        return word.Exc
    }
    return word.True
}

// Spec (TC39 ShadowRealm Stage 2.7): 3.1.2 WrappedFunctionCreate (esid sec-wrappedfunctioncreate)
/// Creates a `WrappedFunction` exotic object in `caller_realm_id` wrapping callable `target_val`.
/// Any abrupt non-`Term` error throws `TypeError` associated with `caller_realm_id`.
export WrappedFunctionCreate(env: mut runtime.Env, caller_realm_id: u32, target_val: word.Value): word.Value {
    // Temporaries: 0 = Target, 1 = new wrapped function.
    t := runtime.ReserveTopWith(env, [target_val, word.Undefined][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)

    // 1. Assert: IsCallable(Target) is true.
    target0 := t.Load(&*env.vs, 0)
    if !runtime.IsCallable(env, target0) {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Wrapped value must be primitive or callable")
    }
    wrapped_fn_index := WrappedNativeIndex(env) else {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "ShadowRealm WrappedFunction intrinsic not installed")
    }

    // 2. Let targetRealm be ? GetFunctionRealm(Target) (throws TypeError in callerRealm on revoked Proxy).
    target1 := t.Load(&*env.vs, 0)
    target_realm_id := GetFunctionRealmId(env, target1, caller_realm_id) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }

    // Resolve caller realm's subspace so [[Prototype]] points to callerRealm.[[Intrinsics]].[[%Function.prototype%]].
    caller_subspace := env.realm.RealmSubspaceId(caller_realm_id) else {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Caller realm unavailable for WrappedFunction")
    }

    // 3-6. Create wrapped exotic object (MethodFunction shape: callable + extensible, NOT a constructor).
    proto_key := realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto)
    root_key := shape.MakeRootShapeKey(cell.InstanceMethodFunction, proto_key, 2, Trunc[u8](closure.FunctionInternalWords(exotic.WrappedCaptureCount)), caller_subspace, 0)
    sid := env.ss.GetOrCreateRootShape(none, root_key) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    target2 := t.Load(&*env.vs, 0)
    wf_idx := exotic.WrappedFunctionCreateCell(mut h, sid, &rec, wrapped_fn_index, target2, caller_realm_id, target_realm_id) else {
        return runtime.InternalIn(env)
    }
    wf_val := word.EncodeObjectUnchecked(wf_idx)
    t.Store(mut *env.vs, 1, wf_val)

    // 7. Let result be CopyNameAndLength(wrapped, Target).
    copied := CopyNameAndLength(env, &t, 1, 0)
    if word.IsSentinel(copied) {
        if copied == word.Term || runtime.TermPending(&*env) {
            return word.Term
        }
        // 8. If result is an Abrupt Completion, throw a TypeError exception (from callerRealm).
        env.s.agent_cx.pending = word.Undefined
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Failed to copy wrapped function name or length")
    }
    // 9. Return wrapped.
    return t.Load(&*env.vs, 1)
}

// Spec (TC39 ShadowRealm Stage 2.7): 3.2.1 GetWrappedValue (esid sec-getwrappedvalue)
/// Wraps `val` for consumption inside `caller_realm_id`: primitives (including Symbol & BigInt)
/// pass unchanged; callable objects become a fresh `WrappedFunction` in `caller_realm_id`;
/// non-callable objects throw a `TypeError` in `caller_realm_id`.
export GetWrappedValue(env: mut runtime.Env, caller_realm_id: u32, val: word.Value): word.Value {
    // 1. If value is an Object, then
    if word.IsObject(val) {
        t := runtime.ReserveTopWith(env, [val][..]) else {
            return word.Exc
        }
        defer runtime.Release(env, t)
        // a. If IsCallable(value) is false, throw a TypeError exception.
        obj_w := t.Load(&*env.vs, 0)
        if !runtime.IsCallable(env, obj_w) {
            return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Cannot pass non-callable object across ShadowRealm boundary")
        }
        // b. Return ? WrappedFunctionCreate(callerRealm, value).
        return WrappedFunctionCreate(env, caller_realm_id, t.Load(&*env.vs, 0))
    }
    // 2. Return value.
    return val
}

// Spec (TC39 ShadowRealm Stage 2.7): 3.1.1 WrappedFunction.[[Call]] ( thisArgument, argumentsList )
// (esid sec-wrapped-function-exotic-objects-call-thisargument-argumentslist)
/// Native [[Call]] handler invoked by Ray / Call for every `WrappedFunction` exotic object.
export WrappedFunctionCallNative(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    // Root: slot 0 = callee (then Target), slot 1 = result, slots 2..(2 + argc - 1) = raw/wrapped arguments.
    total_temps := 2 + Cast[u64](argc)
    t := runtime.Reserve(env, fp, argc, total_temps) else {
        return word.Exc
    }
    defer runtime.Release(env, t)

    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    for i in 0..argc {
        t.Store(mut *env.vs, u64(2 +% i), runtime.Arg(&*env, fp, i))
    }

    wrapped_fn_index := WrappedNativeIndex(env) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WrappedFunction intrinsic missing")
    }
    var h_chk := runtime.HeapOf(mut *env.s)
    callee := t.Load(&*env.vs, 0)
    if !exotic.IsWrappedFunction(&h_chk, env.ss, callee, wrapped_fn_index) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Invalid WrappedFunction callee")
    }

    // 2. Let target be F.[[WrappedTargetFunction]]. 4. Let callerRealm be F.[[Realm]].
    callee_idx := word.RefIndex(callee)
    caller_realm_id := exotic.WrappedCallerRealmId(&h_chk, callee_idx)
    target_initial := exotic.WrappedTargetFunction(&h_chk, callee_idx)
    if !word.IsObject(target_initial) {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Wrapped target function is invalid")
    }
    t.Store(mut *env.vs, 0, target_initial)

    // 5. NOTE: Any exception objects produced after this point are associated with callerRealm.
    // 6. Let targetRealm be ? GetFunctionRealm(target).
    target_w0 := t.Load(&*env.vs, 0)
    target_realm_id := GetFunctionRealmId(env, target_w0, caller_realm_id) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }

    // 7-8. For each arg of argumentsList, wrap into targetRealm.
    for i in 0..argc {
        if runtime.TermPending(&*env) {
            return word.Term
        }
        slot := u64(2 +% i)
        arg_w := t.Load(&*env.vs, slot)
        wrapped_arg := GetWrappedValue(env, target_realm_id, arg_w)
        if word.IsSentinel(wrapped_arg) {
            if wrapped_arg == word.Term || runtime.TermPending(&*env) {
                return word.Term
            }
            // Note: wrapping failure creates a targetRealm or callerRealm error; per step 5, re-wrap in callerRealm.
            env.s.agent_cx.pending = word.Undefined
            return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Invalid argument crossed ShadowRealm boundary")
        }
        t.Store(mut *env.vs, slot, wrapped_arg)
    }

    // Switch active realm to targetRealm before calling target(undefined, wrappedArgs), restoring on all exits.
    prev_realm_id := SwitchEnvRealm(env, target_realm_id) else {
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "WrappedFunction target realm missing")
    }
    defer RestoreEnvRealm(env, prev_realm_id)

    // 9. Let result be Completion(Call(target, undefined, wrappedArgs)).
    var call_res: word.Value = word.Undefined
    n := Cast[int](argc)
    if n <= MaxStackWrappedArgs {
        var stack_args: [MaxStackWrappedArgs]word.Value = [word.Undefined; MaxStackWrappedArgs]
        for i in 0..argc {
            stack_args[Cast[int](i)] = t.Load(&*env.vs, u64(2 +% i))
        }
        call_res = runtime.Call(env, t.Load(&*env.vs, 0), word.Undefined, stack_args[0..n])
    } else {
        var sc := env.scratch.Sub() else {
            RestoreEnvRealm(env, prev_realm_id)
            return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Out of scratch memory during wrapped call")
        }
        defer sc.Free()
        var heap_args := sc.Slice[word.Value](n) else {
            RestoreEnvRealm(env, prev_realm_id)
            return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.RangeError, "Out of scratch memory during wrapped call")
        }
        for i in 0..argc {
            heap_args[Cast[int](i)] = t.Load(&*env.vs, u64(2 +% i))
        }
        call_res = runtime.Call(env, t.Load(&*env.vs, 0), word.Undefined, heap_args[..])
    }

    // Root call_res before switching realm back across potential allocations.
    t.Store(mut *env.vs, 1, call_res)
    // Restore caller's realm immediately after returning from target call.
    RestoreEnvRealm(env, prev_realm_id)

    res_w := t.Load(&*env.vs, 1)
    if word.IsSentinel(res_w) {
        if res_w == word.Term || runtime.TermPending(&*env) {
            return word.Term
        }
        // 11. Else (abrupt throw completion): throw a TypeError exception in callerRealm.
        env.s.agent_cx.pending = word.Undefined
        return ThrowErrorInRealm(env, caller_realm_id, runtime.ErrorKind.TypeError, "Wrapped target function threw an uncaught exception")
    }

    // 10. If result.[[Type]] is normal, return ? GetWrappedValue(callerRealm, result.[[Value]]).
    return GetWrappedValue(env, caller_realm_id, res_w)
}
