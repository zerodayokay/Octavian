// Why: Implements the `SuppressedError` constructor and internal `SuppressedError` creation helper for disposal error chaining.
// What: `CreateInternalSuppressedError`, `SuppressedError`, `SuppressedErrorNative`.
// How: Allocates an `InstanceError` with stack capture, installs configurable non-enumerable `error` and `suppressed` data properties (plus optional `message` without `cause`), and roots all operands in `runtime.Temps`.

import builtins.errors
import builtins.object
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import runtime

/// Temporaries for `SuppressedError` construction.
const SEObj: u64 = 0
const SEProto: u64 = 1
const SEErr: u64 = 2
const SESup: u64 = 3
const SEMsg: u64 = 4
const SEScratch: u64 = 5
const SECells: u64 = 6

/// Allocates a new `InstanceError` cell with root shape `%Error.prototype%` and captures stack frames.
AllocSuppressedErrorCell(
    env: mut runtime.Env,
    t: &runtime.Temps,
    fp_opt: ?u64,
    obj_slot: u64,
    scratch_slot: u64,
): bool {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceError, realm.EncodeIntrinsicProto(realm.IntrinsicId.ErrorProto), 3, 2, env.realm.Subspace(), 0)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedAny, &closure.NoSlots) else {
        _ = runtime.InternalIn(env)
        return false
    }
    if !h.StoreRaw64(o.idx, o.size, errors.OffErrorData, 0) || !h.InitValue(o.idx, o.size, errors.OffErrorValue, word.Undefined) {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, obj_slot, word.EncodeObjectUnchecked(o.idx))
    var frames: [errors.MaxStackFrames]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: 0); errors.MaxStackFrames]
    frame_n := if fp := fp_opt {
        errors.CaptureStackFrames(env, fp, errors.NoOptArg, true, mut frames)
    } else {
        runtime.WalkStack(&*env, mut frames)
    }
    return errors.StoreCapturedFrames(env, t, obj_slot, scratch_slot, frames[0..frame_n])
}

/// Initializes prototype, optional `message`, `error`, and `suppressed` on the Error cell in `t[obj_slot]`.
PopulateSuppressedError(
    env: mut runtime.Env,
    t: &runtime.Temps,
    fp_opt: ?u64,
    proto_slot: u64,
    err_slot: u64,
    sup_slot: u64,
    msg_slot: ?u64,
    obj_slot: u64,
    scratch_slot: u64,
): word.Value {
    if !AllocSuppressedErrorCell(env, t, fp_opt, obj_slot, scratch_slot) {
        return word.Exc
    }
    proto := t.Load(&*env.vs, proto_slot)
    if word.IsObject(proto) && proto != env.realm.GetIntrinsic(realm.IntrinsicId.ErrorProto) {
        r := runtime.SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), proto)
        if word.IsSentinel(r) {
            return r
        }
        if r == word.False {
            return runtime.InternalIn(env)
        }
    }
    // 3. If message is not undefined, then
    if ms := msg_slot {
        msg_arg := t.Load(&*env.vs, ms)
        if !word.IsUndefined(msg_arg) {
            // 3.a. Let messageString be ? ToString(message).
            msg_str := runtime.ToString(env, msg_arg)
            if word.IsSentinel(msg_str) {
                return msg_str
            }
            t.Store(mut *env.vs, scratch_slot, msg_str)
            // 3.b. Perform CreateNonEnumerableDataPropertyOrThrow(obj, "message", messageString).
            if !errors.DefineHidden(env, t.Load(&*env.vs, obj_slot), prop.AtomPropertyKey(env.s.Cells(), env.names.message), t.Load(&*env.vs, scratch_slot)) {
                return word.Exc
            }
        }
    }
    // 4. Perform CreateNonEnumerableDataPropertyOrThrow(obj, "error", error).
    err_atom := InternAtom(env, "error") else {
        return word.Exc
    }
    t.Store(mut *env.vs, scratch_slot, word.EncodeStringUnchecked(err_atom))
    if !errors.DefineHidden(env, t.Load(&*env.vs, obj_slot), prop.AtomPropertyKey(env.s.Cells(), word.RefIndex(t.Load(&*env.vs, scratch_slot))), t.Load(&*env.vs, err_slot)) {
        return word.Exc
    }
    // 5. Perform CreateNonEnumerableDataPropertyOrThrow(obj, "suppressed", suppressed).
    sup_atom := InternAtom(env, "suppressed") else {
        return word.Exc
    }
    t.Store(mut *env.vs, scratch_slot, word.EncodeStringUnchecked(sup_atom))
    if !errors.DefineHidden(env, t.Load(&*env.vs, obj_slot), prop.AtomPropertyKey(env.s.Cells(), word.RefIndex(t.Load(&*env.vs, scratch_slot))), t.Load(&*env.vs, sup_slot)) {
        return word.Exc
    }
    // 6. Return obj.
    return t.Load(&*env.vs, obj_slot)
}

/// Creates a `SuppressedError` internally for `DisposeResources` step 4.c.iii.1 (`error = t[err_slot]`,
/// `suppressed = t[sup_slot]`, no `message`), storing into `t[out_slot]`.
export CreateInternalSuppressedError(
    env: mut runtime.Env,
    t: &runtime.Temps,
    err_slot: u64,
    sup_slot: u64,
    proto_slot: u64,
    out_slot: u64,
    scratch_slot: u64,
): word.Value {
    t.Store(mut *env.vs, proto_slot, SuppressedErrorProtoObject(env))
    return PopulateSuppressedError(env, t, none, proto_slot, err_slot, sup_slot, none, out_slot, scratch_slot)
}

// ECMA-262 20.5.8.1.1 SuppressedError (sec-suppressederror)
/// `SuppressedError(error, suppressed, message)`: creates and initializes a `SuppressedError` object.
export SuppressedError(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, SECells, SuppressedErrorIn)
}

SuppressedErrorIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If NewTarget is undefined, let newTarget be the active function object; else let newTarget be NewTarget.
    nt := errors.NewTargetOrCallee(env, fp)
    // 2. Let obj be ? OrdinaryCreateFromConstructor(newTarget, "%SuppressedError.prototype%", « [[ErrorData]] »).
    if proto := object.PrototypeFrom(env, nt, realm.IntrinsicId.SuppressedErrorProto) {
        if word.IsSentinel(proto) {
            return proto
        }
        t.Store(mut *env.vs, SEProto, proto)
    } else {
        t.Store(mut *env.vs, SEProto, SuppressedErrorProtoObject(env))
    }
    t.Store(mut *env.vs, SEErr, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, SESup, runtime.Arg(&*env, fp, 1))
    t.Store(mut *env.vs, SEMsg, runtime.Arg(&*env, fp, 2))
    return PopulateSuppressedError(env, t, some(fp), SEProto, SEErr, SESup, some(SEMsg), SEObj, SEScratch)
}

/// Exported alias for `SuppressedError` native table registration.
export SuppressedErrorNative(env: mut runtime.Env, fp: u64): word.Value {
    return SuppressedError(env, fp)
}
