// Why: explicit resource management (`using` and `await using`) tracks disposable
// resources in scope order and chains disposal errors into SuppressedError.
// What: KindAsyncDisposeFulfill, KindAsyncDisposeReject, and internal disposal handlers.
// How: records resources and @@dispose/@@asyncDispose methods, runs LIFO disposal on scope
// exit, and roots all pending errors and continuations in Temps.

import oct_front.lumen
import oct_heap.word
import oct_object.closure
import oct_object.exotic
import oct_object.realm

/// PromiseInternalNative kind for async disposal fulfillment step continuation.
export const KindAsyncDisposeFulfill: i32 = 24
/// PromiseInternalNative kind for async disposal rejection step continuation.
export const KindAsyncDisposeReject: i32 = 25

// Creates a SuppressedError(error, suppressed, "An error was suppressed during disposal") object.
MakeSuppressedErrorIn(env: mut Env, new_err: word.Value, suppressed: word.Value): word.Value {
    t := ReserveTopWith(env, [new_err, suppressed, word.Undefined][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    if word.IsObject(env.realm.GetIntrinsic(realm.IntrinsicId.SuppressedError)) {
        msg_atom := env.s.InternBytes(env.atoms, "An error was suppressed during disposal".AsBytes()) else {
            return Fault(env, OutOfMemory)
        }
        ctor_now := env.realm.GetIntrinsic(realm.IntrinsicId.SuppressedError)
        args := [t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), word.EncodeStringUnchecked(msg_atom)]
        e := Construct(env, ctor_now, args[..], ctor_now)
        if !word.IsSentinel(e) {
            return e
        }
        // Fallback if SuppressedError constructor threw (clear pending unless Term).
        if e == word.Term {
            return word.Term
        }
        env.s.agent_cx.pending = word.Undefined
    }
    // Minimal realm fallback when SuppressedError intrinsic is not installed.
    o_opt := NewError(env, ErrorKind.Internal, "An error was suppressed during disposal".AsBytes()) else err {
        return Fault(env, err)
    }
    o := o_opt else {
        return InternalIn(env)
    }
    t.Store(mut *env.vs, 2, o)
    err_atom := env.s.InternBytes(env.atoms, "error".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    sup_atom := env.s.InternBytes(env.atoms, "suppressed".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    _ = GenericDefineNamed(env, t.Load(&*env.vs, 2), err_atom, t.Load(&*env.vs, 0))
    _ = GenericDefineNamed(env, t.Load(&*env.vs, 2), sup_atom, t.Load(&*env.vs, 1))
    return t.Load(&*env.vs, 2)
}

// ECMA-262 7.5.4 AddDisposableResource (`Op.AddDisposable stack, v, hint, f`; dispatched in `Perform`).
AddDisposableAt(env: mut Env, fp: u64, x: &Exited): Resume {
    stack_reg := Reg(x, 0)
    v := In(&*env, fp, x, 1)
    hint := Trunc[i32](x.ins.operands[2].val)
    is_async := hint != 0

    // 1. If V is null or undefined: sync is a no-op; async pushes a dummy async tick resource.
    if word.IsUndefinedOrNull(v) {
        if !is_async {
            return Resume(fp: fp, pc: x.next, raise: word.Undefined)
        }
        r := PushDisposableRecord(env, fp, stack_reg, word.Undefined, word.Undefined, hint)
        if word.IsSentinel(r) {
            return Resume(fp: fp, pc: x.ins.pc, raise: r)
        }
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }
    // 2. If V is not an Object, throw a TypeError.
    if !word.IsObject(v) {
        return Resume(fp: fp, pc: x.ins.pc, raise: ThrowIn(env, ErrorKind.TypeError, "Disposable resource must be an object"))
    }
    // 3. GetDisposeMethod(V, hint).
    t := ReserveTopWith(env, [v, word.Undefined][..]) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }
    defer Release(env, t)
    var method := word.Undefined
    if is_async {
        if env.names.async_dispose != 0 {
            method = GenericGetKeyed(env, t.Load(&*env.vs, 0), word.EncodeSymbolUnchecked(env.names.async_dispose))
            if word.IsSentinel(method) {
                return Resume(fp: fp, pc: x.ins.pc, raise: method)
            }
        }
        if word.IsUndefinedOrNull(method) && env.names.dispose != 0 {
            method = GenericGetKeyed(env, t.Load(&*env.vs, 0), word.EncodeSymbolUnchecked(env.names.dispose))
            if word.IsSentinel(method) {
                return Resume(fp: fp, pc: x.ins.pc, raise: method)
            }
        }
    } else if env.names.dispose != 0 {
        method = GenericGetKeyed(env, t.Load(&*env.vs, 0), word.EncodeSymbolUnchecked(env.names.dispose))
        if word.IsSentinel(method) {
            return Resume(fp: fp, pc: x.ins.pc, raise: method)
        }
    }
    t.Store(mut *env.vs, 1, method)
    if !IsCallable(env, t.Load(&*env.vs, 1)) {
        return Resume(fp: fp, pc: x.ins.pc, raise: ThrowIn(env, ErrorKind.TypeError, "Object is not disposable"))
    }
    r := PushDisposableRecord(env, fp, stack_reg, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), hint)
    if word.IsSentinel(r) {
        return Resume(fp: fp, pc: x.ins.pc, raise: r)
    }
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// Lazily initializes `stack_reg` as a JS Array and pushes `[v, method, hint]` `CaptureList`.
PushDisposableRecord(env: mut Env, fp: u64, stack_reg: u32, v: word.Value, method: word.Value, hint: i32): word.Value {
    cur := env.vs.ReadReg(fp, stack_reg)
    t := ReserveTopWith(env, [cur, v, method, word.Undefined][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    if !word.IsObject(t.Load(&*env.vs, 0)) {
        arr := NewArrayIn(env)
        if word.IsSentinel(arr) {
            return arr
        }
        t.Store(mut *env.vs, 0, arr)
        env.vs.WriteReg(fp, stack_reg, t.Load(&*env.vs, 0))
    }
    var h := HeapOf(mut *env.s)
    var rec: [3]word.Value = [t.Load(&*env.vs, 1), t.Load(&*env.vs, 2), word.BoxInt32(hint)]
    cl := closure.NewCaptureList(mut h, rec[..]) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 3, word.EncodeObjectUnchecked(cl))
    len := ArrayLenIn(env, word.RefIndex(t.Load(&*env.vs, 0)))
    _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 0)), len, t.Load(&*env.vs, 3), true) else err {
        return Fault(env, err)
    }
    return word.Undefined
}

// ECMA-262 7.5.6 DisposeResources (`Op.DisposeResources stack, kind, val`; dispatched in `Perform`).
DisposeResourcesAt(env: mut Env, fp: u64, x: &Exited): Resume {
    stack_reg := Reg(x, 0)
    kind_reg := Reg(x, 1)
    val_reg := Reg(x, 2)
    stack_val := env.vs.ReadReg(fp, stack_reg)
    if !word.IsObject(stack_val) {
        env.vs.WriteReg(fp, stack_reg, word.Undefined)
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }
    kind_w := env.vs.ReadReg(fp, kind_reg)
    val_w := env.vs.ReadReg(fp, val_reg)
    throw_w := word.BoxInt32(lumen.CompletionThrow)
    has_err := kind_w == throw_w

    // Temps: 0=stack, 1=err_val, 2=entry, 3=v, 4=method, 5..7=cap.
    t := ReserveTopWith(env, [stack_val, val_w, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined][..]) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }
    defer Release(env, t)
    s0 := t.Load(&*env.vs, 0)
    len := ArrayLenIn(env, word.RefIndex(s0))
    if len == 0 {
        env.vs.WriteReg(fp, stack_reg, word.Undefined)
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }
    // Check if any resource in the stack has hint == async (1).
    var any_async := false
    var ci: u32 = 0
    for ci < len {
        ent := ReadArrayElemIn(env, word.RefIndex(t.Load(&*env.vs, 0)), ci)
        if word.IsObject(ent) && word.UnboxInt32(CaptureListAtIn(&*env, word.RefIndex(ent), 3, 2)) != 0 {
            any_async = true
            break
        }
        ci = ci +% 1
    }
    if !any_async {
        // Synchronous LIFO disposal.
        var cur_err := has_err
        var idx := len
        for idx > 0 {
            idx = idx -% 1
            ent := ReadArrayElemIn(env, word.RefIndex(t.Load(&*env.vs, 0)), idx)
            if !word.IsObject(ent) {
                continue
            }
            t.Store(mut *env.vs, 2, ent)
            eidx := word.RefIndex(ent)
            t.Store(mut *env.vs, 3, CaptureListAtIn(&*env, eidx, 3, 0))
            t.Store(mut *env.vs, 4, CaptureListAtIn(&*env, eidx, 3, 1))
            if !word.IsObject(t.Load(&*env.vs, 4)) {
                continue
            }
            res := Call0(env, t.Load(&*env.vs, 4), t.Load(&*env.vs, 3))
            if res == word.Term {
                return Resume(fp: fp, pc: x.ins.pc, raise: word.Term)
            }
            if word.IsSentinel(res) {
                e2 := TakePending(env)
                if !cur_err {
                    cur_err = true
                    t.Store(mut *env.vs, 1, e2)
                } else {
                    se := MakeSuppressedErrorIn(env, e2, t.Load(&*env.vs, 1))
                    if word.IsSentinel(se) {
                        return Resume(fp: fp, pc: x.ins.pc, raise: se)
                    }
                    t.Store(mut *env.vs, 1, se)
                }
            }
        }
        env.vs.WriteReg(fp, stack_reg, word.Undefined)
        if cur_err {
            env.vs.WriteReg(fp, kind_reg, word.BoxInt32(lumen.CompletionThrow))
            env.vs.WriteReg(fp, val_reg, t.Load(&*env.vs, 1))
        }
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }

    // Async LIFO disposal: build a Promise settled after all resources dispose (awaited by the immediately
    // following `Await stack, stack, idx` emitted by `gen_stmt.mk:165`).
    t.Store(mut *env.vs, 5, PromiseConstructorOf(&*env))
    made := NewPromiseCapability(env, &t, 5, false)
    if word.IsSentinel(made) {
        return Resume(fp: fp, pc: x.ins.pc, raise: made)
    }
    st := AsyncDisposeAdvance(env, &t, 0, len, has_err, 1, 5)
    if word.IsSentinel(st) {
        return Resume(fp: fp, pc: x.ins.pc, raise: st)
    }
    env.vs.WriteReg(fp, stack_reg, t.Load(&*env.vs, 5))
    // When prior error is folded into the disposal Promise, clear `kind_reg` so `Await` throws it once (or
    // throws the combined `SuppressedError` if a disposer also throws/rejects).
    if has_err {
        env.vs.WriteReg(fp, kind_reg, word.BoxInt32(lumen.CompletionNormal))
        env.vs.WriteReg(fp, val_reg, word.Undefined)
    }
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// Advances async LIFO disposal starting at `remaining` down to 0, chaining `PerformPromiseThen` for each async step.
AsyncDisposeAdvance(
    env: mut Env,
    t: &Temps,
    stack_slot: u64,
    remaining: u32,
    has_err: bool,
    err_slot: u64,
    cap_slot: u64,
): word.Value {
    var rem := remaining
    var cur_err := has_err
    for rem > 0 {
        rem = rem -% 1
        ent := ReadArrayElemIn(env, word.RefIndex(t.Load(&*env.vs, stack_slot)), rem)
        if !word.IsObject(ent) {
            continue
        }
        eidx := word.RefIndex(ent)
        res_v := CaptureListAtIn(&*env, eidx, 3, 0)
        method := CaptureListAtIn(&*env, eidx, 3, 1)
        hint_w := CaptureListAtIn(&*env, eidx, 3, 2)
        hint := word.UnboxInt32(hint_w)
        // Call method (or `undefined` for null/undefined async resource tick).
        var call_res := word.Undefined
        if word.IsObject(method) {
            call_res = Call0(env, method, res_v)
            if call_res == word.Term {
                return word.Term
            }
            if word.IsSentinel(call_res) {
                e2 := TakePending(env)
                if !cur_err {
                    cur_err = true
                    t.Store(mut *env.vs, err_slot, e2)
                } else {
                    se := MakeSuppressedErrorIn(env, e2, t.Load(&*env.vs, err_slot))
                    if word.IsSentinel(se) {
                        return se
                    }
                    t.Store(mut *env.vs, err_slot, se)
                }
                continue
            }
        }
        if hint != 0 {
            // Await `call_res` via PromiseResolve + PerformPromiseThen, continuing with `rem`.
            // Captures for continuation: [stack, rem, has_err, err_val, cap_p, cap_res, cap_rej] (7 captures + kind = 8).
            init_ct := [
                t.Load(&*env.vs, stack_slot),
                word.BoxInt32(Cast[i32](rem)),
                word.BoxBool(cur_err),
                t.Load(&*env.vs, err_slot),
                t.Load(&*env.vs, cap_slot),
                t.Load(&*env.vs, cap_slot +% 1),
                t.Load(&*env.vs, cap_slot +% 2),
                PromiseConstructorOf(&*env),
                word.Undefined,
                word.Undefined,
                call_res,
                word.Undefined,
                word.Undefined,
                word.Undefined,
            ]
            ct := ReserveTopWith(env, init_ct[..]) else {
                return word.Exc
            }
            defer Release(env, ct)
            wp := PromiseResolve(env, &ct, 7)
            if !word.IsSentinel(wp) {
                ct.Store(mut *env.vs, 11, wp)
            } else {
                if wp == word.Term {
                    return word.Term
                }
                e2 := TakePending(env)
                if !cur_err {
                    cur_err = true
                    t.Store(mut *env.vs, err_slot, e2)
                } else {
                    se := MakeSuppressedErrorIn(env, e2, t.Load(&*env.vs, err_slot))
                    if word.IsSentinel(se) {
                        return se
                    }
                    t.Store(mut *env.vs, err_slot, se)
                }
                continue
            }
            on_ful := NewPromiseFunction(env, KindAsyncDisposeFulfill, 1, 8, &ct, 0)
            if word.IsSentinel(on_ful) {
                return on_ful
            }
            ct.Store(mut *env.vs, 12, on_ful)
            on_rej := NewPromiseFunction(env, KindAsyncDisposeReject, 1, 8, &ct, 0)
            if word.IsSentinel(on_rej) {
                return on_rej
            }
            ct.Store(mut *env.vs, 13, on_rej)
            init_tt := [ct.Load(&*env.vs, 11), ct.Load(&*env.vs, 12), ct.Load(&*env.vs, 13), word.Undefined, word.Undefined, word.Undefined]
            then_t := ReserveTopWith(env, init_tt[..]) else {
                return word.Exc
            }
            defer Release(env, then_t)
            return PerformPromiseThen(env, &then_t, 0, 3)
        }
    }
    if cur_err {
        return CapReject(env, t, cap_slot, t.Load(&*env.vs, err_slot))
    }
    return CapResolve(env, t, cap_slot, word.Undefined)
}

/// Dispatched by `PromiseInternalNative` for `KindAsyncDisposeFulfill` and `KindAsyncDisposeReject`.
AsyncDisposeContinuationNative(env: mut Env, fp: u64, rejected: bool): word.Value {
    rem_w := PromiseSlot(env, fp, 2)
    rem := Cast[u32](word.UnboxInt32(rem_w))
    he_w := PromiseSlot(env, fp, 3)
    var has_err := he_w == word.True
    // Temps: 0=stack, 1=err_val, 2..4=cap, 5=arg0.
    init_adc := [
        PromiseSlot(env, fp, 1),
        PromiseSlot(env, fp, 4),
        PromiseSlot(env, fp, 5),
        PromiseSlot(env, fp, 6),
        PromiseSlot(env, fp, 7),
        Arg(&*env, fp, 0),
    ]
    t := ReserveTopWith(env, init_adc[..]) else {
        return word.Exc
    }
    defer Release(env, t)
    if rejected {
        if has_err {
            se := MakeSuppressedErrorIn(env, t.Load(&*env.vs, 5), t.Load(&*env.vs, 1))
            if word.IsSentinel(se) {
                return se
            }
            t.Store(mut *env.vs, 1, se)
        } else {
            has_err = true
            t.Store(mut *env.vs, 1, t.Load(&*env.vs, 5))
        }
    }
    r := AsyncDisposeAdvance(env, &t, 0, rem, has_err, 1, 2)
    return if word.IsSentinel(r) { r } else { word.Undefined }
}
