// Why: bytecode iterator opcodes and async-from-sync iterator adapters connect Ray and
// async generators to ECMA-262 sync and async iteration protocols.
// What: KindAsyncFromSyncNext, KindAsyncFromSyncReturn, KindAsyncFromSyncThrow,
// KindAsyncFromSyncUnwrap, and internal bytecode iterator handlers.
// How: wraps sync iterators in %AsyncFromSyncIteratorPrototype% promise continuations and
// roots all intermediate iterator records and promises in Temps.

import oct_heap.word
import oct_object.prop
import oct_object.realm

/// PromiseInternalNative kind for `%AsyncFromSyncIteratorPrototype%.next`.
export const KindAsyncFromSyncNext: i32 = 20
/// PromiseInternalNative kind for `%AsyncFromSyncIteratorPrototype%.return`.
export const KindAsyncFromSyncReturn: i32 = 21
/// PromiseInternalNative kind for `%AsyncFromSyncIteratorPrototype%.throw`.
export const KindAsyncFromSyncThrow: i32 = 22
/// PromiseInternalNative kind for async-from-sync iterator value unwrap function.
export const KindAsyncFromSyncUnwrap: i32 = 23

// `Op.GetIterator rec, o, f`: writes 3-register record [rec=iter, rec+1=next, rec+2=false].
GetIteratorAt(env: mut Env, fp: u64, x: &Exited): Resume {
    rec := Reg(x, 0)
    o := In(&*env, fp, x, 1)
    t := ReserveTopWith(env, [o, word.Undefined, word.Undefined, word.Undefined][..]) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }
    defer Release(env, t)
    r := GetIterator(env, &t, 0, 1, 2, 3)
    if word.IsSentinel(r) {
        return Resume(fp: fp, pc: x.ins.pc, raise: r)
    }
    env.vs.WriteReg(fp, rec, t.Load(&*env.vs, 1))
    env.vs.WriteReg(fp, rec +% 1, t.Load(&*env.vs, 2))
    env.vs.WriteReg(fp, rec +% 2, word.False)
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// ECMA-262 7.4.4 GetIterator(obj, async) (`Op.GetAsyncIterator rec, o, f`).
GetAsyncIteratorAt(env: mut Env, fp: u64, x: &Exited): Resume {
    rec := Reg(x, 0)
    o := In(&*env, fp, x, 1)
    // Temps: 0=o, 1=method/iter, 2=next, 3=scratch, 4=wrap.
    t := ReserveTopWith(env, [o, word.Undefined, word.Undefined, word.Undefined, word.Undefined][..]) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }
    defer Release(env, t)
    // 2.a. Let method be ? GetMethod(obj, %Symbol.asyncIterator%).
    var has_async_method := false
    if env.names.async_iterator != 0 {
        sym_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), env.names.async_iterator))
        m := GetV(env, t.Load(&*env.vs, 0), sym_key) else err {
            return Resume(fp: fp, pc: x.ins.pc, raise: Fault(env, err))
        }
        if word.IsSentinel(m) {
            return Resume(fp: fp, pc: x.ins.pc, raise: m)
        }
        if !word.IsUndefinedOrNull(m) {
            t.Store(mut *env.vs, 1, m)
            if !IsCallable(env, t.Load(&*env.vs, 1)) {
                return Resume(fp: fp, pc: x.ins.pc, raise: ThrowIn(env, ErrorKind.TypeError, "Symbol.asyncIterator is not a function"))
            }
            has_async_method = true
        }
    }
    if has_async_method {
        iter := Call0(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 0))
        if word.IsSentinel(iter) {
            return Resume(fp: fp, pc: x.ins.pc, raise: iter)
        }
        if !word.IsObject(iter) {
            return Resume(fp: fp, pc: x.ins.pc, raise: ThrowIn(env, ErrorKind.TypeError, "Async iterator result is not an object"))
        }
        t.Store(mut *env.vs, 1, iter)
        next_atom := env.s.InternBytes(env.atoms, "next".AsBytes()) else {
            return Resume(fp: fp, pc: x.ins.pc, raise: Fault(env, OutOfMemory))
        }
        next_fn := GenericGetNamed(env, t.Load(&*env.vs, 1), next_atom)
        if word.IsSentinel(next_fn) {
            return Resume(fp: fp, pc: x.ins.pc, raise: next_fn)
        }
        t.Store(mut *env.vs, 2, next_fn)
        env.vs.WriteReg(fp, rec, t.Load(&*env.vs, 1))
        env.vs.WriteReg(fp, rec +% 1, t.Load(&*env.vs, 2))
        env.vs.WriteReg(fp, rec +% 2, word.False)
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }
    // 2.b. If method is undefined, fallback to sync iterator wrapped in CreateAsyncFromSyncIterator.
    got := GetIterator(env, &t, 0, 1, 2, 3)
    if word.IsSentinel(got) {
        return Resume(fp: fp, pc: x.ins.pc, raise: got)
    }
    wrap := CreateAsyncFromSyncIterator(env, &t, 1, 2, 4)
    if word.IsSentinel(wrap) {
        return Resume(fp: fp, pc: x.ins.pc, raise: wrap)
    }
    t.Store(mut *env.vs, 4, wrap)
    next_atom := env.s.InternBytes(env.atoms, "next".AsBytes()) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: Fault(env, OutOfMemory))
    }
    next_fn := GenericGetNamed(env, t.Load(&*env.vs, 4), next_atom)
    if word.IsSentinel(next_fn) {
        return Resume(fp: fp, pc: x.ins.pc, raise: next_fn)
    }
    t.Store(mut *env.vs, 2, next_fn)
    env.vs.WriteReg(fp, rec, t.Load(&*env.vs, 4))
    env.vs.WriteReg(fp, rec +% 1, t.Load(&*env.vs, 2))
    env.vs.WriteReg(fp, rec +% 2, word.False)
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// ECMA-262 27.1.4.1 CreateAsyncFromSyncIterator: builds an object wrapping `(syncIter, syncNext)` with
// `.next`, `.return`, and `.throw` backed by `PromiseInternalNative`.
CreateAsyncFromSyncIterator(env: mut Env, t: &Temps, iter_slot: u64, next_slot: u64, out_slot: u64): word.Value {
    obj := NewOrdinaryObject(env, word.Undefined, realm.IntrinsicId.ObjectProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, out_slot, obj)
    // Captures: 0=kind, 1=syncIter, 2=syncNext (packed in consecutive temps at iter_slot, next_slot).
    init_bt := [t.Load(&*env.vs, iter_slot), t.Load(&*env.vs, next_slot), word.Undefined]
    bt := ReserveTopWith(env, init_bt[..]) else {
        return word.Exc
    }
    defer Release(env, bt)
    next_fn := NewPromiseFunction(env, KindAsyncFromSyncNext, 1, 3, &bt, 0)
    if word.IsSentinel(next_fn) {
        return next_fn
    }
    bt.Store(mut *env.vs, 2, next_fn)
    next_atom := env.s.InternBytes(env.atoms, "next".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    r1 := GenericDefineNamed(env, t.Load(&*env.vs, out_slot), next_atom, bt.Load(&*env.vs, 2))
    if word.IsSentinel(r1) {
        return r1
    }
    ret_fn := NewPromiseFunction(env, KindAsyncFromSyncReturn, 1, 3, &bt, 0)
    if word.IsSentinel(ret_fn) {
        return ret_fn
    }
    bt.Store(mut *env.vs, 2, ret_fn)
    ret_atom := env.s.InternBytes(env.atoms, "return".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    r2 := GenericDefineNamed(env, t.Load(&*env.vs, out_slot), ret_atom, bt.Load(&*env.vs, 2))
    if word.IsSentinel(r2) {
        return r2
    }
    throw_fn := NewPromiseFunction(env, KindAsyncFromSyncThrow, 1, 3, &bt, 0)
    if word.IsSentinel(throw_fn) {
        return throw_fn
    }
    bt.Store(mut *env.vs, 2, throw_fn)
    throw_atom := env.s.InternBytes(env.atoms, "throw".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    r3 := GenericDefineNamed(env, t.Load(&*env.vs, out_slot), throw_atom, bt.Load(&*env.vs, 2))
    if word.IsSentinel(r3) {
        return r3
    }
    return t.Load(&*env.vs, out_slot)
}

// ECMA-262 27.1.4.4 AsyncFromSyncIteratorContinuation(result, promiseCapability, syncIteratorRecord, closeOnRejection)
AsyncFromSyncContinuation(env: mut Env, t: &Temps, res_slot: u64, cap_slot: u64): word.Value {
    // 1. Let done be Completion(IteratorComplete(result)).
    done_atom := env.s.InternBytes(env.atoms, "done".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    done_v := GenericGetNamed(env, t.Load(&*env.vs, res_slot), done_atom)
    if word.IsSentinel(done_v) {
        if done_v == word.Term {
            return word.Term
        }
        err := TakePending(env)
        _ = CapReject(env, t, cap_slot, err)
        return t.Load(&*env.vs, cap_slot)
    }
    done_w := ToBoolean(env, done_v)
    done := done_w == word.True
    // 3. Let value be Completion(IteratorValue(result)).
    val_atom := env.s.InternBytes(env.atoms, "value".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    val := GenericGetNamed(env, t.Load(&*env.vs, res_slot), val_atom)
    if word.IsSentinel(val) {
        if val == word.Term {
            return word.Term
        }
        err := TakePending(env)
        _ = CapReject(env, t, cap_slot, err)
        return t.Load(&*env.vs, cap_slot)
    }
    // 5. Let valueWrapper be Completion(PromiseResolve(%Promise%, value)).
    // Temps: 0..2 = resolve_cap, 3 = value, 4 = wrapped_promise, 5 = onFulfill, 6 = onReject, 7 = done_bool.
    init_wt := [PromiseConstructorOf(&*env), word.Undefined, word.Undefined, val, word.Undefined, word.Undefined, word.Undefined, word.BoxBool(done)]
    wt := ReserveTopWith(env, init_wt[..]) else {
        return word.Exc
    }
    defer Release(env, wt)
    wp := PromiseResolve(env, &wt, 0)
    if word.IsSentinel(wp) {
        if wp == word.Term {
            return word.Term
        }
        err := TakePending(env)
        _ = CapReject(env, t, cap_slot, err)
        return t.Load(&*env.vs, cap_slot)
    }
    wt.Store(mut *env.vs, 4, wp)
    // 8. Let unwrap be CreateBuiltinFunction(KindAsyncFromSyncUnwrap, 1, "", « done »).
    unwrap := NewPromiseFunction(env, KindAsyncFromSyncUnwrap, 1, 2, &wt, 7)
    if word.IsSentinel(unwrap) {
        return unwrap
    }
    wt.Store(mut *env.vs, 5, unwrap)
    wt.Store(mut *env.vs, 6, word.Undefined)
    // 14. Perform PerformPromiseThen(valueWrapper, onFulfilled, onRejected, promiseCapability).
    init_tt := [wt.Load(&*env.vs, 4), wt.Load(&*env.vs, 5), word.Undefined, t.Load(&*env.vs, cap_slot), t.Load(&*env.vs, cap_slot +% 1), t.Load(&*env.vs, cap_slot +% 2)]
    then_t := ReserveTopWith(env, init_tt[..]) else {
        return word.Exc
    }
    defer Release(env, then_t)
    pr := PerformPromiseThen(env, &then_t, 0, 3)
    if word.IsSentinel(pr) {
        return pr
    }
    return t.Load(&*env.vs, cap_slot)
}

/// Dispatched by `PromiseInternalNative` for `KindAsyncFromSyncNext`.
AsyncFromSyncNextNative(env: mut Env, fp: u64): word.Value {
    // Temps: 0..2 = cap, 3 = syncIter, 4 = syncNext, 5 = arg0, 6 = res.
    argc := ArgCount(&*env, fp)
    arg0 := if argc > 0 { Arg(&*env, fp, 0) } else { word.Undefined }
    init_t := [PromiseConstructorOf(&*env), word.Undefined, word.Undefined, PromiseSlot(env, fp, 1), PromiseSlot(env, fp, 2), arg0, word.Undefined]
    t := ReserveTopWith(env, init_t[..]) else {
        return word.Exc
    }
    defer Release(env, t)
    made := NewPromiseCapability(env, &t, 0, false)
    if word.IsSentinel(made) {
        return made
    }
    res := IteratorNext(env, &t, 3, 4, argc > 0, 5)
    if word.IsSentinel(res) {
        if res == word.Term {
            return word.Term
        }
        err := TakePending(env)
        _ = CapReject(env, &t, 0, err)
        return t.Load(&*env.vs, 0)
    }
    t.Store(mut *env.vs, 6, res)
    return AsyncFromSyncContinuation(env, &t, 6, 0)
}

/// Dispatched by `PromiseInternalNative` for `KindAsyncFromSyncReturn` and `KindAsyncFromSyncThrow`.
AsyncFromSyncMethodNative(env: mut Env, fp: u64, is_return: bool): word.Value {
    argc := ArgCount(&*env, fp)
    arg0 := if argc > 0 { Arg(&*env, fp, 0) } else { word.Undefined }
    // Temps: 0..2 = cap, 3 = syncIter, 4 = method, 5 = arg0, 6 = res.
    init_t := [PromiseConstructorOf(&*env), word.Undefined, word.Undefined, PromiseSlot(env, fp, 1), word.Undefined, arg0, word.Undefined]
    t := ReserveTopWith(env, init_t[..]) else {
        return word.Exc
    }
    defer Release(env, t)
    made := NewPromiseCapability(env, &t, 0, false)
    if word.IsSentinel(made) {
        return made
    }
    m_name := if is_return { "return" } else { "throw" }
    m_atom := env.s.InternBytes(env.atoms, m_name.AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    m_fn := GenericGetNamed(env, t.Load(&*env.vs, 3), m_atom)
    if word.IsSentinel(m_fn) {
        if m_fn == word.Term {
            return word.Term
        }
        err := TakePending(env)
        _ = CapReject(env, &t, 0, err)
        return t.Load(&*env.vs, 0)
    }
    if word.IsUndefinedOrNull(m_fn) {
        if is_return {
            ir := CreateIterResultObject(env, t.Load(&*env.vs, 5), true)
            if word.IsSentinel(ir) {
                return ir
            }
            _ = CapResolve(env, &t, 0, ir)
            return t.Load(&*env.vs, 0)
        }
        _ = CapReject(env, &t, 0, t.Load(&*env.vs, 5))
        return t.Load(&*env.vs, 0)
    }
    t.Store(mut *env.vs, 4, m_fn)
    if !IsCallable(env, t.Load(&*env.vs, 4)) {
        te := ThrowIn(env, ErrorKind.TypeError, "Iterator method is not callable")
        _ = te
        err := TakePending(env)
        _ = CapReject(env, &t, 0, err)
        return t.Load(&*env.vs, 0)
    }
    var res := word.Undefined
    if argc > 0 {
        args := [t.Load(&*env.vs, 5)]
        res = CallFunction(env, t.Load(&*env.vs, 4), t.Load(&*env.vs, 3), args[..])
    } else {
        res = Call0(env, t.Load(&*env.vs, 4), t.Load(&*env.vs, 3))
    }
    if word.IsSentinel(res) {
        if res == word.Term {
            return word.Term
        }
        err := TakePending(env)
        _ = CapReject(env, &t, 0, err)
        return t.Load(&*env.vs, 0)
    }
    if !word.IsObject(res) {
        _ = ThrowIn(env, ErrorKind.TypeError, "Iterator result is not an object")
        err := TakePending(env)
        _ = CapReject(env, &t, 0, err)
        return t.Load(&*env.vs, 0)
    }
    t.Store(mut *env.vs, 6, res)
    return AsyncFromSyncContinuation(env, &t, 6, 0)
}

/// Dispatched by `PromiseInternalNative` for `KindAsyncFromSyncUnwrap`.
AsyncFromSyncUnwrapNative(env: mut Env, fp: u64): word.Value {
    done_w := PromiseSlot(env, fp, 1)
    done := done_w == word.True
    val := if ArgCount(&*env, fp) > 0 { Arg(&*env, fp, 0) } else { word.Undefined }
    return CreateIterResultObject(env, val, done)
}

// ECMA-262 7.4.10 IteratorStepValue (`Op.IterNext d, rec, f`).
// CRITICAL: on ANY abrupt completion (next() throws, non-object result, .done throws, .value throws),
// sets `rec+2 = word.True` BEFORE returning so catch-handler `IterCloseQuiet` never double-closes!
IterNextAt(env: mut Env, fp: u64, x: &Exited): Resume {
    dst := Reg(x, 0)
    rec := Reg(x, 1)
    if env.vs.ReadReg(fp, rec +% 2) == word.True {
        env.vs.WriteReg(fp, dst, word.Undefined)
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }
    // Temps: 0=iter, 1=next, 2=val, 3=scratch.
    init_t := [env.vs.ReadReg(fp, rec), env.vs.ReadReg(fp, rec +% 1), word.Undefined, word.Undefined]
    t := ReserveTopWith(env, init_t[..]) else {
        env.vs.WriteReg(fp, rec +% 2, word.True)
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }
    defer Release(env, t)
    step := IteratorStepValue(env, &t, 0, 1, 2, 3)
    return match step {
        IterStep.Done {
            env.vs.WriteReg(fp, rec +% 2, word.True)
            env.vs.WriteReg(fp, dst, word.Undefined)
            Resume(fp: fp, pc: x.next, raise: word.Undefined)
        }
        IterStep.Value {
            env.vs.WriteReg(fp, rec +% 2, word.False)
            env.vs.WriteReg(fp, dst, t.Load(&*env.vs, 2))
            Resume(fp: fp, pc: x.next, raise: word.Undefined)
        }
        IterStep.Throw {
            env.vs.WriteReg(fp, rec +% 2, word.True)
            Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
        }
        IterStep.Term {
            env.vs.WriteReg(fp, rec +% 2, word.True)
            Resume(fp: fp, pc: x.ins.pc, raise: word.Term)
        }
    }
}

// ECMA-262 7.4.11 IteratorClose (`Op.IterClose rec` and `Op.IterCloseQuiet rec`).
// For `IterCloseQuiet` (emitted inside a catch handler AFTER `GetPending` already saved & cleared the original
// exception, right before `ReThrow`), any exception thrown by `.return` is swallowed and `cx.pending` cleared
// so execution proceeds cleanly to `ReThrow val` (while `word.Term` still propagates immediately!).
IterCloseAt(env: mut Env, fp: u64, x: &Exited, quiet: bool): Resume {
    rec := Reg(x, 0)
    if env.vs.ReadReg(fp, rec +% 2) == word.True {
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }
    iter := env.vs.ReadReg(fp, rec)
    env.vs.WriteReg(fp, rec +% 2, word.True)
    if !word.IsObject(iter) {
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }
    // Temps: 0=iter, 1=err, 2=ret_fn.
    t := ReserveTopWith(env, [iter, word.Undefined, word.Undefined][..]) else {
        if quiet {
            env.s.agent_cx.pending = word.Undefined
            return Resume(fp: fp, pc: x.next, raise: word.Undefined)
        }
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }
    defer Release(env, t)
    if !quiet {
        r := IteratorClose(env, &t, 0, 1, 2, false, word.Undefined)
        if word.IsSentinel(r) {
            return Resume(fp: fp, pc: x.ins.pc, raise: r)
        }
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }
    // Quiet close: run .return if present & callable, swallow any JS error (keep only Term).
    ret_atom := env.s.InternBytes(env.atoms, "return".AsBytes()) else {
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }
    ret_fn := GenericGetNamed(env, t.Load(&*env.vs, 0), ret_atom)
    if word.IsSentinel(ret_fn) {
        if ret_fn == word.Term {
            return Resume(fp: fp, pc: x.ins.pc, raise: word.Term)
        }
        env.s.agent_cx.pending = word.Undefined
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }
    if word.IsUndefinedOrNull(ret_fn) {
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }
    t.Store(mut *env.vs, 2, ret_fn)
    if !IsCallable(env, t.Load(&*env.vs, 2)) {
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }
    inner := Call0(env, t.Load(&*env.vs, 2), t.Load(&*env.vs, 0))
    if inner == word.Term {
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Term)
    }
    if word.IsSentinel(inner) {
        env.s.agent_cx.pending = word.Undefined
    }
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}
