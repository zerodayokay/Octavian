// Why: Verifies `SuppressedError`, `DisposableStack`, `AsyncDisposableStack`, LIFO disposal, `SuppressedError` chaining, `TERM` interrupt polling, and GC evacuation/write barriers.
// What: Six `test` blocks covering `SuppressedError` attributes/subclassing, sync/async stack order and reentrancy, promise/microtask async disposal, `TERM` polling within 4,096 steps, `RewriteRoots`, and nursery promotion with young resource appends.
// How: Drives disposal natives via `runtime.Call` and `DrainJobs` in `tests_fixture`, verifying `walk.Walk` and `CheckRemembered` across mid-disposal collections.

import builtins.errors
import builtins.object
import oct_heap.cx
import oct_heap.halo
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import runtime

/// Test 1: `SuppressedError` constructor, prototype properties, attributes, ErrorData, subclassing, no `cause`.
BodySuppressedError(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    ctor := ReadHiddenBinding(env, "%SuppressedError%") else { word.Undefined }
    proto := SuppressedErrorProtoObject(env)
    ck.That(word.IsObject(ctor) && word.IsObject(proto))
    ck.That(Prop(env, ctor, "length") == word.BoxInt32(3))
    ck.That(IsText(env, Prop(env, ctor, "name"), "SuppressedError"))
    ck.That(IsText(env, Prop(env, proto, "name"), "SuppressedError"))
    ck.That(IsText(env, Prop(env, proto, "message"), ""))
    ck.That(Prop(env, proto, "constructor") == ctor)

    // `new SuppressedError(err, sup, msg)`
    err_v := object.Str(env, "newErr") else { word.Undefined }
    sup_v := object.Str(env, "oldErr") else { word.Undefined }
    msg_v := object.Str(env, "two errors") else { word.Undefined }
    se := runtime.Construct(env, ctor, [err_v, sup_v, msg_v][..], ctor)
    ck.That(word.IsObject(se))
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(se)) == proto)
    ck.That(errors.IsError(env, se))
    ck.That(IsText(env, Prop(env, se, "error"), "newErr"))
    ck.That(IsText(env, Prop(env, se, "suppressed"), "oldErr"))
    ck.That(IsText(env, Prop(env, se, "message"), "two errors"))
    ck.That(IsText(env, Prop(env, se, "name"), "SuppressedError"))

    // Verify own `error`, `suppressed`, `message` are non-enumerable, writable, configurable.
    for key_name in ["error", "suppressed", "message"] {
        k_atom := InternAtom(env, key_name) else { 0 }
        k := prop.AtomPropertyKey(env.s.Cells(), k_atom)
        desc := runtime.GetOwnProperty(env, word.RefIndex(se), k) else { none }
        ck.That(desc.IsSome())
        if d := desc {
            ck.That(d.attrs == (shape.AttrWritable | shape.AttrConfigurable))
        }
    }

    // Call without `new` and with `undefined` message (inherits `""`, no own `message` property) and extra options (no `cause`).
    opts := Obj(env)
    _ = SetProp(env, opts, "cause", word.BoxInt32(77))
    se_call := runtime.Call(env, ctor, word.Undefined, [word.BoxInt32(1), word.BoxInt32(2), word.Undefined, opts][..])
    ck.That(word.IsObject(se_call) && runtime.GetPrototypeOf(env, word.RefIndex(se_call)) == proto)
    ck.That(Prop(env, se_call, "error") == word.BoxInt32(1) && Prop(env, se_call, "suppressed") == word.BoxInt32(2))
    ck.That(IsText(env, Prop(env, se_call, "message"), ""))
    msg_k := prop.AtomPropertyKey(env.s.Cells(), env.names.message)
    ck.That((runtime.GetOwnProperty(env, word.RefIndex(se_call), msg_k) else { none }).IsNone())
    cause_atom := InternAtom(env, "cause") else { 0 }
    cause_k := prop.AtomPropertyKey(env.s.Cells(), cause_atom)
    ck.That((runtime.GetOwnProperty(env, word.RefIndex(se_call), cause_k) else { none }).IsNone())

    // Subclass `newTarget.prototype`.
    sub := Callback(env, CbSubCtor)
    sub_proto := Obj(env)
    _ = SetProp(env, sub, "prototype", sub_proto)
    se_sub := runtime.Construct(env, ctor, [word.BoxInt32(10), word.BoxInt32(20)][..], sub)
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(se_sub)) == sub_proto && errors.IsError(env, se_sub))
}

test "Dispose SuppressedError constructor, prototype, non-enumerable properties, subclassing" (sys: &System) {
    Assert(try WithEnv(sys, BodySuppressedError))
}

/// Test 2: `DisposableStack` constructor, metadata, `use`/`adopt`/`defer`/`move`/`dispose`/`disposed`, LIFO order.
BodyDisposableStackBasics(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    ctor := ReadHiddenBinding(env, "%DisposableStack%") else { word.Undefined }
    proto := DisposableStackProtoObject(env)
    ck.That(word.IsObject(ctor) && word.IsObject(proto))
    ck.That(Prop(env, ctor, "length") == word.BoxInt32(0))
    ck.That(IsText(env, Prop(env, ctor, "name"), "DisposableStack"))

    // Calling without `new` throws TypeError.
    ck.That(ThrewKind(env, runtime.Call(env, ctor, word.Undefined, NoArgs[..]), realm.IntrinsicId.TypeErrorProto))

    // `[Symbol.toStringTag]` and `[Symbol.dispose] === dispose`.
    sym_tag := ReadHiddenBinding(env, HiddenSymbolToStringTag) else { word.Undefined }
    tag_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), word.RefIndex(sym_tag)))
    ck.That(IsText(env, runtime.GetProperty(env, word.RefIndex(proto), tag_key, proto), "DisposableStack"))
    sym_disp := ReadHiddenBinding(env, HiddenSymbolDispose) else { word.Undefined }
    disp_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), word.RefIndex(sym_disp)))
    ck.That(runtime.GetProperty(env, word.RefIndex(proto), disp_key, proto) == Prop(env, proto, "dispose"))

    // Construct a pending stack.
    stk := runtime.Construct(env, ctor, NoArgs[..], ctor)
    ck.That(word.IsObject(stk) && Prop(env, stk, "disposed") == word.False)

    // `use(null)` and `use(undefined)` are no-ops and return their argument.
    ck.That(CallMethod(env, stk, "use", [word.Null][..]) == word.Null)
    ck.That(CallMethod(env, stk, "use", [word.Undefined][..]) == word.Undefined)
    // `use(primitive)` or `use({})` without `[Symbol.dispose]` throws TypeError.
    ck.That(ThrewKind(env, CallMethod(env, stk, "use", [word.BoxInt32(42)][..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(ThrewKind(env, CallMethod(env, stk, "use", [Obj(env)][..]), realm.IntrinsicId.TypeErrorProto))
    // `adopt` / `defer` with non-callable throw TypeError.
    ck.That(ThrewKind(env, CallMethod(env, stk, "adopt", [word.BoxInt32(1), word.Null][..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(ThrewKind(env, CallMethod(env, stk, "defer", [word.BoxInt32(1)][..]), realm.IntrinsicId.TypeErrorProto))

    // Register mixed resources (`use`, `adopt`, `defer`) and verify LIFO order + `this` binding.
    log := ArrOf(env, NoArgs[..])

    r1_cb := Callback(env, CbPushTag)
    _ = SetProp(env, r1_cb, "_log", log)
    _ = SetProp(env, r1_cb, "_tag", word.BoxInt32(1))
    _ = SetProp(env, r1_cb, "_checkThis", word.True)
    r1 := MakeDisposable(env, false, r1_cb)
    _ = SetProp(env, r1_cb, "_expectThis", r1)
    ck.That(CallMethod(env, stk, "use", [r1][..]) == r1)

    r2_cb := Callback(env, CbPushArgAndTag)
    _ = SetProp(env, r2_cb, "_log", log)
    _ = SetProp(env, r2_cb, "_tag", word.BoxInt32(2))
    adopted_val := word.BoxInt32(200)
    ck.That(CallMethod(env, stk, "adopt", [adopted_val, r2_cb][..]) == adopted_val)

    r3_cb := Callback(env, CbPushTag)
    _ = SetProp(env, r3_cb, "_log", log)
    _ = SetProp(env, r3_cb, "_tag", word.BoxInt32(3))
    _ = SetProp(env, r3_cb, "_checkThis", word.True)
    _ = SetProp(env, r3_cb, "_expectThis", word.Undefined)
    ck.That(CallMethod(env, stk, "defer", [r3_cb][..]) == word.Undefined)

    // `move()` transfers resources to a new stack and marks old stack disposed.
    moved := CallMethod(env, stk, "move", NoArgs[..])
    ck.That(word.IsObject(moved) && moved != stk)
    ck.That(Prop(env, stk, "disposed") == word.True && Prop(env, moved, "disposed") == word.False)
    // Disposed-stack errors: `use`, `adopt`, `defer`, `move` all throw ReferenceError (even with invalid args!).
    ck.That(ThrewKind(env, CallMethod(env, stk, "use", [word.BoxInt32(1)][..]), realm.IntrinsicId.ReferenceErrorProto))
    ck.That(ThrewKind(env, CallMethod(env, stk, "adopt", [word.BoxInt32(1), word.Null][..]), realm.IntrinsicId.ReferenceErrorProto))
    ck.That(ThrewKind(env, CallMethod(env, stk, "defer", [word.Null][..]), realm.IntrinsicId.ReferenceErrorProto))
    ck.That(ThrewKind(env, CallMethod(env, stk, "move", NoArgs[..]), realm.IntrinsicId.ReferenceErrorProto))
    // Calling `dispose()` on already-disposed `stk` is a no-op.
    ck.That(CallMethod(env, stk, "dispose", NoArgs[..]) == word.Undefined)
    ck.That(ArrLen(env, log) == 0)

    // Dispose `moved` via `[Symbol.dispose]()`: LIFO order -> 3, 200, 2, 1.
    ck.That(CallSymbolMethod(env, moved, sym_disp, NoArgs[..]) == word.Undefined)
    ck.That(Prop(env, moved, "disposed") == word.True)
    ck.That(ArrLen(env, log) == 4)
    ck.That(ArrAt(env, log, 0) == word.BoxInt32(3) && ArrAt(env, log, 1) == word.BoxInt32(200) && ArrAt(env, log, 2) == word.BoxInt32(2) && ArrAt(env, log, 3) == word.BoxInt32(1))

    // Second `dispose()` is idempotent.
    ck.That(CallMethod(env, moved, "dispose", NoArgs[..]) == word.Undefined)
    ck.That(ArrLen(env, log) == 4)

    // Incompatible receiver throws TypeError.
    plain := Obj(env)
    ck.That(ThrewKind(env, CallMethod(env, ctor, "dispose", NoArgs[..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(ThrewKind(env, runtime.Call0(env, Prop(env, proto, "dispose"), plain), realm.IntrinsicId.TypeErrorProto))
    ck.That(ThrewKind(env, runtime.Call0(env, Prop(env, proto, "move"), plain), realm.IntrinsicId.TypeErrorProto))
    ck.That(ThrewKind(env, runtime.Call(env, Prop(env, proto, "use"), plain, [word.Undefined][..]), realm.IntrinsicId.TypeErrorProto))
}

test "DisposableStack LIFO order, adopt/defer/use/move/dispose, ReferenceError & TypeError" (sys: &System) {
    Assert(try WithEnv(sys, BodyDisposableStackBasics))
}

/// Test 3: Multiple throwing disposers chain into `SuppressedError` in exact LIFO spec order + reentrancy.
BodySuppressedChaining(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    ctor := ReadHiddenBinding(env, "%DisposableStack%") else { word.Undefined }
    sup_proto := SuppressedErrorProtoObject(env)
    stk := runtime.Construct(env, ctor, NoArgs[..], ctor)
    log := ArrOf(env, NoArgs[..])

    // Push e0 (disposed last), e1 (middle), ok (runs between errors), e2 (disposed first).
    for pair in [(tag: i32(0), msg: "e0"), (tag: i32(1), msg: "e1")] {
        cb := Callback(env, CbThrowMsg)
        _ = SetProp(env, cb, "_log", log)
        _ = SetProp(env, cb, "_tag", word.BoxInt32(pair.tag))
        _ = SetProp(env, cb, "_err", object.Str(env, pair.msg) else { word.Undefined })
        _ = CallMethod(env, stk, "defer", [cb][..])
    }
    ok_cb := Callback(env, CbPushTag)
    _ = SetProp(env, ok_cb, "_log", log)
    _ = SetProp(env, ok_cb, "_tag", word.BoxInt32(99))
    _ = CallMethod(env, stk, "defer", [ok_cb][..])

    e2_cb := Callback(env, CbThrowMsg)
    _ = SetProp(env, e2_cb, "_log", log)
    _ = SetProp(env, e2_cb, "_tag", word.BoxInt32(2))
    _ = SetProp(env, e2_cb, "_err", object.Str(env, "e2") else { word.Undefined })
    _ = CallMethod(env, stk, "defer", [e2_cb][..])

    // Dispose runs e2 -> ok(99) -> e1 -> e0.
    // Final error: SuppressedError(error: "e0", suppressed: SuppressedError(error: "e1", suppressed: "e2")).
    res := CallMethod(env, stk, "dispose", NoArgs[..])
    err_opt := TakeThrew(env, res)
    ck.That(err_opt.IsSome())
    if se2 := err_opt {
        ck.That(word.IsObject(se2) && runtime.GetPrototypeOf(env, word.RefIndex(se2)) == sup_proto && errors.IsError(env, se2))
        ck.That(IsText(env, Prop(env, se2, "error"), "e0"))
        se1 := Prop(env, se2, "suppressed")
        ck.That(word.IsObject(se1) && runtime.GetPrototypeOf(env, word.RefIndex(se1)) == sup_proto && errors.IsError(env, se1))
        ck.That(IsText(env, Prop(env, se1, "error"), "e1"))
        ck.That(IsText(env, Prop(env, se1, "suppressed"), "e2"))
    }
    ck.That(ArrLen(env, log) == 4 && ArrAt(env, log, 0) == word.BoxInt32(2) && ArrAt(env, log, 1) == word.BoxInt32(99) && ArrAt(env, log, 2) == word.BoxInt32(1) && ArrAt(env, log, 3) == word.BoxInt32(0))

    // Reentrancy during `dispose()`: nested `dispose()` is a no-op; nested `use()` / `move()` throw ReferenceError.
    stk2 := runtime.Construct(env, ctor, NoArgs[..], ctor)
    log2 := ArrOf(env, NoArgs[..])
    after_cb := Callback(env, CbPushTag)
    _ = SetProp(env, after_cb, "_log", log2)
    _ = SetProp(env, after_cb, "_tag", word.BoxInt32(10))
    _ = CallMethod(env, stk2, "defer", [after_cb][..])

    re_disp := Callback(env, CbReentrantDispose)
    _ = SetProp(env, re_disp, "_stack", stk2)
    _ = SetProp(env, re_disp, "_log", log2)
    _ = SetProp(env, re_disp, "_tag", word.BoxInt32(20))
    _ = CallMethod(env, stk2, "defer", [re_disp][..])

    re_use := Callback(env, CbReentrantUse)
    _ = SetProp(env, re_use, "_stack", stk2)
    _ = CallMethod(env, stk2, "defer", [re_use][..])

    re_res := CallMethod(env, stk2, "dispose", NoArgs[..])
    ck.That(ThrewKind(env, re_res, realm.IntrinsicId.ReferenceErrorProto))
    ck.That(ArrLen(env, log2) == 2 && ArrAt(env, log2, 0) == word.BoxInt32(20) && ArrAt(env, log2, 1) == word.BoxInt32(10))
}

test "DisposeResources LIFO SuppressedError chaining order and reentrancy" (sys: &System) {
    Assert(try WithEnv(sys, BodySuppressedChaining))
}

/// Test 4: `AsyncDisposableStack` constructor, methods, Promises, sync fallback, `null`/`undefined` await, and SuppressedError.
BodyAsyncDisposableStack(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    ctor := ReadHiddenBinding(env, "%AsyncDisposableStack%") else { word.Undefined }
    proto := AsyncDisposableStackProtoObject(env)
    sup_proto := SuppressedErrorProtoObject(env)
    ck.That(word.IsObject(ctor) && word.IsObject(proto))
    ck.That(IsText(env, Prop(env, ctor, "name"), "AsyncDisposableStack"))
    ck.That(ThrewKind(env, runtime.Call(env, ctor, word.Undefined, NoArgs[..]), realm.IntrinsicId.TypeErrorProto))

    // `[Symbol.toStringTag]` and `[Symbol.asyncDispose] === disposeAsync`.
    sym_tag := ReadHiddenBinding(env, HiddenSymbolToStringTag) else { word.Undefined }
    tag_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), word.RefIndex(sym_tag)))
    ck.That(IsText(env, runtime.GetProperty(env, word.RefIndex(proto), tag_key, proto), "AsyncDisposableStack"))
    sym_ad := ReadHiddenBinding(env, HiddenSymbolAsyncDispose) else { word.Undefined }
    ad_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), word.RefIndex(sym_ad)))
    ck.That(runtime.GetProperty(env, word.RefIndex(proto), ad_key, proto) == Prop(env, proto, "disposeAsync"))

    // 1. `disposeAsync()` on invalid receiver returns a REJECTED Promise with TypeError (does not throw synchronously!).
    sync_ctor := ReadHiddenBinding(env, "%DisposableStack%") else { word.Undefined }
    sync_stk := runtime.Construct(env, sync_ctor, NoArgs[..], sync_ctor)
    bad_p := runtime.Call0(env, Prop(env, proto, "disposeAsync"), sync_stk)
    ck.That(runtime.IsPromise(env, bad_p))
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(bad_p)) == runtime.PromiseRejected)
    bad_err := runtime.PromiseResultOf(env, word.RefIndex(bad_p))
    ck.That(word.IsObject(bad_err) && runtime.GetPrototypeOf(env, word.RefIndex(bad_err)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto))

    // 2. Empty `AsyncDisposableStack.disposeAsync()` fulfills immediately with `undefined`.
    empty_stk := runtime.Construct(env, ctor, NoArgs[..], ctor)
    empty_p := CallMethod(env, empty_stk, "disposeAsync", NoArgs[..])
    ck.That(runtime.IsPromise(env, empty_p) && runtime.PromiseStateOf(env, word.RefIndex(empty_p)) == runtime.PromiseFulfilled)
    ck.That(runtime.PromiseResultOf(env, word.RefIndex(empty_p)) == word.Undefined)
    ck.That(Prop(env, empty_stk, "disposed") == word.True)
    // Disposed-stack `use`/`adopt`/`defer`/`move` throw ReferenceError.
    ck.That(ThrewKind(env, CallMethod(env, empty_stk, "use", [word.Null][..]), realm.IntrinsicId.ReferenceErrorProto))
    ck.That(ThrewKind(env, CallMethod(env, empty_stk, "move", NoArgs[..]), realm.IntrinsicId.ReferenceErrorProto))

    // 3. `use(null)` triggers an async Await tick (pending before DrainJobs, fulfilled after DrainJobs).
    null_stk := runtime.Construct(env, ctor, NoArgs[..], ctor)
    ck.That(CallMethod(env, null_stk, "use", [word.Null][..]) == word.Null)
    null_p := CallMethod(env, null_stk, "disposeAsync", NoArgs[..])
    ck.That(runtime.IsPromise(env, null_p) && runtime.PromiseStateOf(env, word.RefIndex(null_p)) == runtime.PromisePending)
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(null_p)) == runtime.PromiseFulfilled)

    // 4. Mixed async resources + sync `[Symbol.dispose]` fallback + `adopt` + `defer` + `move` + multiple rejections -> SuppressedError.
    stk := runtime.Construct(env, ctor, NoArgs[..], ctor)
    log := ArrOf(env, NoArgs[..])

    // Resource 0 (disposed last): sync `[Symbol.dispose]` fallback that returns a rejected-ignoring promise (only throws or resolves `undefined`) -> throws "s0".
    s0_cb := Callback(env, CbThrowMsg)
    _ = SetProp(env, s0_cb, "_log", log)
    _ = SetProp(env, s0_cb, "_tag", word.BoxInt32(0))
    _ = SetProp(env, s0_cb, "_err", object.Str(env, "s0") else { word.Undefined })
    r0 := MakeDisposable(env, false, s0_cb)
    _ = CallMethod(env, stk, "use", [r0][..])

    // Resource 1: `adopt` returning resolved Promise (fulfilled value 99, ignored), logs (101, 1).
    a1_cb := Callback(env, CbResolvePromise)
    _ = SetProp(env, a1_cb, "_log", log)
    _ = SetProp(env, a1_cb, "_tag", word.BoxInt32(1))
    _ = CallMethod(env, stk, "adopt", [word.BoxInt32(101), a1_cb][..])

    // Resource 2: `[Symbol.asyncDispose]` returning a rejected Promise ("a2").
    a2_cb := Callback(env, CbRejectPromise)
    _ = SetProp(env, a2_cb, "_log", log)
    _ = SetProp(env, a2_cb, "_tag", word.BoxInt32(2))
    _ = SetProp(env, a2_cb, "_err", object.Str(env, "a2") else { word.Undefined })
    r2 := MakeDisposable(env, true, a2_cb)
    _ = CallMethod(env, stk, "use", [r2][..])

    // Resource 3 (disposed first): `defer` throwing synchronously ("d3").
    d3_cb := Callback(env, CbThrowMsg)
    _ = SetProp(env, d3_cb, "_log", log)
    _ = SetProp(env, d3_cb, "_tag", word.BoxInt32(3))
    _ = SetProp(env, d3_cb, "_err", object.Str(env, "d3") else { word.Undefined })
    _ = CallMethod(env, stk, "defer", [d3_cb][..])

    moved := CallMethod(env, stk, "move", NoArgs[..])
    ck.That(Prop(env, stk, "disposed") == word.True && Prop(env, moved, "disposed") == word.False)

    dp := CallSymbolMethod(env, moved, sym_ad, NoArgs[..])
    ck.That(runtime.IsPromise(env, dp))
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(dp)) == runtime.PromiseRejected)
    // Order: d3 (3) -> a2 (2) -> a1 (1) -> s0 (0).
    ck.That(ArrLen(env, log) == 4 && ArrAt(env, log, 0) == word.BoxInt32(3) && ArrAt(env, log, 1) == word.BoxInt32(2) && ArrAt(env, log, 2) == word.BoxInt32(1) && ArrAt(env, log, 3) == word.BoxInt32(0))
    // Chained errors: s0 (error) suppresses a2 (error) which suppresses d3!
    res_err := runtime.PromiseResultOf(env, word.RefIndex(dp))
    ck.That(word.IsObject(res_err) && runtime.GetPrototypeOf(env, word.RefIndex(res_err)) == sup_proto)
    ck.That(IsText(env, Prop(env, res_err, "error"), "s0"))
    inner_se := Prop(env, res_err, "suppressed")
    ck.That(word.IsObject(inner_se) && runtime.GetPrototypeOf(env, word.RefIndex(inner_se)) == sup_proto)
    ck.That(IsText(env, Prop(env, inner_se, "error"), "a2"))
    ck.That(IsText(env, Prop(env, inner_se, "suppressed"), "d3"))
}

test "AsyncDisposableStack async disposal, sync fallback, null await, move, SuppressedError" (sys: &System) {
    Assert(try WithEnv(sys, BodyAsyncDisposableStack))
}

/// Test 5: `TERM` interrupt poll stops a large `DisposableStack` disposal within the poll stride (4,096 iterations).
BodyBi3TermDispose(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    ctor := ReadHiddenBinding(env, "%DisposableStack%") else { word.Undefined }
    stk := runtime.Construct(env, ctor, NoArgs[..], ctor)
    cb := Callback(env, CbTermDispose)
    _ = SetProp(env, cb, "_count", word.BoxInt32(0))
    _ = SetProp(env, cb, "_triggerAt", word.BoxInt32(500))

    // Register 5,000 defer callbacks: TERM fires at iteration 500, and the interrupt poll checks at iteration 4,095!
    for i in 0..5000 {
        _ = i
        dr := CallMethod(env, stk, "defer", [cb][..])
        ck.That(dr == word.Undefined)
    }
    res := CallMethod(env, stk, "dispose", NoArgs[..])
    cnt := word.UnboxInt32(Prop(env, cb, "_count"))
    ck.That(res == word.Term)
    ck.That(cnt >= 4095 && cnt < 4200)
}

test "Dispose BI3: TERM interrupt poll stops large DisposableStack disposal within poll budget" (sys: &System) {
    Assert(try WithEnv(sys, BodyBi3TermDispose))
}

/// Test 6: Moving nursery GC (`Safepoint` + `walk.Walk` + `verify.CheckRemembered` + `RewriteRoots`) mid-disposal!
BodyGcDispose(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    // Part 1: `RewriteRoots` mid-`SuppressedError` (during `ToString(message)`), mid-`DisposableStack.dispose()`.
    se_ctor := ReadHiddenBinding(env, "%SuppressedError%") else { word.Undefined }
    e_from := Obj(env)
    e_to := Obj(env)
    _ = SetProp(env, e_to, "tag", word.BoxInt32(555))
    msg_obj := Obj(env)
    to_str := Callback(env, CbRewriteAndReturn)
    _ = SetProp(env, to_str, "_from", e_from)
    _ = SetProp(env, to_str, "_to", e_to)
    _ = SetProp(env, msg_obj, "toString", to_str)
    se := runtime.Construct(env, se_ctor, [e_from, e_from, msg_obj][..], se_ctor)
    ck.That(word.IsInt32(Prop(env, to_str, "_moved")) && word.UnboxInt32(Prop(env, to_str, "_moved")) > 0)
    ck.That(Prop(env, se, "error") == e_to && Prop(env, se, "suppressed") == e_to)
    ck.That(IsText(env, Prop(env, se, "message"), "rewritten"))

    // RewriteRoots during `DisposableStack.use(r_from)`: `[Symbol.dispose]` getter moves `r_from -> r_to` while
    // `UseSyncIn` & `CreateDisposableResource` hold it in `runtime.Temps`, so `use` returns `r_to` and `dispose`
    // passes `this === r_to`!
    sync_ctor := ReadHiddenBinding(env, "%DisposableStack%") else { word.Undefined }
    stk_rw := runtime.Construct(env, sync_ctor, NoArgs[..], sync_ctor)
    rw_log := ArrOf(env, NoArgs[..])
    r0_cb := Callback(env, CbPushTag)
    _ = SetProp(env, r0_cb, "_log", rw_log)
    _ = SetProp(env, r0_cb, "_tag", word.BoxInt32(7))
    _ = SetProp(env, r0_cb, "_checkThis", word.True)
    _ = SetProp(env, r0_cb, "_expectThis", e_to)
    sym_disp := ReadHiddenBinding(env, HiddenSymbolDispose) else { word.Undefined }
    disp_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), word.RefIndex(sym_disp)))
    getter := Callback(env, CbRewriteAndReturn)
    _ = SetProp(env, getter, "_from", e_from)
    _ = SetProp(env, getter, "_to", e_to)
    _ = SetProp(env, getter, "_ret", r0_cb)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(e_from), disp_key, &runtime.AccessorDescriptor(getter, word.Undefined, shape.AttrConfigurable))
    used_rw := CallMethod(env, stk_rw, "use", [e_from][..])
    ck.That(used_rw == e_to)
    ck.That(CallMethod(env, stk_rw, "dispose", NoArgs[..]) == word.Undefined)
    ck.That(ArrLen(env, rw_log) == 1 && ArrAt(env, rw_log, 0) == word.BoxInt32(7))

    // Part 2: Real Halo moving nursery GC + heap `walk.Walk` + `verify.CheckRemembered` mid-disposal!
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    t := runtime.ReserveTop(env, 4) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    async_ctor := ReadHiddenBinding(env, "%AsyncDisposableStack%") else { word.Undefined }
    t.Store(mut *env.vs, 0, runtime.Construct(env, sync_ctor, NoArgs[..], sync_ctor))
    t.Store(mut *env.vs, 1, runtime.Construct(env, async_ctor, NoArgs[..], async_ctor))
    t.Store(mut *env.vs, 2, ArrOf(env, NoArgs[..]))

    // Register young resources on both stacks.
    gc_cb := Callback(env, CbTriggerGcDispose)
    _ = SetProp(env, gc_cb, "_log", t.Load(&*env.vs, 2))
    _ = SetProp(env, gc_cb, "_tag", word.BoxInt32(11))
    _ = CallMethod(env, t.Load(&*env.vs, 0), "defer", [gc_cb][..])

    gc_cb2 := Callback(env, CbTriggerGcDispose)
    _ = SetProp(env, gc_cb2, "_log", t.Load(&*env.vs, 2))
    _ = SetProp(env, gc_cb2, "_tag", word.BoxInt32(22))
    _ = CallMethod(env, t.Load(&*env.vs, 0), "defer", [gc_cb2][..])

    old_sync_idx := word.RefIndex(t.Load(&*env.vs, 0))
    old_async_idx := word.RefIndex(t.Load(&*env.vs, 1))

    // Promote both stacks and lists to old space via 2 nursery evacuations, then add NEW young resources (testing write barrier + remembered set)!
    for round in 1..3 {
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)
        v := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
        hooks := cx.NoVerifyHooks
        heap_rep := walk.Walk(a, &v, &hooks) else {
            ck.That(false)
            return
        }
        rem_rep := verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx) else {
            ck.That(false)
            return
        }
        ck.That(heap_rep.Ok() && rem_rep.Ok())
        _ = round
    }
    ck.That(word.RefIndex(t.Load(&*env.vs, 0)) != old_sync_idx)
    ck.That(word.RefIndex(t.Load(&*env.vs, 1)) != old_async_idx)

    // Store a NEW young callback into the OLD stack's list and `move()` the OLD async stack, then run GC + walk + CheckRemembered!
    young_cb := Callback(env, CbTriggerGcDispose)
    _ = SetProp(env, young_cb, "_log", t.Load(&*env.vs, 2))
    _ = SetProp(env, young_cb, "_tag", word.BoxInt32(33))
    _ = CallMethod(env, t.Load(&*env.vs, 1), "defer", [young_cb][..])
    t.Store(mut *env.vs, 3, CallMethod(env, t.Load(&*env.vs, 1), "move", NoArgs[..]))

    // Dispose sync stack (triggers Safepoint inside CbTriggerGcDispose mid-disposal!).
    ck.That(CallMethod(env, t.Load(&*env.vs, 0), "dispose", NoArgs[..]) == word.Undefined)

    // Dispose moved async stack (triggers Safepoint inside CbTriggerGcDispose mid-async-disposal!) and drain jobs!
    ap := CallMethod(env, t.Load(&*env.vs, 3), "disposeAsync", NoArgs[..])
    ck.That(runtime.IsPromise(env, ap))
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(ap)) == runtime.PromiseFulfilled)

    // Final walk & remembered-set verification.
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    v2 := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    hooks2 := cx.NoVerifyHooks
    heap_rep2 := walk.Walk(a, &v2, &hooks2) else {
        ck.That(false)
        return
    }
    rem_rep2 := verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx) else {
        ck.That(false)
        return
    }
    ck.That(heap_rep2.Ok() && rem_rep2.Ok())

    // Verify all 3 disposers ran in exact order: 22, 11 (from sync), 33 (from async).
    log_arr := t.Load(&*env.vs, 2)
    ck.That(ArrLen(env, log_arr) == 3 && ArrAt(env, log_arr, 0) == word.BoxInt32(22) && ArrAt(env, log_arr, 1) == word.BoxInt32(11) && ArrAt(env, log_arr, 2) == word.BoxInt32(33))
}

test "Dispose GC: RewriteRoots and real Halo moving nursery evacuation + HV1 walk + CheckRemembered" (sys: &System) {
    Assert(try WithEnv(sys, BodyGcDispose))
}
