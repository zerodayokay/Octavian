// Why: A Proxy trap getter may collect, invoke script or revoke the proxy. An
// absent trap forwards the original argument list without exposing an array.
// What: Proxy [[Call]] and [[Construct]], including the Reflect entry points.
// How: Keep arguments in traced call slots until a trap actually needs an array.
// Reflect has already created a fresh private arguments array and can hand it off.

import oct_heap.word
import runtime

const InvokeProxy: u64 = 0
const InvokeReceiver: u64 = 1
const InvokeTarget: u64 = 2
const InvokeHandler: u64 = 3
const InvokeTrap: u64 = 4
const InvokeList: u64 = 5
const InvokeArgs: u64 = 6

// ECMA-262 10.5.12 [[Call]] (sec-proxy-object-internal-methods-and-internal-slots-call-thisargument-argumentslist)
/// Call a proxy with native arguments that remain rooted through apply lookup.
export ProxyCall(env: mut runtime.Env, proxy: word.Value, this: word.Value, args: []word.Value): word.Value {
    return InvokeFromArgs(env, proxy, this, args, false)
}

// ECMA-262 10.5.13 [[Construct]] (sec-proxy-object-internal-methods-and-internal-slots-construct-argumentslist-newtarget)
/// Construct with native arguments and preserve the original newTarget.
export ProxyConstruct(env: mut runtime.Env, proxy: word.Value, args: []word.Value, new_target: word.Value): word.Value {
    return InvokeFromArgs(env, proxy, new_target, args, true)
}

/// Reflect.apply has built a fresh, unexposed CreateListFromArrayLike array.
export ProxyCallWithArray(env: mut runtime.Env, proxy: word.Value, this: word.Value, caller_t: &runtime.Temps, arr_slot: u64): word.Value {
    return InvokeFromList(env, proxy, this, caller_t.Load(&*env.vs, arr_slot), false)
}

/// Reflect.construct has built a fresh, unexposed CreateListFromArrayLike array.
export ProxyConstructWithArray(env: mut runtime.Env, proxy: word.Value, caller_t: &runtime.Temps, arr_slot: u64, new_target: word.Value): word.Value {
    return InvokeFromList(env, proxy, new_target, caller_t.Load(&*env.vs, arr_slot), true)
}

InvokeFromArgs(env: mut runtime.Env, proxy: word.Value, recv: word.Value, args: []word.Value, construct: bool): word.Value {
    fixed := [proxy, recv, word.Undefined, word.Undefined, word.Undefined, word.Undefined]
    t := runtime.ReserveTopWith2(env, &fixed, args) else { return word.Exc }
    defer runtime.Release(env, t)
    return InvokeProxyIn(env, &t, construct, args.Len())
}

InvokeFromList(env: mut runtime.Env, proxy: word.Value, recv: word.Value, list: word.Value, construct: bool): word.Value {
    fixed := [proxy, recv, word.Undefined, word.Undefined, word.Undefined, list]
    t := runtime.ReserveTopWith(env, &fixed) else { return word.Exc }
    defer runtime.Release(env, t)
    return InvokeProxyIn(env, &t, construct, 0)
}

InvokeProxyIn(env: mut runtime.Env, t: &runtime.Temps, construct: bool, n: int): word.Value {
    name := if construct { "construct" } else { "apply" }
    for {
        // 1-5. ValidateNonRevokedProxy and GetMethod(handler, name).
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, InvokeProxy), t, InvokeTarget, InvokeHandler) ||
            !GetMethod(env, t, InvokeHandler, InvokeTrap, name) {
            return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
        }
        if !word.IsUndefined(t.Load(&*env.vs, InvokeTrap)) {
            break
        }
        // 6. Flatten chains of transparent proxies without recursive host calls.
        if !IsProxy(&*env, t.Load(&*env.vs, InvokeTarget)) {
            return ForwardInvoke(env, t, construct, n)
        }
        t.Store(mut *env.vs, InvokeProxy, t.Load(&*env.vs, InvokeTarget))
    }
    // 7. CreateArrayFromList(argumentsList), once and only for a visible trap.
    if word.IsUndefined(t.Load(&*env.vs, InvokeList)) {
        if list := runtime.TryPackedListIn(env, t, InvokeArgs, n) {
            if word.IsSentinel(list) { return list }
            t.Store(mut *env.vs, InvokeList, list)
        } else {
            if !runtime.NewListIn(env, t, InvokeList) {
                return word.Exc
            }
            for j in 0..n {
                if !runtime.SetItemIn(env, t, InvokeList, Trunc[u32](Cast[u64](j)), t.Load(&*env.vs, InvokeArgs +% Cast[u64](j))) {
                    return word.Exc
                }
            }
        }
    }
    // 8. Call the chosen trap with the specified argument order.
    second := if construct { InvokeList } else { InvokeReceiver }
    third := if construct { InvokeReceiver } else { InvokeList }
    args := [t.Load(&*env.vs, InvokeTarget), t.Load(&*env.vs, second), t.Load(&*env.vs, third)]
    result := DispatchCall(env, t.Load(&*env.vs, InvokeTrap), t.Load(&*env.vs, InvokeHandler), &args)
    if construct && !word.IsSentinel(result) && !word.IsObject(result) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'construct' on proxy: trap returned non-object")
    }
    return result
}

ForwardInvoke(env: mut runtime.Env, t: &runtime.Temps, construct: bool, n: int): word.Value {
    if !word.IsUndefined(t.Load(&*env.vs, InvokeList)) {
        if construct {
            return ConstructWithArrayArg(env, t, InvokeTarget, InvokeList, InvokeReceiver)
        }
        return CallWithArrayArg(env, t, InvokeTarget, InvokeReceiver, InvokeList)
    }
    if n <= MaxStackArgs {
        var buf: [MaxStackArgs]word.Value = [word.Undefined; MaxStackArgs]
        return ForwardSlots(env, t, construct, mut buf[..n])
    }
    var sc := env.scratch.Sub() else { return runtime.InternalIn(env) }
    defer sc.Free()
    buf := sc.Slice[word.Value](n) else { return runtime.InternalIn(env) }
    return ForwardSlots(env, t, construct, mut buf[..])
}

// No collecting operation between reloading the argument slots and dispatch.
ForwardSlots(env: mut runtime.Env, t: &runtime.Temps, construct: bool, buf: mut []word.Value): word.Value {
    for i in 0..buf.Len() {
        buf[i] = t.Load(&*env.vs, InvokeArgs +% Cast[u64](i))
    }
    if construct {
        return runtime.Construct(env, t.Load(&*env.vs, InvokeTarget), buf[..], t.Load(&*env.vs, InvokeReceiver))
    }
    return runtime.Call(env, t.Load(&*env.vs, InvokeTarget), t.Load(&*env.vs, InvokeReceiver), buf[..])
}
