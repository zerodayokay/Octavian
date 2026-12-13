// Why: The runtime needs a populated ProxyHooks table to dispatch object operations onto Proxy exotic objects without upward imports.
//
// What: BuildProxyHooks.
//
// How: Adapts ProxyGetOwnProperty and ProxyDefineOwnProperty to runtime.ProxyHooks signatures using rooted stack temporaries and wires all 13 trap handlers.

import builtins.object
import oct_heap.word
import oct_object.prop
import runtime

ProxyGetOwnPropertyHookAdapter(env: mut runtime.Env, proxy: word.Value, key: prop.PropertyKey): runtime.ProxyOwnProp {
    init := [word.Undefined, word.Undefined, word.Undefined, word.Undefined, proxy]
    t := runtime.ReserveTopWith(env, &init) else {
        return runtime.ProxyOwnProp(
            outcome: runtime.ProxyOwnOutcome.Exc,
            desc: runtime.PropertyDescriptor(present: 0, attrs: 0, value: word.Undefined, get: word.Undefined, set: word.Undefined),
        )
    }
    defer runtime.Release(env, t)
    res := ProxyGetOwnProperty(env, &t, 0, t.Load(&*env.vs, object.BlockCells), key)
    if res.outcome == OwnPropOutcome.Threw {
        out := if runtime.TermPending(&*env) { runtime.ProxyOwnOutcome.Term } else { runtime.ProxyOwnOutcome.Exc }
        return runtime.ProxyOwnProp(
            outcome: out,
            desc: runtime.PropertyDescriptor(present: 0, attrs: 0, value: word.Undefined, get: word.Undefined, set: word.Undefined),
        )
    }
    if res.outcome == OwnPropOutcome.Absent {
        return runtime.ProxyOwnProp(
            outcome: runtime.ProxyOwnOutcome.Absent,
            desc: runtime.PropertyDescriptor(present: 0, attrs: 0, value: word.Undefined, get: word.Undefined, set: word.Undefined),
        )
    }
    desc := object.Described(&*env, &t, 0, &res.meta)
    return runtime.ProxyOwnProp(outcome: runtime.ProxyOwnOutcome.Found, desc: desc)
}

ProxyDefineOwnPropertyHookAdapter(
    env: mut runtime.Env,
    proxy: word.Value,
    key: prop.PropertyKey,
    desc: &runtime.PropertyDescriptor,
): word.Value {
    init := [word.Undefined, desc.value, desc.get, desc.set, proxy]
    t := runtime.ReserveTopWith(env, &init) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyDefineOwnProperty(env, &t, 0, t.Load(&*env.vs, object.BlockCells), key, desc)
}

/// Returns the `runtime.ProxyHooks` dispatch table for `Env.proxy`.
export BuildProxyHooks(): runtime.ProxyHooks {
    return runtime.ProxyHooks(
        standard_forwarding: true,
        get_prototype_of: ProxyGetPrototypeOf,
        set_prototype_of: ProxySetPrototypeOf,
        is_extensible: ProxyIsExtensible,
        prevent_extensions: ProxyPreventExtensions,
        get_own_property: ProxyGetOwnPropertyHookAdapter,
        define_own_property: ProxyDefineOwnPropertyHookAdapter,
        has_property: ProxyHasProperty,
        get: ProxyGet,
        set: ProxySet,
        delete_property: ProxyDelete,
        own_property_keys: ProxyOwnPropertyKeys,
        call: ProxyCall,
        construct: ProxyConstruct,
    )
}
