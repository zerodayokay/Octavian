// Why: oct_exec.runtime sits below oct_exec.builtins, so ordinary and generic object ops
// cannot import Proxy trap implementations directly.
// What: ProxyOwnOutcome, ProxyOwnProp, and ProxyHooks.
// How: defines a function-pointer hook table installed on Env.proxy to dispatch all 13
// ECMA-262 Proxy internal methods across the layer boundary.

import oct_heap.word
import oct_object.elements
import oct_object.prop
import oct_object.shape

/// Outcome of Proxy `[[GetOwnProperty]]` across the runtime/builtins seam.
export enum ProxyOwnOutcome {
    Absent
    Found
    Exc
    Term
}

/// Result of `ProxyHooks.get_own_property`: `desc` is populated when `outcome == ProxyOwnOutcome.Found`.
export struct ProxyOwnProp {
    export outcome: ProxyOwnOutcome
    export desc: PropertyDescriptor
}

const EmptyProxyDesc: PropertyDescriptor = PropertyDescriptor(
    present: 0,
    attrs: 0,
    value: word.Undefined,
    get: word.Undefined,
    set: word.Undefined,
)

/// Function pointers for all 13 Proxy internal methods (ECMA-262 10.5.1–10.5.13).
export struct ProxyHooks {
    /// The standard implementation delegates absent get and apply traps
    /// to the target. Custom dispatch tables can require every callback.
    export standard_forwarding: bool
    export get_prototype_of: fn(mut Env, word.Value): word.Value
    export set_prototype_of: fn(mut Env, word.Value, word.Value): word.Value
    export is_extensible: fn(mut Env, word.Value): word.Value
    export prevent_extensions: fn(mut Env, word.Value): word.Value
    export get_own_property: fn(mut Env, word.Value, prop.PropertyKey): ProxyOwnProp
    export define_own_property: fn(mut Env, word.Value, prop.PropertyKey, &PropertyDescriptor): word.Value
    export has_property: fn(mut Env, word.Value, prop.PropertyKey): word.Value
    export get: fn(mut Env, word.Value, prop.PropertyKey, word.Value): word.Value
    export set: fn(mut Env, word.Value, prop.PropertyKey, word.Value, word.Value): word.Value
    export delete_property: fn(mut Env, word.Value, prop.PropertyKey): word.Value
    export own_property_keys: fn(mut Env, word.Value): word.Value
    export call: fn(mut Env, word.Value, word.Value, []word.Value): word.Value
    export construct: fn(mut Env, word.Value, []word.Value, word.Value): word.Value
}

/// Calls `env.proxy.get_prototype_of` on `proxy`, or returns `InternalIn(env)` when `env.proxy` is `none`.
ProxyGetPrototypeOfHook(env: mut Env, proxy: word.Value): word.Value {
    hooks := env.proxy else {
        return InternalIn(env)
    }
    f := hooks.get_prototype_of
    return f(env, proxy)
}

/// Calls `env.proxy.set_prototype_of` on `proxy`, or returns `InternalIn(env)` when `env.proxy` is `none`.
ProxySetPrototypeOfHook(env: mut Env, proxy: word.Value, v: word.Value): word.Value {
    hooks := env.proxy else {
        return InternalIn(env)
    }
    f := hooks.set_prototype_of
    return f(env, proxy, v)
}

/// Calls `env.proxy.is_extensible` on `proxy`, or returns `InternalIn(env)` when `env.proxy` is `none`.
ProxyIsExtensibleHook(env: mut Env, proxy: word.Value): word.Value {
    hooks := env.proxy else {
        return InternalIn(env)
    }
    f := hooks.is_extensible
    return f(env, proxy)
}

/// Calls `env.proxy.prevent_extensions` on `proxy`, or returns `InternalIn(env)` when `env.proxy` is `none`.
ProxyPreventExtensionsHook(env: mut Env, proxy: word.Value): word.Value {
    hooks := env.proxy else {
        return InternalIn(env)
    }
    f := hooks.prevent_extensions
    return f(env, proxy)
}

/// Calls `env.proxy.get_own_property` on `proxy`, or fails with `InternalIn(env)` when `env.proxy` is `none`.
ProxyGetOwnPropertyHook(env: mut Env, proxy: word.Value, key: prop.PropertyKey): ProxyOwnProp {
    hooks := env.proxy else {
        _ = InternalIn(env)
        return ProxyOwnProp(outcome: ProxyOwnOutcome.Exc, desc: EmptyProxyDesc)
    }
    f := hooks.get_own_property
    return f(env, proxy, key)
}

/// Calls `env.proxy.define_own_property` on `proxy`, or returns `InternalIn(env)` when `env.proxy` is `none`.
ProxyDefineOwnPropertyHook(env: mut Env, proxy: word.Value, key: prop.PropertyKey, desc: &PropertyDescriptor): word.Value {
    hooks := env.proxy else {
        return InternalIn(env)
    }
    f := hooks.define_own_property
    return f(env, proxy, key, desc)
}

/// Calls `env.proxy.has_property` on `proxy`, or returns `InternalIn(env)` when `env.proxy` is `none`.
ProxyHasPropertyHook(env: mut Env, proxy: word.Value, key: prop.PropertyKey): word.Value {
    hooks := env.proxy else {
        return InternalIn(env)
    }
    f := hooks.has_property
    return f(env, proxy, key)
}

/// Calls `env.proxy.get` on `proxy`, or returns `InternalIn(env)` when `env.proxy` is `none`.
ProxyGetHook(env: mut Env, proxy: word.Value, key: prop.PropertyKey, receiver: word.Value): word.Value {
    hooks := env.proxy else {
        return InternalIn(env)
    }
    f := hooks.get
    return f(env, proxy, key, receiver)
}

/// Calls `env.proxy.set` on `proxy`, or returns `InternalIn(env)` when `env.proxy` is `none`.
ProxySetHook(env: mut Env, proxy: word.Value, key: prop.PropertyKey, v: word.Value, receiver: word.Value): word.Value {
    hooks := env.proxy else {
        return InternalIn(env)
    }
    f := hooks.set
    return f(env, proxy, key, v, receiver)
}

/// Calls `env.proxy.delete_property` on `proxy`, or returns `InternalIn(env)` when `env.proxy` is `none`.
ProxyDeletePropertyHook(env: mut Env, proxy: word.Value, key: prop.PropertyKey): word.Value {
    hooks := env.proxy else {
        return InternalIn(env)
    }
    f := hooks.delete_property
    return f(env, proxy, key)
}

/// Calls `env.proxy.own_property_keys` on `proxy`, or returns `InternalIn(env)` when `env.proxy` is `none`.
ProxyOwnPropertyKeysHook(env: mut Env, proxy: word.Value): word.Value {
    hooks := env.proxy else {
        return InternalIn(env)
    }
    f := hooks.own_property_keys
    return f(env, proxy)
}

/// Calls `env.proxy.call` on `proxy`, or returns `InternalIn(env)` when `env.proxy` is `none`.
ProxyCallHook(env: mut Env, proxy: word.Value, this: word.Value, args: []word.Value): word.Value {
    hooks := env.proxy else {
        return InternalIn(env)
    }
    f := hooks.call
    return f(env, proxy, this, args)
}

/// Calls `env.proxy.construct` on `proxy`, or returns `InternalIn(env)` when `env.proxy` is `none`.
ProxyConstructHook(env: mut Env, proxy: word.Value, args: []word.Value, new_target: word.Value): word.Value {
    hooks := env.proxy else {
        return InternalIn(env)
    }
    f := hooks.construct
    return f(env, proxy, args, new_target)
}

/// Dispatches `Receiver.[[GetOwnProperty]]` and `Receiver.[[DefineOwnProperty]]` when `OrdinarySetWithOwnDescriptor`
/// (ECMA-262 10.1.9.2 steps 2.c–2.h) lands on a Proxy `receiver`.
ProxyReceiverSet(env: mut Env, receiver: u32, key: prop.PropertyKey, v: word.Value): word.Value {
    rw := word.EncodeObject(receiver) else {
        return InternalIn(env)
    }
    t := ReserveTopWith(env, &[rw, v]) else {
        return word.Exc
    }
    defer Release(env, t)
    res := ProxyGetOwnPropertyHook(env, t.Load(&*env.vs, 0), key)
    if res.outcome == ProxyOwnOutcome.Exc {
        return word.Exc
    }
    if res.outcome == ProxyOwnOutcome.Term {
        return word.Term
    }
    if res.outcome == ProxyOwnOutcome.Found {
        if IsAccessorDescriptor(&res.desc) || (res.desc.attrs & shape.AttrWritable) == 0 {
            return word.False
        }
        d := ValueOnly(t.Load(&*env.vs, 1))
        return ProxyDefineOwnPropertyHook(env, t.Load(&*env.vs, 0), key, &d)
    }
    d := DataDescriptor(t.Load(&*env.vs, 1), shape.AttrDefaultData)
    return ProxyDefineOwnPropertyHook(env, t.Load(&*env.vs, 0), key, &d)
}

/// Collects a Proxy's `[[OwnPropertyKeys]]` array into `indexes` and `names`, returning `word.Undefined` on success
/// or a sentinel (`word.Exc` / `word.Term`) on error/termination.
ProxyOwnKeysInto(env: mut Env, obj: u32, indexes: mut List[u32], names: mut List[word.Value]): word.Value {
    pw := word.EncodeObject(obj) else {
        return InternalIn(env)
    }
    arr := ProxyOwnPropertyKeysHook(env, pw)
    if word.IsSentinel(arr) {
        return arr
    }
    if !word.IsObject(arr) || LookShape(&*env, word.RefIndex(arr)).instance_type != shape.InstanceArray {
        return InternalIn(env)
    }
    t := ReserveTopWith(env, &[arr]) else {
        return word.Exc
    }
    defer Release(env, t)
    var i: u32 = 0
    for {
        if (i & 4095) == 4095 && TermPending(&*env) {
            return word.Term
        }
        var h := HeapOf(mut *env.s)
        arr_idx := word.RefIndex(t.Load(&*env.vs, 0))
        if i >= elements.ArrayLength(&h, arr_idx) {
            break
        }
        el := elements.GetElement(&h, arr_idx, i) else { word.Undefined }
        if word.IsSymbol(el) {
            names.Push(el) else {
                return Fault(env, OutOfMemory)
            }
        } else if word.IsString(el) {
            pk := prop.StringPropertyKey(mut *env.s, env.atoms, word.RefIndex(el)) else {
                return Fault(env, OutOfMemory)
            }
            match pk {
                .Index(i: idx) {
                    indexes.Push(idx) else {
                        return Fault(env, OutOfMemory)
                    }
                }
                .Named(k) {
                    names.Push(k.word) else {
                        return Fault(env, OutOfMemory)
                    }
                }
            }
        }
        i = i +% 1
    }
    return word.Undefined
}
