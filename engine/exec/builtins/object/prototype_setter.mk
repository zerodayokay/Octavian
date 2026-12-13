// Why: Prototype setters for iterators and Error.stack must respect existing own
// properties and proxy traps while refusing an assignment to their own home.
// What: SetterThatIgnoresPrototypeProperties shared by the three accessors.
// How: Keep this, value and key in traced slots. After [[GetOwnProperty]] use
// CreateDataProperty only for a missing property, otherwise use [[Set]].

import oct_heap.word
import oct_object.prop
import oct_object.shape
import runtime

/// Receiver and assigned value occupy slots zero and one, followed by the key.
export const PrototypeSetterKey: u64 = 2
/// Total traced slots consumed by the shared setter.
export const PrototypeSetterCells: u64 = PrototypeSetterKey + 1

// ECMA-262 7.3.37 SetterThatIgnoresPrototypeProperties (sec-SetterThatIgnoresPrototypeProperties)
/// Set the property on the receiver in slot zero to the value in slot one.
export SetterThatIgnoresPrototypeProperties(env: mut runtime.Env, t: &runtime.Temps, home: word.Value, key: prop.PropertyKey): word.Value {
    receiver := t.Load(&*env.vs, 0)
    // 1-2. An inherited setter must never replace the accessor on its home.
    if !word.IsObject(receiver) || receiver == home {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Invalid receiver for inherited setter")
    }
    // 3. Preserve an exception from a proxy's getOwnPropertyDescriptor trap.
    t.Store(mut *env.vs, PrototypeSetterKey, KeyWord(key))
    desc := runtime.GetOwnPropertyStatus(env, word.RefIndex(receiver), key)
    if desc.outcome == runtime.ProxyOwnOutcome.Exc {
        return word.Exc
    }
    if desc.outcome == runtime.ProxyOwnOutcome.Term {
        return word.Term
    }
    var ok := word.Undefined
    if desc.outcome == runtime.ProxyOwnOutcome.Absent {
        // 4. An ordinary assignment creates a writable enumerable property.
        d := runtime.DataDescriptor(t.Load(&*env.vs, 1), shape.AttrDefaultData)
        ok = runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), KeyIn(&*env, t, PrototypeSetterKey), &d)
    } else {
        // 5. Keep existing descriptors and invoke any own setter.
        obj := t.Load(&*env.vs, 0)
        ok = runtime.SetProperty(env, word.RefIndex(obj), KeyIn(&*env, t, PrototypeSetterKey), t.Load(&*env.vs, 1), obj)
    }
    if word.IsSentinel(ok) {
        return ok
    }
    if ok == word.False {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot assign property")
    }
    return word.Undefined
}
