// Why: Provide scratch-arena `[[OwnPropertyKeys]]` iteration (`OwnKeys`) and optional JS-Array rooting (`RootNames`) for `Object` static methods.
// What: `OwnKeys`, `KeyType`, `ReadOwnKeys`, `OwnKeys.Len`, `OwnKeys.IsSymbol`, `OwnKeys.Keeps`, `OwnKeys.Key`, `OwnKeys.Value`, `RootNames`, `OwnKeys.RootedKey`, `OwnKeys.RootedValue`, and `IsEnumerableOwn`.
// How: Orders integer indexes before string/symbol names; script-free walks read atoms/symbols directly from scratch while script-calling walks first root names into an Array via `RootNames`.

import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.prop
import oct_object.shape
import runtime

/// The own keys of one object, in [[OwnPropertyKeys]] order.
export view struct OwnKeys {
    indexes: List[u32]
    names: List[word.Value]
}

/// Which keys a walk keeps (GetOwnPropertyKeys's type, 20.1.2.11.1).
export enum KeyType {
    Strings
    Symbols
    All
}

/// Object `obj`'s own keys, preserving exact Proxy `ownKeys` trap order and propagating trap exceptions without
/// overwriting `cx.pending`, or none with a pending exception/termination.
export ReadOwnKeys(env: mut runtime.Env, a: &Arena, obj: u32): ?OwnKeys from a {
    var keys := OwnKeys(indexes: List[u32].New(a), names: List[word.Value].New(a))
    if InstanceTypeOf(env, obj) == cell.InstanceProxy {
        pw := word.EncodeObject(obj) else {
            _ = runtime.InternalIn(env)
            return none
        }
        hooks := env.proxy else {
            _ = runtime.InternalIn(env)
            return none
        }
        f := hooks.own_property_keys
        arr := f(env, pw)
        if word.IsSentinel(arr) {
            return none
        }
        t := runtime.ReserveTopWith(env, [arr][..]) else {
            return none
        }
        defer runtime.Release(env, t)
        var h := runtime.HeapOf(mut *env.s)
        n := elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, 0)))
        var i: u32 = 0
        for i < n {
            el := runtime.ItemIn(env, &t, 0, i)
            if word.IsSymbol(el) {
                keys.names.Push(el) else {
                    _ = runtime.InternalIn(env)
                    return none
                }
            } else {
                el2 := runtime.ItemIn(env, &t, 0, i)
                if word.IsString(el2) {
                    atom := env.s.Intern(env.atoms, word.RefIndex(el2)) else {
                        _ = runtime.InternalIn(env)
                        return none
                    }
                    keys.names.Push(word.EncodeStringUnchecked(atom)) else {
                        _ = runtime.InternalIn(env)
                        return none
                    }
                }
            }
            i = i +% 1
        }
        return some(keys)
    }
    st := runtime.OwnPropertyKeysStatus(env, obj, mut keys.indexes, mut keys.names)
    if word.IsSentinel(st) {
        return none
    }
    return some(keys)
}

/// The number of keys.
export OwnKeys.Len(&self): int {
    return self.indexes.Len() + self.names.Len()
}

/// True when key `j` is a Symbol.
export OwnKeys.IsSymbol(&self, j: int): bool {
    return j >= self.indexes.Len() && word.IsSymbol(self.names.Items()[j - self.indexes.Len()])
}

/// True when key `j` is of `t`.
export OwnKeys.Keeps(&self, j: int, t: KeyType): bool {
    return match t {
        KeyType.All { true }
        KeyType.Symbols { self.IsSymbol(j) }
        KeyType.Strings { !self.IsSymbol(j) }
    }
}

/// Key `j` as a storage key: an index, an atom or a symbol, with no lookup.
export OwnKeys.Key(&self, env: &runtime.Env, j: int): prop.PropertyKey {
    n := self.indexes.Len()
    if j < n {
        return prop.PropertyKey.Index(i: self.indexes.Items()[j])
    }
    w := self.names.Items()[j - n]
    cl := env.s.Cells()
    if word.IsSymbol(w) {
        return prop.PropertyKey.Named(k: prop.SymbolPropertyKey(cl, word.RefIndex(w)))
    }
    return prop.AtomPropertyKey(cl, word.RefIndex(w))
}

/// Key `j` as a value: a String (an index's canonical numeric String, interned) or a Symbol; a sentinel when the
/// String cannot be made.
export OwnKeys.Value(&self, env: mut runtime.Env, j: int): word.Value {
    n := self.indexes.Len()
    if j < n {
        return IndexString(env, self.indexes.Items()[j])
    }
    return self.names.Items()[j - n]
}

/// Copies the names of `keys` into a new Array in temporary `at` of `t` before any script runs, for a walk that reads
/// them back with RootedKey and RootedValue: false with a sentinel pending.
export RootNames(env: mut runtime.Env, keys: &OwnKeys, t: &runtime.Temps, at: u64): bool {
    if !runtime.NewListIn(env, t, at) {
        return false
    }
    names := keys.names.Items()
    for i in 0..names.Len() {
        if !runtime.SetItemIn(env, t, at, Trunc[u32](Cast[u64](i)), names[i]) {
            return false
        }
    }
    return true
}

/// Key `j` as a storage key, a name read from the rooted copy in temporary `at` of `t` (RootNames).
export OwnKeys.RootedKey(&self, env: mut runtime.Env, t: &runtime.Temps, at: u64, j: int): prop.PropertyKey {
    n := self.indexes.Len()
    if j < n {
        return prop.PropertyKey.Index(i: self.indexes.Items()[j])
    }
    w := runtime.ItemIn(env, t, at, Trunc[u32](Cast[u64](j - n)))
    return KeyOfWord(&*env, w)
}

/// Key `j` as a value (as Value), a name read from the rooted copy in temporary `at` of `t` (RootNames).
export OwnKeys.RootedValue(&self, env: mut runtime.Env, t: &runtime.Temps, at: u64, j: int): word.Value {
    n := self.indexes.Len()
    if j < n {
        return IndexString(env, self.indexes.Items()[j])
    }
    return runtime.ItemIn(env, t, at, Trunc[u32](Cast[u64](j - n)))
}

/// The enumerable flag of own property `key` of `obj`: true, false (absent or not enumerable), or none with a
/// sentinel pending (propagates Proxy `getOwnPropertyDescriptor` trap exceptions intact).
export IsEnumerableOwn(env: mut runtime.Env, obj: u32, key: prop.PropertyKey): ?bool {
    res := runtime.GetOwnPropertyStatus(env, obj, key)
    if res.outcome == runtime.ProxyOwnOutcome.Exc || res.outcome == runtime.ProxyOwnOutcome.Term {
        return none
    }
    return some(res.outcome == runtime.ProxyOwnOutcome.Found && (res.desc.attrs & shape.AttrEnumerable) != 0)
}
