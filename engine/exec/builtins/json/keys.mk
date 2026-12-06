// Why: Collects own enumerable string keys (`EnumerableOwnProperties(O, key)`) and formats array indices for JSON traversal.
// What: `EnumerableKeys` and `IndexString`.
// How: Reads non-dictionary shape records and dense elements directly on ordinary objects, and falls back to `OwnPropertyKeysStatus` in a scoped scratch sub-arena plus `coll.SmallList` with GC rooting.

import builtins.array
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.prop
import oct_object.shape
import oct_object.symbol
import runtime
import std.coll
import stdrt = std.runtime

/// Linear GC root guard backed by `env.root_scope` (with fallback when unit fixtures pass `root_scope: none`).
linear view struct JsonRoot {
    root: ?stdrt.Root[word.Value]
    fallback: word.Value
}

PushJsonRoot(rs: ?&stdrt.RootScope, v: word.Value): JsonRoot from rs {
    if s := rs {
        return JsonRoot(root: some(s.Push(v)), fallback: v)
    }
    return JsonRoot(root: none, fallback: v)
}

JsonRoot.Get(&self): word.Value {
    if r := &self.root {
        return r.Get()
    }
    return self.fallback
}

JsonRoot.Pop(self) {
    JsonRoot(root: opt, fallback: _) := self
    if r := opt {
        r.Pop()
    }
}

/// The snapshot's temporaries: the object and the array of its keys.
const KeysObject: u64 = 0
const KeysOut: u64 = 1
const KeysCells: u64 = 2

// ECMA-262 7.3.23 EnumerableOwnProperties (sec-enumerableownproperties)
/// EnumerableOwnProperties(o, key): object `o`'s own enumerable String keys, as an array of Strings, or a sentinel;
/// its temporaries are reserved in the native frame at `fp`.
export EnumerableKeys(env: mut runtime.Env, fp: u64, o: word.Value): word.Value {
    o_r := PushJsonRoot(env.root_scope, o)
    defer o_r.Pop()
    t := runtime.Reserve(env, fp, 0, KeysCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, KeysObject, o_r.Get())
    return EnumerableKeysIn(env, &t)
}

/// EnumerableKeys over its temporaries `t`.
EnumerableKeysIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    out := array.NewArray(env, 0)
    if word.IsSentinel(out) {
        return out
    }
    t.Store(mut *env.vs, KeysOut, out)
    l := array.LookAt(env, ObjectOf(&*env, t))
    if (l.flags & shape.ShapeFlagDictionary) == 0 && elements.IsLatticeKind(l.kind) && !cell.IsExoticGetType(l.instance_type) {
        return ShapeKeys(env, t)
    }
    return ListedKeys(env, t)
}

/// The cage index of the object in `t`, read again after anything that may have moved it.
ObjectOf(env: &runtime.Env, t: &runtime.Temps): u32 {
    return word.RefIndex(t.Load(&*env.vs, KeysObject))
}

/// The fast path: the present elements of a lattice store ascending (1. Let ownKeys be ? O.[[OwnPropertyKeys]]():
/// indexes first), then the shape's enumerable String keys in creation order (2. For each String key of ownKeys:
/// a. Let desc be ? O.[[GetOwnProperty]](key). b. If desc is not undefined and desc.[[Enumerable]] is true, append).
ShapeKeys(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    var n: u32 = 0
    o := ObjectOf(&*env, t)
    var h := runtime.HeapOf(mut *env.s)
    len := elements.ReadStore(&h, o).len
    for i in 0..len {
        // The store is read again for each element: an append may have moved it.
        oi := ObjectOf(&*env, t)
        var h2 := runtime.HeapOf(mut *env.s)
        sv := elements.ReadStore(&h2, oi)
        if i < sv.len && elements.ReadSlot(&h2, &sv, sv.start +% i).IsSome() {
            r := Append(env, t, mut n, IndexString(env, i))
            if word.IsSentinel(r) {
                return r
            }
        }
    }
    o2 := ObjectOf(&*env, t)
    var h3 := runtime.HeapOf(mut *env.s)
    // The shape record lives in the shape space, which no collection moves, and its keys are atoms or symbols.
    rec := env.ss.GetShape(h3.ShapeId(o2))
    // A sealed or frozen shape keeps its descriptors' enumerable bits (integrity transitions change only writable and configurable).
    for i in 0..u32(rec.prop_count) {
        d := rec.descriptors.At(i)
        key := shape.DescriptorKey(d)
        if (shape.DescriptorAttrs(d) & (shape.AttrPrivate | shape.AttrEnumerable)) != shape.AttrEnumerable || symbol.IsSymbol(env.s.Cells(), key) {
            continue
        }
        r := Append(env, t, mut n, word.EncodeStringUnchecked(key))
        if word.IsSentinel(r) {
            return r
        }
    }
    return t.Load(&*env.vs, KeysOut)
}

/// The general path: [[OwnPropertyKeys]] into a scoped scratch sub-arena (`env.scratch.Sub()`) + `coll.SmallList[u32, 64]`,
/// then each String key whose own property is enumerable, propagating Proxy traps and rooting via `env.root_scope`.
ListedKeys(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var raw_indexes := List[u32].New(&sc)
    // Every key pushed by `OwnPropertyKeysStatus` is either a pinned atom or a pinned symbol (never moves).
    var raw_names := List[word.Value].New(&sc)
    st := runtime.OwnPropertyKeysStatus(env, ObjectOf(&*env, t), mut raw_indexes, mut raw_names)
    if word.IsSentinel(st) {
        return st
    }
    // Keep up to 64 integer indices and 64 string-atom indices inline via `coll.SmallList[u32, 64]`,
    // spilling cleanly into `&sc` for objects with 10,000+ keys.
    var indexes := coll.SmallList[u32, 64].New(&sc)
    for idx in raw_indexes.Items() {
        indexes.Push(idx) else {
            return runtime.InternalIn(env)
        }
    }
    var str_atoms := coll.SmallList[u32, 64].New(&sc)
    for w in raw_names.Items() {
        if word.IsString(w) {
            str_atoms.Push(word.RefIndex(w)) else {
                return runtime.InternalIn(env)
            }
        }
    }
    var n: u32 = 0
    for i in indexes.AsSlice() {
        if (n & 4095) == 4095 && runtime.TermPending(&*env) {
            return word.Term
        }
        enum_st := IsOwnEnumerable(env, t, prop.PropertyKey.Index(i: i))
        if word.IsSentinel(enum_st) {
            return enum_st
        }
        if enum_st != word.True {
            continue
        }
        r := Append(env, t, mut n, IndexString(env, i))
        if word.IsSentinel(r) {
            return r
        }
    }
    for atom in str_atoms.AsSlice() {
        if (n & 4095) == 4095 && runtime.TermPending(&*env) {
            return word.Term
        }
        key_w := word.EncodeStringUnchecked(atom)
        key_r := PushJsonRoot(env.root_scope, key_w)
        defer key_r.Pop()
        key := prop.AtomPropertyKey(env.s.Cells(), word.RefIndex(key_r.Get()))
        enum_st := IsOwnEnumerable(env, t, key)
        if word.IsSentinel(enum_st) {
            return enum_st
        }
        if enum_st != word.True {
            continue
        }
        r := Append(env, t, mut n, key_r.Get())
        if word.IsSentinel(r) {
            return r
        }
    }
    return t.Load(&*env.vs, KeysOut)
}

/// Reports whether own property `key` of the object in `t` exists and is enumerable (`word.True` / `word.False`),
/// propagating Proxy exceptions (`word.Exc`) and termination (`word.Term`).
IsOwnEnumerable(env: mut runtime.Env, t: &runtime.Temps, key: prop.PropertyKey): word.Value {
    res := runtime.GetOwnPropertyStatus(env, ObjectOf(&*env, t), key)
    if res.outcome == runtime.ProxyOwnOutcome.Term {
        return word.Term
    }
    if res.outcome == runtime.ProxyOwnOutcome.Exc {
        return word.Exc
    }
    if res.outcome == runtime.ProxyOwnOutcome.Absent {
        return word.False
    }
    return word.BoxBool((res.desc.attrs & shape.AttrEnumerable) != 0)
}

/// Appends String `s` (or the sentinel that making it gave) as element `n` of the fresh array in `t`.
Append(env: mut runtime.Env, t: &runtime.Temps, n: mut u32, s: word.Value): word.Value {
    if word.IsSentinel(s) {
        return s
    }
    r := array.StoreElement(env, word.RefIndex(t.Load(&*env.vs, KeysOut)), *n, s)
    *n += 1
    return r
}

/// The String of array index `i` (its canonical numeric String), interned.
export IndexString(env: mut runtime.Env, i: u32): word.Value {
    var buf: [10]u8 = [0; 10]
    var n := 10
    var x := i
    for {
        n -= 1
        buf[n] = 0x30 + Trunc[u8](x % 10)
        x = x / 10
        if x == 0 {
            break
        }
    }
    atom := env.s.InternBytes(env.atoms, buf[n..10]) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeStringUnchecked(atom)
}
