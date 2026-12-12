// Why: Implement the key-walking `Object` static algorithms (`keys`, `values`, `entries`, `getOwnPropertyNames`, `getOwnPropertySymbols`, `getOwnPropertyDescriptors`, `assign`, `defineProperties`, `create`, `fromEntries`, `groupBy`).
// What: `Kind`, `EnCells`, `EnumerableOwnProperties`, `GetOwnPropertyKeys`, `GoCells`, `GetOwnPropertyDescriptors`, `CreateDataPropertyOrThrow`, `AsCells`, `Assign`, `SetOrThrow`, `DfCells`, `DefineProperties`, `DefinePropertiesStatic`, `Create`, `FeCells`, `FromEntries`, `GbCells`, and `GroupBy`.
// How: Reads key lists into a scratch arena (`keys.mk`), copies names into a rooted JS Array (`RootNames`) whenever `Get`/`Set`/`DefineOwnProperty` may run script, and routes `Proxy` objects through their trap sequences.

import oct_heap.word
import oct_object.cell
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime

/// What EnumerableOwnProperties collects (7.3.23 step 1's kind).
export enum Kind {
    Key
    Value
    KeyValue
}

/// EnumerableOwnProperties' temporaries: the object, the result Array, the rooted names, a value and its entry.
const EnObj: u64 = 0
const EnOut: u64 = 1
const EnNames: u64 = 2
const EnValue: u64 = 3
const EnEntry: u64 = 4
/// The count of EnumerableOwnProperties' temporaries.
export const EnCells: u64 = 5

// ECMA-262 7.3.23 EnumerableOwnProperties (sec-enumerableownproperties)
// ECMA-262 20.1.2.19 Object.keys (sec-object.keys)
/// True iff the rooted object at `t[slot]` is an `InstanceProxy` (takes `&runtime.Env` since no collection occurs).
IsProxyTemp(env: &runtime.Env, t: &runtime.Temps, slot: u64): bool {
    v := t.Load(&*env.vs, slot)
    if !word.IsObject(v) {
        return false
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(v), 16)
    return env.ss.GetShape(sid).instance_type == cell.InstanceProxy
}

/// Proxy path for `EnumerableOwnProperties`: walks `own_property_keys` directly from rooted `t[EnNames]`.
EnumerableOwnPropertiesProxy(env: mut runtime.Env, t: &runtime.Temps, kind: Kind): word.Value {
    n := ProxyKeysInto(env, t, EnObj, EnNames) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    if !runtime.NewListIn(env, t, EnOut) {
        return word.Exc
    }
    var out_n: u32 = 0
    var j: u32 = 0
    for j < n {
        if word.IsSymbol(runtime.ItemIn(env, t, EnNames, j)) {
            j = j +% 1
            continue
        }
        key := ProxyKeyAt(env, t, EnNames, j) else {
            return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
        }
        enumerable := IsEnumerableOwn(env, word.RefIndex(t.Load(&*env.vs, EnObj)), key) else {
            return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
        }
        if !enumerable {
            j = j +% 1
            continue
        }
        if kind == Kind.Key {
            if !runtime.SetItemIn(env, t, EnOut, out_n, runtime.ItemIn(env, t, EnNames, j)) {
                return word.Exc
            }
            out_n += 1
            j = j +% 1
            continue
        }
        key2 := ProxyKeyAt(env, t, EnNames, j) else {
            return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
        }
        o := t.Load(&*env.vs, EnObj)
        v := runtime.GetProperty(env, word.RefIndex(o), key2, o)
        if word.IsSentinel(v) {
            return v
        }
        t.Store(mut *env.vs, EnValue, v)
        if kind == Kind.Value {
            if !runtime.SetItemIn(env, t, EnOut, out_n, t.Load(&*env.vs, EnValue)) {
                return word.Exc
            }
            out_n += 1
            j = j +% 1
            continue
        }
        if !runtime.NewListIn(env, t, EnEntry) {
            return word.Exc
        }
        if !runtime.SetItemIn(env, t, EnEntry, 0, runtime.ItemIn(env, t, EnNames, j)) ||
            !runtime.SetItemIn(env, t, EnEntry, 1, t.Load(&*env.vs, EnValue)) {
            return word.Exc
        }
        if !runtime.SetItemIn(env, t, EnOut, out_n, t.Load(&*env.vs, EnEntry)) {
            return word.Exc
        }
        out_n += 1
        j = j +% 1
    }
    return t.Load(&*env.vs, EnOut)
}

// ECMA-262 20.1.2.24 Object.values (sec-object.values)
// ECMA-262 20.1.2.5 Object.entries (sec-object.entries)
/// The Array of the enumerable own String-keyed properties of ToObject(`O`), argument 0 of the frame at `fp`, as
/// `kind` says, with temporaries `t`; or a sentinel.
export EnumerableOwnProperties(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps, kind: Kind): word.Value {
    // 1. Let obj be ? ToObject(O).
    obj := runtime.ToObject(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, EnObj, obj)
    if IsProxyTemp(&*env, t, EnObj) {
        return EnumerableOwnPropertiesProxy(env, t, kind)
    }
    // 2. Let ownKeys be ? O.[[OwnPropertyKeys]](). 3. Let results be a new empty List: the result Array, in place.
    en_idx := word.RefIndex(t.Load(&*env.vs, EnObj))
    keys := ReadOwnKeys(env, a, en_idx) else {
        return word.Exc
    }
    // Values and entries run getters, so their names are rooted first (keys.mk).
    rooted := kind != Kind.Key
    if (rooted && !RootNames(env, &keys, t, EnNames)) || !runtime.NewListIn(env, t, EnOut) {
        return word.Exc
    }
    var n: u32 = 0
    // 4. For each element key of ownKeys, do a. If key is a String, then
    for j in 0..keys.Len() {
        if keys.IsSymbol(j) {
            continue
        }
        key := if rooted { keys.RootedKey(env, t, EnNames, j) } else { keys.Key(&*env, j) }
        // i. Let desc be ? O.[[GetOwnProperty]](key). ii. If desc is not undefined and desc.[[Enumerable]] is true:
        enumerable := IsEnumerableOwn(env, word.RefIndex(t.Load(&*env.vs, EnObj)), key) else {
            return word.Exc
        }
        if !enumerable {
            continue
        }
        item := EnumerableItem(env, &keys, t, j, key, kind)
        if word.IsSentinel(item) {
            return item
        }
        if !runtime.SetItemIn(env, t, EnOut, n, item) {
            return word.Exc
        }
        n += 1
    }
    // 5. Return results (CreateArrayFromList(results) is the Array itself).
    return t.Load(&*env.vs, EnOut)
}

/// 7.3.23 step 4.a.ii for key `j` (storage key `key`) of `keys`: the key, the value or the entry, or a sentinel.
EnumerableItem(env: mut runtime.Env, keys: &OwnKeys, t: &runtime.Temps, j: int, key: prop.PropertyKey, kind: Kind): word.Value {
    // 1. If kind is key, append key to results.
    if kind == Kind.Key {
        return keys.Value(env, j)
    }
    // 2.a. Let value be ? Get(O, key).
    o := t.Load(&*env.vs, EnObj)
    v := runtime.GetProperty(env, word.RefIndex(o), key, o)
    // 2.b. If kind is value, append value to results.
    if word.IsSentinel(v) || kind == Kind.Value {
        return v
    }
    // 2.c. Else: i. Let entry be CreateArrayFromList(« key, value »). ii. Append entry to results.
    t.Store(mut *env.vs, EnValue, v)
    if !runtime.NewListIn(env, t, EnEntry) {
        return word.Exc
    }
    k := keys.RootedValue(env, t, EnNames, j)
    if word.IsSentinel(k) {
        return k
    }
    if !runtime.SetItemIn(env, t, EnEntry, 0, k) || !runtime.SetItemIn(env, t, EnEntry, 1, t.Load(&*env.vs, EnValue)) {
        return word.Exc
    }
    return t.Load(&*env.vs, EnEntry)
}

/// Proxy path for `GetOwnPropertyKeys`: filters String or Symbol keys in exact trap order from rooted `t[2]`.
GetOwnPropertyKeysProxy(env: mut runtime.Env, t: &runtime.Temps, ty: KeyType): word.Value {
    n := ProxyKeysInto(env, t, 0, 2) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    if !runtime.NewListIn(env, t, 1) {
        return word.Exc
    }
    var out_n: u32 = 0
    var j: u32 = 0
    for j < n {
        is_sym := word.IsSymbol(runtime.ItemIn(env, t, 2, j))
        keep := match ty {
            KeyType.All { true }
            KeyType.Symbols { is_sym }
            KeyType.Strings { !is_sym }
        }
        if keep {
            if !runtime.SetItemIn(env, t, 1, out_n, runtime.ItemIn(env, t, 2, j)) {
                return word.Exc
            }
            out_n += 1
        }
        j = j +% 1
    }
    return t.Load(&*env.vs, 1)
}

// ECMA-262 20.1.2.11.1 GetOwnPropertyKeys (sec-getownpropertykeys)
// ECMA-262 20.1.2.10 Object.getOwnPropertyNames (sec-object.getownpropertynames)
// ECMA-262 20.1.2.11 Object.getOwnPropertySymbols (sec-object.getownpropertysymbols)
/// The Array of the own keys of type `ty` of ToObject(`O`), argument 0 of the frame at `fp`, with temporaries `t`
/// (the object, the Array, then Proxy key list); or a sentinel.
export GetOwnPropertyKeys(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps, ty: KeyType): word.Value {
    // 1. Let obj be ? ToObject(O).
    obj := runtime.ToObject(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, 0, obj)
    if IsProxyTemp(&*env, t, 0) {
        return GetOwnPropertyKeysProxy(env, t, ty)
    }
    // 2. Let keys be ? obj.[[OwnPropertyKeys]](). 3. Let nameList be a new empty List: the result Array, in place.
    obj_idx := word.RefIndex(t.Load(&*env.vs, 0))
    keys := ReadOwnKeys(env, a, obj_idx) else {
        return word.Exc
    }
    if !runtime.NewListIn(env, t, 1) {
        return word.Exc
    }
    var n: u32 = 0
    // 4. For each element nextKey of keys: a. If nextKey is a Symbol and type is symbol, or nextKey is a String and
    // type is string, append nextKey to nameList.
    for j in 0..keys.Len() {
        if !keys.Keeps(j, ty) {
            continue
        }
        v := keys.Value(env, j)
        if word.IsSentinel(v) {
            return v
        }
        if !runtime.SetItemIn(env, t, 1, n, v) {
            return word.Exc
        }
        n += 1
    }
    // 5. Return CreateArrayFromList(nameList).
    return t.Load(&*env.vs, 1)
}

/// Object.getOwnPropertyDescriptors' temporaries: the object, the result, rooted Proxy names, then a descriptor block.
const GoObj: u64 = 0
const GoOut: u64 = 1
const GoNames: u64 = 2
const GoBlock: u64 = 3
/// The count of Object.getOwnPropertyDescriptors' temporaries.
export const GoCells: u64 = GoBlock + BlockCells

/// Proxy path for `GetOwnPropertyDescriptors`: walks `own_property_keys` from rooted `t[GoNames]`.
GetOwnPropertyDescriptorsProxy(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    n := ProxyKeysInto(env, t, GoObj, GoNames) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    out := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(out) {
        return out
    }
    t.Store(mut *env.vs, GoOut, out)
    var j: u32 = 0
    for j < n {
        key := ProxyKeyAt(env, t, GoNames, j) else {
            return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
        }
        d := DescriptorObject(env, t, GoBlock, word.RefIndex(t.Load(&*env.vs, GoObj)), key)
        if word.IsSentinel(d) {
            return d
        }
        if !word.IsUndefined(d) {
            t.Store(mut *env.vs, GoBlock +% BlockObj, d)
            k_post := ProxyKeyAt(env, t, GoNames, j) else {
                return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
            }
            if !CreateDataPropertyOrThrow(env, t.Load(&*env.vs, GoOut), k_post, t.Load(&*env.vs, GoBlock +% BlockObj)) {
                return word.Exc
            }
        }
        j = j +% 1
    }
    return t.Load(&*env.vs, GoOut)
}

// ECMA-262 20.1.2.9 Object.getOwnPropertyDescriptors (sec-object.getownpropertydescriptors)
/// An object mapping each own key of ToObject(`O`), argument 0 of the frame at `fp`, to its descriptor object, with
/// temporaries `t`; or a sentinel.
export GetOwnPropertyDescriptors(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let obj be ? ToObject(O). 2. Let ownKeys be ? obj.[[OwnPropertyKeys]]().
    obj := runtime.ToObject(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, GoObj, obj)
    if IsProxyTemp(&*env, t, GoObj) {
        return GetOwnPropertyDescriptorsProxy(env, t)
    }
    go_idx := word.RefIndex(t.Load(&*env.vs, GoObj))
    keys := ReadOwnKeys(env, a, go_idx) else {
        return word.Exc
    }
    // 3. Let descriptors be OrdinaryObjectCreate(%Object.prototype%).
    out := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(out) {
        return out
    }
    t.Store(mut *env.vs, GoOut, out)
    // 4. For each element key of ownKeys, do
    for j in 0..keys.Len() {
        key := keys.Key(&*env, j)
        // a. Let desc be ? obj.[[GetOwnProperty]](key). b. Let descriptor be FromPropertyDescriptor(desc).
        d := DescriptorObject(env, t, GoBlock, word.RefIndex(t.Load(&*env.vs, GoObj)), key)
        if word.IsSentinel(d) {
            return d
        }
        // c. If descriptor is not undefined, perform ! CreateDataPropertyOrThrow(descriptors, key, descriptor).
        if !word.IsUndefined(d) && !CreateDataPropertyOrThrow(env, t.Load(&*env.vs, GoOut), key, d) {
            return word.Exc
        }
    }
    // 5. Return descriptors.
    return t.Load(&*env.vs, GoOut)
}

// ECMA-262 7.3.6 CreateDataPropertyOrThrow (sec-createdatapropertyorthrow)
/// CreateDataPropertyOrThrow(O, key, v) for storage key `key`: false with a sentinel pending.
export CreateDataPropertyOrThrow(env: mut runtime.Env, o: word.Value, key: prop.PropertyKey, v: word.Value): bool {
    return DefinePropertyOrThrow(env, word.RefIndex(o), key, &runtime.DataDescriptor(v, shape.AttrDefaultData))
}

/// Object.assign's temporaries: the target, the current source, its rooted names.
const AsTo: u64 = 0
const AsFrom: u64 = 1
const AsNames: u64 = 2
/// The count of Object.assign's temporaries.
export const AsCells: u64 = 3

// ECMA-262 20.1.2.1 Object.assign (sec-object.assign)
/// ToObject(`target`), argument 0 of the frame at `fp`, with the enumerable own properties of each source (arguments
/// 1 to `argc` - 1, `argc` read before the temporaries were reserved) copied in, with temporaries `t`; or a sentinel.
export Assign(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps, argc: u32): word.Value {
    // 1. Let to be ? ToObject(target).
    to := runtime.ToObject(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(to) {
        return to
    }
    t.Store(mut *env.vs, AsTo, to)
    // 2. If only one argument was passed, return to. 3. For each element nextSource of sources, do
    for i in 1..argc {
        // a. If nextSource is neither undefined nor null, then
        next := runtime.Arg(&*env, fp, i)
        if word.IsUndefinedOrNull(next) {
            continue
        }
        // i. Let from be ! ToObject(nextSource). ii. Let keys be ? from.[[OwnPropertyKeys]]().
        from := runtime.ToObject(env, next)
        if word.IsSentinel(from) {
            return from
        }
        t.Store(mut *env.vs, AsFrom, from)
        r := AssignFrom(env, a, t)
        if word.IsSentinel(r) {
            return r
        }
    }
    // 4. Return to.
    return t.Load(&*env.vs, AsTo)
}

/// 20.1.2.1 step 3.a.ii and iii for the source in AsFrom of `t`: True, or a sentinel. Get and Set run script, so the
/// names are rooted first (keys.mk).
AssignFrom(env: mut runtime.Env, a: &Arena, t: &runtime.Temps): word.Value {
    from_idx := word.RefIndex(t.Load(&*env.vs, AsFrom))
    keys := ReadOwnKeys(env, a, from_idx) else {
        return word.Exc
    }
    if !RootNames(env, &keys, t, AsNames) {
        return word.Exc
    }
    // iii. For each element nextKey of keys, do
    for j in 0..keys.Len() {
        key := keys.RootedKey(env, t, AsNames, j)
        // 1. Let desc be ? from.[[GetOwnProperty]](nextKey). 2. If desc is not undefined and desc.[[Enumerable]] is
        // true, then
        enumerable := IsEnumerableOwn(env, word.RefIndex(t.Load(&*env.vs, AsFrom)), key) else {
            return word.Exc
        }
        if !enumerable {
            continue
        }
        // a. Let propValue be ? Get(from, nextKey). b. Perform ? Set(to, nextKey, propValue, true).
        from := t.Load(&*env.vs, AsFrom)
        v := runtime.GetProperty(env, word.RefIndex(from), key, from)
        if word.IsSentinel(v) {
            return v
        }
        if !SetOrThrow(env, t.Load(&*env.vs, AsTo), key, v) {
            return word.Exc
        }
    }
    return word.True
}

// ECMA-262 7.3.4 Set (sec-set-o-p-v-throw)
// With Throw true.
/// O.[[Set]](key, v, O), a refusal thrown as a TypeError: false with a sentinel pending.
export SetOrThrow(env: mut runtime.Env, o: word.Value, key: prop.PropertyKey, v: word.Value): bool {
    // 1. Let success be ? O.[[Set]](P, V, O). 2. If success is false and Throw is true, throw a TypeError exception.
    r := runtime.SetProperty(env, word.RefIndex(o), key, v, o)
    if word.IsSentinel(r) {
        return false
    }
    if r == word.False {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "cannot assign to read only property")
        return false
    }
    // 3. Return unused.
    return true
}

/// ObjectDefineProperties' temporaries (Object.create's too).
const DfTarget: u64 = 0
const DfProps: u64 = 1
const DfBlock: u64 = 2
/// The count of ObjectDefineProperties' temporaries.
export const DfCells: u64 = DfBlock + BlockCells
const DescriptorValues: u64 = BlockCells - BlockValue

// Numeric array elements can widen from integer to double. Keep descriptor
// flags in native scratch storage so a fractional value or -0 cannot change
// their representation. Only the corresponding JS words need tracing.
struct DescriptorInfo {
    key_index: int
    present: u8
    attrs: u8
}

OwnKeys.DescriptorKey(&self, env: &runtime.Env, words: &runtime.RootedWords, j: int): prop.PropertyKey {
    n := self.indexes.Len()
    if j < n {
        return prop.PropertyKey.Index(i: self.indexes.Items()[j])
    }
    return KeyOfWord(env, words.RootAt(env, Cast[u64](j - n)))
}

// ECMA-262 20.1.2.3.1 ObjectDefineProperties (sec-objectdefineproperties)
/// The object in DfTarget of `t` with each enumerable own property of ToObject(`Properties`), argument 1 of the frame
/// at `fp`, defined from its descriptor object: every descriptor is read before any is defined. The object, or a
/// sentinel.
export DefineProperties(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let props be ? ToObject(Properties). 2. Let keys be ? props.[[OwnPropertyKeys]]().
    props := runtime.ToObject(env, runtime.Arg(&*env, fp, 1))
    if word.IsSentinel(props) {
        return props
    }
    t.Store(mut *env.vs, DfProps, props)
    df_idx := word.RefIndex(t.Load(&*env.vs, DfProps))
    keys := ReadOwnKeys(env, a, df_idx) else {
        return word.Exc
    }
    // 3. Reserve the descriptor list and root the names before any getter.
    if keys.Len() == 0 {
        return t.Load(&*env.vs, DfTarget)
    }
    meta := a.Slice[DescriptorInfo](keys.Len()) else {
        return runtime.InternalIn(env)
    }
    names := Cast[u64](keys.names.Len())
    var words := runtime.ReserveRootedWords(env, a, names + Cast[u64](keys.Len()) * DescriptorValues) else {
        return word.Exc
    }
    defer words.ReleaseRoots(env)
    for v in keys.names.Items() {
        if !words.AppendRoot(env, v) {
            return runtime.InternalIn(env)
        }
    }
    var n := 0
    var run := DescriptorRun(prior: none)
    // 4. Read every enumerable descriptor, including proxy traps, in order.
    for j in 0..keys.Len() {
        bag := word.RefIndex(t.Load(&*env.vs, DfProps))
        direct := PlainBag(&*env, bag)
        if !direct { run.prior = none }
        own := runtime.GetOwnPropertyStatus(env, bag, keys.DescriptorKey(&*env, &words, j))
        if own.outcome == runtime.ProxyOwnOutcome.Exc || own.outcome == runtime.ProxyOwnOutcome.Term {
            return runtime.FailSentinel(&*env)
        }
        if own.outcome != runtime.ProxyOwnOutcome.Found || (own.desc.attrs & shape.AttrEnumerable) == 0 {
            continue
        }
        var desc_obj := own.desc.value
        if !direct || !runtime.IsDataDescriptor(&own.desc) {
            run.prior = none
            p := t.Load(&*env.vs, DfProps)
            desc_obj = runtime.GetProperty(env, word.RefIndex(p), keys.DescriptorKey(&*env, &words, j), p)
            if word.IsSentinel(desc_obj) { return desc_obj }
        }
        t.Store(mut *env.vs, DfBlock +% BlockObj, desc_obj)
        var desc := runtime.PropertyDescriptor(present: 0, attrs: 0, value: word.Undefined, get: word.Undefined, set: word.Undefined)
        if plain := run.Read(&*env, desc_obj) {
            desc = plain
            t.Store(mut *env.vs, DfBlock +% BlockValue, plain.value)
            t.Store(mut *env.vs, DfBlock +% BlockGet, word.Undefined)
            t.Store(mut *env.vs, DfBlock +% BlockSet, word.Undefined)
        } else {
            run.prior = none
            desc = ToPropertyDescriptor(env, t, DfBlock) else {
                return runtime.FailSentinel(&*env)
            }
        }
        meta[n] = DescriptorInfo(key_index: j, present: desc.present, attrs: desc.attrs)
        for field in BlockValue..BlockCells {
            if !words.AppendRoot(env, t.Load(&*env.vs, DfBlock +% field)) {
                return runtime.InternalIn(env)
            }
        }
        n += 1
    }
    // 5. Only after the final conversion may a definition trap run.
    for i in 0..n {
        info := meta[i]
        base := names + Cast[u64](i) * DescriptorValues
        d := runtime.PropertyDescriptor(
            present: info.present, attrs: info.attrs,
            value: words.RootAt(&*env, base),
            get: words.RootAt(&*env, base + 1),
            set: words.RootAt(&*env, base + 2),
        )
        key := keys.DescriptorKey(&*env, &words, info.key_index)
        if !DefinePropertyOrThrow(env, word.RefIndex(t.Load(&*env.vs, DfTarget)), key, &d) {
            return runtime.FailSentinel(&*env)
        }
    }
    // 6. Return O.
    return t.Load(&*env.vs, DfTarget)
}

// ECMA-262 20.1.2.3 Object.defineProperties (sec-object.defineproperties)
/// `O` (argument 0 of the frame at `fp`) with ObjectDefineProperties(O, Properties), with temporaries `t`; or a
/// sentinel.
export DefinePropertiesStatic(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If O is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Object.defineProperties called on non-object")
    }
    // 2. Return ? ObjectDefineProperties(O, Properties).
    t.Store(mut *env.vs, DfTarget, runtime.Arg(&*env, fp, 0))
    return DefineProperties(env, a, fp, t)
}

// ECMA-262 20.1.2.2 Object.create (sec-object.create)
/// A new object whose prototype is `O` (argument 0 of the frame at `fp`), with `Properties` (argument 1) defined,
/// with temporaries `t`; or a sentinel.
export Create(env: mut runtime.Env, a: &Arena, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If O is not an Object and O is not null, throw a TypeError exception.
    proto := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(proto) && !word.IsNull(proto) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Object prototype may only be an Object or null")
    }
    // 2. Let obj be OrdinaryObjectCreate(O).
    t.Store(mut *env.vs, DfTarget, proto)
    obj := ObjectCreateIn(env, t, DfTarget)
    if word.IsSentinel(obj) || word.IsUndefined(runtime.Arg(&*env, fp, 1)) {
        // 4. Return obj.
        return obj
    }
    // 3. If Properties is not undefined, then a. Return ? ObjectDefineProperties(obj, Properties).
    return DefineProperties(env, a, fp, t)
}

/// Object.fromEntries' temporaries: the object, entry, key, value, iterator, next, scratch, return.
const FeObj: u64 = 0
const FeEntry: u64 = 1
const FeKey: u64 = 2
const FeValue: u64 = 3
const FeIter: u64 = 4
const FeNext: u64 = 5
const FeScratch: u64 = 6
const FeRet: u64 = 7
/// The count of Object.fromEntries' temporaries.
export const FeCells: u64 = 8

// ECMA-262 20.1.2.7 Object.fromEntries (sec-object.fromentries)
/// A new object with one property per [key, value] entry of `iterable`, argument 0 of the frame at `fp`, with
/// temporaries `t`; routes through `runtime.GetIterator` + `IteratorClose` on abrupt completions (7.4.11).
export FromEntries(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Perform ? RequireObjectCoercible(iterable).
    if word.IsSentinel(RequireObjectCoercible(env, runtime.Arg(&*env, fp, 0))) {
        return word.Exc
    }
    // 2. Let obj be OrdinaryObjectCreate(%Object.prototype%).
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, FeObj, obj)
    if env.names.iterator != 0 {
        t.Store(mut *env.vs, FeEntry, runtime.Arg(&*env, fp, 0))
        gi := runtime.GetIterator(env, t, FeEntry, FeIter, FeNext, FeScratch)
        if word.IsSentinel(gi) {
            return gi
        }
        var k: u64 = 0
        for {
            if (k & 4095) == 4095 && runtime.TermPending(&*env) {
                return word.Term
            }
            step := runtime.IteratorStepValue(env, t, FeIter, FeNext, FeEntry, FeScratch)
            if step == runtime.IterStep.Term {
                return word.Term
            }
            if step == runtime.IterStep.Throw {
                return word.Exc
            }
            if step == runtime.IterStep.Done {
                return t.Load(&*env.vs, FeObj)
            }
            if !word.IsObject(t.Load(&*env.vs, FeEntry)) {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "iterator value is not an entry object")
                return runtime.IfAbruptCloseIterator(env, t, FeIter, FeScratch, FeRet, word.Exc)
            }
            r := AddEntryStatus(env, t)
            if word.IsSentinel(r) {
                return runtime.IfAbruptCloseIterator(env, t, FeIter, FeScratch, FeRet, r)
            }
            k = k +% 1
        }
    }
    // Fallback for minimal unit-test environments without well-known symbols wired on `env.names`.
    n := IterableArrayLength(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    for i in 0..n {
        entry := runtime.GenericGetKeyed(env, runtime.Arg(&*env, fp, 0), IndexWord(i))
        if word.IsSentinel(entry) {
            return entry
        }
        if !word.IsObject(entry) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "iterator value is not an entry object")
        }
        t.Store(mut *env.vs, FeEntry, entry)
        if word.IsSentinel(AddEntryStatus(env, t)) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, FeObj)
}

/// 24.1.1.2 steps 4.e to 4.g for the entry in FeEntry of `t`, defining it on FeObj: `word.True`, or a sentinel.
AddEntryStatus(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    // e. Let k be ? Get(nextItem, "0"). f. Let v be ? Get(nextItem, "1").
    k := runtime.GenericGetKeyed(env, t.Load(&*env.vs, FeEntry), word.BoxInt32(0))
    if word.IsSentinel(k) {
        return k
    }
    t.Store(mut *env.vs, FeKey, k)
    v := runtime.GenericGetKeyed(env, t.Load(&*env.vs, FeEntry), word.BoxInt32(1))
    if word.IsSentinel(v) {
        return v
    }
    t.Store(mut *env.vs, FeValue, v)
    // g. Call adder: i. Let propertyKey be ? ToPropertyKey(key). ii. Perform ! CreateDataPropertyOrThrow(obj,
    // propertyKey, value).
    key := ToPropertyKey(env, t.Load(&*env.vs, FeKey)) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    if !CreateDataPropertyOrThrow(env, t.Load(&*env.vs, FeObj), key, t.Load(&*env.vs, FeValue)) {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    return word.True
}

/// Object.groupBy's temporaries: the object, current value, key (KeyWord), group, iterator, next, scratch, return.
const GbObj: u64 = 0
const GbValue: u64 = 1
const GbKey: u64 = 2
const GbGroup: u64 = 3
const GbIter: u64 = 4
const GbNext: u64 = 5
const GbScratch: u64 = 6
const GbRet: u64 = 7
/// The count of Object.groupBy's temporaries.
export const GbCells: u64 = 8

// ECMA-262 20.1.2.13 Object.groupBy (sec-object.groupby)
// ECMA-262 7.3.35 GroupBy (sec-groupby)
// GroupBy with keyCoercion property.
/// A null-prototype object mapping each key `callback` (argument 1 of the frame at `fp`) gives to the Array of the
/// items (argument 0) that gave it, routing through `runtime.GetIterator` + `IteratorClose` on abrupt completions.
export GroupBy(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 7.3.35 1. Perform ? RequireObjectCoercible(items). 2. If IsCallable(callback) is false, throw a TypeError.
    if word.IsSentinel(RequireObjectCoercible(env, runtime.Arg(&*env, fp, 0))) {
        return word.Exc
    }
    if !runtime.IsCallable(env, runtime.Arg(&*env, fp, 1)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Object.groupBy: callback is not a function")
    }
    if env.names.iterator != 0 {
        // 7.3.35 4. Let iteratorRecord be ? GetIterator(items, sync).
        t.Store(mut *env.vs, GbValue, runtime.Arg(&*env, fp, 0))
        gi := runtime.GetIterator(env, t, GbValue, GbIter, GbNext, GbScratch)
        if word.IsSentinel(gi) {
            return gi
        }
        // 20.1.2.13 2. Let obj be OrdinaryObjectCreate(null).
        t.Store(mut *env.vs, GbObj, word.Null)
        obj := ObjectCreateIn(env, t, GbObj)
        if word.IsSentinel(obj) {
            return obj
        }
        var k: u64 = 0
        for {
            if (k & 4095) == 4095 && runtime.TermPending(&*env) {
                return word.Term
            }
            if k >= 0x1F_FFFF_FFFF_FFFF {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Object.groupBy exceeded maximum safe integer")
                return runtime.IfAbruptCloseIterator(env, t, GbIter, GbScratch, GbRet, word.Exc)
            }
            step := runtime.IteratorStepValue(env, t, GbIter, GbNext, GbValue, GbScratch)
            if step == runtime.IterStep.Term {
                return word.Term
            }
            if step == runtime.IterStep.Throw {
                return word.Exc
            }
            if step == runtime.IterStep.Done {
                return t.Load(&*env.vs, GbObj)
            }
            // 6.d. Let key be Completion(Call(callback, undefined, « value, 𝔽(k) »)).
            kv := runtime.Call(env, runtime.Arg(&*env, fp, 1), word.Undefined, &[t.Load(&*env.vs, GbValue), value.FromNumber(Cast[f64](k))])
            if word.IsSentinel(kv) {
                return runtime.IfAbruptCloseIterator(env, t, GbIter, GbScratch, GbRet, kv)
            }
            // 6.e. If keyCoercion is property, set key to Completion(ToPropertyKey(key)).
            key := ToPropertyKey(env, kv) else {
                sent := if runtime.TermPending(&*env) { word.Term } else { word.Exc }
                return runtime.IfAbruptCloseIterator(env, t, GbIter, GbScratch, GbRet, sent)
            }
            t.Store(mut *env.vs, GbKey, KeyWord(key))
            // 6.g. Perform AddValueToKeyedGroup(groups, key, value).
            if !AddToGroup(env, t) {
                sent := if runtime.TermPending(&*env) { word.Term } else { word.Exc }
                return runtime.IfAbruptCloseIterator(env, t, GbIter, GbScratch, GbRet, sent)
            }
            k = k +% 1
        }
    }
    // Fallback for minimal unit-test environments without well-known symbols wired on `env.names`.
    t.Store(mut *env.vs, GbObj, word.Null)
    obj := ObjectCreateIn(env, t, GbObj)
    if word.IsSentinel(obj) {
        return obj
    }
    n := IterableArrayLength(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    for k in 0..n {
        val := runtime.GenericGetKeyed(env, runtime.Arg(&*env, fp, 0), IndexWord(k))
        if word.IsSentinel(val) {
            return val
        }
        t.Store(mut *env.vs, GbValue, val)
        kv := runtime.Call(env, runtime.Arg(&*env, fp, 1), word.Undefined, &[t.Load(&*env.vs, GbValue), IndexWord(k)])
        if word.IsSentinel(kv) {
            return kv
        }
        key := ToPropertyKey(env, kv) else {
            return word.Exc
        }
        t.Store(mut *env.vs, GbKey, KeyWord(key))
        if !AddToGroup(env, t) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, GbObj)
}

// ECMA-262 7.3.34 AddValueToKeyedGroup (sec-add-value-to-keyed-group)
/// Appends the value in GbValue of `t` to GbObj's group for the key in GbKey, making the group's Array on its first
/// value: false with a sentinel pending.
AddToGroup(env: mut runtime.Env, t: &runtime.Temps): bool {
    obj := t.Load(&*env.vs, GbObj)
    group := runtime.GetProperty(env, word.RefIndex(obj), KeyIn(&*env, t, GbKey), obj)
    if word.IsSentinel(group) {
        return false
    }
    if word.IsUndefined(group) {
        // 2. Let group be the Record { [[Key]]: key, [[Elements]]: « value » }. 3. Append group to groups.
        if !runtime.NewListIn(env, t, GbGroup) || !runtime.SetItemIn(env, t, GbGroup, 0, t.Load(&*env.vs, GbValue)) {
            return false
        }
        return CreateDataPropertyOrThrow(env, t.Load(&*env.vs, GbObj), KeyIn(&*env, t, GbKey), t.Load(&*env.vs, GbGroup))
    }
    // 1. For each Record g of groups, if SameValue(g.[[Key]], key) is true: a. Append value to g.[[Elements]].
    t.Store(mut *env.vs, GbGroup, group)
    len := runtime.GenericGetNamed(env, t.Load(&*env.vs, GbGroup), env.names.length)
    return !word.IsSentinel(len) && !word.IsSentinel(runtime.GenericDefineKeyed(env, t.Load(&*env.vs, GbGroup), len, t.Load(&*env.vs, GbValue)))
}
