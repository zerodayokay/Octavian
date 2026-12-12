// Why: Object rest compares property keys, including computed numbers, and
// Proxy traps must run in the order returned by [[OwnPropertyKeys]].
// What: CopyDataPropsAt, with traced key snapshots and exclusion lists.
// How: Use PR1's index or interned name for equality. Keep indexes numeric,
// root names before any getter runs and retain the Proxy's ordered list.

import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.shape
import oct_object.value

// ToPropertyKey permits a Number to stand for its string. Normalize both
// sides once, including -0 and named numbers such as NaN or 4294967295.
CanonicalCopyKey(env: mut Env, v: word.Value): word.Value {
    key := KeyOf(env, v) else err {
        return Fault(env, err)
    }
    return match key {
        .Index(i: idx) { value.FromNumber(f64(idx)) }
        .Named(k) { k.word }
    }
}

const CopyTarget: u64 = 0
const CopySource: u64 = 1
const CopyKey: u64 = 2
const CopyValue: u64 = 3
const CopyTrapKeys: u64 = 4

// ECMA-262 7.3.23 CopyDataProperties (sec-copydataproperties)
/// Copy enumerable own properties from source to target, excluding the
/// pattern's already evaluated keys. Return the target or a sentinel.
CopyDataPropsAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    target := In(&*env, fp, x, 0)
    if !word.IsObject(target) {
        return InternalIn(env)
    }
    source := In(&*env, fp, x, 1)
    // 1. A nullish source contributes no properties.
    if word.IsUndefinedOrNull(source) {
        return target
    }
    t := ReserveTopWith(env, &[target, source, word.Undefined, word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    run := x.ins.operands[2]
    var excluded := ReserveRootedWords(env, &sc, u64(run.count)) else {
        return word.Exc
    }
    defer excluded.ReleaseRoots(env)
    for i in 0..run.count {
        kw := CanonicalCopyKey(env, env.vs.ReadReg(fp, Trunc[u32](run.val) +% i))
        if word.IsSentinel(kw) {
            return kw
        }
        if !excluded.AppendRoot(env, kw) {
            return Fault(env, OutOfMemory)
        }
    }
    return CopySelectedData(env, &sc, &t, &excluded, CopyPurpose.ObjectRest)
}

enum CopyPurpose {
    ObjectRest
    ImportAttributes
}

// Packed elements are all enumerable data properties. For an ordinary
// extensible target with no indices, creating these properties in order
// cannot call script. Keep the snapshot of names for later getters.
CopyPackedIndices(env: mut Env, t: &Temps, excluded: &RootedWords, count: int): word.Value {
    src := word.RefIndex(t.Load(&*env.vs, CopySource))
    dst := word.RefIndex(t.Load(&*env.vs, CopyTarget))
    kind := LookShape(&*env, src).instance_type
    if kind != shape.InstanceOrdinary && kind != shape.InstanceArray { return word.False }
    target := LookShape(&*env, dst)
    if target.instance_type != shape.InstanceOrdinary ||
        (target.flags & (shape.ShapeFlagExtensible | shape.ShapeFlagIsPrototype)) != shape.ShapeFlagExtensible {
        return word.False
    }
    for i in 0..excluded.count {
        if word.IsNumber(excluded.RootAt(&*env, i)) { return word.False }
    }
    var h := HeapOf(mut *env.s)
    sv := elements.ReadStore(&h, word.RefIndex(t.Load(&*env.vs, CopySource)))
    if !elements.IsLatticeKind(sv.kind) || elements.IsHoley(sv.kind) || int(sv.len) != count ||
        elements.ReadStore(&h, word.RefIndex(t.Load(&*env.vs, CopyTarget))).idx != 0 {
        return word.False
    }
    fresh := elements.NewLatticeStore(mut h, sv.kind, sv.len, sv.len, 0) else err {
        return Fault(env, err)
    }
    elements.InstallCopy(mut h, word.RefIndex(t.Load(&*env.vs, CopySource)),
        word.RefIndex(t.Load(&*env.vs, CopyTarget)), &fresh, fresh.len) else err {
        return Fault(env, err)
    }
    return word.True
}

// Both CopyDataProperties and import() snapshot keys, then interleave
// descriptor checks and reads in trap order. Only imports omit symbols.
CopySelectedData(env: mut Env, sc: &Arena, t: &Temps, excluded: &RootedWords, purpose: CopyPurpose): word.Value {
    // 2-3. Snapshot [[OwnPropertyKeys]] once, before any descriptors or values.
    from := ToObject(env, t.Load(&*env.vs, CopySource))
    if word.IsSentinel(from) {
        return from
    }
    t.Store(mut *env.vs, CopySource, from)
    if LookShape(&*env, word.RefIndex(from)).instance_type == cell.InstanceProxy {
        return CopyProxyKeys(env, t, excluded, purpose)
    }
    var indexes := List[u32].New(sc)
    var names := List[word.Value].New(sc)
    status := OwnPropertyKeysStatus(env, word.RefIndex(t.Load(&*env.vs, CopySource)), mut indexes, mut names)
    if word.IsSentinel(status) {
        return status
    }
    var keys := ReserveRootedWords(env, sc, Cast[u64](names.Len())) else {
        return word.Exc
    }
    defer keys.ReleaseRoots(env)
    for i in 0..names.Len() {
        if !keys.AppendRoot(env, names.Items()[i]) {
            return Fault(env, OutOfMemory)
        }
    }
    var packed := word.False
    if purpose == CopyPurpose.ObjectRest && indexes.Len() > 0 {
        packed = CopyPackedIndices(env, t, excluded, indexes.Len())
        if word.IsSentinel(packed) { return packed }
    }
    if packed != word.True {
        for idx in indexes.Items() {
            t.Store(mut *env.vs, CopyKey, value.FromNumber(f64(idx)))
            st := CopyEnumerable(env, t, excluded, purpose)
            if word.IsSentinel(st) {
                return st
            }
        }
    }
    for i in 0..keys.count {
        key := CanonicalCopyKey(env, keys.RootAt(&*env, i))
        if word.IsSentinel(key) {
            return key
        }
        t.Store(mut *env.vs, CopyKey, key)
        st := CopyEnumerable(env, t, excluded, purpose)
        if word.IsSentinel(st) {
            return st
        }
    }
    return t.Load(&*env.vs, CopyTarget)
}

// The Proxy hook returns a fresh List as an Array. Splitting indexes from
// names here would reorder observable getOwnPropertyDescriptor and get traps.
CopyProxyKeys(env: mut Env, t: &Temps, excluded: &RootedWords, purpose: CopyPurpose): word.Value {
    arr := ProxyOwnPropertyKeysHook(env, t.Load(&*env.vs, CopySource))
    if word.IsSentinel(arr) {
        return arr
    }
    t.Store(mut *env.vs, CopyTrapKeys, arr)
    var h := HeapOf(mut *env.s)
    n := elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, CopyTrapKeys)))
    for i in 0..n {
        key := CanonicalCopyKey(env, ItemIn(env, t, CopyTrapKeys, i))
        if word.IsSentinel(key) {
            return key
        }
        t.Store(mut *env.vs, CopyKey, key)
        st := CopyEnumerable(env, t, excluded, purpose)
        if word.IsSentinel(st) {
            return st
        }
    }
    return t.Load(&*env.vs, CopyTarget)
}

// 4. Exclusions precede [[GetOwnProperty]]. Re-read keys after each
// observable operation because a trap or getter can trigger moving GC.
CopyEnumerable(env: mut Env, t: &Temps, excluded: &RootedWords, purpose: CopyPurpose): word.Value {
    if purpose == CopyPurpose.ImportAttributes && word.IsSymbol(t.Load(&*env.vs, CopyKey)) {
        return word.Undefined
    }
    for i in 0..excluded.count {
        if excluded.RootAt(&*env, i) == t.Load(&*env.vs, CopyKey) {
            return word.Undefined
        }
    }
    k := KeyOf(env, t.Load(&*env.vs, CopyKey)) else err {
        return Fault(env, err)
    }
    own := GetOwnPropertyStatus(env, word.RefIndex(t.Load(&*env.vs, CopySource)), k)
    if own.outcome == ProxyOwnOutcome.Exc {
        return word.Exc
    }
    if own.outcome == ProxyOwnOutcome.Term {
        return word.Term
    }
    if own.outcome != ProxyOwnOutcome.Found || (own.desc.attrs & shape.AttrEnumerable) == 0 {
        return word.Undefined
    }
    live := KeyOf(env, t.Load(&*env.vs, CopyKey)) else err {
        return Fault(env, err)
    }
    v := GetProperty(env, word.RefIndex(t.Load(&*env.vs, CopySource)), live, t.Load(&*env.vs, CopySource))
    if word.IsSentinel(v) {
        return v
    }
    t.Store(mut *env.vs, CopyValue, v)
    if purpose == CopyPurpose.ImportAttributes {
        return AppendImportAttribute(env, t)
    }
    return GenericDefineKeyed(env, t.Load(&*env.vs, CopyTarget), t.Load(&*env.vs, CopyKey), t.Load(&*env.vs, CopyValue))
}
