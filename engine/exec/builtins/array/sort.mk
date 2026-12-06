// Why: Implements `Array.prototype.sort` and `Array.prototype.toSorted` using a stable O(n log n) merge sort.
// What: `ArraySort`, `ArrayToSorted`.
// How: Collects defined indexed values into private GC-rooted scratch arrays, pre-converts keys to strings when no comparator and no objects are present, runs a bottom-up merge sort with periodic interrupt polls, and writes sorted elements back while deleting trailing holes.

import oct_heap.word
import oct_object.elements
import oct_object.value
import runtime

/// The largest number of items a sort holds in its scratch arrays (maximum elements-store capacity).
const MaxScratch: u32 = 0x1000_0000

/// The temporaries of the scratch arrays: the values and keys of the two stores the merge moves between.
const SortVals: u64 = TmpCells
const SortKeys: u64 = TmpCells + 1
const SortVals2: u64 = TmpCells + 2
const SortKeys2: u64 = TmpCells + 3

/// The temporaries of sort and toSorted: roots.mk's four (O, A, xString in TmpV), then the scratch arrays.
const SortCells: u64 = TmpCells + 4

/// The items being sorted: the temporaries of their values and, when made once, their Strings (`keyed`); `n` items in
/// `[0, n)`.
struct Items {
    vals: u64
    keys: u64
    keyed: bool
    n: u32
    /// The `undefined` items, left out of the stores: they sort last (CompareArrayElements steps 1 to 3).
    undefs: u64
}

/// No items yet: Collect fills them.
NoItems(): Items {
    return Items(vals: SortVals, keys: SortKeys, keyed: false, n: 0, undefs: 0)
}

/// A new scratch array of `cap` slots, every one a hole, in temporary `at` of `t`: an Array whose holey Any store has
/// length `cap` (holes are valid inside a holey kind's window). False with a sentinel pending.
Scratch(env: mut runtime.Env, t: &runtime.Temps, at: u64, cap: u32): bool {
    a := NewArray(env, 0)
    if word.IsSentinel(a) {
        return false
    }
    t.Store(mut *env.vs, at, a)
    var h := runtime.HeapOf(mut *env.s)
    var sv := elements.NewLatticeStore(mut h, elements.KindHoleyAny, cap, 0, 0) else {
        _ = runtime.InternalIn(env)
        return false
    }
    // Nothing allocates from here to the install: the array is read again from its temporary after the store's
    // allocation.
    arr := word.RefIndex(t.Load(&*env.vs, at))
    if !elements.SetStoreLength(&h, mut sv, cap) || !elements.InstallStore(mut h, arr, &sv) || !elements.SetArrayLengthField(mut h, arr, cap) {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

/// The store of the scratch array in temporary `at` of `t`, read now: valid until the next call that may collect.
View(env: mut runtime.Env, t: &runtime.Temps, at: u64): elements.StoreView {
    var h := runtime.HeapOf(mut *env.s)
    return elements.ReadStore(&h, word.RefIndex(t.Load(&*env.vs, at)))
}

/// Slot `i` of store `sv` (a hole reads undefined, which only a corrupt store gives).
ReadView(env: mut runtime.Env, sv: &elements.StoreView, i: u32): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    return elements.ReadSlot(&h, sv, i) else { word.Undefined }
}

/// Slot `i` of the scratch array in temporary `at` of `t`.
ReadAt(env: mut runtime.Env, t: &runtime.Temps, at: u64, i: u32): word.Value {
    sv := View(env, t, at)
    return ReadView(env, &sv, i)
}

/// Writes `v` into slot `i` of store `sv`; false when the store refuses it (a corrupt store).
WriteView(env: mut runtime.Env, sv: &elements.StoreView, i: u32, v: word.Value): bool {
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    var h := runtime.HeapOf(mut *env.s)
    return elements.WriteSlot(mut h, sv, i, v_r.Get(), false)
}

/// Writes `v` into slot `i` of the scratch array in temporary `at` of `t`; false when the store refuses it.
WriteAt(env: mut runtime.Env, t: &runtime.Temps, at: u64, i: u32, v: word.Value): bool {
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    sv := View(env, t, at)
    return WriteView(env, &sv, i, v_r.Get())
}

// ECMA-262 23.1.3.30.1 SortIndexedProperties (sec-sortindexedproperties), steps 1 to 3
/// Collects the `len` elements of O (TmpO of `t`) into `items`: absent ones skipped when `skip_holes` (read as
/// `undefined` otherwise), `undefined` ones counted apart.
Collect(env: mut runtime.Env, t: &runtime.Temps, len: u64, skip_holes: bool, items: mut Items): word.Value {
    if len > u64(MaxScratch) {
        // OCT: a sort of more than 2^28 items is refused as out of memory.
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Array too large to sort")
    }
    if !Scratch(env, t, items.vals, Trunc[u32](len)) {
        return word.Exc
    }
    // 1. Let items be a new empty List. 2. Let k be 0. 3. Repeat, while k < len:
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        // a. Let Pk be ! ToString(𝔽(k)). b-c. If holes is skip-holes, let kRead be ? HasProperty(obj, Pk); else true.
        // d. If kRead is true: i. Let kValue be ? Get(obj, Pk). ii. Append kValue to items.
        var v := word.Undefined
        if skip_holes {
            got := GetIfPresent(env, t, TmpO, k) else {
                continue
            }
            v = got
        } else {
            v = GetIndex(env, t.Load(&*env.vs, TmpO), k)
        }
        if word.IsSentinel(v) {
            return v
        }
        if word.IsUndefined(v) {
            items.undefs += 1
        } else {
            if !WriteAt(env, t, items.vals, items.n, v) {
                return runtime.InternalIn(env)
            }
            items.n += 1
        }
    }
    return word.True
}

/// For the default comparison over items with no object among them: each item's String, made once into a key array
/// (ToString of a primitive runs no script, so making it once is unobservable).
MakeKeys(env: mut runtime.Env, t: &runtime.Temps, items: mut Items): word.Value {
    // No comparison runs below two items, so no ToString may either (a Symbol alone sorts without a throw).
    if items.n < 2 {
        return word.True
    }
    // An Object's ToString runs script, and a Symbol's throws: each comparison makes those itself. Nothing allocates
    // in this scan, so one view serves it.
    sv := View(env, t, items.vals)
    for i in 0..items.n {
        p := Poll(env, u64(i))
        if word.IsSentinel(p) {
            return p
        }
        v := ReadView(env, &sv, i)
        if word.IsObject(v) || word.IsSymbol(v) {
            return word.True
        }
    }
    if !Scratch(env, t, items.keys, items.n) {
        return word.Exc
    }
    for i in 0..items.n {
        p := Poll(env, u64(i))
        if word.IsSentinel(p) {
            return p
        }
        s := runtime.ToString(env, ReadAt(env, t, items.vals, i))
        if word.IsSentinel(s) {
            return s
        }
        if !WriteAt(env, t, items.keys, i, s) {
            return runtime.InternalIn(env)
        }
    }
    items.keyed = true
    return word.True
}

/// The merge sort's state: the items it moves from and into, and the comparisons made for interrupt polling.
struct Merge {
    src: Items
    dst: Items
    compares: u64
}

/// The stores of a merge step, read from their rooted arrays: valid until the next call that may collect. The key
/// views repeat the value views when the items are not keyed.
struct Views {
    sv: elements.StoreView
    sk: elements.StoreView
    dv: elements.StoreView
    dk: elements.StoreView
}

/// The stores of `m`, read now.
LoadViews(env: mut runtime.Env, t: &runtime.Temps, m: &Merge): Views {
    sv := View(env, t, m.src.vals)
    dv := View(env, t, m.dst.vals)
    if !m.src.keyed {
        return Views(sv: sv, sk: sv, dv: dv, dk: dv)
    }
    sk := View(env, t, m.src.keys)
    dk := View(env, t, m.dst.keys)
    return Views(sv: sv, sk: sk, dv: dv, dk: dk)
}

/// Items `x` and `y` of a comparison, read at once.
struct Pair {
    x: word.Value
    y: word.Value
}

/// Slots `i` and `j` of store `sv`.
ReadPair(env: mut runtime.Env, sv: &elements.StoreView, i: u32, j: u32): Pair {
    var h := runtime.HeapOf(mut *env.s)
    x := elements.ReadSlot(&h, sv, i) else { word.Undefined }
    y := elements.ReadSlot(&h, sv, j) else { word.Undefined }
    return Pair(x: x, y: y)
}

// ECMA-262 23.1.3.30.2 CompareArrayElements (sec-comparearrayelements), for x and y neither undefined
/// True when item `j` sorts strictly before item `i` of `m.src` (CompareArrayElements(x, y) > 0), so a stable merge
/// takes it first; False otherwise; or a sentinel. `vw` holds the stores, read since the last call that may collect.
After(env: mut runtime.Env, fp: u64, t: &runtime.Temps, m: &Merge, vw: &Views, i: u32, j: u32): word.Value {
    // 1-3. Neither is undefined (Collect set them apart).
    // 4. If comparator is not undefined: a. Let v be ? ToNumber(? Call(comparator, undefined, « x, y »)). b. If v is
    // NaN, return +0. c. Return v.
    if !word.IsUndefined(runtime.Arg(&*env, fp, 0)) {
        p := ReadPair(env, &vw.sv, i, j)
        args := [p.x, p.y]
        r := runtime.Call(env, runtime.Arg(&*env, fp, 0), word.Undefined, args[..])
        if word.IsSentinel(r) {
            return r
        }
        if word.IsInt32(r) {
            return word.BoxBool(word.UnboxInt32(r) > 0)
        }
        n := runtime.ToNumber(env, r)
        if word.IsSentinel(n) {
            return n
        }
        return word.BoxBool(value.NumberValue(n) > 0.0)
    }
    // 5. Let xString be ? ToString(x). 6. Let yString be ? ToString(y). 7-8. If xString < yString, return -1; if
    // yString < xString, return 1. 9. Return +0: so y sorts first exactly when yString < xString.
    if m.src.keyed {
        k := ReadPair(env, &vw.sk, i, j)
        r := runtime.IsLessThan(env, k.y, k.x, true)
        return if word.IsSentinel(r) { r } else { word.BoxBool(r == word.True) }
    }
    xs := runtime.ToString(env, ReadView(env, &vw.sv, i))
    if word.IsSentinel(xs) {
        return xs
    }
    t.Store(mut *env.vs, TmpV, xs)
    ys := runtime.ToString(env, ReadAt(env, t, m.src.vals, j))
    if word.IsSentinel(ys) {
        return ys
    }
    r := runtime.IsLessThan(env, ys, t.Load(&*env.vs, TmpV), true)
    return if word.IsSentinel(r) { r } else { word.BoxBool(r == word.True) }
}

/// Sorts `items` stably with the frame's comparator (undefined for the default order), leaving them sorted in `items`
/// (in one of the two scratch pairs). Bottom-up: runs of width 1, 2, 4, ... merged from one pair into the other,
/// O(n log n) comparisons and moves.
SortItems(env: mut runtime.Env, fp: u64, t: &runtime.Temps, items: mut Items): word.Value {
    if items.n < 2 {
        return word.True
    }
    var other := *items
    other.vals = SortVals2
    other.keys = SortKeys2
    if !Scratch(env, t, other.vals, items.n) || (items.keyed && !Scratch(env, t, other.keys, items.n)) {
        return word.Exc
    }
    n := items.n
    var m := Merge(src: *items, dst: other, compares: 0)
    var width: u32 = 1
    for width < n {
        var lo: u32 = 0
        for lo < n {
            mid := Min32(lo +% width, n)
            hi := Min32(mid +% width, n)
            r := MergeRuns(env, fp, t, mut m, lo, mid, hi)
            if word.IsSentinel(r) {
                return r
            }
            lo = hi
        }
        swap := m.src
        m.src = m.dst
        m.dst = swap
        width = if width > n / 2 { n } else { width *% 2 }
    }
    *items = m.src
    return word.True
}

/// The smaller of `a` and `b`.
Min32(a: u32, b: u32): u32 {
    return if a < b { a } else { b }
}

/// Merges `m.src`'s sorted runs `[lo, mid)` and `[mid, hi)` into `m.dst`'s `[lo, hi)`, the left run first on ties
/// (stable). The stores are read again after each comparison, which may collect or run script.
MergeRuns(env: mut runtime.Env, fp: u64, t: &runtime.Temps, m: mut Merge, lo: u32, mid: u32, hi: u32): word.Value {
    var i := lo
    var j := mid
    var out := lo
    var vw := LoadViews(env, t, &*m)
    for out < hi {
        var take_right := i >= mid
        if !take_right && j < hi {
            m.compares += 1
            p := Poll(env, m.compares)
            if word.IsSentinel(p) {
                return p
            }
            r := After(env, fp, t, &*m, &vw, i, j)
            if word.IsSentinel(r) {
                return r
            }
            take_right = r == word.True
            vw = LoadViews(env, t, &*m)
        }
        from := if take_right { j } else { i }
        if !MoveItem(env, &vw, m.src.keyed, from, out) {
            return runtime.InternalIn(env)
        }
        if take_right {
            j += 1
        } else {
            i += 1
        }
        out += 1
    }
    return word.True
}

/// Copies item `from` of the source stores of `vw` (its value and, when `keyed`, its key) to slot `to` of the
/// destination stores; false when a store refuses it (a corrupt store). Nothing here allocates.
MoveItem(env: mut runtime.Env, vw: &Views, keyed: bool, from: u32, to: u32): bool {
    if !WriteView(env, &vw.dv, to, ReadView(env, &vw.sv, from)) {
        return false
    }
    return !keyed || WriteView(env, &vw.dk, to, ReadView(env, &vw.sk, from))
}

/// SortIndexedProperties (23.1.3.30.1) with SortCompare into `items`: collect, key when it is unobservable, sort.
SortedItems(env: mut runtime.Env, fp: u64, t: &runtime.Temps, len: u64, skip_holes: bool, items: mut Items): word.Value {
    c := Collect(env, t, len, skip_holes, items)
    if word.IsSentinel(c) {
        return c
    }
    // 4. Sort items using an implementation-defined sequence of calls to SortCompare.
    if word.IsUndefined(runtime.Arg(&*env, fp, 0)) {
        k := MakeKeys(env, t, items)
        if word.IsSentinel(k) {
            return k
        }
    }
    return SortItems(env, fp, t, items)
}

/// The comparator argument checked (23.1.3.30 step 1, 23.1.3.34 step 1): undefined or callable, else a TypeError
/// (a sentinel).
Comparator(env: mut runtime.Env, fp: u64): word.Value {
    cmp := runtime.Arg(&*env, fp, 0)
    if !word.IsUndefined(cmp) && !IsCallable(env, cmp) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "The comparison function must be either a function or undefined")
    }
    return word.True
}

/// Writes the sorted items, then their `undefined`s, to the object in temporary `at` of `t` from index 0: Set(O, j,
/// v, true) when `set`, CreateDataPropertyOrThrow otherwise (toSorted's fresh array).
WriteSorted(env: mut runtime.Env, t: &runtime.Temps, items: &Items, at: u64, set: bool): word.Value {
    total := u64(items.n) +% items.undefs
    for j in 0..total {
        p := Poll(env, j)
        if word.IsSentinel(p) {
            return p
        }
        v := if j < u64(items.n) { ReadAt(env, t, items.vals, Trunc[u32](j)) } else { word.Undefined }
        r := if set { SetIndex(env, t.Load(&*env.vs, at), j, v) } else { CreateIndex(env, t.Load(&*env.vs, at), j, v) }
        if word.IsSentinel(r) {
            return r
        }
    }
    return word.True
}

// ECMA-262 23.1.3.30 Array.prototype.sort (sec-array.prototype.sort)
/// `Array.prototype.sort(comparator)`.
export ArraySort(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, SortCells, SortIn)
}

/// Array.prototype.sort's steps over its temporaries `t`.
SortIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If comparator is not undefined and IsCallable(comparator) is false, throw a TypeError exception.
    cmp := Comparator(env, fp)
    if word.IsSentinel(cmp) {
        return cmp
    }
    // 2. Let obj be ? ToObject(this value). 3. Let len be ? LengthOfArrayLike(obj).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 4. Let SortCompare be a new Abstract Closure (After). 5. Let sortedList be ? SortIndexedProperties(obj, len,
    // SortCompare, skip-holes).
    var items := NoItems()
    sorted := SortedItems(env, fp, t, len, true, mut items)
    if word.IsSentinel(sorted) {
        return sorted
    }
    // 6. Let itemCount be the number of elements in sortedList. 7-8. Set each obj[j] to sortedList[j], j < itemCount.
    r := WriteSorted(env, t, &items, TmpO, true)
    if word.IsSentinel(r) {
        return r
    }
    // 9. NOTE: the holes go last. 10. Repeat, while j < len: a. Perform ? DeletePropertyOrThrow(obj, ! ToString(j)).
    var j := u64(items.n) +% items.undefs
    for j < len {
        p := Poll(env, j)
        if word.IsSentinel(p) {
            return p
        }
        d := DeleteIndex(env, t.Load(&*env.vs, TmpO), j)
        if word.IsSentinel(d) {
            return d
        }
        j += 1
    }
    // 11. Return obj.
    return t.Load(&*env.vs, TmpO)
}

// ECMA-262 23.1.3.34 Array.prototype.toSorted (sec-array.prototype.tosorted)
/// `Array.prototype.toSorted(comparator)`.
export ArrayToSorted(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, SortCells, ToSortedIn)
}

/// Array.prototype.toSorted's steps over its temporaries `t`.
ToSortedIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If comparator is not undefined and IsCallable(comparator) is false, throw a TypeError exception.
    cmp := Comparator(env, fp)
    if word.IsSentinel(cmp) {
        return cmp
    }
    // 2. Let O be ? ToObject(this value). 3. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 4. Let A be ? ArrayCreate(len).
    a := NewArray(env, len)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, TmpA, a)
    // 5. Let SortCompare be (After). 6. Let sortedList be ? SortIndexedProperties(O, len, SortCompare,
    // read-through-holes).
    var items := NoItems()
    sorted := SortedItems(env, fp, t, len, false, mut items)
    if word.IsSentinel(sorted) {
        return sorted
    }
    // 7-8. Set each A[j] to sortedList[j] (CreateDataPropertyOrThrow). 9. Return A.
    r := WriteSorted(env, t, &items, TmpA, false)
    return if word.IsSentinel(r) { r } else { t.Load(&*env.vs, TmpA) }
}
