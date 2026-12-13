// Why: Zip opens iterators during construction. Errors while opening or padding must
// release exactly the previously acquired records, even before the first next().
// What: Iterator.zip and Iterator.zipKeyed, option processing and iterator acquisition.
// How: Share the helper's rooted record list with the reverse close walk. Snapshot
// own keys before invoking getters, then check each descriptor when it is visited.

import builtins.array
import builtins.object
import oct_heap.word
import runtime

// Slots HIter, HNext and HCb hold the record list, optional keys and optional padding.
// HInnerIter and HInnerNext root a new record until both halves are in the list.
const ZipInput: u64 = HCells
const ZipOptions: u64 = ZipInput + 1
const ZipPadding: u64 = ZipOptions + 1
const ZipOuter: u64 = ZipPadding + 1
const ZipOuterNext: u64 = ZipOuter + 1
const ZipAllKeys: u64 = ZipOuterNext + 1
const ZipKey: u64 = ZipAllKeys + 1
const ZipCells: u64 = ZipKey + 1
const ZipPair: u32 = 2
const MaxZipSources: u32 = 0xffff_ffff / ZipPair

// ECMA-262 27.1.3.2.4 Iterator.zip (sec-iterator.zip)
/// Open each source from an iterable and yield corresponding elements in arrays.
export IteratorZip(env: mut runtime.Env, fp: u64): word.Value {
    return StartZip(env, fp, false)
}

// ECMA-262 27.1.3.2.5 Iterator.zipKeyed (sec-iterator.zipkeyed)
/// Open enumerable own sources in key order and yield null-prototype records.
export IteratorZipKeyed(env: mut runtime.Env, fp: u64): word.Value {
    return StartZip(env, fp, true)
}

StartZip(env: mut runtime.Env, fp: u64, keyed: bool): word.Value {
    t := runtime.Reserve(env, fp, 2, ZipCells) else { return word.Exc }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, ZipInput, runtime.Arg(&*env, fp, 0))
    if !word.IsObject(t.Load(&*env.vs, ZipInput)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Expected an object of iterables")
    }
    t.Store(mut *env.vs, ZipOptions, runtime.Arg(&*env, fp, 1))
    t.Store(mut *env.vs, ZipPadding, word.Undefined)
    var kind := HelperZipShortest
    status := ReadZipOptions(env, &t, mut kind)
    if word.IsSentinel(status) {
        return status
    }
    t.Store(mut *env.vs, HNext, word.Undefined)
    t.Store(mut *env.vs, HCb, word.Undefined)
    if !runtime.NewListIn(env, &t, HIter) || (keyed && !runtime.NewListIn(env, &t, HNext)) {
        return word.Exc
    }
    var count: u32 = 0
    opened := if keyed { OpenKeyedSources(env, &t, mut count) } else { OpenZipSources(env, &t, mut count) }
    if word.IsSentinel(opened) {
        return CloseZip(env, &t, count, opened)
    }
    if !word.IsUndefined(t.Load(&*env.vs, ZipPadding)) {
        padded := ReadZipPadding(env, &t, count, keyed)
        if word.IsSentinel(padded) {
            return CloseZip(env, &t, count, padded)
        }
    }
    result := CreateIteratorHelper(env, &t, kind, HIter, HNext, some(HCb), f64(count), HSelf)
    if word.IsSentinel(result) {
        return CloseZip(env, &t, count, result)
    }
    return result
}

ReadZipOptions(env: mut runtime.Env, t: &runtime.Temps, kind: mut u8): word.Value {
    if word.IsUndefined(t.Load(&*env.vs, ZipOptions)) {
        return word.Undefined
    }
    if !word.IsObject(t.Load(&*env.vs, ZipOptions)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Expected an options object")
    }
    t.Store(mut *env.vs, HVal, GetNamedProp(env, t, ZipOptions, "mode"))
    if word.IsSentinel(t.Load(&*env.vs, HVal)) || word.IsUndefined(t.Load(&*env.vs, HVal)) {
        return t.Load(&*env.vs, HVal)
    }
    modes := ["shortest", "strict", "longest"]
    for name in modes {
        str_val := array.AtomString(env, name)
        if word.IsSentinel(str_val) {
            return str_val
        }
        eq := runtime.IsStrictlyEqual(env, t.Load(&*env.vs, HVal), str_val)
        if word.IsSentinel(eq) {
            return eq
        }
        if eq == word.True {
            if name == "strict" {
                *kind = HelperZipStrict
            } else if name == "longest" {
                *kind = HelperZipLongest
                pad := GetNamedProp(env, t, ZipOptions, "padding")
                if word.IsSentinel(pad) {
                    return pad
                }
                if !word.IsUndefined(pad) && !word.IsObject(pad) {
                    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Expected an object for padding")
                }
                t.Store(mut *env.vs, ZipPadding, pad)
            }
            return word.Undefined
        }
    }
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Unknown iterator zip mode")
}

OpenZipRecord(env: mut runtime.Env, t: &runtime.Temps, count: mut u32): word.Value {
    if *count >= MaxZipSources {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Too many zip sources")
    }
    status := GetIteratorFlattenable(env, t, HVal, false, HInnerIter, HInnerNext, HScratch)
    if word.IsSentinel(status) {
        return status
    }
    off := *count *% ZipPair
    if !runtime.SetItemIn(env, t, HIter, off, t.Load(&*env.vs, HInnerIter)) ||
        !runtime.SetItemIn(env, t, HIter, off +% 1, t.Load(&*env.vs, HInnerNext)) {
        return runtime.IfAbruptCloseIterator(env, t, HInnerIter, HErr, HScratch, word.Exc)
    }
    *count = *count +% 1
    return word.Undefined
}

OpenZipSources(env: mut runtime.Env, t: &runtime.Temps, count: mut u32): word.Value {
    outer := runtime.GetIterator(env, t, ZipInput, ZipOuter, ZipOuterNext, HScratch)
    if word.IsSentinel(outer) {
        return outer
    }
    for {
        if Poll(env, u64(*count)) == word.Term {
            return word.Term
        }
        step := runtime.IteratorStepValue(env, t, ZipOuter, ZipOuterNext, HVal, HScratch)
        if step != runtime.IterStep.Value {
            return StepStatus(step)
        }
        status := OpenZipRecord(env, t, mut *count)
        if word.IsSentinel(status) {
            // The input iterator precedes the opened records in the spec's needClosing
            // list, so its return runs last. Avoid closing the records again in StartZip.
            closed := CloseZip(env, t, *count, status)
            *count = 0
            return runtime.IfAbruptCloseIterator(env, t, ZipOuter, HErr, HScratch, closed)
        }
    }
}

OpenKeyedSources(env: mut runtime.Env, t: &runtime.Temps, count: mut u32): word.Value {
    var sc := env.scratch.Sub() else { return runtime.InternalIn(env) }
    defer sc.Free()
    input := word.RefIndex(t.Load(&*env.vs, ZipInput))
    keys := object.ReadOwnKeys(env, &sc, input) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    if !object.RootNames(env, &keys, t, ZipAllKeys) {
        return word.Exc
    }
    return OpenRootedSources(env, t, mut *count, &keys)
}

// Use only the rooted names after this point. Numeric indexes remain in scratch.
OpenRootedSources(env: mut runtime.Env, t: &runtime.Temps, count: mut u32, keys: &object.OwnKeys): word.Value {
    for j in 0..keys.Len() {
        if Poll(env, Cast[u64](j)) == word.Term {
            return word.Term
        }
        key := keys.RootedKey(env, t, ZipAllKeys, j)
        enumerable := object.IsEnumerableOwn(env, word.RefIndex(t.Load(&*env.vs, ZipInput)), key) else {
            return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
        }
        if !enumerable {
            continue
        }
        t.Store(mut *env.vs, ZipKey, keys.RootedValue(env, t, ZipAllKeys, j))
        if word.IsSentinel(t.Load(&*env.vs, ZipKey)) {
            return t.Load(&*env.vs, ZipKey)
        }
        t.Store(mut *env.vs, HVal, runtime.GenericGetKeyed(env, t.Load(&*env.vs, ZipInput), t.Load(&*env.vs, ZipKey)))
        if word.IsSentinel(t.Load(&*env.vs, HVal)) {
            return t.Load(&*env.vs, HVal)
        }
        if word.IsUndefined(t.Load(&*env.vs, HVal)) {
            continue
        }
        if !runtime.SetItemIn(env, t, HNext, *count, t.Load(&*env.vs, ZipKey)) {
            return word.Exc
        }
        status := OpenZipRecord(env, t, mut *count)
        if word.IsSentinel(status) {
            return status
        }
    }
    return word.Undefined
}

ReadZipPadding(env: mut runtime.Env, t: &runtime.Temps, count: u32, keyed: bool): word.Value {
    if !runtime.NewListIn(env, t, HCb) {
        return word.Exc
    }
    if !keyed {
        outer := runtime.GetIterator(env, t, ZipPadding, ZipOuter, ZipOuterNext, HScratch)
        if word.IsSentinel(outer) {
            return outer
        }
    }
    for i in 0..count {
        if Poll(env, u64(i)) == word.Term {
            return word.Term
        }
        if keyed {
            t.Store(mut *env.vs, ZipKey, runtime.ItemIn(env, t, HNext, i))
            t.Store(mut *env.vs, HVal, runtime.GenericGetKeyed(env, t.Load(&*env.vs, ZipPadding), t.Load(&*env.vs, ZipKey)))
            if word.IsSentinel(t.Load(&*env.vs, HVal)) {
                return t.Load(&*env.vs, HVal)
            }
        } else {
            step := runtime.IteratorStepValue(env, t, ZipOuter, ZipOuterNext, HVal, HScratch)
            if step != runtime.IterStep.Value {
                // Unfilled private list slots read as undefined, with no prototype lookup.
                return StepStatus(step)
            }
        }
        if !runtime.SetItemIn(env, t, HCb, i, t.Load(&*env.vs, HVal)) {
            return word.Exc
        }
    }
    if keyed {
        return word.Undefined
    }
    return runtime.IteratorClose(env, t, ZipOuter, HErr, HScratch, false, word.Undefined)
}

StepStatus(step: runtime.IterStep): word.Value {
    return match step {
        runtime.IterStep.Done { word.Undefined }
        runtime.IterStep.Term { word.Term }
        _ { word.Exc }
    }
}
