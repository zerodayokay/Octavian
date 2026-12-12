// Why: import options can run script and throw before a host sees a request.
// What: read dynamic attributes and forward static and dynamic maps to the resolver.
// How: snapshot enumerable string keys into a null-prototype data object.
// Delay type errors until all getters have run, as required by EvaluateImportCall.

import oct_front.lumen
import oct_heap.word
import oct_object.realm

// ECMA-262 13.3.10.2 EvaluateImportCall (sec-evaluate-import-call)
ImportAttributes(env: mut Env, sc: &Arena, options: word.Value): word.Value {
    if !word.IsObject(options) {
        return ThrowIn(env, ErrorKind.TypeError, "Import options must be an object")
    }
    t := ReserveTopWith(env, &[word.Undefined, options, word.Undefined, word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    with_atom := env.s.InternBytes(env.atoms, b"with") else {
        return Fault(env, OutOfMemory)
    }
    attrs := GenericGetNamed(env, t.Load(&*env.vs, CopySource), with_atom)
    if word.IsSentinel(attrs) || word.IsUndefined(attrs) {
        return attrs
    }
    if !word.IsObject(attrs) {
        return ThrowIn(env, ErrorKind.TypeError, "Import attributes must be an object")
    }
    t.Store(mut *env.vs, CopySource, attrs)
    var empty := ReserveRootedWords(env, sc, 0) else { return word.Exc }
    defer empty.ReleaseRoots(env)
    copied := CopySelectedData(env, sc, &t, &empty, CopyPurpose.ImportAttributes)
    if copied == word.False {
        return ThrowIn(env, ErrorKind.TypeError, "Import attribute values must be strings")
    }
    return copied
}

// The target is undefined until the first enumerable key. False remembers
// a non-string value without suppressing an exception from a later getter.
AppendImportAttribute(env: mut Env, t: &Temps): word.Value {
    if !word.IsString(t.Load(&*env.vs, CopyValue)) || t.Load(&*env.vs, CopyTarget) == word.False {
        t.Store(mut *env.vs, CopyTarget, word.False)
        return word.Undefined
    }
    if word.IsUndefined(t.Load(&*env.vs, CopyTarget)) {
        target := NewOrdinaryObjectWithNull(env, word.Null, realm.IntrinsicId.ObjectProto) else err {
            return Fault(env, err)
        }
        t.Store(mut *env.vs, CopyTarget, target)
    }
    return GenericDefineKeyed(env, t.Load(&*env.vs, CopyTarget), t.Load(&*env.vs, CopyKey), t.Load(&*env.vs, CopyValue))
}

// Static requests have already passed the parser's key and value checks.
StaticImportAttributes(env: mut Env, attrs: []lumen.ModuleAttr): word.Value {
    if attrs.Len() == 0 {
        return word.Undefined
    }
    t := ReserveTopWith(env, &[word.Undefined, word.Undefined, word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    for i in 0..attrs.Len() {
        attr := &attrs[i]
        if attr.key_atom == lumen.ImageNoAtom {
            return ThrowIn(env, ErrorKind.SyntaxError, "Invalid import attribute name")
        }
        val := env.s.InternBytes(env.atoms, attr.value) else {
            return Fault(env, OutOfMemory)
        }
        t.Store(mut *env.vs, CopyKey, word.EncodeStringUnchecked(attr.key_atom))
        t.Store(mut *env.vs, CopyValue, word.EncodeStringUnchecked(val))
        st := AppendImportAttribute(env, &t)
        if word.IsSentinel(st) {
            return st
        }
    }
    return t.Load(&*env.vs, CopyTarget)
}

RejectDynamicImport(env: mut Env, t: &Temps, abrupt: word.Value): word.Value {
    if abrupt == word.Term {
        return abrupt
    }
    reason := TakePending(env)
    rejected := CapReject(env, t, 0, reason)
    if word.IsSentinel(rejected) {
        return rejected
    }
    return t.Load(&*env.vs, 0)
}
