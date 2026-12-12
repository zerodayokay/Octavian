// Why: static and dynamic ES module loading must intercept built-in synthetic modules
// before delegating resolution and loading to HostModuleHooks.
// What: HasModuleLoader, ResolveModuleNamespace, ResolveModuleNamespaceFrom,
// and PerformDynamicImportAt.
// How: resolves `"octavian:agents"` directly when enabled and otherwise forwards referrer,
// specifier, and phase information through HostModuleHooks and module_eval.mk.

import oct_heap.word
import oct_object.closure

/// Reads UTF-8 bytes of JS string `s` into `a` (or returns none on OOM/non-string).
export ReadJsStringUtf8(env: mut Env, a: &Arena, s: word.Value): ?str from a {
    if !word.IsString(s) {
        return none
    }
    flat := env.s.Flatten(word.RefIndex(s)) else { return none }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else { return none }
    var buf := a.Slice[u8](Cast[int](span.len)) else { return none }
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[..])
    s_utf8 := str.From(buf[..]) else { return none }
    return some(s_utf8)
}

/// Whether a canonical resolver or the synthetic agents module is installed.
export HasModuleLoader(env: &Env): bool {
    if env.jobs.AgentsModule() {
        return true
    }
    hooks := env.module_hooks else { return false }
    return hooks.resolve_module.IsSome()
}

/// Resolves module specifier `specifier` to its Module Namespace object (or sentinel on throw),
/// checking synthetic `"octavian:agents"` BEFORE `HostLoadImportedModule`.
export ResolveModuleNamespace(env: mut Env, specifier: str): word.Value {
    return ResolveModuleNamespaceFrom(env, 0, specifier)
}

/// Resolves `specifier` relative to `referrer_id` (`0` = root/script) to its Module Namespace object.
export ResolveModuleNamespaceFrom(env: mut Env, referrer_id: u32, specifier: str): word.Value {
    return ResolveModuleRequest(env, referrer_id, specifier, word.Undefined)
}

ResolveModuleRequest(env: mut Env, referrer_id: u32, specifier: str, attrs: word.Value): word.Value {
    var id: u32 = 0
    direct := ResolveModuleTarget(env, referrer_id, specifier, attrs, mut id)
    if !word.IsUndefined(direct) {
        return direct
    }
    return LoadHostModule(env, id, none)
}

// Resolve without executing the requested module. The synthetic agents
// module supplies a namespace directly. Hosts return a canonical id.
ResolveModuleTarget(env: mut Env, referrer_id: u32, specifier: str, attrs: word.Value, id: mut u32): word.Value {
    // 1. Synthetic `octavian:agents` interception precedes host hook whenever cluster `agents_module` is enabled.
    if env.jobs.AgentsModule() && specifier == "octavian:agents" {
        if pin := env.jobs.agents_module_ns_pin {
            cached := GetPinnedJobRoot(&*env, pin)
            if cached != word.Undefined {
                return cached
            }
        }
        builder := env.jobs.oct_agents_build_fn else {
            return ThrowIn(env, ErrorKind.TypeError, "octavian:agents module builder is not installed")
        }
        ns := builder(env)
        if word.IsSentinel(ns) {
            return ns
        }
        t := ReserveTopWith(env, &[ns]) else {
            return word.Exc
        }
        defer Release(env, t)
        if pin := env.jobs.agents_module_ns_pin {
            SetPinnedJobRoot(env, pin, t.Load(&*env.vs, 0))
        } else if new_pin := PinJobRoot(env, t.Load(&*env.vs, 0)) {
            env.jobs.agents_module_ns_pin = some(new_pin)
        }
        return t.Load(&*env.vs, 0)
    }

    // 2. HostModuleHooks (`resolve_module` + `load_module`).
    if mh := env.module_hooks {
        if res_fn := mh.resolve_module {
            t := ReserveTopWith(env, &[attrs]) else {
                return word.Exc
            }
            defer Release(env, t)
            spec_atom := env.s.InternBytes(env.atoms, specifier.AsBytes()) else {
                return Fault(env, OutOfMemory)
            }
            var mod_id: u32 = 0
            st := res_fn(mh.host, mh.ctx, env, referrer_id, word.EncodeStringUnchecked(spec_atom), t.Load(&*env.vs, 0), mut mod_id)
            if st == HostModuleStatus.Terminate {
                return word.Term
            }
            if st == HostModuleStatus.Throw {
                MaterializePendingError(env)
                return word.Exc
            }
            if st == HostModuleStatus.Ok {
                *id = mod_id
                return word.Undefined
            }
        }
    }

    return ThrowIn(env, ErrorKind.TypeError, "Cannot resolve imported module")
}

/// ECMA-262 13.3.10.1 EvaluateImportCall (`import(specifier, options)`) from active VM frame `fp`.
/// Resolves caller `referrer_id` from `fp`'s module record (`0` ONLY for non-module script / `eval` / `new Function` frames).
export PerformDynamicImportAt(env: mut Env, fp: u64, spec_word: word.Value, opts_word: word.Value, phase: u32): word.Value {
    // Root `spec_word` and `opts_word` across `FindFrameModuleRec` (`InternalRegGetBytes` may allocate; CS38).
    t := ReserveTopWith(env, &[spec_word, opts_word]) else {
        return word.Exc
    }
    defer Release(env, t)
    var ref_mod_id: u32 = 0
    if mod_rec := FindFrameModuleRec(env, fp) {
        mod_id_w := CaptureListAtIn(&*env, word.RefIndex(mod_rec), ModRecLen, ModSlotId)
        ref_mod_id = Trunc[u32](UnboxU64Num(mod_id_w))
    }
    return PerformDynamicImportFrom(env, ref_mod_id, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), phase)
}

/// ECMA-262 13.3.10.1 EvaluateImportCall (`import(specifier, options)`) with explicit caller `referrer_id` (`0` = root/script).
export PerformDynamicImportFrom(env: mut Env, referrer_id: u32, spec_word: word.Value, opts_word: word.Value, phase: u32): word.Value {
    _ = phase
    // 0. If host installed `env.module_hooks.import_dynamic`, delegate directly with real `referrer_id`.
    if mh := env.module_hooks {
        if imp_fn := mh.import_dynamic {
            res := imp_fn(mh.host, mh.ctx, env, referrer_id, spec_word, opts_word)
            if res == word.Exc {
                MaterializePendingError(env)
            }
            return res
        }
    }
    // 1. Reserve temporaries: 0=PromiseCtor/[[Promise]], 1=[[Resolve]], 2=[[Reject]], 3=specifier, 4=options/attributes
    t := ReserveTopWith(env, &[word.Undefined, word.Undefined, word.Undefined, spec_word, opts_word]) else {
        return word.Exc
    }
    defer Release(env, t)
    pctor := PromiseConstructorOf(&*env)
    t.Store(mut *env.vs, 0, pctor)
    // 2. Let promiseCapability be ! NewPromiseCapability(%Promise%).
    made := NewPromiseCapability(env, &t, 0, false)
    if word.IsSentinel(made) {
        return made
    }
    // 3. Let specifierString be Completion(ToString(specRef)).
    // 4. IfAbruptRejectPromise(specifierString, promiseCapability).
    sw := ToString(env, t.Load(&*env.vs, 3))
    if word.IsSentinel(sw) {
        return RejectDynamicImport(env, &t, sw)
    }
    t.Store(mut *env.vs, 3, sw)
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    if !word.IsUndefined(t.Load(&*env.vs, 4)) {
        attrs := ImportAttributes(env, &sc, t.Load(&*env.vs, 4))
        if word.IsSentinel(attrs) {
            return RejectDynamicImport(env, &t, attrs)
        }
        t.Store(mut *env.vs, 4, attrs)
    }
    spec_opt := ReadJsStringUtf8(env, &sc, t.Load(&*env.vs, 3))
    spec_str := spec_opt else {
        failed := ThrowIn(env, ErrorKind.TypeError, "Invalid module specifier string")
        return RejectDynamicImport(env, &t, failed)
    }
    // 5. Resolve with a private snapshot of the string-valued attributes.
    ns := ResolveModuleRequest(env, referrer_id, spec_str, t.Load(&*env.vs, 4))
    if word.IsSentinel(ns) {
        return RejectDynamicImport(env, &t, ns)
    }
    t.Store(mut *env.vs, 3, ns)
    completion := ModuleNamespaceCompletion(env, t.Load(&*env.vs, 3))
    return FinishNamespaceImport(env, &t, completion)
}

// Slots 0..2 are the promise capability. Slot 3 roots the namespace while
// dependency jobs run. Resolve exactly once, including a callable "then" export.
FinishNamespaceImport(env: mut Env, t: &Temps, completion: word.Value): word.Value {
    if word.IsSentinel(completion) {
        return RejectDynamicImport(env, t, completion)
    }
    if !word.IsUndefined(completion) {
        return ResolveAsyncNamespace(env, t, completion)
    }
    res := CapResolve(env, t, 0, t.Load(&*env.vs, 3))
    if word.IsSentinel(res) {
        return res
    }
    // 6. Return promiseCapability.[[Promise]].
    return t.Load(&*env.vs, 0)
}

// ECMA-262 16.2.1.11 ParseJSONModule: parses `json_bytes` natively (creating own `"__proto__"` data
// properties without mutating `[[Prototype]]`, rejecting non-JSON JS payloads with `SyntaxError`), wraps the parsed
// value in a live `closure.Cell` exported as `"default"` on a non-extensible `InstanceModuleNamespace`, and caches
// under `"__modid_<mod_id>"` when `mod_id != 0`.
LoadAndEvalJsonHostModule(env: mut Env, sc: &Arena, json_bytes: []u8, mod_id: u32): word.Value {
    parse_fn := env.jobs.json_parse_utf8 else {
        return ThrowIn(env, ErrorKind.TypeError, "Native JSON module parser hook is not installed")
    }
    val := parse_fn(env, json_bytes)
    if word.IsSentinel(val) {
        return val
    }
    // Temps: 0=parsed_val, 1=binding_cell, 2=entries_cl, 3=ns_obj.
    t := ReserveTopWith(env, &[val, word.Undefined, word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    var hc := HeapOf(mut *env.s)
    c := closure.NewCell(mut hc, t.Load(&*env.vs, 0)) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 1, closure.CellCapture(c))
    def_atom := env.s.InternBytes(env.atoms, "default".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    var he := HeapOf(mut *env.s)
    var entries_init: [2]word.Value = [word.EncodeStringUnchecked(def_atom), t.Load(&*env.vs, 1)]
    entries_cl := closure.NewCaptureList(mut he, &entries_init) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(entries_cl))
    ns := AllocModuleNamespace(env, mod_id, &t, 2)
    if word.IsSentinel(ns) {
        return ns
    }
    t.Store(mut *env.vs, 3, ns)
    if mod_id != 0 {
        if key := RealmCacheKey(sc, "__modid_", mod_id) {
            r := InternalRegSetBytes(env, key, t.Load(&*env.vs, 3))
            if word.IsSentinel(r) {
                return r
            }
        }
    }
    return t.Load(&*env.vs, 3)
}
