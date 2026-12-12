import oct_front.lumen
import oct_front.lumen.cache
import oct_front.lumen.verify
import oct_front.prism
import oct_heap.word

// `"LUMA"` module bytecode cache execution and `ScriptEvaluationWithCache` module support.
// Every loaded function is ALWAYS verified via `verify.VerifyAndPublish` (LB7/SX19) before execution.

/// Combined error set returned by `EvalLuma` and `LoadLumaModuleWithId`.
export type LumaScriptError = cache.LumaError | ScriptError

// Attempts to load, verify (LV1-LV15), and link a cached module `"LUMA"` entry.
// Returns none on corrupt/mismatched cache bytes so `ScriptEvaluationWithCache` can evict and recompile (SX19).
TryLoadVerifiedModuleCache(
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    entry: []u8,
    expected_key: ?&cache.Key,
    build_id: &cache.BuildId,
    mod_id: u32,
): ScriptError!?(fn_index: u32, ns: word.Value) {
    var sink := ScriptSink(
        inner: lumen.TrustedSink(code_table: mut *env.code, store: code.store, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
    var interner := EnvAtomInterner(s: mut *env.s, atoms: env.atoms)
    cm_opt := cache.LoadModuleWithAtoms(a, entry, expected_key, build_id, mut sink, mut interner) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { none }
        }
    }
    cm := cm_opt else {
        return none
    }
    var limits := ScriptLimits
    limits.module_vars = cm.module_var_count
    var v := verify.Verifier.New(a)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, a, code.cap, sink.inner.code_table.States(), idx, &limits, &sink) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { none }
            }
        }
    }
    made_copy := try a.Slice[u32](sink.made.Len())
    for i in 0..sink.made.Len() {
        made_copy[i] = sink.made.Items()[i]
    }
    env.jobs.mod_link_runtime_throw = false
    ns := InitCompiledModule(env, &cm, made_copy[..], mod_id)
    if ns == word.Term {
        fail ScriptTerminated
    }
    if ns == word.Exc {
        MaterializePendingError(env)
        ph := if env.jobs.mod_link_runtime_throw { Phase.Runtime } else { Phase.Resolution }
        env.jobs.mod_link_runtime_throw = false
        fail ScriptThrow(phase: ph)
    }
    return some((fn_index: cm.root_fn, ns: ns))
}

// Parses, compiles a module through `AtomEntryWriter`, verifies all records (LB7/SX19), stores the
// sealed module `"LUMA"` entry into `bcache`, and links live module bindings.
ParseCompileModuleAndCache[C: BytecodeCache](
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    name: str,
    text: str,
    kind: prism.SourceKind,
    goal: prism.ParseGoal,
    parse_opts: &prism.ParseOptions,
    bcache: mut C,
    key: &cache.Key,
    build_id: &cache.BuildId,
): ScriptError!u32 {
    unit := if goal == prism.ParseGoal.ModuleGoal {
        try ParseModuleSourceChecked(env, a, name, text, kind, parse_opts, 0)
    } else {
        try ParseSourceChecked(env, a, name, text, kind, goal, parse_opts)
    }
    map := try InternUnit(env, a, &unit)
    lookup := try cache.MapAtomLookup.FromUnit(a, &unit, &map)
    inner_sink := ScriptSink(
        inner: lumen.TrustedSink(code_table: mut *env.code, store: code.store, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
    var writer := try cache.AtomEntryWriter.New(a, inner_sink, &lookup)
    cm := lumen.GenerateModuleWith(a, &unit, mut writer, &map) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail ScriptRefused(why: Refusal.Generator) }
        }
    }
    (entry: sealed_opt, inner: sink) := writer.SealModuleWithVxts(&cm, key, build_id, unit.vx_type_summary)
    var limits := ScriptLimits
    limits.module_vars = cm.module_var_count
    var v := verify.Verifier.New(a)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, a, code.cap, sink.inner.code_table.States(), idx, &limits, &sink) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail ScriptRefused(why: Refusal.Verifier) }
            }
        }
    }
    if sealed := sealed_opt {
        try bcache.Put(key, sealed)
    }
    made_copy := try a.Slice[u32](sink.made.Len())
    for i in 0..sink.made.Len() {
        made_copy[i] = sink.made.Items()[i]
    }
    post := try BodyPostOrder(a, unit.bodies)
    env.jobs.RecordScriptSources(text, made_copy[..], post)
    env.jobs.mod_link_runtime_throw = false
    ns := InitCompiledModule(env, &cm, made_copy[..], 0)
    if ns == word.Term {
        fail ScriptTerminated
    }
    if ns == word.Exc {
        MaterializePendingError(env)
        ph := if env.jobs.mod_link_runtime_throw { Phase.Runtime } else { Phase.Resolution }
        env.jobs.mod_link_runtime_throw = false
        fail ScriptThrow(phase: ph)
    }
    return cm.root_fn
}

/// Verifies, loads, LV1-LV15 verifies, and evaluates a precompiled `"LUMA"` binary envelope
/// (classic script returns its completion value; module returns its `InstanceModuleNamespace`).
export EvalLuma(
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    bytes: []u8,
    build_id: &cache.BuildId,
): LumaScriptError!word.Value {
    hdr := try cache.VerifyLumaWithBuild(bytes, some(build_id))
    if hdr.is_module {
        return try LoadLumaModuleWithId(env, code, a, bytes, build_id, 0)
    }
    var sink := ScriptSink(
        inner: lumen.TrustedSink(code_table: mut *env.code, store: code.store, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
    var interner := EnvAtomInterner(s: mut *env.s, atoms: env.atoms)
    root_opt := cache.LoadWithAtomsAnyKey(a, bytes, none, build_id, mut sink, mut interner) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail cache.LumaError(kind: cache.LumaErrorKind.CorruptPayload) }
        }
    }
    root := root_opt else {
        fail cache.LumaError(kind: cache.LumaErrorKind.CorruptPayload)
    }
    var v := verify.Verifier.New(a)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, a, code.cap, sink.inner.code_table.States(), idx, &ScriptLimits, &sink) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail cache.LumaError(kind: cache.LumaErrorKind.VerifyFailed) }
            }
        }
    }
    return try RunScript(env, root, false)
}

/// Verifies, loads, LV1-LV15 verifies, links (with optional `mod_id`), and evaluates a precompiled
/// module `"LUMA"` envelope, returning its live `InstanceModuleNamespace`.
export LoadLumaModuleWithId(
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    bytes: []u8,
    build_id: &cache.BuildId,
    mod_id: u32,
): LumaScriptError!word.Value {
    return try ReadLumaModule(env, code, a, bytes, build_id, mod_id, none)
}

ReadLumaModule(
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    bytes: []u8,
    build_id: &cache.BuildId,
    mod_id: u32,
    staging: ?mut LinkGraph,
): LumaScriptError!word.Value {
    hdr := try cache.VerifyLumaWithBuild(bytes, some(build_id))
    if !hdr.is_module {
        fail cache.LumaError(kind: cache.LumaErrorKind.WrongKind)
    }
    var sink := ScriptSink(
        inner: lumen.TrustedSink(code_table: mut *env.code, store: code.store, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
    var interner := EnvAtomInterner(s: mut *env.s, atoms: env.atoms)
    cm_opt := cache.LoadModuleWithAtoms(a, bytes, none, build_id, mut sink, mut interner) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail cache.LumaError(kind: cache.LumaErrorKind.CorruptPayload) }
        }
    }
    cm := cm_opt else {
        fail cache.LumaError(kind: cache.LumaErrorKind.CorruptPayload)
    }
    var limits := ScriptLimits
    limits.module_vars = cm.module_var_count
    var v := verify.Verifier.New(a)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, a, code.cap, sink.inner.code_table.States(), idx, &limits, &sink) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail cache.LumaError(kind: cache.LumaErrorKind.VerifyFailed) }
            }
        }
    }
    made_copy := try a.Slice[u32](sink.made.Len())
    for i in 0..sink.made.Len() {
        made_copy[i] = sink.made.Items()[i]
    }
    if staging.IsSome() {
        graph := staging else { return word.Exc }
        return graph.Stage(env, &cm, made_copy[..], mod_id)
    }
    env.jobs.mod_link_runtime_throw = false
    ns := InitCompiledModule(env, &cm, made_copy[..], mod_id)
    if ns == word.Term {
        fail ScriptTerminated
    }
    if ns == word.Exc {
        MaterializePendingError(env)
        ph := if env.jobs.mod_link_runtime_throw { Phase.Runtime } else { Phase.Resolution }
        env.jobs.mod_link_runtime_throw = false
        fail ScriptThrow(phase: ph)
    }
    t := ReserveTopWith(env, &[ns]) else {
        fail ScriptThrow(phase: Phase.Runtime)
    }
    defer Release(env, t)
    _ = RunScript(env, cm.root_fn, true) else err {
        ClearModIdCache(env, mod_id)
        fail err
    }
    return t.Load(&*env.vs, 0)
}

// Host-module-hook entrypoint for `HostModuleKindLuma` payloads returned by `HostModuleHooks.load_module`.
LoadAndEvalLumaHostModule(
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    bytes: []u8,
    build_id: &cache.BuildId,
    mod_id: u32,
    staging: ?mut LinkGraph,
): word.Value {
    ns := ReadLumaModule(env, code, a, bytes, build_id, mod_id, staging) else err {
        return match err {
            ScriptThrow(phase) {
                if phase == Phase.Runtime {
                    env.jobs.mod_link_runtime_throw = true
                }
                word.Exc
            }
            ScriptTerminated { word.Term }
            OutOfMemory { Fault(env, OutOfMemory) }
            cache.LumaError(kind: _) { ThrowIn(env, ErrorKind.SyntaxError, "Invalid LUMA module bytecode cache") }
            _ { InternalIn(env) }
        }
    }
    return ns
}

/// Looks up the pinned ES module state `CaptureList` (`mod_rec`) and its `module_var_count` for
/// compiled function `fn_idx`, if `fn_idx` belongs to an evaluated ES module.
export LookupModuleRecForFn(env: mut Env, fn_idx: u32): ?(mod_rec_idx: u32, module_var_count: u32) {
    mr_w := FindModuleRecForFn(env, fn_idx) else {
        return none
    }
    mr_idx := word.RefIndex(mr_w)
    cells_w := CaptureListAtIn(&*env, mr_idx, ModRecLen, ModSlotCells)
    var mvc: u32 = 0
    if word.IsObject(cells_w) {
        mvc = CaptureListLenIn(&*env, word.RefIndex(cells_w))
    }
    return some((mod_rec_idx: mr_idx, module_var_count: mvc))
}

/// Registers an already-pinned `mod_rec` pin slot `mr_pin` under `__mod_<fn_idx>` in `env`'s
/// `InternalRegistry` during app snapshot restore.
export RegisterModuleRecPinForFn(env: mut Env, fn_idx: u32, mr_pin: u32): bool {
    var sc := env.scratch.Sub() else {
        return false
    }
    defer sc.Free()
    key := RealmCacheKey(&sc, "__mod_", fn_idx) else {
        return false
    }
    r := InternalRegSetBytes(env, key, word.BoxInt32(Cast[i32](mr_pin)))
    if word.IsSentinel(r) {
        return false
    }
    env.jobs.CacheModRecPin(fn_idx, mr_pin)
    return true
}
