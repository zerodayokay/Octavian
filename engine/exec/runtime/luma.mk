import oct_front.lumen
import oct_front.lumen.cache
import oct_front.lumen.verify
import oct_front.prism
import oct_heap.word

// `"LUMA"` module bytecode cache execution and `ScriptEvaluationWithCache` module support.
// Every loaded function is ALWAYS verified via `verify.VerifyAndPublish` (LB7/SX19) before execution.

/// Combined error set returned by `EvalLuma` and `LoadLumaModule`.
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
    cm_opt := cache.LoadModule(a, entry, expected_key, build_id, mut sink, mut interner) else err {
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

// Parses, compiles a module through `LumaWriter`, verifies all records (LB7/SX19), stores the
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
    var writer := try cache.LumaWriter.New(a, inner_sink, lookup)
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
    return try EvaluateLumaEntry(env, code, a, bytes, build_id, 0, none, true, false)
}

/// Verifies, loads, LV1-LV15 verifies, links (with optional `mod_id`), and evaluates a precompiled
/// module `"LUMA"` envelope, returning its live `InstanceModuleNamespace`.
export LoadLumaModule(
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    bytes: []u8,
    build_id: &cache.BuildId,
    mod_id: u32,
): LumaScriptError!word.Value {
    return try EvaluateLumaEntry(env, code, a, bytes, build_id, mod_id, none, true, true)
}

EvaluateLumaEntry(
    env: mut Env,
    code: &ScriptCode,
    parent: &Arena,
    bytes: []u8,
    build_id: &cache.BuildId,
    mod_id: u32,
    staging: ?mut LinkGraph,
    observe: bool,
    module_only: bool,
): LumaScriptError!word.Value {
    var sc := try parent.Sub()
    defer sc.Free()
    a := &sc
    reader := try cache.OpenLuma(bytes, build_id, none)
    if module_only && !reader.IsModule() {
        fail cache.LumaError(kind: cache.LumaErrorKind.WrongKind)
    }
    var sink := ScriptSink(
        inner: lumen.TrustedSink(code_table: mut *env.code, store: code.store, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
    var interner := EnvAtomInterner(s: mut *env.s, atoms: env.atoms)
    loaded := reader.Decode(a, mut sink, mut interner) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail cache.LumaError(kind: cache.LumaErrorKind.CorruptPayload) }
        }
    }
    (root, compiled) := loaded else {
        fail cache.LumaError(kind: cache.LumaErrorKind.CorruptPayload)
    }
    var limits := ScriptLimits
    if meta := &compiled {
        limits.module_vars = meta.module_var_count
    }
    var v := verify.Verifier.New(a)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, a, code.cap, sink.inner.code_table.States(), idx, &limits, &sink) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail cache.LumaError(kind: cache.LumaErrorKind.VerifyFailed) }
            }
        }
    }
    cm := compiled else {
        return try RunScript(env, root, false)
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
    _ = StartModule(env, cm.root_fn, observe) else err {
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
    ns := EvaluateLumaEntry(env, code, a, bytes, build_id, mod_id, staging, false, true) else err {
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
