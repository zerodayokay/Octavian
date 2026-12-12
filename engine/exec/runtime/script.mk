// Why: scripts and ES modules must parse, verify, optionally load/store bytecode caches,
// instantiate closures, and execute to completion with structured error phases.
// What: Phase, ScriptThrow, ScriptTerminated, Refusal, ScriptRefused, ScriptError,
// ScriptCode, SourceKindForName, ScriptEvaluation, ScriptEvaluationWithCache,
// ModuleEvaluation and CompileIsolatedBody.
// How: compiles source via Prism/Lumen under VerifyCap, validates cached images on hit,
// and dispatches top-level frames through Env.ray.

import oct_front.lumen
import oct_front.lumen.cache
import oct_front.lumen.verify
import oct_front.prism
import oct_heap.roots
import oct_heap.trusted
import oct_heap.word
import oct_object.realm
import oct_object.string

/// The phase of a script's throw (17 3.2): parse for Prism's early errors, before any of the script runs;
/// resolution for ES module linking/resolution errors; runtime for an uncaught execution exception.
/// The phase is the step's, never parsed from a message (18 1.3).
export enum Phase {
    Parse
    Resolution
    Runtime
}

/// The script threw: its exception is pending on the agent (`cx.pending`, CT9.1), and `phase` says which step threw.
export error ScriptThrow(phase: Phase)

/// The script was terminated (TERM, CT9.1): no exception is pending (06 K3).
export error ScriptTerminated

/// Why the engine refused a script it parsed: the generator refused an unsupported construct, or the
/// verifier rejected a record the generator made, which is an engine bug. Neither is a JavaScript throw.
export enum Refusal {
    Generator
    Verifier
}

/// The engine refused to compile the script (Refusal); nothing of it ran.
// OCT: a refusal is not a Phase; the shell reports it as an uncaught internal error.
export error ScriptRefused(why: Refusal)

/// What ScriptEvaluation fails with.
export type ScriptError = ScriptThrow | ScriptTerminated | ScriptRefused | OutOfMemory

/// What compiling a script needs besides the code table the environment owns: the table's
/// VerifyCap, which the cluster record holds, and the cluster's trusted allocator for the images.
export plain view struct ScriptCode {
    export cap: &trusted.VerifyCap
    export store: &trusted.ClusterTrustedAlloc
}

// LV7's table sizes: the realm's intrinsics, generator message ids (`MsgConstAssign`, `MsgDeleteSuper`,
// `MsgYieldStarNoThrow`), and `module_vars` (0 for classic scripts; exact count for ES modules).
const ScriptLimits: verify.Limits = verify.Limits(intrinsics: realm.IntrinsicCount, runtime_fns: 0, messages: lumen.MessageCount, module_vars: 0)

/// Auto-detects Prism `(SourceKind, ParseGoal)` from a source filename's extension (case-insensitive):
///   - `.ts` / `.cts`   -> `(TypeScript, ScriptGoal)`
///   - `.tsx` / `.jsx`  -> `(Tsx, ScriptGoal)`
///   - `.mts`           -> `(TypeScriptModule, ModuleGoal)`
///   - `.mtsx` / `.mjsx`-> `(TsxModule, ModuleGoal)`
///   - `.mjs`           -> `(Module, ModuleGoal)`
///   - otherwise        -> `(Script, ScriptGoal)`
export SourceKindForName(name: str): (kind: prism.SourceKind, goal: prism.ParseGoal) {
    if HasExtCI(name, ".mtsx") || HasExtCI(name, ".mjsx") {
        return (kind: prism.SourceKind.TsxModule, goal: prism.ParseGoal.ModuleGoal)
    }
    if HasExtCI(name, ".tsx") || HasExtCI(name, ".jsx") {
        return (kind: prism.SourceKind.Tsx, goal: prism.ParseGoal.ScriptGoal)
    }
    if HasExtCI(name, ".mts") {
        return (kind: prism.SourceKind.TypeScriptModule, goal: prism.ParseGoal.ModuleGoal)
    }
    if HasExtCI(name, ".cts") || HasExtCI(name, ".ts") {
        return (kind: prism.SourceKind.TypeScript, goal: prism.ParseGoal.ScriptGoal)
    }
    if HasExtCI(name, ".mjs") {
        return (kind: prism.SourceKind.Module, goal: prism.ParseGoal.ModuleGoal)
    }
    return (kind: prism.SourceKind.Script, goal: prism.ParseGoal.ScriptGoal)
}

/// Maps a script or module extension onto its explicit ES module parse mode.
export ModuleSourceKind(kind: prism.SourceKind): prism.SourceKind {
    return match kind {
        .Tsx | .TsxModule { prism.SourceKind.TsxModule }
        .TypeScript | .TypeScriptModule { prism.SourceKind.TypeScriptModule }
        _ { prism.SourceKind.Module }
    }
}

/// Decodes imported file extensions with the same rules as top-level scripts.
export ModuleKindForName(name: str): HostModuleKind {
    if HasExtCI(name, ".json") { return HostModuleKind.Json }
    return match SourceKindForName(name).kind {
        .Tsx | .TsxModule { HostModuleKind.Tsx }
        .TypeScript | .TypeScriptModule { HostModuleKind.Ts }
        _ { HostModuleKind.Js }
    }
}

// ASCII case-insensitive suffix check (`ext` is lowercase ASCII, e.g. `".tsx"`).
HasExtCI(name: str, ext: str): bool {
    nb := name.AsBytes()
    eb := ext.AsBytes()
    if nb.Len() < eb.Len() {
        return false
    }
    off := nb.Len() - eb.Len()
    for i in 0..eb.Len() {
        var c := nb[off + i]
        if c >= b'A' && c <= b'Z' {
            c = c + 32
        }
        if c != eb[i] {
            return false
        }
    }
    return true
}

// Adapts `Env`'s string heap and atom table to `cache.AtomInterner` (borrows disjoint fields from `env.code`).
view struct EnvAtomInterner {
    s: mut string.StrHeap
    atoms: &string.AtomTable
}

impl cache.AtomInterner for EnvAtomInterner {
    Intern(mut self, bytes: []u8): OutOfMemory!u32 {
        return self.s.InternBytes(self.atoms, bytes) else {
            fail OutOfMemory
        }
    }
}

// The engine's record sink for one script: TrustedSink makes each function, and this keeps the indexes made, in the
// generator's order (children before parents), and each record's capture descriptors for LV12 and LV14, all in one
// list, record i's from `cap_end[i - 1]` (0 for the first) to `cap_end[i]`.
view struct ScriptSink {
    inner: lumen.TrustedSink
    made: List[u32]
    bodies: List[u32]
    cap_end: List[u32]
    caps: List[lumen.CaptureDesc]
}

// Keep original Prism body IDs alongside the real emission order. A
// synthetic class constructor has a source range and no parsed body.
ScriptSink.New(inner: lumen.TrustedSink): ScriptSink from inner {
    a := inner.a
    return ScriptSink(
        inner: inner,
        made: List[u32].New(a),
        bodies: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
}

impl lumen.RecordSink for ScriptSink {
    Make(mut self, rec: &lumen.CodeRecord, body_id: u32): lumen.LumenError!u32 {
        idx := try self.inner.Make(rec, body_id)
        try self.caps.Extend(rec.captures.Items())
        try self.made.Push(idx)
        try self.bodies.Push(body_id)
        try self.cap_end.Push(Trunc[u32](self.caps.Len()))
        return idx
    }
}

// Record `at`'s capture descriptors.
ScriptSink.CapturesAt(&self, at: int): []lumen.CaptureDesc from self {
    end := self.cap_end.Items()
    start := if at == 0 { 0 } else { Cast[int](end[at - 1]) }
    return self.caps.Items()[start..Cast[int](end[at])]
}

impl verify.ChildCaptures for ScriptSink {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        made := self.made.Items()
        // The table hands out consecutive indexes to one unit's functions, so the first guess is the offset from the
        // first; a table that reused a freed index falls back to the scan.
        if made.Len() > 0 && fn_index >= made[0] {
            at := Cast[int](fn_index -% made[0])
            if at < made.Len() && made[at] == fn_index {
                return some(self.CapturesAt(at))
            }
        }
        for i in 0..made.Len() {
            if made[i] == fn_index {
                return some(self.CapturesAt(i))
            }
        }
        return none
    }
}

// Builds `prism.ParseOptions` for `env`, wiring cluster HashDoS secret (`hash_key`) and `--experimental-structs`.
ScriptParseOptions(env: &Env): prism.ParseOptions {
    var parse_opts := prism.ParseOptions.Default()
    parse_opts.hash_key = env.s.secret.AsHashKey()
    parse_opts.experimental_structs = env.jobs.ExperimentalStructs()
    parse_opts.velox_schema_lowering = env.jobs.VeloxSchemaLowering()
    return parse_opts
}

/// Builds `prism.ParseOptions` in `a` (borrowing only `a`), wiring `hash_key`, `experimental_structs`, `jsx`, and `velox_schema_lowering`.
export ScriptParseOptionsIn(a: &Arena, env: &Env): OutOfMemory!prism.ParseOptions from a {
    d := prism.ParseOptions.Default()
    return prism.ParseOptions(
        strict: d.strict,
        stack_limit: d.stack_limit,
        stack_reserve: d.stack_reserve,
        hash_key: env.s.secret.AsHashKey(),
        allow_new_target: d.allow_new_target,
        allow_super_prop: d.allow_super_prop,
        allow_super_call: d.allow_super_call,
        in_class_field_init: d.in_class_field_init,
        experimental_structs: env.jobs.ExperimentalStructs(),
        jsx: try env.jobs.JsxOptionsIn(a),
        velox_schema_lowering: env.jobs.VeloxSchemaLowering(),
        vx_type_index: none,
        vx_module_id: try a.Dup(""),
    )
}

// ECMA-262 16.1.6 ScriptEvaluation (sec-runtime-semantics-scriptevaluation)
// ECMA-262 16.1.5 ParseScript (sec-parse-script)
/// Parses `text` (named `name`, auto-detecting `.ts`/`.tsx`/`.mts`/`.cts`/`.mjs`), compiles it into
/// `env`'s code table with `code`, verifies and publishes every record, and runs it in `env`'s agent
/// through its Ray entry on its VM stack: returns the script's completion value.
export ScriptEvaluation(env: mut Env, code: &ScriptCode, a: &Arena, name: str, text: str): ScriptError!word.Value {
    entry := try PrepareEntry(env, code, a, name, text, none)
    return try RunScript(env, entry.fn_index, entry.is_module)
}

/// Compile and link an entry for evaluation or inspection. A host ID
/// forces module semantics even for a .js file or an inline expression.
/// Release parser and verifier state before user code can enter the host.
export PrepareEntry(
    env: mut Env, code: &ScriptCode, parent: &Arena,
    name: str, text: str, module_id: ?u32,
): ScriptError!(fn_index: u32, is_module: bool) {
    if id := module_id {
        entry := try PrepareModule(env, code, parent, name, text, id)
        return (fn_index: entry.fn_index, is_module: true)
    }
    sk := SourceKindForName(name)
    var sc := try parent.Sub()
    defer sc.Free()
    opts := try ScriptParseOptionsIn(&sc, &*env)
    index := try ParseAndCompile(env, code, &sc, name, text, sk.kind, sk.goal, &opts)
    return (fn_index: index, is_module: sk.goal == prism.ParseGoal.ModuleGoal)
}

/// Like `ScriptEvaluation`, backed by `bcache` (`MemoryBytecodeCache` or `HostBytecodeCache` disk hook):
///   - Computes `cache.KeyOf(source, kind, goal, opts, build_id)`.
///   - On hit (classic JS/TS/TSX scripts): loads `"LUMA"` via `cache.LoadScript` (interning all atoms
///     into `env`'s atom table), verifies every record via `VerifyAndPublish` (never skipping verification,
///     LB7/SX19), and executes immediately without parsing or generating.
///   - On corrupt/rejected hit: invokes `bcache.OnCorrupt` and falls back transparently to source compilation.
///   - On miss: parses, compiles via `cache.LumaWriter`, verifies every record, and stores the sealed
///     `"LUMA"` entry only after verification succeeds.
export ScriptEvaluationWithCache[C: BytecodeCache](
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    name: str,
    text: str,
    bcache: mut C,
    build_id: &cache.BuildId,
): ScriptError!word.Value {
    sk := SourceKindForName(name)
    fn_index := try PrepareCachedScript(env, code, a, name, text, sk.kind, sk.goal, bcache, build_id)
    return try RunScript(env, fn_index, sk.goal == prism.ParseGoal.ModuleGoal)
}

PrepareCachedScript[C: BytecodeCache](
    env: mut Env, code: &ScriptCode, parent: &Arena, name: str, text: str,
    kind: prism.SourceKind, goal: prism.ParseGoal, bcache: mut C, build_id: &cache.BuildId,
): ScriptError!u32 {
    var sc := try parent.Sub()
    defer sc.Free()
    a := &sc
    parse_opts := try ScriptParseOptionsIn(a, &*env)
    if goal == prism.ParseGoal.ModuleGoal {
        // Live cross-file TypeScript schema lowering depends on mutable `HostModuleHooks` targets
        // not captured by `cache.KeyOf`; skip `bcache` so imported DTO edits never serve stale schemas.
        if parse_opts.velox_schema_lowering && kind.IsTypeScript() &&
            env.module_hooks.IsSome() && parse_opts.vx_type_index.IsNone() {
            return try ParseAndCompile(env, code, a, name, text, kind, goal, &parse_opts)
        }
        key := cache.KeyOf(text.AsBytes(), kind, goal, &parse_opts, build_id)
        if cached := try bcache.Get(a, &key) {
            if hit := try TryLoadVerifiedModuleCache(env, code, a, cached, &key, build_id, name, text) {
                return hit.fn_index
            }
            bcache.OnCorrupt(&key)
        }
        return try ParseCompileModuleAndCache(env, code, a, name, text, kind, goal, &parse_opts, bcache, &key, build_id)
    }
    key := cache.KeyOf(text.AsBytes(), kind, goal, &parse_opts, build_id)
    if cached := try bcache.Get(a, &key) {
        if hit_fn := try TryLoadVerifiedCache(env, code, a, cached, &key, build_id, name, text) {
            return hit_fn
        }
        bcache.OnCorrupt(&key)
    }
    return try ParseCompileAndCache(env, code, a, name, text, kind, goal, &parse_opts, bcache, &key, build_id)
}

// Attempts to load and verify a cached `"LUMA"` entry; returns none on any decode/remap/verify failure (SX19).
TryLoadVerifiedCache(
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    entry: []u8,
    key: &cache.Key,
    build_id: &cache.BuildId,
    name: str,
    text: str,
): OutOfMemory!?u32 {
    var sink := ScriptSink.New(lumen.TrustedSink(code_table: mut *env.code, store: code.store, a: a))
    var interner := EnvAtomInterner(s: mut *env.s, atoms: env.atoms)
    root_opt := cache.LoadScript(a, entry, some(key), build_id, mut sink, mut interner) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            _ { return none }
        }
    }
    root := root_opt else {
        return none
    }
    var v := verify.Verifier.New(a)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, a, code.cap, sink.inner.code_table.States(), idx, &ScriptLimits, &sink) else err {
            match err {
                OutOfMemory { fail OutOfMemory }
                _ { return none }
            }
        }
    }
    try env.jobs.RecordScriptSources(name, text.AsBytes(), sink.made.Items(), sink.bodies.Items())
    return some(root)
}

// Parses `text` under `(kind, goal, parse_opts)` and throws a JS SyntaxError/RangeError on early error.
ParseSourceChecked(
    env: mut Env,
    a: &Arena,
    name: str,
    text: str,
    kind: prism.SourceKind,
    goal: prism.ParseGoal,
    parse_opts: &prism.ParseOptions,
): ScriptError!prism.ParseUnit from a {
    return try ParseSourceBytesChecked(env, a, name, text.AsBytes(), kind, goal, parse_opts)
}

// JavaScript source strings may contain lone UTF-16 code units. Prism
// accepts canonical WTF-8, so the parser can decide where each is legal.
ParseSourceBytesChecked(
    env: mut Env,
    a: &Arena,
    name: str,
    bytes: []u8,
    kind: prism.SourceKind,
    goal: prism.ParseGoal,
    parse_opts: &prism.ParseOptions,
): ScriptError!prism.ParseUnit from a {
    empty: [0]prism.EvalPrivateName = []
    return try ParseBytesWithPrivateNames(env, a, name, bytes, kind, goal, parse_opts, &empty)
}

ParseBytesWithPrivateNames(
    env: mut Env,
    a: &Arena,
    name: str,
    bytes: []u8,
    kind: prism.SourceKind,
    goal: prism.ParseGoal,
    parse_opts: &prism.ParseOptions,
    names: []prism.EvalPrivateName,
): ScriptError!prism.ParseUnit from a {
    kept := try a.Fmt("{n}", (n: name))
    src := prism.Source.New(a, kept, bytes, kind, goal) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            _ {
                _ = ThrowIn(env, ErrorKind.RangeError, "Source text exceeds maximum length")
                fail ScriptThrow(phase: Phase.Parse)
            }
        }
    }
    unit := ParseWithCallerNames(a, src, *parse_opts, names) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            prism.ParseError(kind: pk, pos, phase: _) { try ThrowEarly(env, a, &src, pk, pos) }
            prism.LexError(kind: lk, pos) { try ThrowDiagnostic(env, a, &src, ErrorKind.SyntaxError, lk.Message(), pos) }
        }
        fail ScriptThrow(phase: Phase.Parse)
    }
    if d := unit.canonical_error {
        try ThrowEarly(env, a, &src, d.kind, d.pos)
        fail ScriptThrow(phase: Phase.Parse)
    }
    return unit
}

// Parses, interns atoms, compiles, verifies, and publishes without cache storage.
// For ES Modules (`ModuleGoal`), also links live module variables and builds the ModuleNamespace exotic object.
ParseAndCompile(
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    name: str,
    text: str,
    kind: prism.SourceKind,
    goal: prism.ParseGoal,
    parse_opts: &prism.ParseOptions,
): ScriptError!u32 {
    unit := if goal == prism.ParseGoal.ModuleGoal {
        try ParseModuleSourceChecked(env, a, name, text, kind, parse_opts, 0)
    } else {
        try ParseSourceChecked(env, a, name, text, kind, goal, parse_opts)
    }
    map := try InternUnit(env, a, &unit)
    if unit.bodies.Len() > 0 && unit.bodies[0].kind == prism.FunctionKind.Module {
        res := try CompileModuleIn(env, code, a, &unit, &map, name, text, 0)
        return res.fn_index
    }
    return try Compile(mut *env.code, code, a, &unit, &map, name, text.AsBytes(), mut *env.jobs)
}

// Compiles, verifies, and publishes an ES Module unit into `table`, returning `(cm, made)` in arena `a`
// so `sink`'s loan on `env.code` ends cleanly before `InitCompiledModule` links imports via `mut Env`.
CompileModuleCode(
    table: mut trusted.CodeTable,
    code: &ScriptCode,
    a: &Arena,
    unit: &prism.ParseUnit,
    map: &lumen.AtomMap,
    name: str,
    text: str,
    jobs: mut JobQueue,
): ScriptError!(cm: lumen.CompiledModule, made: []u32) from a {
    var sink := ScriptSink.New(lumen.TrustedSink(code_table: mut *table, store: code.store, a: a))
    cm := lumen.GenerateModuleWith(a, unit, mut sink, map) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail ScriptRefused(why: Refusal.Generator) }
        }
    }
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
    try jobs.RecordScriptSources(name, text.AsBytes(), sink.made.Items(), sink.bodies.Items())
    made_copy := try a.Slice[u32](sink.made.Len())
    for i in 0..sink.made.Len() {
        made_copy[i] = sink.made.Items()[i]
    }
    return (cm: cm, made: made_copy[..])
}

/// Compiles, verifies, links live bindings, and initializes an ES Module unit, returning `(fn_index, ns)`.
CompileModuleIn(
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    unit: &prism.ParseUnit,
    map: &lumen.AtomMap,
    name: str,
    text: str,
    mod_id: u32,
): ScriptError!(fn_index: u32, ns: word.Value) {
    built := try CompileModuleCode(mut *env.code, code, a, unit, map, name, text, mut *env.jobs)
    env.jobs.mod_link_runtime_throw = false
    ns := InitCompiledModule(env, &built.cm, built.made, mod_id)
    if ns == word.Term {
        fail ScriptTerminated
    }
    if ns == word.Exc {
        MaterializePendingError(env)
        ph := if env.jobs.mod_link_runtime_throw { Phase.Runtime } else { Phase.Resolution }
        env.jobs.mod_link_runtime_throw = false
        fail ScriptThrow(phase: ph)
    }
    return (fn_index: built.cm.root_fn, ns: ns)
}

/// Parses, links, evaluates an ES Module source (`name`, `text`) with optional pre-assigned `mod_id` (`0` = anonymous),
/// and returns its live `InstanceModuleNamespace`.
export ModuleEvaluation(env: mut Env, code: &ScriptCode, a: &Arena, name: str, text: str, mod_id: u32): ScriptError!word.Value {
    res := try PrepareModule(env, code, a, name, text, mod_id)
    t := ReserveTopWith(env, &[res.ns]) else {
        fail ScriptThrow(phase: Phase.Runtime)
    }
    defer Release(env, t)
    _ = try RunScript(env, res.fn_index, true)
    return t.Load(&*env.vs, 0)
}

/// Evaluate anonymous source for a host that wants a promise for the namespace.
/// Synchronous compilation and evaluation errors still follow the script error path.
export ModuleEvaluationPromise(env: mut Env, code: &ScriptCode, a: &Arena, name: str, text: str): ScriptError!word.Value {
    res := try PrepareModule(env, code, a, name, text, 0)
    init := [PromiseConstructorOf(&*env), word.Undefined, word.Undefined, res.ns]
    t := ReserveTopWith(env, &init) else {
        fail ScriptThrow(phase: Phase.Runtime)
    }
    defer Release(env, t)
    made := NewPromiseCapability(env, &t, 0, false)
    if made == word.Term { fail ScriptTerminated }
    if made == word.Exc { fail ScriptThrow(phase: Phase.Runtime) }
    completion := try StartModule(env, res.fn_index, false)
    result := FinishNamespaceImport(env, &t, completion)
    if result == word.Term { fail ScriptTerminated }
    if result == word.Exc { fail ScriptThrow(phase: Phase.Runtime) }
    return result
}

// Keep the module's live namespace and published code. Parse trees,
// atom maps and verifier buffers can go away before any body runs.
PrepareModule(env: mut Env, code: &ScriptCode, parent: &Arena, name: str, text: str, mod_id: u32): ScriptError!(fn_index: u32, ns: word.Value) {
    var sc := try parent.Sub()
    defer sc.Free()
    a := &sc
    sk := SourceKindForName(name)
    kind := ModuleSourceKind(sk.kind)
    parse_opts := try ScriptParseOptionsIn(a, &*env)
    unit := try ParseModuleSourceChecked(env, a, name, text, kind, &parse_opts, mod_id)
    map := try InternUnit(env, a, &unit)
    return try CompileModuleIn(env, code, a, &unit, &map, name, text, mod_id)
}

// Parses, compiles through `LumaWriter`, verifies, and stores into `bcache` only after LV1-LV15 pass.
ParseCompileAndCache[C: BytecodeCache](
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
    unit := try ParseSourceChecked(env, a, name, text, kind, goal, parse_opts)
    map := try InternUnit(env, a, &unit)
    lookup := try cache.MapAtomLookup.FromUnit(a, &unit, &map)
    inner_sink := ScriptSink.New(lumen.TrustedSink(code_table: mut *env.code, store: code.store, a: a))
    var writer := try cache.LumaWriter.New(a, inner_sink, lookup)
    fn_index := lumen.GenerateScriptWith(a, &unit, mut writer, &map) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail ScriptRefused(why: Refusal.Generator) }
        }
    }
    (entry: sealed_opt, inner: sink) := writer.Seal(fn_index, key, build_id)
    var v := verify.Verifier.New(a)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, a, code.cap, sink.inner.code_table.States(), idx, &ScriptLimits, &sink) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail ScriptRefused(why: Refusal.Verifier) }
            }
        }
    }
    if sealed := sealed_opt {
        try bcache.Put(key, sealed)
    }
    try env.jobs.RecordScriptSources(name, text.AsBytes(), sink.made.Items(), sink.bodies.Items())
    return fn_index
}

// Makes pending the SyntaxError (or, for too deep nesting, the RangeError) of an early error of `kind`.
// Syntax failures may have no ParseUnit yet. Count only the prefix up to
// the offending token, with the same CRLF and UTF-16 rules as Prism.
ThrowEarly(env: mut Env, a: &Arena, src: &prism.Source, kind: prism.ParseErrorKind, pos: u32): OutOfMemory!void {
    k := if kind.IsRangeError() { ErrorKind.RangeError } else { ErrorKind.SyntaxError }
    try ThrowDiagnostic(env, a, src, k, kind.Message(), pos)
}

ThrowDiagnostic(env: mut Env, a: &Arena, src: &prism.Source, k: ErrorKind, message: str, pos: u32): OutOfMemory!void {
    coord := prism.SourcePosition(src.bytes, pos)
    text := try a.Fmt("{message} ({file}:{line}:{col})", (
        message: message, file: DisplaySourceName(src.name), line: coord.line, col: coord.col,
    ))
    _ = ThrowIn(env, k, text)
}

// Interns `unit`'s atoms, string literals and template chunks into the agent's atom table (T14) and returns the map
// the generator names them by (lumen's gen_atoms.mk; coordinator ruling on atoms). The slices live in `a`, with the
// parse.
InternUnit(env: mut Env, a: &Arena, unit: &prism.ParseUnit): ScriptError!lumen.AtomMap from a {
    n := unit.atoms.Count()
    ids := try a.Slice[u32](n)
    if n > 0 {
        ids[0] = lumen.ImageNoAtom
    }
    for i in 1..n {
        ids[i] = try InternIn(env, unit.atoms.Name(Trunc[u32](Cast[u64](i))).AsBytes())
    }
    lits := unit.lits.strings.Items()
    strings := try a.Slice[u32](lits.Len())
    for i in 0..lits.Len() {
        strings[i] = try InternIn(env, lits[i].cooked)
    }
    qs := unit.lits.quasis.Items()
    quasis := try a.Slice[u32](qs.Len())
    for i in 0..qs.Len() {
        quasis[i] = lumen.ImageNoAtom
        if c := qs[i].cooked {
            quasis[i] = try InternIn(env, c)
        }
    }
    done_atom := try InternIn(env, "done".AsBytes())
    value_atom := try InternIn(env, "value".AsBytes())
    throw_atom := try InternIn(env, "throw".AsBytes())
    return_atom := try InternIn(env, "return".AsBytes())
    default_atom := try InternIn(env, "default".AsBytes())
    return lumen.AtomMap(
        ids: ids[..],
        strings: strings[..],
        quasis: quasis[..],
        length: env.names.length,
        prototype: env.names.prototype,
        done: done_atom,
        value: value_atom,
        throw_atom: throw_atom,
        return_atom: return_atom,
        default_atom: default_atom,
    )
}

// The agent's atom of WTF-8 `b`, interning it.
InternIn(env: mut Env, b: []u8): OutOfMemory!u32 {
    return env.s.InternBytes(env.atoms, b) else {
        fail OutOfMemory
    }
}

// Generates every body of `unit` into the code table and publishes each record (LB7), children first, so a parent's
// closure sites find their children's captures; returns the script or module body's function index.
Compile(table: mut trusted.CodeTable, code: &ScriptCode, a: &Arena, unit: &prism.ParseUnit, map: &lumen.AtomMap, name: str, text: []u8, jobs: mut JobQueue): ScriptError!u32 {
    var sink := ScriptSink.New(lumen.TrustedSink(code_table: mut *table, store: code.store, a: a))
    var fn_index: u32 = 0
    var limits := ScriptLimits
    if unit.bodies.Len() > 0 && unit.bodies[0].kind == prism.FunctionKind.Module {
        cm := lumen.GenerateModuleWith(a, unit, mut sink, map) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail ScriptRefused(why: Refusal.Generator) }
            }
        }
        fn_index = cm.root_fn
        limits.module_vars = cm.module_var_count
    } else {
        fn_index = lumen.GenerateScriptWith(a, unit, mut sink, map) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail ScriptRefused(why: Refusal.Generator) }
            }
        }
    }
    var v := verify.Verifier.New(a)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, a, code.cap, sink.inner.code_table.States(), idx, &limits, &sink) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail ScriptRefused(why: Refusal.Verifier) }
            }
        }
    }
    try jobs.RecordScriptSources(name, text, sink.made.Items(), sink.bodies.Items())
    return fn_index
}

/// Compiles `body_id` (and its nested bodies) in `unit` into `env`'s code table with `FlagIsolated` and
/// `ImportCell` indirection, verifying and publishing every generated record.
export CompileIsolatedBody(
    env: mut Env,
    code: &ScriptCode,
    a: &Arena,
    unit: &prism.ParseUnit,
    body_id: u32,
    imports: []lumen.ImportBindingMapEntry,
): ScriptError!u32 {
    map := try InternUnit(env, a, unit)
    var sink := ScriptSink.New(lumen.TrustedSink(code_table: mut *env.code, store: code.store, a: a))
    fn_index := lumen.GenerateIsolatedWith(a, unit, body_id, mut sink, &map, imports) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            _ { fail ScriptRefused(why: Refusal.Generator) }
        }
    }
    var v := verify.Verifier.New(a)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, a, code.cap, sink.inner.code_table.States(), idx, &ScriptLimits, &sink) else err {
            return match err {
                OutOfMemory { fail OutOfMemory }
                _ { fail ScriptRefused(why: Refusal.Verifier) }
            }
        }
    }
    return fn_index
}

// Pushes the script/module body's frame in the current realm and runs it through `env.ray`.
// Classic scripts receive `env.global_object` as `this` (falling back cleanly to `word.Undefined`
// when uninstalled in isolated tests); ES modules receive `word.Undefined`
// per ECMA-262 16.2.1.6.4.
RunScript(env: mut Env, fn_index: u32, is_module: bool): ScriptError!word.Value {
    var runner := DefaultScriptRunner()
    return try RunEntryWith(env, fn_index, is_module, mut runner)
}

/// The frame driver is the only difference between inspection and evaluation.
export interface ScriptRunner {
    Drive(mut self, ray: RayEntry, env: mut Env, fp: u64, pc: u32): word.Value
}

struct DefaultScriptRunner {}

impl ScriptRunner for DefaultScriptRunner {
    Drive(mut self, ray: RayEntry, env: mut Env, fp: u64, pc: u32): word.Value {
        return ray.RunIn(env, fp, pc)
    }
}

/// Run a prepared script or module with the supplied frame driver. Module
/// bodies waiting for dependencies resume through the regular job queue.
export RunEntryWith[R: ScriptRunner](env: mut Env, fn_index: u32, is_module: bool, runner: mut R): ScriptError!word.Value {
    if is_module {
        return try StartModuleWith(env, fn_index, true, runner)
    }
    return try RunScriptFrameWith(env, fn_index, false, false, runner)
}

RunModuleFrame(env: mut Env, fn_index: u32, instantiate: bool): ScriptError!word.Value {
    var runner := DefaultScriptRunner()
    return try RunScriptFrameWith(env, fn_index, true, instantiate, mut runner)
}

RunScriptFrameWith[R: ScriptRunner](
    env: mut Env, fn_index: u32, is_module: bool, instantiate: bool, runner: mut R,
): ScriptError!word.Value {
    _ = EnsureGlobalObject(env)
    entry := if is_module && !instantiate { ModuleEntry(&*env, fn_index) } else { EmptyModuleEntry }
    e := env.code.GetFunction(fn_index) else {
        fail ScriptRefused(why: Refusal.Verifier)
    }
    // OCT: an environment made with no Ray entry (a cluster `octavian` has not filled) runs nothing: an internal error.
    ray := env.ray else {
        _ = InternalIn(env)
        fail ScriptThrow(phase: Phase.Runtime)
    }
    var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        _ = InternalIn(env)
        fail ScriptThrow(phase: Phase.Runtime)
    }
    fp := h.Cx().vm_sp
    script_this := if is_module { word.Undefined } else if env.global_object != word.Undefined { env.global_object } else { word.Undefined }
    f := CallFrame(
        fn_index: fn_index,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: 0,
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: script_this,
        realm: h.Cx().realm,
    )
    if PushFrame(mut h, mut *env.vs, &f) != word.Undefined {
        MaterializePendingError(env)
        fail ScriptThrow(phase: Phase.Runtime)
    }
    Prologue(mut *env.vs, fp, e.Arity(), e.Regs(), 0)
    if entry.env_reg != 0 && entry.env_reg <= u32(e.Regs()) {
        env.vs.WriteReg(fp, entry.env_reg, RecordValue(&*env, entry.record, ModSlotEnv))
        _ = StoreModuleState(env, entry.record, ModSlotEnv, word.Undefined)
    }
    res := runner.Drive(ray, env, fp, entry.pc)
    if res == word.Exc {
        MaterializePendingError(env)
        fail ScriptThrow(phase: Phase.Runtime)
    }
    if res == word.Term {
        fail ScriptTerminated
    }
    return res
}
