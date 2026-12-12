// Why: scripts and ES modules must parse, verify, optionally load/store bytecode caches,
// instantiate closures, and execute to completion with structured error phases.
// What: Phase, ScriptThrow, ScriptTerminated, Refusal, ScriptRefused, ScriptError,
// ScriptCode, SourceKindForName, DefaultCacheBuildId, BytecodeCache,
// MemoryBytecodeCache, DiskCacheHooks, HostBytecodeCache, ScriptEvaluation,
// ScriptEvaluationWithCache, ModuleEvaluation, CompileIsolatedBody.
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
import std.dyn
import std.hash
import std.simd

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

// Compute the fingerprint once at build time. A format bump or intrinsic
// table resize also invalidates envelopes compiled without a source key.
const CacheFingerprint: cache.BuildId = BuildFingerprint(EvalArena()) fuel 1_000_000

BuildFingerprint(a: &Arena): cache.BuildId {
    text := a.Fmt("octavian-luma-{format}-{intrinsics}", (
        format: lumen.LumenFormatVersion,
        intrinsics: realm.IntrinsicCount,
    )).Must()
    return hash.Blake3(text.AsBytes())
}

/// Returns the deterministic cache build fingerprint for this Octavian Lumen bytecode format.
export DefaultCacheBuildId(): cache.BuildId {
    return CacheFingerprint
}

/// Abstract bytecode cache store for `ScriptEvaluationWithCache` (zero `Io` below `octavian`, `CS5`).
export interface BytecodeCache {
    /// Looks up a cached portable `"LUMA"` entry for `key`, copying/borrowing bytes into `a`.
    Get(mut self, a: &Arena, key: &cache.Key): OutOfMemory!?[]u8 from a
    /// Persists a verified, sealed `"LUMA"` entry for `key`.
    Put(mut self, key: &cache.Key, entry: []u8): OutOfMemory!void
    /// Called when a returned entry failed decoding, atom remapping, or LV1-LV15 verification (SX19).
    OnCorrupt(mut self, key: &cache.Key)
}

// One slot index into `MemoryBytecodeCache.blob`.
struct MemCacheSlot {
    key: cache.Key
    off: int
    len: int
}

/// In-memory bytecode cache implementing `BytecodeCache` for instant repeat script startup without
/// re-parsing or re-generating bytecode, with full atom remapping and LV1-LV15 verification on hit.
export view struct MemoryBytecodeCache {
    slots: List[MemCacheSlot]
    blob: List[u8]
    /// Number of cache hits whose entries loaded from the cache.
    export hits: u64
    /// Number of cache misses (compiled from source).
    export misses: u64
    /// Number of verified entries stored into the cache.
    export stores: u64
    /// Number of corrupt or unverified entries evicted via `OnCorrupt`.
    export corruptions: u64
}

/// Creates an empty `MemoryBytecodeCache` backed by arena `a`.
export MemoryBytecodeCache.New(a: &Arena): MemoryBytecodeCache from a {
    return MemoryBytecodeCache(
        slots: List[MemCacheSlot].New(a),
        blob: List[u8].New(a),
        hits: 0,
        misses: 0,
        stores: 0,
        corruptions: 0,
    )
}

impl BytecodeCache for MemoryBytecodeCache {
    Get(mut self, a: &Arena, key: &cache.Key): OutOfMemory!?[]u8 from a {
        slots := self.slots.Items()
        blob := self.blob.Items()
        for i in 0..slots.Len() {
            sl := slots[i]
            if simd.Equal(&sl.key, key) {
                dup := try a.Slice[u8](sl.len)
                (mut dup[..]).CopyFrom(blob[sl.off..sl.off + sl.len])
                self.hits += 1
                return some(dup[..])
            }
        }
        self.misses += 1
        return none
    }

    Put(mut self, key: &cache.Key, entry: []u8): OutOfMemory!void {
        off := self.blob.Len()
        try self.blob.Extend(entry)
        slots := self.slots.ItemsMut()
        for i in 0..slots.Len() {
            if simd.Equal(&slots[i].key, key) {
                slots[i].off = off
                slots[i].len = entry.Len()
                self.stores += 1
                return
            }
        }
        try self.slots.Push(MemCacheSlot(key: *key, off: off, len: entry.Len()))
        self.stores += 1
    }

    OnCorrupt(mut self, key: &cache.Key) {
        self.corruptions += 1
        slots := self.slots.ItemsMut()
        for i in 0..slots.Len() {
            if simd.Equal(&slots[i].key, key) {
                last := slots.Len() - 1
                slots[i] = slots[last]
                _ = self.slots.Pop()
                return
            }
        }
    }
}

/// Zero-`Io`, zero-`unsafe` host disk/external bytecode cache hook table.
/// Hosts (e.g. `octavian` CLI or embedders) supply filesystem/KV backing via function pointers.
export plain view struct DiskCacheHooks {
    /// Optional type-erased host cache handle (`&HostDiskCache` in `octavian`; `none` for C ABI).
    export host: ?dyn.SharedRef
    /// Opaque host context word forwarded to every callback.
    export ctx: u64
    /// Reads cached bytes for `key` into `a`, returning `none` on miss.
    export get: ?fn(host: ?dyn.SharedRef, ctx: u64, a: &Arena, key: &cache.Key): OutOfMemory!?[]u8 from a
    /// Persists verified sealed `"LUMA"` bytes for `key`.
    export put: ?fn(?dyn.SharedRef, u64, &cache.Key, []u8): OutOfMemory!void
    /// Evicts a corrupt or rejected entry for `key` (SX19).
    export on_corrupt: ?fn(?dyn.SharedRef, u64, &cache.Key): void
}

/// Adapts `DiskCacheHooks` to the `BytecodeCache` interface.
export view struct HostBytecodeCache {
    export hooks: DiskCacheHooks
}

impl BytecodeCache for HostBytecodeCache {
    Get(mut self, a: &Arena, key: &cache.Key): OutOfMemory!?[]u8 from a {
        if f := self.hooks.get {
            return try f(self.hooks.host, self.hooks.ctx, a, key)
        }
        return none
    }

    Put(mut self, key: &cache.Key, entry: []u8): OutOfMemory!void {
        if f := self.hooks.put {
            try f(self.hooks.host, self.hooks.ctx, key, entry)
        }
    }

    OnCorrupt(mut self, key: &cache.Key) {
        if f := self.hooks.on_corrupt {
            f(self.hooks.host, self.hooks.ctx, key)
        }
    }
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
    cap_end: List[u32]
    caps: List[lumen.CaptureDesc]
}

impl lumen.RecordSink for ScriptSink {
    Make(mut self, rec: &lumen.CodeRecord): lumen.LumenError!u32 {
        idx := try self.inner.Make(rec)
        for c in rec.captures.Items() {
            try self.caps.Push(c)
        }
        try self.made.Push(idx)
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

// Builds `prism.ParseOptions` in `a` (borrowing only `a`), wiring `hash_key`, `experimental_structs`, `jsx`, and `velox_schema_lowering`.
ScriptParseOptionsIn(a: &Arena, env: &Env): OutOfMemory!prism.ParseOptions from a {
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
    sk := SourceKindForName(name)
    fn_index := try PrepareScript(env, code, a, name, text, sk.kind, sk.goal)
    return try RunScript(env, fn_index, sk.goal == prism.ParseGoal.ModuleGoal)
}

// Release all transient compiler state on early errors and before JS can
// re-enter the host. Only verified code and owned source bytes survive.
PrepareScript(
    env: mut Env, code: &ScriptCode, parent: &Arena,
    name: str, text: str, kind: prism.SourceKind, goal: prism.ParseGoal,
): ScriptError!u32 {
    var sc := try parent.Sub()
    defer sc.Free()
    opts := try ScriptParseOptionsIn(&sc, &*env)
    return try ParseAndCompile(env, code, &sc, name, text, kind, goal, &opts)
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
            if hit := try TryLoadVerifiedModuleCache(env, code, a, cached, some(&key), build_id, 0) {
                return hit.fn_index
            }
            bcache.OnCorrupt(&key)
        }
        return try ParseCompileModuleAndCache(env, code, a, name, text, kind, goal, &parse_opts, bcache, &key, build_id)
    }
    key := cache.KeyOf(text.AsBytes(), kind, goal, &parse_opts, build_id)
    if cached := try bcache.Get(a, &key) {
        if hit_fn := try TryLoadVerifiedCache(env, code, a, cached, &key, build_id) {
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
): OutOfMemory!?u32 {
    var sink := ScriptSink(
        inner: lumen.TrustedSink(code_table: mut *env.code, store: code.store, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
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
            prism.ParseError(kind: pk, pos: _, phase: _) { ThrowEarly(env, pk) }
            _ { _ = ThrowIn(env, ErrorKind.SyntaxError, "Invalid or unexpected token") }
        }
        fail ScriptThrow(phase: Phase.Parse)
    }
    if d := unit.canonical_error {
        ThrowEarly(env, d.kind)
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
        res := try CompileModuleIn(env, code, a, &unit, &map, text, 0)
        return res.fn_index
    }
    return try Compile(mut *env.code, code, a, &unit, &map, text.AsBytes(), mut *env.jobs)
}

// Compiles, verifies, and publishes an ES Module unit into `table`, returning `(cm, made)` in arena `a`
// so `sink`'s loan on `env.code` ends cleanly before `InitCompiledModule` links imports via `mut Env`.
CompileModuleCode(
    table: mut trusted.CodeTable,
    code: &ScriptCode,
    a: &Arena,
    unit: &prism.ParseUnit,
    map: &lumen.AtomMap,
    text: str,
    jobs: mut JobQueue,
): ScriptError!(cm: lumen.CompiledModule, made: []u32) from a {
    var sink := ScriptSink(
        inner: lumen.TrustedSink(code_table: mut *table, store: code.store, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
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
    post := try BodyPostOrder(a, unit.bodies)
    jobs.RecordScriptSources(text, sink.made.Items(), post)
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
    text: str,
    mod_id: u32,
): ScriptError!(fn_index: u32, ns: word.Value) {
    built := try CompileModuleCode(mut *env.code, code, a, unit, map, text, mut *env.jobs)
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

// Keep the module's live namespace and published code. Parse trees,
// atom maps and verifier buffers can go away before any body runs.
PrepareModule(env: mut Env, code: &ScriptCode, parent: &Arena, name: str, text: str, mod_id: u32): ScriptError!(fn_index: u32, ns: word.Value) {
    var sc := try parent.Sub()
    defer sc.Free()
    a := &sc
    sk := SourceKindForName(name)
    kind := match sk.kind {
        .Tsx | .TsxModule { prism.SourceKind.TsxModule }
        .TypeScript | .TypeScriptModule { prism.SourceKind.TypeScriptModule }
        _ { prism.SourceKind.Module }
    }
    parse_opts := try ScriptParseOptionsIn(a, &*env)
    unit := try ParseModuleSourceChecked(env, a, name, text, kind, &parse_opts, mod_id)
    map := try InternUnit(env, a, &unit)
    return try CompileModuleIn(env, code, a, &unit, &map, text, mod_id)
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
    inner_sink := ScriptSink(
        inner: lumen.TrustedSink(code_table: mut *env.code, store: code.store, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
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
    post := try BodyPostOrder(a, unit.bodies)
    env.jobs.RecordScriptSources(text, sink.made.Items(), post)
    return fn_index
}

// Makes pending the SyntaxError (or, for too deep nesting, the RangeError) of an early error of `kind`.
ThrowEarly(env: mut Env, kind: prism.ParseErrorKind) {
    k := if kind.IsRangeError() { ErrorKind.RangeError } else { ErrorKind.SyntaxError }
    _ = ThrowIn(env, k, kind.Message())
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

// Post-order body traversal matching `lumen.BuildBodyTree.post`.
BodyPostOrder(a: &Arena, bodies: []prism.BodyRecord): OutOfMemory![]u32 from a {
    n := bodies.Len()
    start := try a.Slice[u32](n + 1)
    for i in 0..(n + 1) {
        start[i] = 0
    }
    for b in bodies {
        if b.parent_body_id >= 0 && int(b.parent_body_id) < n {
            start[int(b.parent_body_id) + 1] += 1
        }
    }
    for i in 0..n {
        start[i + 1] += start[i]
    }
    ids := try a.Slice[u32](n)
    fill := try a.Slice[u32](n)
    for i in 0..n {
        fill[i] = start[i]
    }
    for i in 0..n {
        p := bodies[i].parent_body_id
        if p >= 0 && int(p) < n {
            ids[int(fill[int(p)])] = Trunc[u32](i)
            fill[int(p)] += 1
        }
    }
    post := try a.Slice[u32](n)
    var count := 0
    var stack := List[u32].New(a)
    if n > 0 {
        try stack.Push(0)
        fill[0] = start[0]
    }
    for stack.Len() > 0 {
        top := int(stack.Items()[stack.Len() - 1])
        if fill[top] < start[top + 1] {
            c := ids[int(fill[top])]
            fill[top] += 1
            fill[int(c)] = start[int(c)]
            try stack.Push(c)
        } else {
            post[count] = Trunc[u32](top)
            count += 1
            _ = stack.Pop()
        }
    }
    return post[0..count]
}

// Generates every body of `unit` into the code table and publishes each record (LB7), children first, so a parent's
// closure sites find their children's captures; returns the script or module body's function index.
Compile(table: mut trusted.CodeTable, code: &ScriptCode, a: &Arena, unit: &prism.ParseUnit, map: &lumen.AtomMap, text: []u8, jobs: mut JobQueue): ScriptError!u32 {
    var sink := ScriptSink(
        inner: lumen.TrustedSink(code_table: mut *table, store: code.store, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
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
    post := try BodyPostOrder(a, unit.bodies)
    jobs.RecordScriptBytes(text, sink.made.Items(), post)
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
    var sink := ScriptSink(
        inner: lumen.TrustedSink(code_table: mut *env.code, store: code.store, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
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
    if is_module {
        return try StartModule(env, fn_index, true)
    }
    return try RunScriptFrame(env, fn_index, false, false)
}

RunScriptFrame(env: mut Env, fn_index: u32, is_module: bool, instantiate: bool): ScriptError!word.Value {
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
    res := ray.RunIn(env, fp, entry.pc)
    if res == word.Exc {
        MaterializePendingError(env)
        fail ScriptThrow(phase: Phase.Runtime)
    }
    if res == word.Term {
        fail ScriptTerminated
    }
    return res
}
