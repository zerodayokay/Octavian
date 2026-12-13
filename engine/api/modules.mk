// Why: embedders need first-class APIs for evaluating ES/TS/JSON modules, dynamic import(), strings, and global/object properties.
// What: HostModuleHooks, HostModuleStatus, HostModuleSource, and Inside.{SetHostModuleHooks, EvalModule, ImportModule, DynamicImport, NewJsString, ReadJsString, GetPropertyNamed, GlobalObject, GetGlobal, SetGlobal, SetPropertyNamed}.
// How: delegates module resolution and loading to installed HostModuleHooks and settles dynamic imports via Promises.

import oct_exec.runtime
import oct_heap.word

/// Re-exported host module & CSP hook table.
export type HostModuleHooks = runtime.HostModuleHooks

/// Re-exported status returned by `HostModuleHooks` callbacks.
export type HostModuleStatus = runtime.HostModuleStatus

/// Module payload formats accepted from a host loader.
export type HostModuleKind = runtime.HostModuleKind

/// Host output buffers for one module load.
export type HostModuleSource = runtime.HostModuleSource

/// Updates this agent's runtime JSX transform options for `.tsx`/`.jsx` sources.
export Inside.SetJsxOptions(mut self, opts: JsxOptions) {
    self.env.jobs.SetJsxOptions(opts)
}

/// Returns a copy of this agent's runtime JSX transform options allocated in `a`.
export Inside.JsxOptions(&self, a: &Arena): OutOfMemory!JsxOptions from a {
    return try self.env.jobs.JsxOptionsIn(a)
}

/// Enables or disables opt-in Phase-A Velox `schema<T>()` / `route.*<Req, Res>` lowering.
export Inside.SetVeloxSchemaLowering(mut self, enabled: bool) {
    self.env.jobs.SetVeloxSchemaLowering(enabled)
}

/// Sizes this agent's Ray Property IC table before any code runs: `sites` is a
/// power of two from `ic.MinPropIcCap` to `ic.PropIcCap` (the default). False, changing
/// nothing, once the table exists or for any other count.
export Inside.SetPropIcCapacity(mut self, sites: int): bool {
    return self.env.jobs.ray_ic.SetPropCapacity(sites)
}

/// Reports whether Phase-A Velox schema lowering is active on this agent.
export Inside.VeloxSchemaLowering(&self): bool {
    return self.env.jobs.VeloxSchemaLowering()
}

/// Installs or clears `HostModuleHooks` (`resolve_module`, `load_module`, `init_import_meta`,
/// `import_dynamic`, `ensure_can_compile_strings`) on this agent.
export Inside.SetHostModuleHooks(mut self, hooks: ?runtime.HostModuleHooks into self) {
    self.env.module_hooks = hooks
}

/// Evaluate an ES/TypeScript module and return its live namespace. Use
/// 0 for anonymous input or the host's resolved ID for cyclic imports.
export Inside.EvalModule(mut self, name: str, src: str, mod_id: u32): EvalError!word.Value {
    return try runtime.ModuleEvaluation(mut self.env, &self.code, self.a, name, src, mod_id)
}

/// Evaluate anonymous source and return a promise for its namespace.
/// The promise stays pending until the entry and all its dependencies have settled.
export Inside.EvalModuleAsync(mut self, name: str, src: str): EvalError!word.Value {
    return try runtime.ModuleEvaluationPromise(mut self.env, &self.code, self.a, name, src)
}

/// Whether evaluation of a module with this host id is waiting on a
/// top-level await, including one in a transitive dependency.
export Inside.ModulePending(mut self, mod_id: u32): EvalError!bool {
    return try runtime.ModulePending(mut self.env, mod_id)
}

/// Resolves, loads (JS, TS, JSON), links, populates `import.meta` with canonical `module_id`, evaluates,
/// and caches module `specifier` via installed `HostModuleHooks`, returning its `InstanceModuleNamespace`.
/// Repeated requests for an evaluated module reuse its namespace or its original exception.
export Inside.ImportModule(mut self, specifier: str): EvalError!word.Value {
    res := runtime.ResolveModuleNamespace(mut self.env, specifier)
    if res == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if res == word.Term {
        fail runtime.ScriptTerminated
    }
    return res
}

/// Performs dynamic `import(specifier, options)` returning a JS Promise settled with the module namespace or error.
export Inside.DynamicImport(mut self, specifier: str, options: word.Value): EvalError!word.Value {
    t := runtime.ReserveTopWith(mut self.env, &[word.Undefined, options]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    spec_w := try self.NewJsString(specifier)
    t.Store(mut *self.env.vs, 0, spec_w)
    res := runtime.PerformDynamicImportFrom(mut self.env, 0, t.Load(&*self.env.vs, 0), t.Load(&*self.env.vs, 1), 0)
    if res == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if res == word.Term {
        fail runtime.ScriptTerminated
    }
    return res
}

/// Allocates a flat JS string from UTF-8 `text`.
export Inside.NewJsString(mut self, text: str): EvalError!word.Value {
    idx := self.env.s.NewFlat(text.AsBytes()) else { fail OutOfMemory }
    return word.EncodeStringUnchecked(idx)
}

/// Copies a JS String `val` into UTF-8 text in arena `a`, returning `none` if `val` is not a String or contains lone surrogates.
export Inside.ReadJsString(mut self, a: &Arena, val: word.Value): OutOfMemory!?str from a {
    if !word.IsString(val) {
        return none
    }
    flat := try self.env.s.Flatten(word.RefIndex(val))
    cl := self.env.s.Cells()
    span := cl.SpanOf(flat) else { return none }
    var buf := try a.Slice[u8](Cast[int](span.len))
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[..])
    var ok := true
    s := str.From(buf[..]) else {
        ok = false
        ""
    }
    if !ok {
        return none
    }
    return some(s)
}

/// Reads named property `name` from JS object `obj` (`Get(obj, name)`), useful for reading module exports and JS objects.
export Inside.GetPropertyNamed(mut self, obj: word.Value, name: str): EvalError!word.Value {
    t := runtime.ReserveTopWith(mut self.env, &[obj]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    atom := self.env.s.InternBytes(self.env.atoms, name.AsBytes()) else { fail OutOfMemory }
    res := runtime.GenericGetNamed(mut self.env, t.Load(&*self.env.vs, 0), atom)
    if res == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if res == word.Term {
        fail runtime.ScriptTerminated
    }
    return res
}

/// Returns the active realm's live `globalThis` object (lazily materialized on first call).
export Inside.GlobalObject(mut self): word.Value {
    return runtime.EnsureGlobalObject(mut self.env)
}

/// Reads global property `name` from the active realm's global object.
export Inside.GetGlobal(mut self, name: str): EvalError!word.Value {
    g := runtime.EnsureGlobalObject(mut self.env)
    return try self.GetPropertyNamed(g, name)
}

/// Defines or updates global binding `name = val` on the active realm's global object (moving-GC safe).
export Inside.SetGlobal(mut self, name: str, val: word.Value): EvalError!void {
    t := runtime.ReserveTopWith(mut self.env, &[val]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    g := runtime.EnsureGlobalObject(mut self.env)
    try self.SetPropertyNamed(g, name, t.Load(&*self.env.vs, 0))
}

/// Defines or sets named property `name` to `val` on JS object `obj`.
export Inside.SetPropertyNamed(mut self, obj: word.Value, name: str, val: word.Value): EvalError!void {
    t := runtime.ReserveTopWith(mut self.env, &[obj, val]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    atom := self.env.s.InternBytes(self.env.atoms, name.AsBytes()) else { fail OutOfMemory }
    res := runtime.GenericDefineNamed(mut self.env, t.Load(&*self.env.vs, 0), atom, t.Load(&*self.env.vs, 1))
    if res == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if res == word.Term {
        fail runtime.ScriptTerminated
    }
}
