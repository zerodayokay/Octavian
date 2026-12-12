// Why: CLI and Test262 module execution needs a thread-safe filesystem loader supporting JS, TS, and JSON modules.
// What: FsModuleHost (New, ResetRoot, Close, Hooks).
// How: canonicalizes and interns module paths under a spin-guarded heap table and implements HostModuleHooks with zero unsafe.

import oct_exec.runtime
import oct_front.prism
import oct_heap.word
import std.dyn
import std.fs
import stdrt = std.runtime

/// Builds `runtime.HostModuleHooks` bound to `self` via `dyn.SharedRef`.
export FsModuleHost.Hooks(&self): runtime.HostModuleHooks from self {
    return runtime.HostModuleHooks(
        host: some(dyn.SharedRef.Of(self)),
        ctx: 0,
        resolve_module: some(FsResolveModule),
        load_module: some(FsLoadModule),
        init_import_meta: some(FsInitImportMeta),
        import_dynamic: none,
        ensure_can_compile_strings: none,
    )
}

/// Uses the parser's case-insensitive extension rules for all shell entry points.
export IsModuleEntry(name: str): bool {
    return runtime.SourceKindForName(name).goal == prism.ParseGoal.ModuleGoal
}

FsParentDir(path: str): str {
    bs := path.AsBytes()
    var last := -1
    for i in 0..bs.Len() {
        if bs[i] == b'/' || bs[i] == b'\\' {
            last = i
        }
    }
    if last < 0 {
        return ""
    }
    if last == 0 {
        return "/"
    }
    return path[0..last]
}

FsIsAbsoluteSpec(spec: str): bool {
    bs := spec.AsBytes()
    if bs.Len() == 0 {
        return false
    }
    if bs[0] == b'/' || bs[0] == b'\\' {
        return true
    }
    return bs.Len() >= 2 && bs[1] == b':'
}

FsResolveModule(
    host_opt: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    referrer_id: u32,
    spec_word: word.Value,
    attrs_word: word.Value,
    out_id: mut u32,
): HostModuleStatus {
    _ = ctx
    _ = attrs_word
    href := host_opt else { return HostModuleStatus.Unsupported }
    var sc := env.scratch.Sub() else { return HostModuleStatus.Unsupported }
    defer sc.Free()
    spec := runtime.ReadJsStringUtf8(env, &sc, spec_word) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid module specifier")
        return HostModuleStatus.Throw
    }
    if spec.Len() == 0 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Empty module specifier")
        return HostModuleStatus.Throw
    }
    host := href.Get[FsModuleHost]()
    var combined := spec
    if spec.StartsWith(FileScheme) {
        combined = FsLocalUrlPath(&sc, spec) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid local file URL")
            return HostModuleStatus.Throw
        }
    } else if !FsIsAbsoluteSpec(spec) {
        ref_id := if referrer_id != 0 { referrer_id } else { FsEntryId }
        ref_path := host.CopyPath(ref_id, &sc) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Cannot resolve relative module without referrer")
            return HostModuleStatus.Throw
        }
        base_dir := FsParentDir(ref_path.path)
        combined = if base_dir.Len() == 0 {
            spec
        } else if base_dir == "/" {
            sc.Fmt("/{s}", (s: spec)) else { return HostModuleStatus.Unsupported }
        } else {
            sc.Fmt("{d}/{s}", (d: base_dir, s: spec)) else { return HostModuleStatus.Unsupported }
        }
    }
    io := stdrt.TaskIo() else { return HostModuleStatus.Unsupported }
    path := FsCanonicalPath(&sc, io, combined) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid module path")
        return HostModuleStatus.Throw
    }
    id := host.InternPath(path, env.s.secret)
    if id == 0 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Cannot resolve module specifier")
        return HostModuleStatus.Throw
    }
    *out_id = id
    return HostModuleStatus.Ok
}

FsLoadModule(
    host_opt: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    module_id: u32,
    payload: mut HostModuleSource,
): HostModuleStatus {
    _ = ctx
    href := host_opt else { return HostModuleStatus.Unsupported }
    host := href.Get[FsModuleHost]()
    io := stdrt.TaskIo() else { return HostModuleStatus.Unsupported }
    var sc := env.scratch.Sub() else { return HostModuleStatus.Unsupported }
    defer sc.Free()
    file := host.CopyPath(module_id, &sc) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Unknown module id")
        return HostModuleStatus.Throw
    }
    raw := fs.ReadText(&sc, io, file.path) else {
        label := runtime.DisplaySourceName(file.name)
        msg := sc.Fmt("Cannot read imported module file '{file}'", (file: label)) else {
            return HostModuleStatus.Unsupported
        }
        _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, msg)
        return HostModuleStatus.Throw
    }
    payload.name.Extend(file.name.AsBytes()) else { return HostModuleStatus.Unsupported }
    payload.bytes.Extend(raw.AsBytes()) else { return HostModuleStatus.Unsupported }
    payload.kind = runtime.ModuleKindForName(file.path)
    return HostModuleStatus.Ok
}

FsInitImportMeta(
    host_opt: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    module_id: u32,
    meta_obj: word.Value,
): HostModuleStatus {
    _ = ctx
    href := host_opt else { return HostModuleStatus.Unsupported }
    host := href.Get[FsModuleHost]()
    var sc := env.scratch.Sub() else { return HostModuleStatus.Unsupported }
    defer sc.Free()
    file := host.CopyPath(module_id, &sc) else { return HostModuleStatus.Ok }
    url_txt := FsFileUrl(&sc, file.path) else { return HostModuleStatus.Unsupported }
    t := runtime.ReserveTopWith(env, &[meta_obj]) else { return HostModuleStatus.Unsupported }
    defer runtime.Release(env, t)
    url_atom := env.s.InternBytes(env.atoms, "url".AsBytes()) else { return HostModuleStatus.Unsupported }
    url_idx := env.s.NewFlat(url_txt.AsBytes()) else { return HostModuleStatus.Unsupported }
    result := runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), url_atom, word.EncodeStringUnchecked(url_idx))
    if result == word.Term { return HostModuleStatus.Terminate }
    if result == word.Exc { return HostModuleStatus.Throw }
    return HostModuleStatus.Ok
}
