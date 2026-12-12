// Why: CLI and Test262 module execution needs a thread-safe filesystem loader supporting JS, TS, and JSON modules.
// What: FsModuleHost (New, ResetRoot, Close, Hooks).
// How: canonicalizes and interns module paths under a spin-guarded heap table and implements HostModuleHooks with zero unsafe.

import oct_exec.agents
import oct_exec.runtime
import oct_heap.word
import std.atomic
import std.dyn
import std.fs
import stdrt = std.runtime

linear struct FsModuleState {
    data: HeapList[u8]
    offs: HeapList[u32]
    lens: HeapList[u32]
}

/// Thread-safe (`Share`) filesystem module table mapping canonical paths to 1-based `module_id`s.
export linear mut view struct FsModuleHost {
    heap: &agents.ProcessHeap
    state: atomic.Spin[FsModuleState] // lock FsModuleHost path-table lock
}

/// Creates a new `FsModuleHost` registering `root_path` (if non-empty) as `module_id = 1`.
export FsModuleHost.New(heap: &agents.ProcessHeap, root_path: str): FsModuleHost from heap {
    alloc := heap.Alloc()
    var st := FsModuleState(
        data: HeapList[u8].New(alloc),
        offs: HeapList[u32].New(alloc),
        lens: HeapList[u32].New(alloc),
    )
    // lock FsModuleHost path-table lock
    var host := FsModuleHost(heap: heap, state: atomic.Spin[FsModuleState].New(st))
    if root_path.Len() > 0 {
        _ = host.InternNormalizedPath(root_path)
    }
    return host
}

/// Resets the module table and registers `root_path` (if non-empty) as `module_id = 1`.
export FsModuleHost.ResetRoot(&self, root_path: str) {
    {
        var g := self.state.Lock()
        defer g.Unlock()
        st := g.Mut()
        st.data.Clear()
        st.offs.Clear()
        st.lens.Clear()
    }
    if root_path.Len() > 0 {
        _ = self.InternNormalizedPath(root_path)
    }
}

/// Releases all heap storage owned by `self`.
export FsModuleHost.Close(self) {
    FsModuleHost(heap, state) := self
    alloc := heap.Alloc()
    FsModuleState(data, offs, lens) := state.Into()
    data.Free(alloc)
    offs.Free(alloc)
    lens.Free(alloc)
}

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

FsNormalizeInto(alloc: &Alloc, raw: str, out: mut HeapList[u8]): bool {
    out.Clear()
    bs := raw.AsBytes()
    if bs.Len() == 0 {
        return false
    }
    var prefix_len := 0
    var absolute := false
    if bs.Len() >= 2 && bs[1] == b':' {
        // Drive prefix (e.g. `F...` or `F:\...)
        prefix_len = 2
        if bs.Len() >= 3 && (bs[2] == b'/' || bs[2] == b'\\') {
            prefix_len = 3
            absolute = true
        }
    } else if bs[0] == b'/' || bs[0] == b'\\' {
        prefix_len = 1
        absolute = true
    }

    var seg_starts := HeapList[int].New(alloc)
    defer seg_starts.Free(alloc)
    var seg_lens := HeapList[int].New(alloc)
    defer seg_lens.Free(alloc)

    var i := prefix_len
    for i < bs.Len() {
        for i < bs.Len() && (bs[i] == b'/' || bs[i] == b'\\') {
            i += 1
        }
        if i >= bs.Len() {
            break
        }
        start := i
        for i < bs.Len() && bs[i] != b'/' && bs[i] != b'\\' {
            i += 1
        }
        slen := i - start
        if slen == 1 && bs[start] == b'.' {
            continue
        }
        if slen == 2 && bs[start] == b'.' && bs[start + 1] == b'.' {
            if seg_starts.Len() > 0 {
                last_s := seg_starts.Items()[seg_starts.Len() - 1]
                last_l := seg_lens.Items()[seg_lens.Len() - 1]
                if !(last_l == 2 && bs[last_s] == b'.' && bs[last_s + 1] == b'.') {
                    _ = seg_starts.Pop()
                    _ = seg_lens.Pop()
                    continue
                }
            }
            if absolute {
                continue
            }
        }
        seg_starts.Push(alloc, start) else { return false }
        seg_lens.Push(alloc, slen) else { return false }
    }

    if prefix_len >= 2 && bs[1] == b':' {
        out.Push(alloc, bs[0]) else { return false }
        out.Push(alloc, b':') else { return false }
        if absolute {
            out.Push(alloc, b'/') else { return false }
        }
    } else if absolute {
        out.Push(alloc, b'/') else { return false }
    }
    for k in 0..seg_starts.Len() {
        if k > 0 {
            out.Push(alloc, b'/') else { return false }
        }
        st := seg_starts.Items()[k]
        ln := seg_lens.Items()[k]
        out.Extend(alloc, bs[st..st + ln]) else { return false }
    }
    return out.Len() > 0
}

FsModuleHost.InternNormalizedPath(&self, raw: str): u32 {
    alloc := self.heap.Alloc()
    var norm := HeapList[u8].New(alloc)
    defer norm.Free(alloc)
    if !FsNormalizeInto(alloc, raw, mut norm) {
        return 0
    }
    needle := norm.Items()
    var g := self.state.Lock()
    defer g.Unlock()
    st := g.Mut()
    n := st.offs.Len()
    data := st.data.Items()
    offs := st.offs.Items()
    lens := st.lens.Items()
    for i in 0..n {
        off := Cast[int](offs[i])
        ln := Cast[int](lens[i])
        if ln == needle.Len() {
            var eq := true
            for j in 0..ln {
                if data[off + j] != needle[j] {
                    eq = false
                    break
                }
            }
            if eq {
                return Trunc[u32](Cast[u64](i + 1))
            }
        }
    }
    new_off := Trunc[u32](st.data.Len())
    st.data.Extend(alloc, needle) else { return 0 }
    st.offs.Push(alloc, new_off) else { return 0 }
    st.lens.Push(alloc, Trunc[u32](needle.Len())) else { return 0 }
    return Trunc[u32](Cast[u64](st.offs.Len()))
}

FsModuleHost.CopyPath(&self, mod_id: u32, a: &Arena): ?str from a {
    if mod_id == 0 {
        return none
    }
    idx := Cast[int](mod_id -% 1)
    var g := self.state.Lock()
    defer g.Unlock()
    st := g.Ref()
    if idx < 0 || idx >= st.offs.Len() {
        return none
    }
    off := Cast[int](st.offs.Items()[idx])
    ln := Cast[int](st.lens.Items()[idx])
    var buf := a.Slice[u8](ln) else { return none }
    data := st.data.Items()
    for j in 0..ln {
        buf[j] = data[off + j]
    }
    s := str.From(buf[..]) else { return none }
    return some(s)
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

FsReadSpecUtf8(env: mut runtime.Env, a: &Arena, v: word.Value): ?str from a {
    if !word.IsString(v) {
        return none
    }
    flat := env.s.Flatten(word.RefIndex(v)) else { return none }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else { return none }
    var buf := a.Slice[u8](Cast[int](span.len)) else { return none }
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[..])
    s := str.From(buf[..]) else { return none }
    return some(s)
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
    spec := FsReadSpecUtf8(env, &sc, spec_word) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid module specifier")
        return HostModuleStatus.Throw
    }
    if spec.Len() == 0 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Empty module specifier")
        return HostModuleStatus.Throw
    }
    host := href.Get[FsModuleHost]()
    var combined := spec
    if !FsIsAbsoluteSpec(spec) {
        ref_id := if referrer_id != 0 { referrer_id } else { u32(1) }
        ref_path := host.CopyPath(ref_id, &sc) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Cannot resolve relative module without referrer")
            return HostModuleStatus.Throw
        }
        base_dir := FsParentDir(ref_path)
        combined = if base_dir.Len() == 0 {
            spec
        } else if base_dir == "/" {
            sc.Fmt("/{s}", (s: spec)) else { return HostModuleStatus.Unsupported }
        } else {
            sc.Fmt("{d}/{s}", (d: base_dir, s: spec)) else { return HostModuleStatus.Unsupported }
        }
    }
    id := host.InternNormalizedPath(combined)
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
    path := host.CopyPath(module_id, &sc) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Unknown module id")
        return HostModuleStatus.Throw
    }
    raw := fs.ReadText(&sc, io, path) else {
        label := runtime.DisplaySourceName(path)
        msg := sc.Fmt("Cannot read imported module file '{file}'", (file: label)) else {
            return HostModuleStatus.Unsupported
        }
        _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, msg)
        return HostModuleStatus.Throw
    }
    payload.name.Extend(path.AsBytes()) else { return HostModuleStatus.Unsupported }
    payload.bytes.Extend(raw.AsBytes()) else { return HostModuleStatus.Unsupported }
    if path.EndsWith(".json") || path.EndsWith(".JSON") {
        payload.kind = HostModuleKind.Json
    } else if path.EndsWith(".tsx") || path.EndsWith(".mtsx") || path.EndsWith(".jsx") || path.EndsWith(".mjsx") {
        payload.kind = HostModuleKind.Tsx
    } else if path.EndsWith(".ts") || path.EndsWith(".mts") {
        payload.kind = HostModuleKind.Ts
    } else {
        payload.kind = HostModuleKind.Js
    }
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
    path := host.CopyPath(module_id, &sc) else { return HostModuleStatus.Ok }
    url_txt := if path.StartsWith("/") {
        sc.Fmt("file://{p}", (p: path)) else { return HostModuleStatus.Unsupported }
    } else {
        sc.Fmt("file:///{p}", (p: path)) else { return HostModuleStatus.Unsupported }
    }
    t := runtime.ReserveTopWith(env, &[meta_obj]) else { return HostModuleStatus.Unsupported }
    defer runtime.Release(env, t)
    url_atom := env.s.InternBytes(env.atoms, "url".AsBytes()) else { return HostModuleStatus.Unsupported }
    url_idx := env.s.NewFlat(url_txt.AsBytes()) else { return HostModuleStatus.Unsupported }
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), url_atom, word.EncodeStringUnchecked(url_idx))
    return HostModuleStatus.Ok
}
