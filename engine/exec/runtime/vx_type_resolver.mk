import oct_front.lumen.cache
import oct_front.prism
import oct_heap.word
import std.simd

// Live `HostModuleHooks`-backed lazy `prism.VxTypeResolver` for cross-file `import type`
// inside `schema<T>()` and `route.*<Req, Res>(...)` with zero pre-built index.
// Zero `unsafe`, bounded by `VxLiveMaxModules`, memoized per parse session.

const VxLiveAnonRootId: str = "#root"
const VxLiveModIdPrefix: str = "#mod:"
const VxLiveModIdPrefixLen: int = 5
const VxLiveMaxModules: int = 256
const VxLiveDigit0: u8 = 0x30
const VxLiveDigit9: u8 = 0x39
const VxLiveRadix10: u64 = 10
const VxLiveMaxU32: u64 = 0xFFFF_FFFF

FormatLiveModId(a: &Arena, mod_id: u32): OutOfMemory!str from a {
    return try a.Fmt("#mod:{id}", (id: mod_id))
}

ParseLiveModId(s: str, default_id: u32): ?u32 {
    if s == VxLiveAnonRootId {
        return some(default_id)
    }
    if !s.StartsWith(VxLiveModIdPrefix) {
        return none
    }
    bs := s.AsBytes()
    if bs.Len() <= VxLiveModIdPrefixLen {
        return none
    }
    var acc: u64 = 0
    for i in VxLiveModIdPrefixLen..bs.Len() {
        c := bs[i]
        if c < VxLiveDigit0 || c > VxLiveDigit9 {
            return none
        }
        acc = acc * VxLiveRadix10 + u64(c - VxLiveDigit0)
        if acc > VxLiveMaxU32 {
            return none
        }
    }
    return some(Trunc[u32](acc))
}

struct LiveVxtsCacheEntry {
    mod_id: u32
    off: int
    len: int
    has_vxts: bool
}

struct LiveResolveCacheEntry {
    referrer_id: u32
    spec_off: int
    spec_len: int
    target_id: u32
}

mut view struct LiveVxTypeResolver {
    env: mut Env
    a: &Arena
    root_mod_id: u32
    hash_key: HashKey
    stack_limit: u64
    stack_reserve: uint
    vxts_buf: List[u8]
    vxts_cache: List[LiveVxtsCacheEntry]
    spec_buf: List[u8]
    resolve_cache: List[LiveResolveCacheEntry]
    loaded_count: int
    terminated: bool
}

LiveVxTypeResolver.New(
    env: mut Env,
    a: &Arena,
    root_mod_id: u32,
    hash_key: HashKey,
    stack_limit: u64,
    stack_reserve: uint,
): LiveVxTypeResolver from env, a {
    return LiveVxTypeResolver(
        env: env,
        a: a,
        root_mod_id: root_mod_id,
        hash_key: hash_key,
        stack_limit: stack_limit,
        stack_reserve: stack_reserve,
        vxts_buf: List[u8].New(a),
        vxts_cache: List[LiveVxtsCacheEntry].New(a),
        spec_buf: List[u8].New(a),
        resolve_cache: List[LiveResolveCacheEntry].New(a),
        loaded_count: 0,
        terminated: false,
    )
}

impl prism.VxTypeResolver for LiveVxTypeResolver {
    ResolveModuleId(mut self, a: &Arena, referrer_id: str, specifier: str): OutOfMemory!?str from a {
        if self.terminated || specifier.Len() == 0 {
            return none
        }
        ref_u32 := ParseLiveModId(referrer_id, self.root_mod_id) else {
            return none
        }
        sbytes := specifier.AsBytes()
        sb := self.spec_buf.Items()
        for rc in self.resolve_cache.Items() {
            if rc.referrer_id == ref_u32 && rc.spec_len == sbytes.Len() &&
                simd.Equal(sb[rc.spec_off..rc.spec_off + rc.spec_len], sbytes) {
                return some(try FormatLiveModId(a, rc.target_id))
            }
        }
        mh := self.env.module_hooks else {
            return none
        }
        res_fn := mh.resolve_module else {
            return none
        }
        spec_atom := self.env.s.InternBytes(self.env.atoms, sbytes) else {
            fail OutOfMemory
        }
        var out_id: u32 = 0
        st := res_fn(mh.host, mh.ctx, mut *self.env, ref_u32, word.EncodeStringUnchecked(spec_atom), word.Undefined, mut out_id)
        if st == HostModuleStatus.Terminate {
            self.terminated = true
            return none
        }
        if st == HostModuleStatus.Throw {
            self.env.s.agent_cx.pending = word.Undefined
            return none
        }
        if st != HostModuleStatus.Ok {
            return none
        }
        spec_off := self.spec_buf.Len()
        try self.spec_buf.Extend(sbytes)
        try self.resolve_cache.Push(LiveResolveCacheEntry(
            referrer_id: ref_u32,
            spec_off: spec_off,
            spec_len: sbytes.Len(),
            target_id: out_id,
        ))
        return some(try FormatLiveModId(a, out_id))
    }

    LoadTypeSummary(mut self, a: &Arena, module_id: str): OutOfMemory!?prism.VxTypeSummary from a {
        if self.terminated {
            return none
        }
        mid := ParseLiveModId(module_id, self.root_mod_id) else {
            return none
        }
        ab := self.vxts_buf.Items()
        for ce in self.vxts_cache.Items() {
            if ce.mod_id == mid {
                if !ce.has_vxts {
                    return some(prism.VxTypeSummary.Empty())
                }
                dec := prism.DecodeVxts(a, ab[ce.off..ce.off + ce.len]) else err {
                    return match err {
                        prism.VxtsError(kind) {
                            if kind == prism.VxtsErrorKind.OutOfMemory { fail OutOfMemory }
                            none
                        }
                    }
                }
                return some(dec)
            }
        }
        if self.loaded_count >= VxLiveMaxModules {
            return none
        }
        mh := self.env.module_hooks else {
            return none
        }
        load_fn := mh.load_module else {
            return none
        }
        var sc := try self.a.Sub()
        defer sc.Free()
        var src_buf := List[u8].New(&sc)
        var mod_kind: u8 = HostModuleKindJs
        st := load_fn(mh.host, mh.ctx, mut *self.env, mid, mut src_buf, mut mod_kind)
        if st == HostModuleStatus.Terminate {
            self.terminated = true
            return none
        }
        if st == HostModuleStatus.Throw {
            self.env.s.agent_cx.pending = word.Undefined
            return none
        }
        if st != HostModuleStatus.Ok {
            return none
        }
        self.loaded_count += 1

        if mod_kind == HostModuleKindLuma {
            vxts_opt := cache.ExtractLumaTypeSummary(src_buf.Items()) else {
                return none
            }
            if raw := vxts_opt {
                off := self.vxts_buf.Len()
                try self.vxts_buf.Extend(raw)
                try self.vxts_cache.Push(LiveVxtsCacheEntry(mod_id: mid, off: off, len: raw.Len(), has_vxts: true))
                dec := prism.DecodeVxts(a, raw) else err {
                    return match err {
                        prism.VxtsError(kind) {
                            if kind == prism.VxtsErrorKind.OutOfMemory { fail OutOfMemory }
                            none
                        }
                    }
                }
                return some(dec)
            }
            try self.vxts_cache.Push(LiveVxtsCacheEntry(mod_id: mid, off: 0, len: 0, has_vxts: false))
            return some(prism.VxTypeSummary.Empty())
        }

        if mod_kind == HostModuleKindTs || mod_kind == HostModuleKindTsx {
            text := str.From(src_buf.Items()) else {
                return none
            }
            raw := prism.ExtractTsTypeSummaryWithOptions(
                &sc,
                text,
                mod_kind == HostModuleKindTsx,
                self.hash_key,
                self.stack_limit,
                self.stack_reserve,
            ) else err {
                return match err {
                    OutOfMemory { fail OutOfMemory }
                    _ { none }
                }
            }
            if raw.Len() == 0 {
                try self.vxts_cache.Push(LiveVxtsCacheEntry(mod_id: mid, off: 0, len: 0, has_vxts: false))
                return some(prism.VxTypeSummary.Empty())
            }
            off := self.vxts_buf.Len()
            try self.vxts_buf.Extend(raw)
            try self.vxts_cache.Push(LiveVxtsCacheEntry(mod_id: mid, off: off, len: raw.Len(), has_vxts: true))
            dec := prism.DecodeVxts(a, raw) else err {
                return match err {
                    prism.VxtsError(kind) {
                        if kind == prism.VxtsErrorKind.OutOfMemory { fail OutOfMemory }
                        none
                    }
                }
            }
            return some(dec)
        }

        try self.vxts_cache.Push(LiveVxtsCacheEntry(mod_id: mid, off: 0, len: 0, has_vxts: false))
        return some(prism.VxTypeSummary.Empty())
    }
}

enum LiveVxParseStatus: u8 {
    Ok
    ParseErr
    OtherSyntaxErr
    Terminated
}

// Scoped helper so `LiveVxTypeResolver`'s exclusive loan of `env` ends cleanly before throwing JS errors.
ParseModuleWithLiveResolver(
    env: mut Env,
    a: &Arena,
    src: prism.Source into a,
    opts: prism.ParseOptions,
    mod_id: u32,
): OutOfMemory!(unit: ?prism.ParseUnit, status: LiveVxParseStatus, err_kind: prism.ParseErrorKind, pos: u32) from a, src {
    var res_arena := try a.Sub()
    defer res_arena.Free()
    var resolver := LiveVxTypeResolver.New(env, &res_arena, mod_id, opts.hash_key, opts.stack_limit, opts.stack_reserve)
    unit := prism.ParseSourceWithTypeResolver(a, src, opts, mut resolver) else err {
        if resolver.terminated {
            return (unit: none, status: LiveVxParseStatus.Terminated, err_kind: prism.ParseErrorKind.UnexpectedToken, pos: 0)
        }
        return match err {
            OutOfMemory { fail OutOfMemory }
            prism.ParseError(kind: pk, pos, phase: _) {
                (unit: none, status: LiveVxParseStatus.ParseErr, err_kind: pk, pos: pos)
            }
            _ {
                (unit: none, status: LiveVxParseStatus.OtherSyntaxErr, err_kind: prism.ParseErrorKind.UnexpectedToken, pos: 0)
            }
        }
    }
    if resolver.terminated {
        return (unit: none, status: LiveVxParseStatus.Terminated, err_kind: prism.ParseErrorKind.UnexpectedToken, pos: 0)
    }
    return (unit: some(unit), status: LiveVxParseStatus.Ok, err_kind: prism.ParseErrorKind.UnexpectedToken, pos: 0)
}

// Parses an ES/TypeScript module under `(kind, parse_opts, mod_id)`, wiring a lazy `HostModuleHooks`-backed
// `LiveVxTypeResolver` whenever `velox_schema_lowering == true` on a TypeScript module.
ParseModuleSourceChecked(
    env: mut Env,
    a: &Arena,
    name: str,
    text: str,
    kind: prism.SourceKind,
    parse_opts: &prism.ParseOptions,
    mod_id: u32,
): ScriptError!prism.ParseUnit from a {
    if !parse_opts.velox_schema_lowering || !kind.IsTypeScript() || env.module_hooks.IsNone() || parse_opts.vx_type_index.IsSome() {
        return try ParseSourceChecked(env, a, name, text, kind, prism.ParseGoal.ModuleGoal, parse_opts)
    }
    kept := try a.Fmt("{n}", (n: name))
    src := prism.Source.FromStr(a, kept, text, kind, prism.ParseGoal.ModuleGoal) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            _ {
                _ = ThrowIn(env, ErrorKind.RangeError, "Source text exceeds maximum length")
                fail ScriptThrow(phase: Phase.Parse)
            }
        }
    }
    var opts := *parse_opts
    opts.vx_module_id = if mod_id == 0 { try a.Dup(VxLiveAnonRootId) } else { try FormatLiveModId(a, mod_id) }
    (unit: unit_opt, status, err_kind, pos) := try ParseModuleWithLiveResolver(env, a, src, opts, mod_id)
    match status {
        .Terminated { fail ScriptTerminated }
        .ParseErr {
            try ThrowEarly(env, a, &src, err_kind, pos)
            fail ScriptThrow(phase: Phase.Parse)
        }
        .OtherSyntaxErr {
            _ = ThrowIn(env, ErrorKind.SyntaxError, "Invalid or unexpected token")
            fail ScriptThrow(phase: Phase.Parse)
        }
        .Ok {}
    }
    unit := unit_opt else {
        fail ScriptThrow(phase: Phase.Parse)
    }
    if d := unit.canonical_error {
        try ThrowEarly(env, a, &src, d.kind, d.pos)
        fail ScriptThrow(phase: Phase.Parse)
    }
    return unit
}
