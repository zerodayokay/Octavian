import lumen
import lumen.verify
import prism
import prism.ts

// Offline JS/TS/JSX/TSX compilation to verified `"LUMA"` binary envelopes with optional embedded
// `"VXTS"` TypeSummary payloads and cross-file `VxTypeSummaryIndex` resolution.

const LumaAsciiCaseDelta: u8 = 32

// Offline RecordSink collecting generated CodeRecords and capture lists for offline LV1-LV15 verification.
view struct OfflineVerifySink {
    a: &Arena
    recs: List[lumen.CodeRecord]
    cap_end: List[u32]
    caps: List[lumen.CaptureDesc]
}

impl lumen.RecordSink for OfflineVerifySink {
    Make(mut self, rec: &lumen.CodeRecord): lumen.LumenError!u32 {
        raw := try lumen.WriteImage(self.a, rec)
        copy := try lumen.ReadImage(self.a, raw)
        idx := Trunc[u32](Cast[u64](self.recs.Len()))
        try self.recs.Push(copy)
        for c in rec.captures.Items() {
            try self.caps.Push(c)
        }
        try self.cap_end.Push(Trunc[u32](Cast[u64](self.caps.Len())))
        return idx
    }
}

impl verify.ChildCaptures for OfflineVerifySink {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        at := Cast[int](fn_index)
        end := self.cap_end.Items()
        if at >= end.Len() {
            return none
        }
        start := if at == 0 { 0 } else { Cast[int](end[at - 1]) }
        return some(self.caps.Items()[start..Cast[int](end[at])])
    }
}

HasSuffixCI(name: str, ext: str): bool {
    nb := name.AsBytes()
    eb := ext.AsBytes()
    if nb.Len() < eb.Len() {
        return false
    }
    off := nb.Len() - eb.Len()
    for i in 0..eb.Len() {
        var c := nb[off + i]
        if c >= b'A' && c <= b'Z' {
            c = c + LumaAsciiCaseDelta
        }
        if c != eb[i] {
            return false
        }
    }
    return true
}

ResolveLumaSourceKind(name: str, is_module: bool): (kind: prism.SourceKind, goal: prism.ParseGoal) {
    is_tsx := HasSuffixCI(name, ".tsx") || HasSuffixCI(name, ".mtsx") || HasSuffixCI(name, ".jsx") || HasSuffixCI(name, ".mjsx")
    is_ts := HasSuffixCI(name, ".ts") || HasSuffixCI(name, ".mts") || HasSuffixCI(name, ".cts")
    if is_module || HasSuffixCI(name, ".mtsx") || HasSuffixCI(name, ".mjsx") || HasSuffixCI(name, ".mts") || HasSuffixCI(name, ".mjs") {
        kind := if is_tsx {
            prism.SourceKind.TsxModule
        } else if is_ts {
            prism.SourceKind.TypeScriptModule
        } else {
            prism.SourceKind.Module
        }
        return (kind: kind, goal: prism.ParseGoal.ModuleGoal)
    }
    kind := if is_tsx {
        prism.SourceKind.Tsx
    } else if is_ts {
        prism.SourceKind.TypeScript
    } else {
        prism.SourceKind.Script
    }
    return (kind: kind, goal: prism.ParseGoal.ScriptGoal)
}

BuildOfflineAtomMap(a: &Arena, unit: &prism.ParseUnit): OutOfMemory!(map: lumen.AtomMap, lookup: MapAtomLookup) from a {
    var ab := AtomTableBuilder.New(a)
    n := unit.atoms.Count()
    ids := try a.Slice[u32](n)
    if n > 0 {
        ids[0] = lumen.ImageNoAtom
    }
    for i in 1..n {
        pa := Trunc[u32](Cast[u64](i))
        ids[i] = (try ab.InternBytes(unit.atoms.Name(pa).AsBytes())) +% 1
    }
    lits := unit.lits.strings.Items()
    strings := try a.Slice[u32](lits.Len())
    for i in 0..lits.Len() {
        strings[i] = (try ab.InternBytes(lits[i].cooked)) +% 1
    }
    qs := unit.lits.quasis.Items()
    quasis := try a.Slice[u32](qs.Len())
    for i in 0..qs.Len() {
        quasis[i] = lumen.ImageNoAtom
        if c := qs[i].cooked {
            quasis[i] = (try ab.InternBytes(c)) +% 1
        }
    }
    length_id := (try ab.InternBytes("length".AsBytes())) +% 1
    proto_id := (try ab.InternBytes("prototype".AsBytes())) +% 1
    done_id := (try ab.InternBytes("done".AsBytes())) +% 1
    value_id := (try ab.InternBytes("value".AsBytes())) +% 1
    throw_id := (try ab.InternBytes("throw".AsBytes())) +% 1
    return_id := (try ab.InternBytes("return".AsBytes())) +% 1
    default_id := (try ab.InternBytes("default".AsBytes())) +% 1
    map := lumen.AtomMap(
        ids: ids[..],
        strings: strings[..],
        quasis: quasis[..],
        length: length_id,
        prototype: proto_id,
        done: done_id,
        value: value_id,
        throw_atom: throw_id,
        return_atom: return_id,
        default_atom: default_id,
    )
    lookup := try MapAtomLookup.FromUnit(a, unit, &map)
    return (map: map, lookup: lookup)
}

CompileToLumaInternal(
    a: &Arena,
    source_name: str,
    src: str,
    is_module: bool,
    jsx: ts.JsxOptions,
    velox_schema_lowering: bool,
    type_index: ?&prism.VxTypeSummaryIndex,
    build: &BuildId,
    intrinsic_limit: u32,
): LumaError![]u8 from a {
    sk := ResolveLumaSourceKind(source_name, is_module)
    var parse_opts := prism.ParseOptions.Default()
    parse_opts.jsx = jsx
    parse_opts.velox_schema_lowering = velox_schema_lowering
    parse_opts.vx_type_index = type_index
    parse_opts.vx_module_id = source_name
    kept := a.Dup(source_name) else { fail LumaError(kind: LumaErrorKind.OutOfMemory) }
    psrc := prism.Source.FromStr(a, kept, src, sk.kind, sk.goal) else err {
        return match err {
            OutOfMemory { fail LumaError(kind: LumaErrorKind.OutOfMemory) }
            _ { fail LumaError(kind: LumaErrorKind.ParseFailed) }
        }
    }
    unit := prism.ParseSource(a, psrc, parse_opts) else err {
        return match err {
            OutOfMemory { fail LumaError(kind: LumaErrorKind.OutOfMemory) }
            _ { fail LumaError(kind: LumaErrorKind.ParseFailed) }
        }
    }
    if unit.canonical_error.IsSome() {
        fail LumaError(kind: LumaErrorKind.ParseFailed)
    }
    built_atoms := BuildOfflineAtomMap(a, &unit) else {
        fail LumaError(kind: LumaErrorKind.OutOfMemory)
    }
    key := KeyOf(src.AsBytes(), sk.kind, sk.goal, &parse_opts, build)
    inner_sink := OfflineVerifySink(
        a: a,
        recs: List[lumen.CodeRecord].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
    var writer := AtomEntryWriter[OfflineVerifySink, MapAtomLookup].New(a, inner_sink, &built_atoms.lookup) else {
        fail LumaError(kind: LumaErrorKind.OutOfMemory)
    }

    if sk.goal == prism.ParseGoal.ModuleGoal {
        cm := lumen.GenerateModuleWith(a, &unit, mut writer, &built_atoms.map) else err {
            return match err {
                OutOfMemory { fail LumaError(kind: LumaErrorKind.OutOfMemory) }
                _ { fail LumaError(kind: LumaErrorKind.CompileFailed) }
            }
        }
        (entry: sealed_opt, inner: sink) := writer.SealModuleWithVxts(&cm, &key, build, unit.vx_type_summary)
        limits := verify.Limits(
            intrinsics: intrinsic_limit,
            runtime_fns: 0,
            messages: lumen.MessageCount,
            module_vars: cm.module_var_count,
        )
        var v := verify.Verifier.New(a)
        for i in 0..sink.recs.Len() {
            verify.Verify(mut v, &sink.recs.Items()[i], &limits, &sink) else err {
                return match err {
                    OutOfMemory { fail LumaError(kind: LumaErrorKind.OutOfMemory) }
                    _ { fail LumaError(kind: LumaErrorKind.VerifyFailed) }
                }
            }
        }
        sealed := sealed_opt else { fail LumaError(kind: LumaErrorKind.OutOfMemory) }
        out := a.Slice[u8](sealed.Len()) else { fail LumaError(kind: LumaErrorKind.OutOfMemory) }
        if sealed.Len() > 0 {
            out.CopyFrom(sealed)
        }
        return out[..]
    }

    fn_idx := lumen.GenerateScriptWith(a, &unit, mut writer, &built_atoms.map) else err {
        return match err {
            OutOfMemory { fail LumaError(kind: LumaErrorKind.OutOfMemory) }
            _ { fail LumaError(kind: LumaErrorKind.CompileFailed) }
        }
    }
    (entry: sealed_opt, inner: sink) := writer.Seal(fn_idx, &key, build)
    limits := verify.Limits(
        intrinsics: intrinsic_limit,
        runtime_fns: 0,
        messages: lumen.MessageCount,
        module_vars: 0,
    )
    var v := verify.Verifier.New(a)
    for i in 0..sink.recs.Len() {
        verify.Verify(mut v, &sink.recs.Items()[i], &limits, &sink) else err {
            return match err {
                OutOfMemory { fail LumaError(kind: LumaErrorKind.OutOfMemory) }
                _ { fail LumaError(kind: LumaErrorKind.VerifyFailed) }
            }
        }
    }
    sealed := sealed_opt else { fail LumaError(kind: LumaErrorKind.OutOfMemory) }
    out := a.Slice[u8](sealed.Len()) else { fail LumaError(kind: LumaErrorKind.OutOfMemory) }
    if sealed.Len() > 0 {
        out.CopyFrom(sealed)
    }
    return out[..]
}

/// Compiles JS/TS/JSX/TSX source text offline (without creating an Engine or Cluster) into a
/// deterministic, verified, BLAKE3-authenticated `"LUMA"` binary cache envelope.
export CompileToLumaWithBuild(
    a: &Arena,
    source_name: str,
    src: str,
    is_module: bool,
    jsx: ts.JsxOptions,
    build: &BuildId,
    intrinsic_limit: u32,
): LumaError![]u8 from a {
    return try CompileToLumaInternal(a, source_name, src, is_module, jsx, false, none, build, intrinsic_limit)
}

/// Like `CompileToLumaWithBuild`, with opt-in Phase-A/B Velox schema lowering and embedded `"VXTS"` summary.
export CompileToLumaWithSchemaLowering(
    a: &Arena,
    source_name: str,
    src: str,
    is_module: bool,
    jsx: ts.JsxOptions,
    velox_schema_lowering: bool,
    build: &BuildId,
    intrinsic_limit: u32,
): LumaError![]u8 from a {
    return try CompileToLumaInternal(a, source_name, src, is_module, jsx, velox_schema_lowering, none, build, intrinsic_limit)
}

/// Like `CompileToLumaWithSchemaLowering(..., true)`, resolving cross-file `import type` bindings
/// inside `schema<T>()` and `route.*<Req, Res>(...)` against pre-built `index`.
export CompileToLumaWithTypeIndex(
    a: &Arena,
    source_name: str,
    src: str,
    is_module: bool,
    jsx: ts.JsxOptions,
    index: &prism.VxTypeSummaryIndex,
    build: &BuildId,
    intrinsic_limit: u32,
): LumaError![]u8 from a {
    return try CompileToLumaInternal(a, source_name, src, is_module, jsx, true, some(index), build, intrinsic_limit)
}
