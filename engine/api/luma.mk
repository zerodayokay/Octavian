// Public `"LUMA"` module-level bytecode cache API.

import oct_exec.runtime
import oct_front.lumen.cache
import oct_front.prism
import oct_object.realm

/// Magic tag `"LUMA"` (`0x414D_554C`) for portable Octavian bytecode cache envelopes.
export const LumaMagic: u32 = cache.LumaMagic

/// Version word marking a module-level `"LUMA"` envelope carrying serialized `CompiledModule` metadata.
export const LumaModuleVersion: u32 = cache.LumaModuleVersion

/// Re-exported failure kind for `"LUMA"` offline compilation and G1 verification.
export type LumaErrorKind = cache.LumaErrorKind

/// Re-exported error returned by `CompileToLuma` / `VerifyLuma` / `Inside.EvalLuma` / `Inside.LoadLumaModule`.
export type LumaError = cache.LumaError

/// Re-exported `LumaError.diag`: where and why a compile failed on its source (`ParseFailed`, `CompileFailed`).
/// Print it as `{ModuleName()}:{line}:{column}: {message}`; `line` is 0 when there is no position.
export type LumaDiagnostic = cache.LumaDiagnostic

/// Re-exported diagnostic of a `LumaError` that says nothing about the source.
export const LumaNoDiagnostic: LumaDiagnostic = cache.LumaNoDiagnostic

/// Re-exported most bytes of a source name a `LumaDiagnostic` keeps.
export const LumaDiagNameBytes: int = cache.LumaDiagNameBytes

/// Re-exported verified `"LUMA"` binary header metadata.
export type LumaHeader = cache.LumaHeader

/// Combined error set returned by `Inside.EvalLuma` and `Inside.LoadLumaModule`.
export type LumaEvalError = LumaError | EvalError

/// Compiles JS/TS/JSX/TSX source text offline (without creating an Engine or Cluster) into a
/// deterministic `"LUMA"` envelope with a BLAKE3 checksum. Verify the source separately.
export CompileToLuma(a: &Arena, source_name: str, src: str, is_module: bool, jsx: JsxOptions): LumaError![]u8 from a {
    build := runtime.DefaultCacheBuildId()
    return try cache.CompileToLumaWithBuild(a, source_name, src, is_module, jsx, &build, realm.IntrinsicCount)
}

/// Like `CompileToLuma`, with opt-in Phase-A Velox `schema<T>()` / `route.*<Req, Res>` lowering.
export CompileToLumaWithSchemaLowering(
    a: &Arena,
    source_name: str,
    src: str,
    is_module: bool,
    jsx: JsxOptions,
    velox_schema_lowering: bool,
): LumaError![]u8 from a {
    build := runtime.DefaultCacheBuildId()
    return try cache.CompileToLumaWithSchemaLowering(a, source_name, src, is_module, jsx, velox_schema_lowering, &build, realm.IntrinsicCount)
}

/// Re-exported error union returned by `CompileTsSchemaToVxsp` / `CompileTsSchemaToVxspBase64` / `CompileTsSchemaToVxspWithIndex`.
export type VxspError = prism.VxspError

/// Re-exported failure kind for decoding or registering `"VXTS"` v1 TypeScript type summaries.
export type VxtsErrorKind = prism.VxtsErrorKind

/// Re-exported error returned when validating or decoding `"VXTS"` v1 TypeSummary bytes.
export type VxtsError = prism.VxtsError

/// Re-exported offline cross-file TypeScript `"VXTS"` TypeSummary index builder.
export type TypeSummaryIndex = prism.VxTypeSummaryIndex

/// Re-exported immutable TypeSummary index, made once by `TypeSummaryIndex.Freeze`. It is `Share`: compiles on many
/// threads can read one at once, through `CompileToLumaWithFrozenIndex` or a per-compile `TypeSummaryIndex.Over`.
export type FrozenTypeSummaryIndex = prism.VxFrozenTypeSummaryIndex

/// Extracts the optional verified `"VXTS"` v1 TypeScript type summary slice embedded inside a
/// `"LUMA"` module envelope (`none` for scripts or modules without embedded type exports).
export ExtractLumaTypeSummary(bytes: []u8): LumaError!?[]u8 from bytes {
    return try cache.ExtractLumaTypeSummary(bytes)
}

/// Parses TypeScript module `ts_source` (without lowering `schema<T>()` calls) and returns its
/// portable `"VXTS"` v1 TypeSummary bytes (or empty `[]u8` if it exports no types or re-exports).
export ExtractTsTypeSummary(a: &Arena, ts_source: str, is_tsx: bool): VxspError![]u8 from a {
    return try prism.ExtractTsTypeSummary(a, ts_source, is_tsx)
}

/// Like `CompileToLumaWithSchemaLowering(..., true)`, resolving cross-file `import type` bindings
/// inside `schema<T>()` and `route.*<Req, Res>(...)` against pre-built `index`.
export CompileToLumaWithTypeIndex(
    a: &Arena,
    source_name: str,
    src: str,
    is_module: bool,
    jsx: JsxOptions,
    index: &TypeSummaryIndex,
): LumaError![]u8 from a {
    build := runtime.DefaultCacheBuildId()
    return try cache.CompileToLumaWithTypeIndex(a, source_name, src, is_module, jsx, index, &build, realm.IntrinsicCount)
}

/// `CompileToLumaWithTypeIndex` against frozen `index`: the same bytes as against the builder it was frozen from.
/// Many threads may compile against one `index` at once; each call reads it and writes only to its own `a`.
export CompileToLumaWithFrozenIndex(
    a: &Arena,
    source_name: str,
    src: str,
    is_module: bool,
    jsx: JsxOptions,
    index: &FrozenTypeSummaryIndex,
): LumaError![]u8 from a {
    over := TypeSummaryIndex.Over(a, index)
    return try CompileToLumaWithTypeIndex(a, source_name, src, is_module, jsx, &over)
}

/// Compiles TypeScript type expression `type_name` (against same-file `interface` / `type` declarations
/// in `ts_source`) directly into deterministic `"VXSP"` v1 binary `ShapePlan` bytes.
export CompileTsSchemaToVxsp(a: &Arena, ts_source: str, type_name: str): VxspError![]u8 from a {
    return try prism.LowerTsSchemaToVxsp(a, ts_source, type_name)
}

/// Compiles TypeScript type expression `type_name` against `ts_source` and cross-file `import type`
/// bindings resolved via `index` relative to `source_name` into deterministic `"VXSP"` v1 bytes.
export CompileTsSchemaToVxspWithIndex(
    a: &Arena,
    source_name: str,
    ts_source: str,
    type_name: str,
    index: &TypeSummaryIndex,
): VxspError![]u8 from a {
    return try prism.LowerTsSchemaToVxspWithIndex(a, source_name, ts_source, type_name, index)
}

/// Compiles TypeScript type expression `type_name` against `ts_source` directly into Base64-encoded
/// `"VXSP"` v1 binary `ShapePlan` bytes.
export CompileTsSchemaToVxspBase64(a: &Arena, ts_source: str, type_name: str): VxspError!str from a {
    return try prism.LowerTsSchemaToVxspBase64(a, ts_source, type_name)
}

/// Verifies a `"LUMA"` binary cache envelope's header, version, build id, BLAKE3 checksum, length
/// table, atom table, and module metadata framing.
export VerifyLuma(bytes: []u8): LumaError!LumaHeader {
    build := runtime.DefaultCacheBuildId()
    return try cache.VerifyLumaWithBuild(bytes, some(&build))
}

/// Loads, LV1-LV15 verifies, and evaluates a precompiled `"LUMA"` binary envelope in this agent
/// (classic script returns its completion value; module returns its `InstanceModuleNamespace`).
export Inside.EvalLuma(mut self, bytes: []u8): LumaEvalError!Value {
    build := runtime.DefaultCacheBuildId()
    return try runtime.EvalLuma(mut self.env, &self.code, self.a, bytes, &build)
}

/// Load and evaluate a verified module envelope. Use 0 for anonymous input
/// or the host's resolved ID for cyclic imports. Script envelopes are rejected.
export Inside.LoadLumaModule(mut self, bytes: []u8, mod_id: u32): LumaEvalError!Value {
    build := runtime.DefaultCacheBuildId()
    return try runtime.LoadLumaModule(mut self.env, &self.code, self.a, bytes, &build, mod_id)
}
