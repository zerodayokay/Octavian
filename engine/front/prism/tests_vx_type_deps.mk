// Why: `ParseUnit.vx_type_deps` is the only part of a type index a LUMA cache key covers, so it must change with
// every answer the lowering relies on and with nothing else.
// What: Tests of the digest `ParseSource` records through `ParseOptions.vx_type_index`.
// How: Parses the same module against indexes that differ in a consulted, an unconsulted and an unrelated summary.

import std.simd

const DepsApp: str = "/app.ts"
const DepsTypesSrc: str = "export interface T { a: string }"
const DepsTypesV2Src: str = "export interface T { a: string; z: number }"
const DepsUnusedSrc: str = "export interface U { b: number }"
const DepsUnusedV2Src: str = "export interface U { b: number; y: string }"
const DepsOtherSrc: str = "export interface Unrelated { c: boolean }"
const DepsLowerSrc: str = "import type { T } from \"./t.ts\"; import type { U } from \"./u.ts\"; function schema(d) { return d; } export const s = schema<T>();"
const DepsPlainSrc: str = "import type { T } from \"./t.ts\"; export const n: number = 1;"
const DepsLocalSrc: str = "interface L { x: string } function schema(d) { return d; } export const s = schema<L>();"

// The `vx_type_deps` of `src` parsed as `DepsApp` against `t.ts`, `u.ts` and (with `other`) an unrelated summary;
// a parse error fails.
DepsOf(a: &Arena, src: str, t_src: str, u_src: str, other: bool): VxspError!VxTypeDeps {
    var idx := VxTypeSummaryIndex.New(a)
    try idx.AddSource("/t.ts", t_src, false)
    try idx.AddSource("/u.ts", u_src, false)
    if other {
        try idx.AddSource("/other.ts", DepsOtherSrc, false)
    }
    return try DepsIn(a, src, &idx)
}

// The `vx_type_deps` of `src` parsed as `DepsApp` against `idx`; a parse error fails.
DepsIn(a: &Arena, src: str, idx: &VxTypeSummaryIndex): VxspError!VxTypeDeps {
    psrc := try Source.FromStr(a, DepsApp, src, SourceKind.TypeScriptModule, ParseGoal.ModuleGoal)
    var opts := ParseOptions.Default()
    opts.velox_schema_lowering = true
    opts.vx_type_index = some(idx)
    opts.vx_module_id = DepsApp
    unit := try ParseSource(a, psrc, opts)
    if d := unit.canonical_error {
        fail ParseError(kind: d.kind, pos: d.pos, phase: d.phase)
    }
    return unit.vx_type_deps
}

test "vx_type_deps covers what the lowering read from the index and nothing else" (sys: &System) {
    a := sys.arena
    none_read := DepsOf(a, DepsPlainSrc, DepsTypesSrc, DepsUnusedSrc, true).Must()
    Assert(simd.Equal(&none_read, &VxNoTypeDeps))

    base := DepsOf(a, DepsLowerSrc, DepsTypesSrc, DepsUnusedSrc, false).Must()
    Assert(!simd.Equal(&base, &VxNoTypeDeps))
    with_other := DepsOf(a, DepsLowerSrc, DepsTypesSrc, DepsUnusedSrc, true).Must()
    Assert(simd.Equal(&base, &with_other))
    unused_changed := DepsOf(a, DepsLowerSrc, DepsTypesSrc, DepsUnusedV2Src, true).Must()
    Assert(simd.Equal(&base, &unused_changed))
    used_changed := DepsOf(a, DepsLowerSrc, DepsTypesV2Src, DepsUnusedSrc, false).Must()
    Assert(!simd.Equal(&base, &used_changed))

    // A local type reads nothing from the index, and without an index the parse records nothing.
    local := DepsOf(a, DepsLocalSrc, DepsTypesSrc, DepsUnusedSrc, true).Must()
    Assert(simd.Equal(&local, &VxNoTypeDeps))
    psrc := Source.FromStr(a, DepsApp, DepsLocalSrc, SourceKind.TypeScriptModule, ParseGoal.ModuleGoal).Must()
    var opts := ParseOptions.Default()
    opts.velox_schema_lowering = true
    unit := ParseSource(a, psrc, opts).Must()
    Assert(simd.Equal(&unit.vx_type_deps, &VxNoTypeDeps))
}

// The root re-exports `X as T` from `q.ts`, and the barrel stars the root and then `q.ts`. With a summary registered
// under the root's own id, the barrel's first star also resolves; it reaches the root, which the lowering reads from
// source and never loads, so both stars give the same `T` and the loads are the same either way.
const DepsStarRootSrc: str = "import type { T } from \"./barrel.ts\";\nexport type { X as T } from \"./q.ts\";\nfunction schema(d) { return d; }\nexport const s = schema<T>();\n"
const DepsStarBarrelSrc: str = "export type * from \"./app.ts\";\nexport type * from \"./q.ts\";\n"
const DepsStarQSrc: str = "export interface X { a: string; b: number }\nexport type { X as T };\n"
const DepsStarRootSummarySrc: str = "export interface Unused { u: string }\n"

test "vx_type_deps records a module resolution that differs while the loaded summaries do not" (sys: &System) {
    a := sys.arena
    var without := VxTypeSummaryIndex.New(a)
    without.AddSource("/barrel.ts", DepsStarBarrelSrc, false).Must()
    without.AddSource("/q.ts", DepsStarQSrc, false).Must()
    var with := VxTypeSummaryIndex.New(a)
    with.AddSource("/barrel.ts", DepsStarBarrelSrc, false).Must()
    with.AddSource("/q.ts", DepsStarQSrc, false).Must()
    with.AddSource(DepsApp, DepsStarRootSummarySrc, false).Must()
    d1 := DepsIn(a, DepsStarRootSrc, &without).Must()
    d2 := DepsIn(a, DepsStarRootSrc, &with).Must()
    // Only the answer for `./app.ts` differs, and here both stars give the same `T`. The LUMA cache key regression test has a
    // case where such an answer alone changes the output.
    Assert(!simd.Equal(&d1, &VxNoTypeDeps) && !simd.Equal(&d1, &d2))
}
