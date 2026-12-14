// regression: a module's LUMA bytes, and the cache key sealed in them, depend only on the type summaries its schema
// lowering consulted. The key used to hash every summary in the type index, so an embedder that hands each compile
// the summaries of every TypeScript file in a project changed every module's bytes whenever any file was added.
// Against an index with one more, unrelated summary, a module gives the same bytes, with and without
// `schema<T>()`. Changing the summary it lowers, or which module an import resolves to (even when no load differs),
// changes its key; changing a summary it imports but never lowers does not. The imported type still lowers to the
// same `"VXSP"` as an inline declaration of it.

import oct_heap.word
import std.simd

const I38App: str = "/app.ts"
const I38Types: str = "/t.ts"
const I38Unused: str = "/u.ts"
const I38Other: str = "/other.ts"
// A module of the same name with the `.js` extension the TypeScript import below spells: resolution prefers it.
const I38TypesJs: str = "/t.js"

const I38TypesSrc: str = "export interface T { a: string }\n"
const I38TypesV2Src: str = "export interface T { a: string; z: number }\n"
const I38UnusedSrc: str = "export interface U { b: number }\n"
const I38UnusedV2Src: str = "export interface U { b: number; y: string }\n"
const I38OtherSrc: str = "export interface Unrelated { c: boolean }\n"

// Velox's probe: an `import type` with no lowering.
const I38PlainSrc: str = "import type { T } from \"./t.ts\";\nexport const n: number = 1;\n"
// Lowers `T` and imports `U` without lowering it.
const I38LowerSrc: str = """
import type { T } from "./t.ts";
import type { U } from "./u.ts";
function schema(d) { return d; }
globalThis.__i38 = schema<T>().__vxsp_b64;
export const n: number = 1;
"""
// Lowers `T` through the `.js` spelling of its module.
const I38LowerJsSrc: str = """
import type { T } from "./t.js";
function schema(d) { return d; }
export const s = schema<T>();
"""

type I38Error = LumaError | VxspError

// Compiles `src` as `I38App` against the summaries of `srcs`, registered under `ids`.
I38Compile(a: &Arena, src: str, ids: []str, srcs: []str): I38Error![]u8 from a {
    var idx := TypeSummaryIndex.New(a)
    for i in 0..ids.Len() {
        try idx.AddSource(ids[i], srcs[i], false)
    }
    return try CompileToLumaWithTypeIndex(a, I38App, src, true, JsxOptions.Default(), &idx)
}

// The cache key sealed in `luma`.
I38Key(luma: []u8): LumaError![32]u8 {
    hdr := try VerifyLuma(luma)
    return hdr.key
}

test "an unrelated summary in the type index leaves a module's LUMA bytes unchanged" (sys: &System) {
    a := sys.arena
    base_ids: [1]str = [I38Types]
    base_srcs: [1]str = [I38TypesSrc]
    more_ids: [2]str = [I38Types, I38Other]
    more_srcs: [2]str = [I38TypesSrc, I38OtherSrc]
    plain := I38Compile(a, I38PlainSrc, &base_ids, &base_srcs).Must()
    plain_more := I38Compile(a, I38PlainSrc, &more_ids, &more_srcs).Must()
    Assert(simd.Equal(plain, plain_more))

    used_ids: [2]str = [I38Types, I38Unused]
    used_srcs: [2]str = [I38TypesSrc, I38UnusedSrc]
    all_ids: [3]str = [I38Types, I38Unused, I38Other]
    all_srcs: [3]str = [I38TypesSrc, I38UnusedSrc, I38OtherSrc]
    lowered := I38Compile(a, I38LowerSrc, &used_ids, &used_srcs).Must()
    lowered_more := I38Compile(a, I38LowerSrc, &all_ids, &all_srcs).Must()
    Assert(simd.Equal(lowered, lowered_more))
    key := I38Key(lowered).Must()
    key_more := I38Key(lowered_more).Must()
    Assert(simd.Equal(&key, &key_more))
}

test "a consulted summary, or the module an import resolves to, changes the key; an unlowered import does not" (sys: &System) {
    a := sys.arena
    ids: [2]str = [I38Types, I38Unused]
    srcs: [2]str = [I38TypesSrc, I38UnusedSrc]
    key := I38Key(I38Compile(a, I38LowerSrc, &ids, &srcs).Must()).Must()

    lowered_changed: [2]str = [I38TypesV2Src, I38UnusedSrc]
    key_lowered := I38Key(I38Compile(a, I38LowerSrc, &ids, &lowered_changed).Must()).Must()
    Assert(!simd.Equal(&key, &key_lowered))

    unlowered_changed: [2]str = [I38TypesSrc, I38UnusedV2Src]
    key_unlowered := I38Key(I38Compile(a, I38LowerSrc, &ids, &unlowered_changed).Must()).Must()
    Assert(simd.Equal(&key, &key_unlowered))

    // `./t.js` resolves to `/t.ts` until a `/t.js` summary exists; the summary it then loads differs.
    ts_ids: [1]str = [I38Types]
    ts_srcs: [1]str = [I38TypesSrc]
    js_ids: [2]str = [I38Types, I38TypesJs]
    js_srcs: [2]str = [I38TypesSrc, I38TypesV2Src]
    via_ts := I38Key(I38Compile(a, I38LowerJsSrc, &ts_ids, &ts_srcs).Must()).Must()
    via_js := I38Key(I38Compile(a, I38LowerJsSrc, &js_ids, &js_srcs).Must()).Must()
    Assert(!simd.Equal(&via_ts, &via_js))
}

// The root lowers `Z` from `./app.tsx`, then `R` through a barrel whose star names `./app`. That specifier resolves to
// `/app.tsx`, already loaded, until a summary is registered under the root's own id `/app.ts`; it then resolves to the
// root, which the lowering reads from source. Neither answer loads a summary, so only the recorded resolution tells
// the two compiles apart, and the two `R`s differ.
const I38StarRootSrc: str = """
import type { Z } from "./app.tsx";
import type { R as Q } from "./barrel.ts";
export interface R { a: string }
function schema(d) { return d; }
export const s = schema<{ z: Z; q: Q }>();
"""
const I38StarBarrel: str = "/barrel.ts"
const I38StarBarrelSrc: str = "export type * from \"./app\";\n"
const I38StarTsx: str = "/app.tsx"
const I38StarTsxSrc: str = "export interface Z { z: boolean }\nexport interface R { a: string; b: number }\n"
const I38StarRootSummarySrc: str = "export interface Unused { u: string }\n"

test "a module resolution that loads no summary still changes the key and the bytes" (sys: &System) {
    a := sys.arena
    ids: [2]str = [I38StarTsx, I38StarBarrel]
    srcs: [2]str = [I38StarTsxSrc, I38StarBarrelSrc]
    with_ids: [3]str = [I38StarTsx, I38StarBarrel, I38App]
    with_srcs: [3]str = [I38StarTsxSrc, I38StarBarrelSrc, I38StarRootSummarySrc]
    to_tsx := I38Compile(a, I38StarRootSrc, &ids, &srcs).Must()
    to_root := I38Compile(a, I38StarRootSrc, &with_ids, &with_srcs).Must()
    // The `R` with two fields lowers to more bytes: the compiles differ in more than their keys.
    Assert(to_tsx.Len() != to_root.Len())
    key_tsx := I38Key(to_tsx).Must()
    key_root := I38Key(to_root).Must()
    Assert(!simd.Equal(&key_tsx, &key_root))
}

// Loads the lowering module and compares what `schema<T>()` gave it with `T` lowered from an inline declaration.
I38LowerBody(w: mut Inside, p: mut &Probe) {
    var sc := w.a.Sub() else {
        p.That(false)
        return
    }
    defer sc.Free()
    ids: [3]str = [I38Types, I38Unused, I38Other]
    srcs: [3]str = [I38TypesSrc, I38UnusedSrc, I38OtherSrc]
    luma := I38Compile(&sc, I38LowerSrc, &ids, &srcs) else {
        p.That(false)
        return
    }
    want := CompileTsSchemaToVxspBase64(&sc, I38TypesSrc, "T") else {
        p.That(false)
        return
    }
    _ = w.LoadLumaModule(luma, 0) else {
        p.That(false)
        return
    }
    got := w.Eval("i38.js", "globalThis.__i38") else { word.Undefined }
    text := w.ReadJsString(&sc, got) else {
        p.That(false)
        return
    }
    if t := text {
        p.That(t == want)
    } else {
        p.That(false)
    }
}

test "an import type from another file still lowers to the same VXSP as an inline declaration" (sys: &System) {
    Assert(RunInside(sys, I38LowerBody))
}
