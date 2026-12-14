// Cache-key distinction tests for D4 (`JsxOptions.ssr_template_lowering`) and I6 (`ssr_template_defs`).

import prism
import prism.ts
import std.simd

// Automatic-runtime JSX from `velox`, with the static-template lowering and its `ssrTplDef` wrapping as given.
VeloxAutoJsx(lowering: bool, defs: bool): ts.JsxOptions {
    return ts.JsxOptions(
        mode: ts.JsxMode.Automatic,
        factory: "React.createElement",
        fragment_factory: "React.Fragment",
        import_source: "velox",
        ssr_template_lowering: lowering,
        ssr_template_defs: defs,
    )
}

test "cache.KeyOf distinguishes JsxOptions.ssr_template_lowering false vs true" (sys: &System) {
    a := sys.arena
    src := "export const el = <div class=\"card\"><span>{1 + 2}</span></div>;"
    var o_off := prism.ParseOptions.Default()
    o_off.jsx = VeloxAutoJsx(false, false)
    var o_on := o_off
    o_on.jsx.ssr_template_lowering = true

    k_off := KeyOf(src.AsBytes(), prism.SourceKind.TsxModule, prism.ParseGoal.ModuleGoal, &o_off, &prism.VxNoTypeDeps, &BuildA)
    k_on := KeyOf(src.AsBytes(), prism.SourceKind.TsxModule, prism.ParseGoal.ModuleGoal, &o_on, &prism.VxNoTypeDeps, &BuildA)
    Assert(!simd.Equal(&k_off, &k_on))

    // Determinism: identical `ssr_template_lowering: true` produces identical cache key and LUMA bytes.
    k_on2 := KeyOf(src.AsBytes(), prism.SourceKind.TsxModule, prism.ParseGoal.ModuleGoal, &o_on, &prism.VxNoTypeDeps, &BuildA)
    Assert(simd.Equal(&k_on, &k_on2))
    l_off := CompileToLumaWithBuild(a, "v.tsx", src, true, o_off.jsx, &BuildA, 0).Must()
    l_on := CompileToLumaWithBuild(a, "v.tsx", src, true, o_on.jsx, &BuildA, 0).Must()
    Assert(!simd.Equal(l_off, l_on))
}

test "I6: cache.KeyOf distinguishes JsxOptions.ssr_template_defs false vs true" (sys: &System) {
    a := sys.arena
    src := "export const el = <div class=\"card\"><span>{1 + 2}</span></div>;"
    var o_tpl := prism.ParseOptions.Default()
    o_tpl.jsx = VeloxAutoJsx(true, false)
    var o_def := o_tpl
    o_def.jsx.ssr_template_defs = true

    k_tpl := KeyOf(src.AsBytes(), prism.SourceKind.TsxModule, prism.ParseGoal.ModuleGoal, &o_tpl, &prism.VxNoTypeDeps, &BuildA)
    k_def := KeyOf(src.AsBytes(), prism.SourceKind.TsxModule, prism.ParseGoal.ModuleGoal, &o_def, &prism.VxNoTypeDeps, &BuildA)
    Assert(!simd.Equal(&k_tpl, &k_def))
    k_def2 := KeyOf(src.AsBytes(), prism.SourceKind.TsxModule, prism.ParseGoal.ModuleGoal, &o_def, &prism.VxNoTypeDeps, &BuildA)
    Assert(simd.Equal(&k_def, &k_def2))
    // The two option sets compile to different units (the `ssrTplDef` import and the wrapped initializer).
    l_tpl := CompileToLumaWithBuild(a, "v.tsx", src, true, o_tpl.jsx, &BuildA, 0).Must()
    l_def := CompileToLumaWithBuild(a, "v.tsx", src, true, o_def.jsx, &BuildA, 0).Must()
    Assert(!simd.Equal(l_tpl, l_def))
}
