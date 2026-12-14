// Verifies `"LUMA"` cache fingerprint and compiled module separation for (`velox_schema_lowering`).

import prism
import prism.ts

test "LUMA fingerprint and CompileToLumaWithSchemaLowering separate lowered vs erased outputs" (sys: &System) {
    a := sys.arena
    src := "interface Req { id: Uuid } const s = schema<Req>();"
    b: BuildId = [0x42; 32]

    opts_off := prism.ParseOptions.Default()
    var opts_on := prism.ParseOptions.Default()
    opts_on.velox_schema_lowering = true

    k_off := KeyOf(src.AsBytes(), prism.SourceKind.TypeScriptModule, prism.ParseGoal.ModuleGoal, &opts_off, &prism.VxNoTypeDeps, &b)
    k_on := KeyOf(src.AsBytes(), prism.SourceKind.TypeScriptModule, prism.ParseGoal.ModuleGoal, &opts_on, &prism.VxNoTypeDeps, &b)
    var diff := false
    for i in 0..k_off.Len() {
        if k_off[i] != k_on[i] {
            diff = true
            break
        }
    }
    Assert(diff)

    luma_off := CompileToLumaWithSchemaLowering(a, "app.ts", src, true, ts.JsxOptions.Default(), false, &b, 64) else {
        Assert(false)
        return
    }
    luma_on := CompileToLumaWithSchemaLowering(a, "app.ts", src, true, ts.JsxOptions.Default(), true, &b, 64) else {
        Assert(false)
        return
    }
    Assert(luma_off.Len() != luma_on.Len())
    h_off := VerifyLumaWithBuild(luma_off, some(&b)) else {
        Assert(false)
        return
    }
    h_on := VerifyLumaWithBuild(luma_on, some(&b)) else {
        Assert(false)
        return
    }
    Assert(h_off.is_module && h_on.is_module)
    Assert(h_off.function_count >= 1 && h_on.function_count >= 1)
    var key_diff := false
    for i in 0..32 {
        if h_off.key[i] != h_on.key[i] {
            key_diff = true
            break
        }
    }
    Assert(key_diff)
}
