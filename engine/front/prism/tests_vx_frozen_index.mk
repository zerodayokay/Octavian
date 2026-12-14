// Why: A frozen index replaces a builder in every compile that reads it, so it must answer every lookup as the
// builder it was frozen from did.
// What: Tests of `VxTypeSummaryIndex.Freeze`, `VxFrozenTypeSummaryIndex.GetVxts` and builders layered by `Over`.
// How: Registers ids out of order and one id twice, then compares lookups and fingerprints across the three forms.

import std.simd

const FrozenModules: int = 3
const FrozenAlphaSrc: str = "export interface A { a: string }"
const FrozenAlphaV2Src: str = "export interface A { a: string; b: number }"
const FrozenBetaSrc: str = "export interface B { b: boolean }"
const FrozenGammaSrc: str = "export interface C { c: number }"

test "a frozen index answers every lookup as its builder did, and Over reads its own entries first" (sys: &System) {
    a := sys.arena
    var builder := VxTypeSummaryIndex.New(a)
    builder.AddSource("/m/gamma.ts", FrozenGammaSrc, false).Must()
    builder.AddSource("/m/alpha.ts", FrozenAlphaSrc, false).Must()
    builder.AddSource("/m/beta.ts", FrozenBetaSrc, false).Must()
    builder.AddSource("/m/alpha.ts", FrozenAlphaV2Src, false).Must()
    frozen := builder.Freeze(a).Must()
    Assert(frozen.Len() == FrozenModules)
    ids: [FrozenModules]str = ["/m/alpha.ts", "/m/beta.ts", "/m/gamma.ts"]
    for id in ids {
        Assert(simd.Equal(frozen.GetVxts(id).Must(), builder.GetVxts(id).Must()))
    }
    Assert(frozen.GetVxts("/m/delta.ts").IsNone())
    Assert(frozen.GetVxts("").IsNone())

    // The same resolution through the builder and through a builder over the frozen index.
    over := VxTypeSummaryIndex.Over(a, &frozen)
    Assert(over.ResolveModuleIdReadOnly(a, "/r/x.ts", "../m/beta.js").Must().Must() == "/m/beta.ts")
    b_fp := builder.Fingerprint()
    o_fp := over.Fingerprint()
    Assert(simd.Equal(&b_fp, &o_fp))

    // An own entry shadows the base's; fingerprints follow what each resolves to.
    var shadow := VxTypeSummaryIndex.Over(a, &frozen)
    shadow.AddSource("/m/beta.ts", FrozenGammaSrc, false).Must()
    shadow.AddSource("/m/delta.ts", FrozenBetaSrc, false).Must()
    Assert(simd.Equal(shadow.GetVxts("/m/beta.ts").Must(), builder.GetVxts("/m/gamma.ts").Must()))
    var flat := VxTypeSummaryIndex.New(a)
    flat.AddSource("/m/alpha.ts", FrozenAlphaV2Src, false).Must()
    flat.AddSource("/m/delta.ts", FrozenBetaSrc, false).Must()
    flat.AddSource("/m/beta.ts", FrozenGammaSrc, false).Must()
    flat.AddSource("/m/gamma.ts", FrozenGammaSrc, false).Must()
    s_fp := shadow.Fingerprint()
    f_fp := flat.Fingerprint()
    Assert(simd.Equal(&s_fp, &f_fp))
    Assert(!simd.Equal(&s_fp, &b_fp))

    // An empty builder freezes to an empty index.
    empty := VxTypeSummaryIndex.New(a)
    none_frozen := empty.Freeze(a).Must()
    Assert(none_frozen.Len() == 0)
    Assert(none_frozen.GetVxts("/m/alpha.ts").IsNone())
}
