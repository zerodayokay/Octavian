// Why: Tests `AffectsRunTime` tsconfig filtering and `ModifierOf` / `Modifier.ErasesMember` classification.
// What: 2 unit tests verifying runtime-affecting tsconfig keys and TypeScript member modifiers.
// How: Checks both accepted runtime compiler options and erased type-checking-only options.

test "TS3: of tsconfig's compilerOptions only JSX, useDefineForClassFields and path mapping are run-time" (sys: &System) {
    _ = sys
    for o in ["jsx", "jsxFactory", "jsxFragmentFactory", "jsxImportSource", "useDefineForClassFields", "paths", "baseUrl"] {
        Assert(AffectsRunTime(o))
    }
    for o in ["target", "strict", "alwaysStrict", "experimentalDecorators", "emitDecoratorMetadata", "noImplicitAny", "module",
        "isolatedModules", "verbatimModuleSyntax", "esModuleInterop", "importsNotUsedAsValues", "preserveValueImports",
        "lib", "declaration", "sourceMap", "removeComments", "downlevelIteration", "noEmit"] {
        Assert(!AffectsRunTime(o))
    }
}

test "modifier words: each names its modifier, only abstract and declare erase a member" (sys: &System) {
    _ = sys
    Assert(ModifierOf("public".AsBytes()).Must() == Modifier.Public)
    Assert(ModifierOf("protected".AsBytes()).Must() == Modifier.Protected)
    Assert(ModifierOf("declare".AsBytes()).Must().ErasesMember())
    Assert(ModifierOf("abstract".AsBytes()).Must().ErasesMember())
    Assert(!ModifierOf("readonly".AsBytes()).Must().ErasesMember())
    Assert(ModifierOf("publics".AsBytes()).IsNone())
    Assert(ModifierOf("static".AsBytes()).IsNone())
    Assert(ModifierOf("x".AsBytes()).IsNone())
}
