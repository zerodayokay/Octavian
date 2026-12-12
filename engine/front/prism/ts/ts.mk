// Why: Defines token-free TypeScript modifier metadata, tsconfig runtime-effect classification, and JSX transform options.
// What: `Layer`, `Modifier`, `ModifierOf`, `AffectsRunTime`, `JsxMode`, and `JsxOptions`.
// How: Sits below `oct_front.prism` with zero dependency on Prism tokens so parser options and JSX configuration remain lightweight.

import oct_base.unicode

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + unicode.Layer()
}

/// A modifier word before a class member or a parameter (TypeScript's ModifierFlags).
export enum Modifier {
    /// `public`: erased.
    Public
    /// `private`: erased.
    Private
    /// `protected`: erased.
    Protected
    /// `readonly`: erased.
    Readonly
    /// `override`: erased.
    Override
    /// `abstract`: the member has no run-time existence.
    Abstract
    /// `declare`: the field has no run-time existence.
    Declare
}

/// The modifier `word` (an identifier's bytes, written without escapes) names, if any.
export ModifierOf(word: []u8): ?Modifier {
    // Every modifier word is 6 to 9 bytes long: most identifiers fail this one compare.
    if word.Len() < 6 || word.Len() > 9 {
        return none
    }
    if Same(word, "public") {
        return some(Modifier.Public)
    }
    if Same(word, "private") {
        return some(Modifier.Private)
    }
    if Same(word, "protected") {
        return some(Modifier.Protected)
    }
    if Same(word, "readonly") {
        return some(Modifier.Readonly)
    }
    if Same(word, "override") {
        return some(Modifier.Override)
    }
    if Same(word, "abstract") {
        return some(Modifier.Abstract)
    }
    if Same(word, "declare") {
        return some(Modifier.Declare)
    }
    return none
}

/// Whether the modifier erases its member altogether (an abstract member or a `declare` field
/// has no run-time existence; the other modifiers only describe the member).
export Modifier.ErasesMember(self): bool {
    return self == Modifier.Abstract || self == Modifier.Declare
}

// Byte equality of `word` and `lit`.
Same(word: []u8, lit: str): bool {
    b := lit.AsBytes()
    if word.Len() != b.Len() {
        return false
    }
    for i in 0..b.Len() {
        if word[i] != b[i] {
            return false
        }
    }
    return true
}

/// Whether the tsconfig `compilerOptions` member `name` may affect runtime execution
/// time, so the host reads it and hands it on: the JSX settings, `useDefineForClassFields`, and
/// path mapping (`paths` with its `baseUrl`), which is module resolution and stays the host's.
/// Every other option (`target`, `strict`, `alwaysStrict`, `experimentalDecorators` among them)
/// leaves the bytecode unchanged and is never read.
export AffectsRunTime(name: str): bool {
    return name == "jsx" || name == "jsxFactory" || name == "jsxFragmentFactory" || name == "jsxImportSource" ||
        name == "useDefineForClassFields" || name == "paths" || name == "baseUrl"
}

/// JSX lowering mode (`tsconfig.json` `compilerOptions.jsx`).
export enum JsxMode {
    /// Classic `React.createElement(tag, props, ...children)` transform (`"react"`).
    Classic
    /// Automatic `_jsx(tag, props, key)` / `_jsxs(tag, props, key)` transform (`"react-jsx"`).
    Automatic
}

/// Runtime JSX transform configuration passed via `prism.ParseOptions`.
export struct JsxOptions {
    /// Transform mode (`Classic` or `Automatic`).
    export mode: JsxMode
    /// Classic element factory expression (default `"React.createElement"`).
    export factory: str
    /// Classic fragment factory expression (default `"React.Fragment"`).
    export fragment_factory: str
    /// Automatic runtime import source (default `"react"`).
    export import_source: str
    /// Opt-in compile-time zero-VNode static-template SSR lowering.
    export ssr_template_lowering: bool
    /// With `ssr_template_lowering`, wrap each hoisted chunk array in the import source's `ssrTplDef`
    /// (`const __ssr_t0 = __ssrTplDef(Object.freeze([...]))`, I6), so the runtime prepares each template
    /// once per module evaluation; `false` (the default) keeps the plain frozen array, which `ssrTpl` must accept.
    export ssr_template_defs: bool
}

/// Returns default JSX options: Classic mode with `React.createElement` and `React.Fragment`.
export JsxOptions.Default(): JsxOptions {
    return JsxOptions(
        mode: JsxMode.Classic,
        factory: "React.createElement",
        fragment_factory: "React.Fragment",
        import_source: "react",
        ssr_template_lowering: false,
        ssr_template_defs: false,
    )
}

/// True iff JSX lowering uses the automatic runtime (`react-jsx`).
export JsxOptions.IsAutomatic(&self): bool {
    return self.mode == JsxMode.Automatic
}
