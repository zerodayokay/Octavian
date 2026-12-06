// Why: Tests `CheckIsolatedBody` acceptance and rejection cases for agent-isolated functions.
// What: `ParseUnitForIsolated`, `CheckIsolatedStr`, `CheckRejectedWith`, and unit tests for accepted captures vs rejected constructs.
// How: Verifies pure functions, `const`/function/class/import captures are accepted while mutable free vars, `eval`, `with`, `super`, constructors, and arrow lexicals fail with exact reasons.

ParseUnitForIsolated(sys: &System, is_mod: bool, src: str): ?ParseUnit from sys, src {
    if is_mod {
        return some(ParseModule(sys.arena, "test.mjs", src, ParseOptions.Default()) else { return none })
    }
    return some(ParseScript(sys.arena, "test.js", src, ParseOptions.Default()) else { return none })
}

CheckIsolatedStr(sys: &System, is_mod: bool, src: str, target_body: u32): ?IsolatedAnalysis from sys, src {
    unit := ParseUnitForIsolated(sys, is_mod, src) else { return none }
    ana := CheckIsolatedBody(sys.arena, &unit, target_body) else { return none }
    return some(ana)
}

CheckRejectedWith(sys: &System, is_mod: bool, src: str, target_body: u32, want: IsolatedRejectReason, want_name: str): bool {
    unit := ParseUnitForIsolated(sys, is_mod, src) else { return false }
    _ = CheckIsolatedBody(sys.arena, &unit, target_body) else err {
        return match err {
            IsolatedRejected(diag) {
                diag.reason == want && (want_name.Len() == 0 || unit.atoms.Name(diag.name_atom) == want_name)
            }
            _ { false }
        }
    }
    return false
}

test "L6-09 A10 prism isolated: accepts pure function, global lookup, const/fn/class capture, and import binding" (sys: &System) {
    a1 := CheckIsolatedStr(sys, false, "function outer() { const C = 7; function helper(x) { return x + 1; } return (y) => globalThis.Math.max(y, C) + helper(y); }", 3).Must()
    Assert(a1.captures.Len() == 2)

    // Nested arrow inside an isolated normal function may use its own enclosing `this` and `arguments`.
    _ = CheckIsolatedStr(sys, false, "function f() { return () => this; }", 1).Must()

    // Module import binding captured by a top-level function.
    a3 := CheckIsolatedStr(sys, true, "import { liveVal } from './mod.mjs'; export function read() { return liveVal + 1; }", 1).Must()
    Assert(a3.captures.Len() == 1)
    Assert(a3.captures[0].is_import)
    Assert(a3.import_specs.Len() == 1)
}

test "L6-09 A10 prism isolated: refuses mutable free vars, eval, with, super, ctor, arrow lexicals, import.meta, dynamic import" (sys: &System) {
    Assert(CheckRejectedWith(sys, false, "{ let mutX = 1; const f = () => mutX; }", 1, IsolatedRejectReason.MutableFreeVar, "mutX"))
    Assert(CheckRejectedWith(sys, false, "function outer() { var mutV = 2; return function f() { return () => mutV; }; }", 2, IsolatedRejectReason.MutableFreeVar, "mutV"))
    Assert(CheckRejectedWith(sys, false, "function outer(p) { return () => p; }", 2, IsolatedRejectReason.MutableFreeVar, "p"))
    Assert(CheckRejectedWith(sys, false, "{ const c = 1; const f = () => { c = 2; }; }", 1, IsolatedRejectReason.WriteToFreeVar, "c"))
    Assert(CheckRejectedWith(sys, false, "function f() { return eval('1'); }", 1, IsolatedRejectReason.DirectEval, ""))
    Assert(CheckRejectedWith(sys, false, "function f(o) { with (o) { return a; } }", 1, IsolatedRejectReason.WithStatement, ""))
    Assert(CheckRejectedWith(sys, false, "class B {} class D extends B { m() { return super.x; } }", 1, IsolatedRejectReason.SuperReference, ""))
    Assert(CheckRejectedWith(sys, false, "class C { constructor() {} }", 1, IsolatedRejectReason.ClassConstructor, ""))
    Assert(CheckRejectedWith(sys, true, "let modMut = 1; export const f = () => modMut;", 1, IsolatedRejectReason.MutableFreeVar, "modMut"))
    Assert(CheckRejectedWith(sys, false, "function outer() { return () => this; }", 2, IsolatedRejectReason.LexicalThisInArrow, ""))
    Assert(CheckRejectedWith(sys, false, "function outer() { return () => arguments[0]; }", 2, IsolatedRejectReason.LexicalArgumentsInArrow, ""))
    Assert(CheckRejectedWith(sys, false, "function outer() { return () => new.target; }", 2, IsolatedRejectReason.LexicalNewTargetInArrow, ""))
    Assert(CheckRejectedWith(sys, true, "export const f = () => import.meta.url;", 1, IsolatedRejectReason.ImportMeta, ""))
    Assert(CheckRejectedWith(sys, true, "export const f = () => import('./a.mjs');", 1, IsolatedRejectReason.DynamicImport, ""))
}
