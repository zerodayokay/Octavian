// Review gate tests for D4 (Wave 1B.3 review `B-1`, `B-2`, `NB-1`, `NB-2`, `NB-5`):
// static-template SSR lowering is ESM-only, overload/abstract/enum bodies drop their deferred JSX references,
// hoisted chunk arrays are frozen, React-only attribute props fall back to `_jsx`, and directives stay first.

import prism.ts

ParseTsxGoalWith(a: &Arena, src_text: str, is_module: bool, jsx: ts.JsxOptions): ?ParseUnit from a {
    kind := if is_module { SourceKind.TsxModule } else { SourceKind.Tsx }
    goal := if is_module { ParseGoal.ModuleGoal } else { ParseGoal.ScriptGoal }
    s := Source.FromStr(a, "rev.tsx", src_text, kind, goal) else { return none }
    var o := ParseOptions.Default()
    o.jsx = jsx
    u := ParseSource(a, s, o) else { return none }
    if u.canonical_error.IsSome() || u.diagnostics.Len() > 0 {
        return none
    }
    return some(u)
}

// Root statement `i` of `u` (the root Program node's counted extra span), or none when out of range.
SsrRevRootStmt(u: &ParseUnit, i: int): ?AstNode {
    b := &u.bodies[0]
    span := int(b.nodes[0].a)
    if span >= b.extra.Len() {
        return none
    }
    n := int(b.extra[span])
    if i < 0 || i >= n || span + 1 + i >= b.extra.Len() {
        return none
    }
    idx := int(b.extra[span + 1 + i])
    if idx >= b.nodes.Len() {
        return none
    }
    return some(b.nodes[idx])
}

// True iff body `bi` of `u` holds exactly one `return <lit> + <lit>;` whose operands are untouched number literals.
SsrRevReturnsLitSum(u: &ParseUnit, bi: int): bool {
    if bi >= u.bodies.Len() {
        return false
    }
    nodes := u.bodies[bi].nodes
    extra := u.bodies[bi].extra
    for nd in nodes {
        if nd.kind != NodeKind.ReturnStmt {
            continue
        }
        if int(nd.a) >= nodes.Len() {
            return false
        }
        e := nodes[int(nd.a)]
        if e.kind != NodeKind.BinaryExpr || int(e.a) + 2 >= extra.Len() {
            return false
        }
        lhs := int(extra[int(e.a) + 1])
        rhs := int(extra[int(e.a) + 2])
        return lhs < nodes.Len() && rhs < nodes.Len() && nodes[lhs].kind == NodeKind.LiteralNum && nodes[rhs].kind == NodeKind.LiteralNum
    }
    return false
}

test "review B-1: classic .tsx scripts never use static-template lowering (falls back to _jsx)" (sys: &System) {
    a := sys.arena
    for src in ["var A = <p>a</p>;", "var B = <div class=\"x\"><span>b</span></div>;"] {
        u := ParseTsxGoalWith(a, src, false, SsrAutoOpts(true)).Must()
        Assert(u.atoms.Lookup("__ssrTpl") == NoAtom)
        Assert(u.atoms.Lookup("__ssr_t0") == NoAtom)
        Assert(u.atoms.Lookup("_jsx") != NoAtom || u.atoms.Lookup("_jsxs") != NoAtom)
        Assert(u.bodies[0].imports.Len() == 0)
    }
    // The same source as an ES module still lowers to `__ssrTpl` with hoisted templates.
    m := ParseTsxGoalWith(a, "export const A = <p>a</p>;", true, SsrAutoOpts(true)).Must()
    Assert(m.atoms.Lookup("__ssrTpl") != NoAtom)
    Assert(m.atoms.Lookup("__ssr_t0") != NoAtom)
}

test "review B-2: overload, abstract and enum bodies drop deferred JSX references in modules and scripts" (sys: &System) {
    a := sys.arena
    for is_module in [true, false] {
        for enable_ssr in [true, false] {
            opts := SsrAutoOpts(enable_ssr)
            // 1. Overload signature alone: its JSX default is erased with it, so nothing is imported or hoisted.
            u1 := ParseTsxGoalWith(a, "function f(x = <b>a</b>): void;", is_module, opts).Must()
            Assert(u1.bodies.Len() == 1)
            Assert(u1.bodies[0].imports.Len() == 0)
            Assert(u1.atoms.Lookup("__ssr_t0") == NoAtom)

            // 2. Overload then implementation reusing the dropped body slot: the implementation stays intact.
            u2 := ParseTsxGoalWith(a, "function f(x = <b>a</b>): void; function f(x?: any) { return 1 + 2; }", is_module, opts).Must()
            Assert(u2.bodies.Len() == 2)
            Assert(u2.bodies[0].imports.Len() == 0)
            Assert(SsrRevReturnsLitSum(&u2, 1))

            // 3. Abstract method signature with a JSX default, then a concrete method reusing the slot.
            u3 := ParseTsxGoalWith(
                a,
                "abstract class C { abstract m(x = <b>a</b>): void; n() { return 1 + 2; } }",
                is_module,
                opts,
            ).Must()
            Assert(u3.bodies[0].imports.Len() == 0)
            Assert(SsrRevReturnsLitSum(&u3, u3.bodies.Len() - 1))

            // 4. Class method overload followed by its implementation.
            u4 := ParseTsxGoalWith(a, "class D { m(x = <i>z</i>): void; m(x?: any) { return 1 + 2; } }", is_module, opts).Must()
            Assert(SsrRevReturnsLitSum(&u4, u4.bodies.Len() - 1))

            // 5. Live JSX around an erased const enum body: every surviving reference still lands on its own node.
            u5 := ParseTsxGoalWith(
                a,
                "var p = <p>a</p>; const enum E { A = 1, B = 2 } function g() { return <i>{E.B}</i>; } function h() { return 1 + 2; }",
                is_module,
                opts,
            ).Must()
            Assert(SsrRevReturnsLitSum(&u5, u5.bodies.Len() - 1))
            if is_module {
                Assert(u5.bodies[0].imports.Len() == 1)
            }
        }
    }
}

test "review NB-1: hoisted template chunk arrays are frozen through an unshadowable Object" (sys: &System) {
    a := sys.arena
    u := ParseTsxGoalWith(a, "export const x = <p>a</p>;", true, SsrAutoOpts(true)).Must()
    Assert(u.atoms.Lookup("freeze") != NoAtom)
    Assert(u.atoms.Lookup("Object") != NoAtom)
    Assert(u.atoms.Lookup("globalThis") == NoAtom)
    // A module binding its own top-level `Object` reaches the intrinsic through `globalThis` instead.
    v := ParseTsxGoalWith(a, "class Object {} export const x = <p>a</p>;", true, SsrAutoOpts(true)).Must()
    Assert(v.atoms.Lookup("freeze") != NoAtom)
    Assert(v.atoms.Lookup("globalThis") != NoAtom)
}

test "review NB-2: children, duplicate, defaultValue, textarea/select value and camelCase attrs fall back" (sys: &System) {
    a := sys.arena
    fallbacks := [
        "export const a = <div children=\"x\"></div>;",
        "export const a = <div title=\"a\" title=\"b\"></div>;",
        "export const a = <input defaultValue=\"x\" />;",
        "export const a = <input defaultvalue=\"x\" />;",
        "export const a = <textarea value=\"x\"></textarea>;",
        "export const a = <select value=\"x\"></select>;",
        "export const a = <div tabIndex=\"1\"></div>;",
        "export const a = <label acceptCharset=\"x\"></label>;",
    ]
    for src in fallbacks {
        u := ParseTsxGoalWith(a, src, true, SsrAutoOpts(true)).Must()
        Assert(u.atoms.Lookup("__ssrTpl") == NoAtom)
        Assert(u.atoms.Lookup("_jsx") != NoAtom)
    }
    // Lowercase standard attributes (including `value` on `<input>`) still lower statically.
    ok := ParseTsxGoalWith(a, "export const a = <input value=\"v\" data-k=\"1\" aria-label=\"l\" />;", true, SsrAutoOpts(true)).Must()
    Assert(ok.atoms.Lookup("__ssrTpl") != NoAtom)
    Assert(HasStringLit(&ok, "<input value=\"v\" data-k=\"1\" aria-label=\"l\">"))
}

test "review NB-5: a leading \"use strict\" directive stays statement 0 and static text escapes &<>" (sys: &System) {
    a := sys.arena
    u := ParseTsxGoalWith(a, "\"use strict\";\nexport const x = <p>1 &lt; 2 &amp; 3 &gt; 0</p>;", true, SsrAutoOpts(true)).Must()
    s0 := SsrRevRootStmt(&u, 0).Must()
    Assert(s0.kind == NodeKind.ExprStmt && (s0.flags & NodeFlagDirective) != 0)
    s1 := SsrRevRootStmt(&u, 1).Must()
    Assert(s1.kind == NodeKind.ImportDecl)
    s2 := SsrRevRootStmt(&u, 2).Must()
    Assert(s2.kind == NodeKind.LexicalDecl)
    Assert(HasStringLit(&u, "<p>1 &lt; 2 &amp; 3 &gt; 0</p>"))
    // Static attribute values escape `&`, `"`, `<` and `>` as well.
    w := ParseTsxGoalWith(a, "export const y = <b title=\"a<b>&c\">t</b>;", true, SsrAutoOpts(true)).Must()
    Assert(HasStringLit(&w, "<b title=\"a&lt;b&gt;&amp;c\">t</b>"))
}
