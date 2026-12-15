// Why: Tests TypeScript runtime lowering (`enum`, `const enum`, `namespace`, parameter properties, decorators, `import =`/`export =`) and `.tsx` JSX transforms.
// What: `ParseTsxWith`, `ParseTsx`, `CountNodes`, and 6 lowering/JSX unit tests.
// How: Parses TypeScript/TSX fixtures and inspects the lowered ECMAScript AST nodes, reverse mappings, inlined constants, and emitted JSX calls.

import prism.ts

ParseTsxWith(a: &Arena, text: str, jsx: ts.JsxOptions): ?ParseUnit from a {
    src := Source.FromStr(a, "c.tsx", text, SourceKind.Tsx, ParseGoal.ScriptGoal) else {
        return none
    }
    var opts := ParseOptions.Default()
    opts.jsx = jsx
    unit := ParseSource(a, src, opts) else {
        return none
    }
    if unit.canonical_error.IsSome() || unit.diagnostics.Len() > 0 {
        return none
    }
    return some(unit)
}

ParseTsx(a: &Arena, text: str): ?ParseUnit from a {
    return ParseTsxWith(a, text, ts.JsxOptions.Default())
}

// Counts nodes of `kind` across body `bi` of `u`.
CountNodes(u: &ParseUnit, bi: int, kind: NodeKind): int {
    var n := 0
    for nd in u.bodies[bi].nodes {
        if nd.kind == kind {
            n += 1
        }
    }
    return n
}

test "TypeScript enum: numeric auto-increment, constant eval, reverse mapping, string enum, merging" (sys: &System) {
    a := sys.arena
    // Numeric enum with auto-increment, bit shifts, earlier member refs, and computed member.
    u := ParseTs(a, "enum Flags { None, Read = 1 << 0, Write = 1 << 1, RW = Read | Write, Dyn = f() }").Must()
    Assert(u.bodies.Len() == 2) // script + IIFE body
    // Outer lowers to `var Flags = (function(Flags){ ...; return Flags; })(Flags || (Flags = {}))`.
    Assert(CountNodes(&u, 0, NodeKind.VarDecl) == 1)
    Assert(CountNodes(&u, 0, NodeKind.CallExpr) == 1)
    // Inside IIFE: 5 reverse-mapped assignments (`Flags[Flags["K"] = v] = "K"` -> 2 AssignExpr per member = 10).
    Assert(CountNodes(&u, 1, NodeKind.AssignExpr) == 10)
    Assert(CountNodes(&u, 1, NodeKind.ReturnStmt) == 1)

    // String enum emits direct assignments with NO reverse mapping (1 AssignExpr per member).
    s := ParseTs(a, "enum Dir { Up = 'UP', Down = `DOWN`, Both = Up + '-' + Down }").Must()
    Assert(s.bodies.Len() == 2)
    Assert(CountNodes(&s, 1, NodeKind.AssignExpr) == 3)

    // Missing initializer after a string member is a SyntaxError.
    Assert(ParseTs(a, "enum Bad { A = 'x', B }").IsNone())

    // Enum declaration merging parses cleanly into two VarDecls sharing the same var binding.
    m := ParseTs(a, "enum M { A = 1 } enum M { B = 2 }").Must()
    Assert(m.bodies.Len() == 3)
    Assert(CountNodes(&m, 0, NodeKind.VarDecl) == 2)

    // Exported enum in a module records the export cleanly.
    em := ParseTsModule(a, "export enum Color { Red, Green, Blue }").Must()
    Assert(em.bodies[0].exports.Len() == 1)
    Assert(em.atoms.Name(em.bodies[0].exports[0].export_atom) == "Color")
}

test "TypeScript const enum: compile-time inlining for member and keyed access, block scoping, export" (sys: &System) {
    a := sys.arena
    // Non-exported const enum erases and inlines both `.A` and `["S"]`.
    u := ParseTs(a, "const enum K { A = 10, B = A * 2 + 5, S = 'hi' } let x = K.B; let y = K['S'];").Must()
    Assert(u.bodies.Len() == 1) // no IIFE body left behind
    // Both K.B (25) and K['S'] ('hi') were inlined to literals -> zero MemberExpr/KeyedMemberExpr!
    Assert(CountNodes(&u, 0, NodeKind.MemberExpr) == 0)
    Assert(CountNodes(&u, 0, NodeKind.KeyedMemberExpr) == 0)
    // Verify folded constant 25.0 is in literal table.
    var saw25 := false
    for nl in u.lits.numbers.Items() {
        if nl.val == 25.0 {
            saw25 = true
        }
    }
    Assert(saw25)

    // Block-scoped const enum does not leak outside its block.
    b := ParseTs(a, "{ const enum Local { X = 7 } let a = Local.X; } let out = Local.X;").Must()
    Assert(CountNodes(&b, 0, NodeKind.MemberExpr) == 1) // only `out = Local.X` remains a MemberExpr

    // Computed non-constant member in const enum is rejected.
    Assert(ParseTs(a, "const enum Bad { A = f() }").IsNone())

    // Exported const enum emits runtime IIFE and records export.
    ex := ParseTsModule(a, "export const enum Mode { Fast = 1, Peak = 2 } let m = Mode.Peak;").Must()
    Assert(ex.bodies.Len() == 2)
    Assert(ex.bodies[0].exports.Len() == 1)
    Assert(CountNodes(&ex, 0, NodeKind.MemberExpr) == 0)
}

test "TypeScript namespace: IIFE lowering, dotted names, exports, merging, erased types" (sys: &System) {
    a := sys.arena
    u := ParseTs(a, "namespace A.B { export const x = 1; export function f() { return x; } export class C {} export enum E { V } export type T = number; export interface I {} }").Must()
    // Bodies: script (0), A IIFE (1), B IIFE (2), f (3), E IIFE (4) -> 5 bodies.
    Assert(u.bodies.Len() == 5)
    Assert(CountNodes(&u, 0, NodeKind.VarDecl) == 1)

    // Declaration merging and `module` keyword form.
    m := ParseTs(a, "namespace N { export const a = 1; } module N { export const b = 2; }").Must()
    Assert(m.bodies.Len() == 3)

    // Exported namespace in a module records its export.
    em := ParseTsModule(a, "export namespace Util { export const ver = 1; }").Must()
    Assert(em.bodies[0].exports.Len() == 1)
    Assert(em.atoms.Name(em.bodies[0].exports[0].export_atom) == "Util")

    // Ambient-style `module "m" { ... }` erases cleanly.
    Assert(ParseTs(a, "module 'ext' { export const z: number; } let ok = 1;").IsSome())
}

test "TypeScript parameter properties and decorators: base/derived injection, validation, refusal" (sys: &System) {
    a := sys.arena
    // Base constructor injects `this.x = x; this.y = y;` at start of body.
    b := ParseTs(a, "class Point { constructor(public x: number, private readonly y: number = 0) { log(x); } }").Must()
    Assert(b.bodies.Len() == 2)
    ctor := &b.bodies[1]
    Assert(ctor.uses_this)
    span := int(ctor.nodes[0].a)
    Assert(ctor.extra[span] == 3) // `this.x = x;`, `this.y = y;`, `log(x);`
    Assert(CountNodes(&b, 1, NodeKind.AssignExpr) == 2)

    // Derived constructor injects `this.z = z;` AFTER `super(x);`.
    d := ParseTs(a, "class Point3D extends Point { constructor(x: number, y: number, public z: number) { super(x, y); done(); } }").Must()
    dctor := &d.bodies[1]
    dspan := int(dctor.nodes[0].a)
    Assert(dctor.extra[dspan] == 3)
    // Stmt 0: super(x, y), Stmt 1: this.z = z, Stmt 2: done()
    s0 := dctor.nodes[int(dctor.extra[dspan + 1])]
    s1 := dctor.nodes[int(dctor.extra[dspan + 2])]
    Assert(s0.kind == NodeKind.ExprStmt && dctor.nodes[int(s0.a)].kind == NodeKind.CallExpr)
    Assert(s1.kind == NodeKind.ExprStmt && dctor.nodes[int(s1.a)].kind == NodeKind.AssignExpr)

    // Invalid parameter property positions are SyntaxErrors.
    Assert(ParseTs(a, "function f(public x: number) {}").IsNone())
    Assert(ParseTs(a, "class C { m(private x: number) {} }").IsNone())
    Assert(ParseTs(a, "class C { constructor(public { x }: any) {} }").IsNone())
    Assert(ParseTs(a, "class C { constructor(abstract x: number) {} }").IsNone())

    // Decorators are refused with UnsupportedDecorator instead of silently erased.
    Assert(ParseTsModule(a, "@sealed export class Svc {}").IsNone())
    Assert(ParseTs(a, "class C { @prop x = 1; }").IsNone())
    Assert(ParseTs(a, "class C { @log() m() {} }").IsNone())
    Assert(ParseTs(a, "class C { m(@inject('k') a: number) { return a; } }").IsNone())
    Assert(ParseTs(a, "class D { @dec\n[k]() {} }").IsNone())
    Assert(ParseTsModule(a, "export default @dec class DefaultSvc {}").IsNone())
    dec_src := Source.FromStr(a, "dec.ts", "@dec class X {}", SourceKind.TypeScript, ParseGoal.ScriptGoal).Must()
    var dec_err_ok := false
    match ParseSource(a, dec_src, ParseOptions.Default()) {
        ok(u) {
            if ce := u.canonical_error {
                dec_err_ok = ce.kind == ParseErrorKind.UnsupportedDecorator
            }
        }
        err(e) {
            match e {
                ParseError(kind, pos: _, phase: _) {
                    dec_err_ok = kind == ParseErrorKind.UnsupportedDecorator
                }
                _ {}
            }
        }
    }
    Assert(dec_err_ok)
}

test "TypeScript import = and export = lowering in scripts and modules" (sys: &System) {
    a := sys.arena
    // Script CommonJS forms: `import x = require('m')`, `import y = A.B`, `export = expr`.
    s := ParseTs(a, "import fs = require('fs'); import Sub = A.B.C; export = { fs, Sub };").Must()
    Assert(CountNodes(&s, 0, NodeKind.LexicalDecl) == 2)
    Assert(CountNodes(&s, 0, NodeKind.CallExpr) == 1)   // require('fs')
    Assert(CountNodes(&s, 0, NodeKind.AssignExpr) == 1) // module.exports = ...

    // `import type x = require('m')` erases cleanly in modules.
    tm := ParseTsModule(a, "import type T = require('types'); import type U = NS.Item;").Must()
    Assert(tm.bodies[0].imports.Len() == 0)
    Assert(CountNodes(&tm, 0, NodeKind.LexicalDecl) == 0)
}

test "TSX JSX transform: classic, automatic, fragments, attributes, entities, spreads, errors" (sys: &System) {
    a := sys.arena
    // Classic mode: intrinsic tag, component tag, member tag, type args, spreads, entities, multiline text, comments.
    c := ParseTsx(a, "const v = <div id='a' data-x={1} disabled {...rest}>hello &amp; &#65;<UI.Btn<number> icon={<I/>}>go{/* c */}</UI.Btn></div>;").Must()
    // 3 JSX elements -> 3 React.createElement calls.
    Assert(CountNodes(&c, 0, NodeKind.CallExpr) == 3)
    Assert(CountNodes(&c, 0, NodeKind.SpreadExpr) == 1)

    // Classic fragment `<>...</>` and custom factory (`h` / `Frag`).
    custom := ts.JsxOptions(mode: ts.JsxMode.Classic, factory: "h", fragment_factory: "Frag", import_source: "preact", ssr_template_lowering: false, ssr_template_defs: false)
    f := ParseTsxWith(a, "const x = <><span>1</span><span>2</span></>;", custom).Must()
    Assert(CountNodes(&f, 0, NodeKind.CallExpr) == 3)
    Assert(f.atoms.Lookup("h") != NoAtom)
    Assert(f.atoms.Lookup("Frag") != NoAtom)

    // Automatic mode: `_jsx` (0/1 child), `_jsxs` (2+ children), `_Fragment`, `key` lifted to 3rd arg.
    auto_opts := ts.JsxOptions(mode: ts.JsxMode.Automatic, factory: "React.createElement", fragment_factory: "React.Fragment", import_source: "react", ssr_template_lowering: false, ssr_template_defs: false)
    au := ParseTsxWith(a, "const el = <><Card key='k1' title='hi'><p>one</p><p>two</p></Card></>;", auto_opts).Must()
    Assert(au.atoms.Lookup("_jsx") != NoAtom)
    Assert(au.atoms.Lookup("_jsxs") != NoAtom)
    Assert(au.atoms.Lookup("_Fragment") != NoAtom)
    // `<Card ...>` has 2 children -> `_jsxs(Card, { title: 'hi', children: [...] }, 'k1')` -> 1 ArrayExpr for children.
    Assert(CountNodes(&au, 0, NodeKind.ArrayExpr) == 1)

    // TypeScript type args immediately before `>` (`<Box<T>>hi</Box>`) and `>=` in child text (`<div>>=</div>`).
    Assert(ParseTsx(a, "const x = <Box<T>>hi</Box>;").IsSome())
    Assert(ParseTsx(a, "const x = <div>=a</div>;").IsSome())
    Assert(ParseTsx(a, "const x = <svg:path xml:lang='en' />;").IsSome())
    Assert(ParseTsx(a, "const x = <my-widget />;").IsSome())

    // Negative JSX syntax errors (G1 panic-freedom, mismatched tags, unescaped delimiters).
    Assert(ParseTsx(a, "const x = <div></span>;").IsNone())
    Assert(ParseTsx(a, "const x = <></div>;").IsNone())
    Assert(ParseTsx(a, "const x = <div>unclosed;").IsNone())
    Assert(ParseTsx(a, "const x = <div>}</div>;").IsNone())
    Assert(ParseTsx(a, "const x = <div>></div>;").IsNone())

    // Generic arrow `<T,>` and `<T extends U>` still work in `.tsx`.
    Assert(ParseTsx(a, "const id = <T,>(x: T): T => x; const id2 = <T extends object>(x: T) => x;").IsSome())
}

test "TSX module automatic JSX injects synthetic jsx-runtime imports from custom import_source" (sys: &System) {
    a := sys.arena
    vx_jsx := ts.JsxOptions(
        mode: ts.JsxMode.Automatic,
        factory: "React.createElement",
        fragment_factory: "React.Fragment",
        import_source: "velox",
        ssr_template_lowering: false,
        ssr_template_defs: false,
    )

    // Single-child JSX only uses `_jsx` -> injects `import { jsx as _jsx } from "velox/jsx-runtime"`.
    s1 := Source.FromStr(a, "page.tsx", "export const el = <div>hi</div>;", SourceKind.TsxModule, ParseGoal.ModuleGoal).Must()
    var o1 := ParseOptions.Default()
    o1.jsx = vx_jsx
    u1 := ParseSource(a, s1, o1).Must()
    Assert(u1.canonical_error.IsNone() && u1.diagnostics.Len() == 0)
    Assert(u1.bodies[0].imports.Len() == 1)
    imp1 := u1.bodies[0].imports[0]
    Assert(u1.atoms.Name(imp1.import_atom) == "jsx")
    Assert(u1.atoms.Name(imp1.local_atom) == "_jsx")
    Assert(CountNodes(&u1, 0, NodeKind.ImportDecl) == 1)
    var saw_vx_rt := false
    for sl in u1.lits.strings.Items() {
        if (str.From(sl.cooked) else { "" }) == "velox/jsx-runtime" {
            saw_vx_rt = true
        }
    }
    Assert(saw_vx_rt)

    // Multi-child + Fragment injects all three: `jsx as _jsx`, `jsxs as _jsxs`, `Fragment as _Fragment`.
    s2 := Source.FromStr(a, "frag.tsx", "export const f = <><p>a</p><p>b</p></>;", SourceKind.TsxModule, ParseGoal.ModuleGoal).Must()
    u2 := ParseSource(a, s2, o1).Must()
    Assert(u2.canonical_error.IsNone() && u2.diagnostics.Len() == 0)
    Assert(u2.bodies[0].imports.Len() == 3)
    var saw_jsx := false
    var saw_jsxs := false
    var saw_frag := false
    for im in u2.bodies[0].imports {
        nm := u2.atoms.Name(im.import_atom)
        ln := u2.atoms.Name(im.local_atom)
        if nm == "jsx" && ln == "_jsx" { saw_jsx = true }
        if nm == "jsxs" && ln == "_jsxs" { saw_jsxs = true }
        if nm == "Fragment" && ln == "_Fragment" { saw_frag = true }
    }
    Assert(saw_jsx && saw_jsxs && saw_frag)

    // Existing manual `_jsx` import is not duplicated.
    s3 := Source.FromStr(a, "dup.tsx", "import { jsx as _jsx } from 'custom'; export const x = <span/>;", SourceKind.TsxModule, ParseGoal.ModuleGoal).Must()
    u3 := ParseSource(a, s3, o1).Must()
    Assert(u3.canonical_error.IsNone() && u3.diagnostics.Len() == 0)
    Assert(u3.bodies[0].imports.Len() == 2)
    Assert(u3.atoms.Name(u3.bodies[0].imports[1].local_atom) == "_jsx$1")

    // B-9: User bindings named `_jsx`, `_jsx$1`, `_jsxs`, `_Fragment` (before or AFTER JSX, top-level or nested)
    // must NEVER collide with synthesized automatic JSX runtime imports!
    s4 := Source.FromStr(a, "hygiene.tsx", "const _jsx = 1; const _jsx$1 = 2; export function V() { const el = <><p>{_jsx}</p><p>{_jsx$1}</p></>; const _Fragment = 3; return [el, _Fragment]; } const _jsxs = 4;", SourceKind.TsxModule, ParseGoal.ModuleGoal).Must()
    u4 := ParseSource(a, s4, o1).Must()
    Assert(u4.canonical_error.IsNone() && u4.diagnostics.Len() == 0)
    Assert(u4.bodies[0].imports.Len() == 3)
    var got_jsx_loc: str = ""
    var got_jsxs_loc: str = ""
    var got_frag_loc: str = ""
    for im in u4.bodies[0].imports {
        nm := u4.atoms.Name(im.import_atom)
        ln := u4.atoms.Name(im.local_atom)
        if nm == "jsx" { got_jsx_loc = ln }
        if nm == "jsxs" { got_jsxs_loc = ln }
        if nm == "Fragment" { got_frag_loc = ln }
    }
    Assert(got_jsx_loc == "_jsx$2")
    Assert(got_jsxs_loc == "_jsxs$1")
    Assert(got_frag_loc == "_Fragment$1")
}
