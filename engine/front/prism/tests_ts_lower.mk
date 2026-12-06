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

test "TypeScript parameter properties and decorators: base/derived injection, validation, erasure" (sys: &System) {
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

    // Decorators erase cleanly on classes, exported classes, class elements, and parameters.
    dec := ParseTsModule(a, "@sealed @ns.tag(1) export class Svc { @prop x = 1; @log() m(@inject('k') a: number, @tag ...r: any[]) { return a; } }").Must()
    Assert(dec.bodies[0].exports.Len() == 1)
    // Decorator `@` before computed member on next line does not swallow `[k]`.
    Assert(ParseTs(a, "class D { @dec\n[k]() {} }").IsSome())
    // Export default decorated class.
    Assert(ParseTsModule(a, "export default @dec class DefaultSvc {}").IsSome())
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
    custom := ts.JsxOptions(mode: ts.JsxMode.Classic, factory: "h", fragment_factory: "Frag", import_source: "preact")
    f := ParseTsxWith(a, "const x = <><span>1</span><span>2</span></>;", custom).Must()
    Assert(CountNodes(&f, 0, NodeKind.CallExpr) == 3)
    Assert(f.atoms.Lookup("h") != NoAtom)
    Assert(f.atoms.Lookup("Frag") != NoAtom)

    // Automatic mode: `_jsx` (0/1 child), `_jsxs` (2+ children), `_Fragment`, `key` lifted to 3rd arg.
    auto_opts := ts.JsxOptions(mode: ts.JsxMode.Automatic, factory: "React.createElement", fragment_factory: "React.Fragment", import_source: "react")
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
