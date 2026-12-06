// Why: Tests TypeScript type-syntax parsing and AST erasure equivalence against plain JavaScript.
// What: `ParseTs`, `ErasesTo`, `ErasesToShape`, `ParseTsModule`, and 10 TypeScript syntax/erasure unit tests.
// How: Compares ASTs node-by-node between `.ts`/`.tsx` sources and equivalent JavaScript with type syntax replaced by spaces.

// Parses `text` as a TypeScript script; none on any error.
ParseTs(a: &Arena, text: str): ?ParseUnit from a {
    src := Source.FromStr(a, "t.ts", text, SourceKind.TypeScript, ParseGoal.ScriptGoal) else {
        return none
    }
    unit := ParseSource(a, src, ParseOptions.Default()) else {
        return none
    }
    if unit.canonical_error.IsSome() || unit.diagnostics.Len() > 0 {
        return none
    }
    return some(unit)
}

// The error a TypeScript script `text` fails with, or none when it parses.
TsErrorOf(a: &Arena, text: str): ?ParseErrorKind {
    src := Source.FromStr(a, "t.ts", text, SourceKind.TypeScript, ParseGoal.ScriptGoal) else {
        return none
    }
    unit := ParseSource(a, src, ParseOptions.Default()) else err {
        match err {
            ParseError(kind: k, pos: _, phase: _) { return some(k) }
            _ { return some(ParseErrorKind.LexicalError) }
        }
    }
    if d := unit.canonical_error {
        return some(d.kind)
    }
    return none
}

// Whether two units have the same bodies, node for node (kind, flags, operands and, when
// `with_pos`, position), the same extra words, and the same atoms: the TypeScript one erased to the
// JavaScript one. A member's modifiers move its start, so they are compared without positions.
SameTrees(t: &ParseUnit, j: &ParseUnit, with_pos: bool): bool {
    if t.bodies.Len() != j.bodies.Len() || t.atoms.Count() != j.atoms.Count() {
        return false
    }
    for i in 0..t.atoms.Count() {
        if t.atoms.Name(Trunc[u32](i)) != j.atoms.Name(Trunc[u32](i)) {
            return false
        }
    }
    for bi in 0..t.bodies.Len() {
        tb := &t.bodies[bi]
        jb := &j.bodies[bi]
        if tb.nodes.Len() != jb.nodes.Len() || tb.extra.Len() != jb.extra.Len() || tb.kind != jb.kind {
            return false
        }
        for k in 0..tb.nodes.Len() {
            x := tb.nodes[k]
            y := jb.nodes[k]
            if x.kind != y.kind || x.flags != y.flags || (with_pos && x.pos != y.pos) || x.a != y.a || x.b != y.b {
                return false
            }
        }
        for k in 0..tb.extra.Len() {
            if tb.extra[k] != jb.extra[k] {
                return false
            }
        }
    }
    return true
}

// `ts` (TypeScript) erases to `js` (JavaScript, its types blanked to spaces: same length).
ErasesTo(a: &Arena, ts_text: str, js_text: str): bool {
    if ts_text.Len() != js_text.Len() {
        return false
    }
    t := ParseTs(a, ts_text) else {
        return false
    }
    j := ParseOk(a, js_text, false) else {
        return false
    }
    return SameTrees(&t, &j, true)
}

// `ts` parses to the tree of `js` but for positions: modifiers that start a member erased.
ErasesToShape(a: &Arena, ts_text: str, js_text: str): bool {
    t := ParseTs(a, ts_text) else {
        return false
    }
    j := ParseOk(a, js_text, false) else {
        return false
    }
    return SameTrees(&t, &j, false)
}

test "TypeScript annotations erase: bindings, parameters, returns, `this`, optional and rest parameters" (sys: &System) {
    a := sys.arena
    // The comparison sees a moved node and a different name.
    Assert(!ErasesTo(a, "x = 1; ", " x = 1;"))
    Assert(!ErasesTo(a, "x = 1;", "y = 1;"))
    Assert(ErasesTo(a, "let x: number = 1, y: string[] = [];", "let x         = 1, y           = [];"))
    Assert(ErasesTo(a, "var d!: Map<string, Array<number>>;", "var d                             ;"))
    Assert(ErasesTo(a, "function f(a: number, b?: string, ...r: T[]): void {}", "function f(a        , b         , ...r     )       {}"))
    Assert(ErasesTo(a, "function g(this: Window, x = 1): x is Foo { return x }", "function g(              x = 1)           { return x }"))
    Assert(ErasesTo(a, "function h({ a, b }: { a: 1; b?: 2 } = o) {}", "function h({ a, b }                  = o) {}"))
    Assert(ErasesTo(a, "try {} catch (e: unknown) {}", "try {} catch (e         ) {}"))
    Assert(ErasesTo(a, "function k(): asserts v is string {}", "function k()                      {}"))
}

test "TypeScript type syntax: unions, functions, conditionals, mapped, tuples, templates, queries" (sys: &System) {
    a := sys.arena
    decls := [
        "let v: A | B & C;", "let v: | 'a' | 'b';", "let v: (a: number, b?: string) => void;",
        "let v: new (...args: any[]) => T;", "let v: abstract new () => object;", "let v: T extends U ? X : Y;",
        "let v: T extends (infer R)[] ? R : never;", "let v: T extends [infer H extends string, ...infer R] ? H : never;",
        "let v: { [K in keyof T]?: T[K] };", "let v: { readonly [K in keyof T as `get${K & string}`]-?: () => T[K] };",
        "let v: [a: number, b?: string, ...rest: boolean[]];", "let v: readonly string[];", "let v: unique symbol;",
        "let v: typeof x.y<number>;", "let v: import('m').N.T<U>;", "let v: T[K][];",
        "let v: { (x: number): string; new (x: number): T; [k: string]: any; m?<U>(u: U): void; get p(): number; readonly q: 1 };",
        "let v: -1 | 1n | true | null | undefined | void | this;", "let v: Array<Array<Array<number>>>;",
        "let v: Promise<Map<string, Set<number>>>= p;", "let v: `prefix-${string}-suffix`;", "let v: (() => void)[];",
        "let v: keyof typeof obj;",
    ]
    for d in decls {
        Assert(ParseTs(a, d).IsSome())
    }
}

test "TypeScript declarations erase: type, interface, declare, overloads, abstract members" (sys: &System) {
    a := sys.arena
    Assert(ErasesTo(a, "type P<T> = { x: T }; f();", ";                     f();"))
    Assert(ErasesTo(a, "interface I extends J<K>, L { m(): void } f();", ";                                         f();"))
    Assert(ErasesTo(a, "declare const c: number; f();", ";                        f();"))
    Assert(ErasesTo(a, "declare function d(x: number): void; f();", ";                                    f();"))
    Assert(ErasesTo(a, "declare class Q<T> extends R implements S { m(): void } f();", ";                                                       f();"))
    Assert(ErasesTo(a, "declare namespace N { const x: number } f();", ";                                       f();"))
    Assert(ErasesTo(a, "declare module 'm' { export const y: 1 } f();", ";                                        f();"))
    Assert(ErasesTo(a, "declare global { interface W {} } f();", ";                                 f();"))
    // Overload signatures erase; the implementation stays.
    Assert(ErasesTo(a, "function o(a: string): void; function o(a: any) {}", ";                            function o(a     ) {}"))
    // `type` and `declare` on a line of their own are names (tsc's same-line rule).
    Assert(ParseTs(a, "var type, declare; type\nx = 1; declare\nvar y").IsSome())
}

test "TypeScript classes: modifiers, optional and definite fields, abstract and declare members, heritage" (sys: &System) {
    a := sys.arena
    Assert(ErasesTo(a, "class C<T> extends B<T> implements I, J<T> { }", "class C    extends B                       { }"))
    Assert(ErasesToShape(a, "class C { public static readonly x: number = 1 }", "class C { static x = 1 }"))
    Assert(ErasesToShape(a, "class C { protected override m() {} }", "class C { m() {} }"))
    Assert(ErasesTo(a, "class C { y?: string; z!: number }", "class C { y         ; z          }"))
    Assert(ErasesTo(a, "class C { m<T>(a: T): T { return a } }", "class C { m   (a   )    { return a } }"))
    // Members with no run-time existence leave no element at all.
    u := ParseTs(a, "abstract class A { declare d: number; abstract m(): void; [k: string]: any; n(): void; n() {} }").Must()
    Assert(u.bodies.Len() == 2) // the script and `n`'s one body
    // Constructor overloads and its implementation: one constructor.
    Assert(ParseTs(a, "class K { constructor(a: string); constructor(a: any) {} }").IsSome())
    // A private method's overloads declare its name once.
    Assert(ParseTs(a, "class P { #m(a: string): void; #m(a: any) {} n() { this.#m(1) } }").IsSome())
    // A parameter property lowers to `this.a = a;` in the constructor body.
    Assert(ParseTs(a, "class K { constructor(private a: number) {} }").IsSome())
}

test "TypeScript expressions: as, satisfies, non-null, type arguments and type assertions erase" (sys: &System) {
    a := sys.arena
    Assert(ErasesTo(a, "x = y as unknown as T;", "x = y                ;"))
    Assert(ErasesTo(a, "x = { a: 1 } satisfies R;", "x = { a: 1 }            ;"))
    Assert(ErasesTo(a, "x = [1] as const;", "x = [1]         ;"))
    Assert(ErasesTo(a, "x = a!.b!.c!;", "x = a .b .c ;"))
    Assert(ErasesTo(a, "f<T>(x); new C<T, U>(y);", "f   (x); new C      (y);"))
    Assert(ErasesTo(a, "g = f<string>;", "g = f        ;"))
    Assert(ErasesTo(a, "x = a + b as number;", "x = a + b          ;"))
    // `<T>x` in `.ts` asserts a type: erased to its operand.
    Assert(ErasesTo(a, "x = <any>y;", "x =      y;"))
}

test "TypeScript type arguments are speculative: tsc's rule picks a comparison where it must (05 2)" (sys: &System) {
    a := sys.arena
    // `a < b > (c)`: `(` follows the list, so the list is type arguments: a call of `a`.
    Assert(ErasesTo(a, "a < b > (c);", "a       (c);"))
    // `+`, `-`, `<` and `>` after the `>` never follow type arguments: comparisons.
    Assert(ErasesTo(a, "x = a < b > +c;", "x = a < b > +c;"))
    Assert(ErasesTo(a, "x = a < b > -c;", "x = a < b > -c;"))
    // An expression start after `>` makes it a comparison too (`(a < b) > c`).
    Assert(ErasesTo(a, "x = a < b > c;", "x = a < b > c;"))
    // A line break or a binary operator after `>` keeps the type arguments.
    Assert(ErasesTo(a, "x = f<T>\ny;", "x = f   \ny;"))
    Assert(ErasesTo(a, "x = f<T> || y;", "x = f    || y;"))
    // `>>` closes two lists one `>` at a time.
    Assert(ErasesTo(a, "f<A<B>>(x);", "f      (x);"))
    // A joined `>=`, `>>` or `>>>` after the last type is an operator, never the list's close.
    Assert(ErasesTo(a, "x = a < b >= c;", "x = a < b >= c;"))
    Assert(ErasesTo(a, "x = a < b >>> c;", "x = a < b >>> c;"))
    Assert(ErasesTo(a, "x = a < b >> c;", "x = a < b >> c;"))
    // A plain comparison chain is untouched.
    Assert(ErasesTo(a, "x = a < b && c > d;", "x = a < b && c > d;"))
}

test "TypeScript arrows: annotated, optional and generic parameters, return types, rewinding at `:`" (sys: &System) {
    a := sys.arena
    Assert(ErasesTo(a, "f = (a: number, b?: string): void => {};", "f = (a        , b         )       => {};"))
    Assert(ErasesTo(a, "f = <T>(x: T): T => x;", "f =    (x   )    => x;"))
    Assert(ErasesTo(a, "f = (a = 1, b: T = 2) => a;", "f = (a = 1, b    = 2) => a;"))
    Assert(ErasesTo(a, "f = async (x: number): Promise<void> => {};", "f = async (x        )                => {};"))
    Assert(ErasesTo(a, "f = (): void => {};", "f = ()       => {};"))
    // `c ? (x) : y`: the `:` is the conditional's, rewound after the return-type attempt.
    Assert(ErasesTo(a, "z = c ? (x) : y;", "z = c ? (x) : y;"))
    // In a true arm a plain list takes no return type: `y => y` is the false arm.
    Assert(ErasesTo(a, "z = c ? (x) : y => y;", "z = c ? (x) : y => y;"))
    // Parentheses opened in the arm allow one again.
    Assert(ErasesTo(a, "z = c ? ((x): T => x) : y;", "z = c ? ((x)    => x) : y;"))
    // Parameter syntax in a list that is no arrow's is an error.
    Assert(ParseTs(a, "z = (a: number);").IsNone())
    Assert(ParseTs(a, "z = (a?);").IsNone())
    // In `.tsx`, `<T,>` is a generic arrow while `<T>` is parsed as JSX.
    src := Source.FromStr(a, "t.tsx", "f = <T,>(x: T) => x;", SourceKind.Tsx, ParseGoal.ScriptGoal) else {
        Assert(false)
        return
    }
    _ = ParseSource(a, src, ParseOptions.Default()) else {
        Assert(false)
        return
    }
}

test "TypeScript run-time forms lower cleanly; JavaScript sources see no TypeScript" (sys: &System) {
    a := sys.arena
    Assert(ParseTs(a, "enum E { A }").IsSome())
    Assert(ParseTs(a, "const enum E { A }").IsSome())
    Assert(ParseTs(a, "namespace N {}").IsSome())
    // A JavaScript script gives none of the TypeScript forms a meaning.
    Assert(ParseOk(a, "let x: number = 1;", false).IsNone())
    Assert(ParseOk(a, "x = y as T;", false).IsNone())
    Assert(ParseOk(a, "x = a!;", false).IsNone())
    Assert(ParseOk(a, "type\nx = 1", false).IsSome())
}

test "TS3: `alwaysStrict` is not read: a .ts script is sloppy unless it says otherwise" (sys: &System) {
    Assert(ParseTs(sys.arena, "with (o) { x }").IsSome())
    Assert(ParseTs(sys.arena, "'use strict'; with (o) { x }").IsNone())
}

// Parses `text` as a TypeScript module; none on any error.
ParseTsModule(a: &Arena, text: str): ?ParseUnit from a {
    src := Source.FromStr(a, "m.mts", text, SourceKind.TypeScriptModule, ParseGoal.ModuleGoal) else {
        return none
    }
    unit := ParseSource(a, src, ParseOptions.Default()) else {
        return none
    }
    if unit.canonical_error.IsSome() || unit.diagnostics.Len() > 0 {
        return none
    }
    return some(unit)
}

// The error a TypeScript module `text` fails with, or none when it parses.
TsModuleErrorOf(a: &Arena, text: str): ?ParseErrorKind {
    src := Source.FromStr(a, "m.mts", text, SourceKind.TypeScriptModule, ParseGoal.ModuleGoal) else {
        return none
    }
    unit := ParseSource(a, src, ParseOptions.Default()) else err {
        match err {
            ParseError(kind: k, pos: _, phase: _) { return some(k) }
            _ { return some(ParseErrorKind.LexicalError) }
        }
    }
    if d := unit.canonical_error {
        return some(d.kind)
    }
    return none
}

test "TypeScript modules: `type`-marked imports and exports erase; nothing is elided by its use (TS1)" (sys: &System) {
    a := sys.arena
    // Type-only statements leave no import, no export and no module request.
    u := ParseTsModule(a, "import type { A } from 'm'; import type B from 'm'; import type * as C from 'm'; export type { A }; export type * from 'm'; export type T = 1; export interface I {} export declare const c: number; export default interface D {}").Must()
    Assert(u.bodies[0].imports.Len() == 0)
    Assert(u.bodies[0].exports.Len() == 0)
    // A `type`-marked specifier goes; the import stays, a module request with its other names.
    v := ParseTsModule(a, "import { type A, b } from 'm'; import { type C } from 'n'; export { type A as X, b };").Must()
    Assert(v.bodies[0].imports.Len() == 1)
    Assert(v.bodies[0].exports.Len() == 1)
    var imports := 0
    span := int(v.bodies[0].nodes[0].a)
    for k in 0..int(v.bodies[0].extra[span]) {
        if v.bodies[0].nodes[int(v.bodies[0].extra[span + 1 + k])].kind == NodeKind.ImportDecl {
            imports += 1
        }
    }
    Assert(imports == 2)
    // An import used only as a type is kept (verbatimModuleSyntax): its use is never looked at.
    w := ParseTsModule(a, "import { P } from 'm'; let p: P;").Must()
    Assert(w.bodies[0].imports.Len() == 1)
    // `import type from 'm'` imports a default named `type`.
    x := ParseTsModule(a, "import type from 'm';").Must()
    Assert(x.bodies[0].imports.Len() == 1)
    // An exported abstract class and an exported overloaded function export once each.
    y := ParseTsModule(a, "export abstract class K {} export function f(a: string): void; export function f(a: any) {}").Must()
    Assert(y.bodies[0].exports.Len() == 2)
    // `export ;` is no erased declaration.
    Assert(ParseTsModule(a, "export ;").IsNone())
    // `import x =`, `export =`, and `export import x =` lower cleanly in modules.
    Assert(ParseTsModule(a, "import x = require('m');").IsSome())
    Assert(ParseTsModule(a, "export = x;").IsSome())
    z := ParseTsModule(a, "export import a = b.c;").Must()
    Assert(z.bodies[0].exports.Len() == 1)
}
