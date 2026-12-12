// Why: Built-in TypeScript, TSX, and Lumen+Verify conformance test corpus for `oct_tsconf`.
// What: `AddCase`, `AddTsOk`, `AddTsModOk`, `AddTsErr`, `AddTsxOk`, `AddTsxErr`, and `AppendBuiltinCorpus`.
// How: Registers positive and negative TS/TSX syntax, type-erasure, JSX lowering, line-table preservation, and end-to-end bytecode verification cases.

import oct_front.prism
import oct_front.prism.ts

AddCase(
    out: mut List[ConfCase],
    name: str,
    source: str,
    kind: prism.SourceKind,
    goal: prism.ParseGoal,
    jsx: ts.JsxOptions,
    experimental_structs: bool,
    compile: bool,
    expect_error: bool,
): OutOfMemory!void {
    try out.Push(ConfCase(
        name: name,
        source: source,
        kind: kind,
        goal: goal,
        jsx: jsx,
        experimental_structs: experimental_structs,
        compile: compile,
        expect_error: expect_error,
        check_lines: !expect_error,
    ))
}

AddTsOk(out: mut List[ConfCase], name: str, source: str): OutOfMemory!void {
    try AddCase(out, name, source, prism.SourceKind.TypeScript, prism.ParseGoal.ScriptGoal, ts.JsxOptions.Default(), false, true, false)
}

AddTsModOk(out: mut List[ConfCase], name: str, source: str): OutOfMemory!void {
    try AddCase(out, name, source, prism.SourceKind.TypeScriptModule, prism.ParseGoal.ModuleGoal, ts.JsxOptions.Default(), false, false, false)
}

AddTsErr(out: mut List[ConfCase], name: str, source: str): OutOfMemory!void {
    try AddCase(out, name, source, prism.SourceKind.TypeScript, prism.ParseGoal.ScriptGoal, ts.JsxOptions.Default(), false, false, true)
}

AddTsxOk(out: mut List[ConfCase], name: str, source: str, jsx: ts.JsxOptions): OutOfMemory!void {
    try AddCase(out, name, source, prism.SourceKind.Tsx, prism.ParseGoal.ScriptGoal, jsx, false, true, false)
}

AddTsxErr(out: mut List[ConfCase], name: str, source: str): OutOfMemory!void {
    try AddCase(out, name, source, prism.SourceKind.Tsx, prism.ParseGoal.ScriptGoal, ts.JsxOptions.Default(), false, false, true)
}

AppendBuiltinCorpus(a: &Arena, out: mut List[ConfCase]): OutOfMemory!void {
    _ = a
    classic := ts.JsxOptions.Default()
    auto_jsx := ts.JsxOptions(mode: ts.JsxMode.Automatic, factory: "React.createElement", fragment_factory: "React.Fragment", import_source: "react", ssr_template_lowering: false, ssr_template_defs: false)
    custom_jsx := ts.JsxOptions(mode: ts.JsxMode.Classic, factory: "h", fragment_factory: "Frag", import_source: "preact", ssr_template_lowering: false, ssr_template_defs: false)

    // --- 1. TypeScript erasure & type grammar ---
    try AddTsOk(out, "ts/erasure-bindings", "let x: number = 1;\nconst y: readonly string[] = ['a'];\nvar d!: Map<string, number>;")
    try AddTsOk(out, "ts/erasure-decls", "type Id<T> = T extends infer U ? U : never;\ninterface Box<T> { value: T }\ndeclare const env: string;\nfunction f(a: string): void;\nfunction f(a: any) { return a; }")
    try AddTsOk(out, "ts/erasure-exprs", "let v: unknown = 1;\nlet a = (v as number)!;\nlet b = { k: 1 } satisfies Record<string, number>;\nlet c = <string>v;\nlet fn = <T>(x: T): T => x;")
    try AddTsOk(out, "ts/erasure-class-mods", "abstract class Base<T> { abstract run(): T; declare tag: string; }\nclass Impl extends Base<number> implements Box<number> { public readonly value: number = 1; protected override run(): number { return this.value; } }")

    // --- 2. TypeScript runtime lowering (enum, const enum, namespace, param-props, import=/export=, decorators) ---
    try AddTsOk(out, "ts/enum-numeric-and-const", "enum Bits { Zero, One = 1 << 0, Two = 1 << 1, Both = One | Two, Neg = ~0 }\nconst v = Bits.Both + Bits[1].length;")
    try AddTsOk(out, "ts/enum-string-and-merge", "enum Str { A = 'a', B = `b`, AB = A + B }\nenum M { X = 1 }\nenum M { Y = 2 }\nlet r = Str.AB + M.X + M.Y;")
    try AddTsOk(out, "ts/const-enum-inline", "const enum Mode { Fast = 1, Peak = 2, Label = 'ok' }\nlet x = Mode.Fast + Mode.Peak;\nlet s = Mode['Label'];")
    try AddTsOk(out, "ts/namespace-dotted-merge", "namespace App.Core {\n  export const version = 1;\n  export function getVer() { return version; }\n  export enum State { Idle, Busy }\n  export class Runner { state = State.Idle; }\n  export type Ignored = number;\n}\nnamespace App.Core {\n  export const extra = 2;\n}\nlet res = App.Core.getVer() + App.Core.extra;")
    try AddTsOk(out, "ts/param-props-base", "class Vec {\n  constructor(public x: number, private readonly y: number = 0) {\n    this.x += y;\n  }\n}\nnew Vec(1, 2);")
    try AddTsOk(out, "ts/param-props-derived", "class Base { constructor(public a: number) {} }\nclass Sub extends Base {\n  constructor(a: number, public b: number, protected c: string) {\n    super(a);\n    this.b += 1;\n  }\n}\nnew Sub(1, 2, 'ok');")
    try AddTsOk(out, "ts/import-export-equals", "import fs = require('fs');\nnamespace NS { export const k = 42; }\nimport k = NS.k;\nexport = { fs, k };")
    try AddTsOk(out, "ts/decorators-erasure", "@sealed\n@tag('v1')\nclass Service {\n  @field x: number = 1;\n  @method()\n  handle(@inject('ctx') ctx: unknown, @rest ...args: any[]) {\n    return [this.x, ctx, args];\n  }\n}")
    try AddTsModOk(out, "ts/module-type-only-and-runtime", "import type { T } from 'm';\nimport type X = require('t');\nimport { type A, b } from 'm';\nexport type { T };\nexport enum E { K = 1 }\nexport const enum CE { V = 2 }\nexport namespace N { export const n = CE.V; }\nexport import alias = N.n;\nexport abstract class Base {}\nexport default @dec class Main extends Base {}")

    // --- 3. TSX / JSX lowering (Classic, Automatic, Custom, TS4 line preservation) ---
    try AddTsxOk(out, "tsx/classic-full", "const view = (\n  <div id=\"root\" data-test={1} disabled {...props}>\n    Hello &amp; &#65;\n    <UI.Button<string> icon={<Icon />} onClick={() => 1}>\n      Click{/* comment */}\n    </UI.Button>\n  </div>\n);", classic)
    try AddTsxOk(out, "tsx/classic-fragment-custom", "const f = <>\n  <my-el />\n  <svg:path xml:lang=\"en\" />\n</>;", custom_jsx)
    try AddTsxOk(out, "tsx/automatic-jsx-jsxs-key", "const list = (\n  <>\n    <Item key=\"k1\" label=\"one\" />\n    <List key={2}>\n      <span>a</span>\n      <span>b</span>\n    </List>\n  </>\n);", auto_jsx)
    try AddTsxOk(out, "tsx/generic-arrow-and-type-args", "const id = <T,>(x: T): T => x;\nconst box = <Box<number>>value</Box>;\nconst eq = <div>=ok</div>;", classic)

    // --- 4. Lumen bytecode emission + lumen/verify (LV1-LV16) end-to-end ---
    try AddTsOk(out, "lumen/class-extends-super-private", "class Base {\n  #secret = 10;\n  static #count = 0;\n  static { Base.#count += 1; }\n  constructor(v: number) { this.#secret += v; }\n  #get() { return this.#secret; }\n  get val() { return this.#get(); }\n  set val(x: number) { this.#secret = x; }\n  has(o: any) { return #secret in o; }\n}\nclass Child extends Base {\n  x = 1;\n  constructor(v: number) { super(v); }\n  read() { return super.val + super['val']; }\n  write(v: number) { super.val = v; super['val'] = v; }\n}\nconst CExpr = class extends Child {};\nnew CExpr(5);")
    try AddTsOk(out, "lumen/class-derived-arrow-super", "class Base {}\nclass Sub extends Base {\n  constructor() {\n    const init = () => { super(); return this; };\n    init();\n  }\n}")
    try AddTsOk(out, "lumen/class-default-ctors", "class A { x = 1; }\nclass B extends A { y = 2; }\nnew B();")
    try AddTsOk(out, "lumen/using-scopes-and-loops", "function f(a: any, xs: any) {\n  using r1 = a;\n  { using r2 = a; if (r1) return r2; }\n  for (using r3 = a; false;) {}\n  for (using item of xs) { if (!item) break; }\n  switch (a) { case 1: { using r4 = a; break; } }\n  return r1;\n}")
    try AddTsOk(out, "lumen/new-target-and-arrow", "function F() {\n  const arrow = () => new.target;\n  return [new.target, arrow()];\n}\nnew F();")
    try AddTsOk(out, "lumen/direct-eval-sloppy-strict", "function sloppy(s: string, args: any[]) {\n  let x = 1;\n  eval(s);\n  eval(...args);\n  return x;\n}\nfunction strictEval(s: string) {\n  'use strict';\n  let y = 2;\n  return eval(s) + y;\n}")
    try AddTsOk(out, "lumen/delete-global-sloppy", "function delGlobal() { return delete someGlobalVar; }")
    try AddTsOk(out, "lumen/lexical-arguments-write", "function f(a: number) {\n  const set = (v: number) => { arguments = v; return arguments; };\n  return set(a);\n}")
    try AddTsOk(out, "lumen/proto-literal-distinction", "let p = {};\nlet a = { __proto__: p, x: 1 };\nlet b = { '__proto__': p };\nlet c = { ['__proto__']: p };\nlet __proto__ = p;\nlet d = { __proto__ };")
    try AddCase(out, "lumen/shared-struct-full", "shared struct Base { a = 1; b; }\nlet k = 'dyn';\nshared struct Sub extends Base { [k] = 2; c = 3; }\nnew Sub();", prism.SourceKind.TypeScript, prism.ParseGoal.ScriptGoal, classic, true, true, false)
    try AddTsOk(out, "lumen/compound-keyed-single-topropertykey", "function f(o: any, k: any) {\n  o[k] += 1;\n  o[k]++;\n  ++o[k];\n  o[k] &&= 2;\n  o[k] ||= 3;\n  o[k] ??= 4;\n  return o[k];\n}")
    try AddTsOk(out, "lumen/with-call-receiver", "function f(o: any) {\n  with (o) {\n    return method(1, 2);\n  }\n}")

    // --- 5. Negative conformance cases (must fail cleanly without panic, G1) ---
    try AddTsErr(out, "neg/ts-enum-missing-init-after-str", "enum E { A = 's', B }")
    try AddTsErr(out, "neg/ts-const-enum-computed", "const enum E { A = getVal() }")
    try AddTsErr(out, "neg/ts-param-prop-in-fn", "function f(public x: number) {}")
    try AddTsErr(out, "neg/ts-param-prop-in-method", "class C { m(private x: number) {} }")
    try AddTsErr(out, "neg/ts-param-prop-destruct", "class C { constructor(public { x }: any) {} }")
    try AddTsErr(out, "neg/ts-param-prop-abstract", "class C { constructor(abstract x: number) {} }")
    try AddTsxErr(out, "neg/tsx-mismatched-tag", "const x = <div></span>;")
    try AddTsxErr(out, "neg/tsx-bad-fragment-close", "const x = <></div>;")
    try AddTsxErr(out, "neg/tsx-unclosed-tag", "const x = <div>hello;")
    try AddTsxErr(out, "neg/tsx-unescaped-rbrace", "const x = <div>}</div>;")
    try AddTsxErr(out, "neg/tsx-unescaped-gt", "const x = <div>></div>;")
    try AddTsErr(out, "neg/js-strict-delete-ident", "'use strict'; delete x;")
    try AddTsErr(out, "neg/js-new-target-toplevel", "let x = new.target;")
    try AddTsErr(out, "neg/js-undeclared-private", "class C { m() { return this.#missing; } }")
    try AddTsErr(out, "neg/js-super-call-in-base", "class C { constructor() { super(); } }")
    try AddTsErr(out, "neg/js-using-script-toplevel", "using x = res;")
}
