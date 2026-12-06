// Why: Tests parser AST construction, ASI, cover-grammar error flushing/rewriting, classes, modules, and `shared struct` declarations.
// What: `ParseOk`, `ExpectSyntaxFail`, `HasNodeKind`, `ParseOkStructs`, and parser unit tests.
// How: `ParseOk` verifies clean parsing, zero diagnostics, and skim-vs-parser body parity on every positive test case.

ParseOk(a: &Arena, text: str, is_mod: bool): ?ParseUnit from a {
    opts := ParseOptions.Default()
    unit := if is_mod {
        ParseModule(a, "mod.mjs", text, opts) else { return none }
    } else {
        ParseScript(a, "test.js", text, opts) else { return none }
    }
    if unit.canonical_error.IsSome() || unit.diagnostics.Len() > 0 || !SkimParityHolds(a, text, is_mod) {
        return none
    }
    return some(unit)
}

ExpectSyntaxFail(a: &Arena, text: str, is_mod: bool, opts: ParseOptions, want: ParseErrorKind): bool {
    if is_mod {
        _ = ParseModule(a, "err.mjs", text, opts) else err {
            match err {
                ParseError(kind: k, pos: _, phase: _) {
                    return k == want
                }
                _ {
                    return false
                }
            }
        }
        return false
    }
    _ = ParseScript(a, "err.js", text, opts) else err {
        match err {
            ParseError(kind: k, pos: _, phase: _) {
                return k == want
            }
            _ {
                return false
            }
        }
    }
    return false
}

HasNodeKind(br: &BodyRecord, kind: NodeKind): bool {
    for n in br.nodes {
        if n.kind == kind {
            return true
        }
    }
    return false
}

test "AstNode size is 16 bytes (03 F2)" (sys: &System) {
    _ = sys
    Assert(SizeOf[AstNode]() == 16)
}

test "parser statements: block, empty, expr, if/else, loops, switch, break/continue/return/throw/try/with/debugger/label" (sys: &System) {
    a := sys.arena

    u1 := ParseOk(a, "; { a; b; }", false).Must()
    Assert(HasNodeKind(&u1.bodies[0], NodeKind.EmptyStmt))
    Assert(HasNodeKind(&u1.bodies[0], NodeKind.Block))
    Assert(HasNodeKind(&u1.bodies[0], NodeKind.ExprStmt))

    u2 := ParseOk(a, "if (x) a(); else b();", false).Must()
    Assert(HasNodeKind(&u2.bodies[0], NodeKind.IfStmt))

    u3 := ParseOk(a, "while (cond) step(); do step(); while (cond);", false).Must()
    Assert(HasNodeKind(&u3.bodies[0], NodeKind.WhileStmt))
    Assert(HasNodeKind(&u3.bodies[0], NodeKind.DoWhileStmt))

    u4 := ParseOk(a, "for (let i = 0; i < 10; i++) {} for (var k in obj) {} for (const v of arr) {} async function f() { for await (const x of stream) {} }", false).Must()
    Assert(HasNodeKind(&u4.bodies[0], NodeKind.ForStmt))
    Assert(HasNodeKind(&u4.bodies[0], NodeKind.ForInStmt))
    Assert(HasNodeKind(&u4.bodies[0], NodeKind.ForOfStmt))
    Assert(u4.bodies.Len() == 2)
    Assert(HasNodeKind(&u4.bodies[1], NodeKind.ForOfStmt))

    u5 := ParseOk(a, "outer: switch (v) { case 1: break outer; case 2: default: break; }", false).Must()
    Assert(HasNodeKind(&u5.bodies[0], NodeKind.LabelledStmt))
    Assert(HasNodeKind(&u5.bodies[0], NodeKind.SwitchStmt))
    Assert(HasNodeKind(&u5.bodies[0], NodeKind.SwitchCase))
    Assert(HasNodeKind(&u5.bodies[0], NodeKind.BreakStmt))

    u6 := ParseOk(a, "loop: for (let i = 0; i < 3; i++) { if (i === 1) continue loop; continue; }", false).Must()
    Assert(HasNodeKind(&u6.bodies[0], NodeKind.ContinueStmt))

    u7 := ParseOk(a, "function ret(x) { if (!x) return; return x + 1; }", false).Must()
    Assert(HasNodeKind(&u7.bodies[1], NodeKind.ReturnStmt))

    u_try := ParseOk(a, "try { throw new Error('e'); } catch (e) {} try { a(); } catch {} finally { cleanup(); }", false).Must()
    Assert(HasNodeKind(&u_try.bodies[0], NodeKind.ThrowStmt))
    Assert(HasNodeKind(&u_try.bodies[0], NodeKind.TryStmt))
    Assert(HasNodeKind(&u_try.bodies[0], NodeKind.CatchClause))

    u9 := ParseOk(a, "with (obj) { debugger; }", false).Must()
    Assert(HasNodeKind(&u9.bodies[0], NodeKind.WithStmt))
    Assert(HasNodeKind(&u9.bodies[0], NodeKind.DebuggerStmt))
    Assert(u9.bodies[0].has_with)
}

test "parser declarations: var, let, const, using, await using, functions, generators, async" (sys: &System) {
    a := sys.arena

    u1 := ParseOk(a, "var x = 1, y; let a = 2, b; const c = 3;", false).Must()
    Assert(HasNodeKind(&u1.bodies[0], NodeKind.VarDecl))
    Assert(HasNodeKind(&u1.bodies[0], NodeKind.LexicalDecl))

    u2 := ParseOk(a, "{ using r1 = acquire(); } async function af() { await using r2 = acquireAsync(); }", false).Must()
    Assert(HasNodeKind(&u2.bodies[0], NodeKind.LexicalDecl))
    Assert(HasNodeKind(&u2.bodies[1], NodeKind.LexicalDecl))

    u3 := ParseOk(a, "function f(a, b) {} function* g(a) { yield a; yield* other(); } async function h(a) { await a; } async function* ag(a) { yield await a; }", false).Must()
    Assert(u3.bodies.Len() == 5)
    Assert(u3.bodies[1].kind == FunctionKind.Function)
    Assert(u3.bodies[2].kind == FunctionKind.Generator)
    Assert(u3.bodies[3].kind == FunctionKind.AsyncFunction)
    Assert(u3.bodies[4].kind == FunctionKind.AsyncGenerator)
    Assert(HasNodeKind(&u3.bodies[2], NodeKind.YieldExpr))
    Assert(HasNodeKind(&u3.bodies[3], NodeKind.AwaitExpr))
    Assert(HasNodeKind(&u3.bodies[4], NodeKind.YieldExpr))
    Assert(HasNodeKind(&u3.bodies[4], NodeKind.AwaitExpr))
}

test "parser expressions, precedence, literals, templates (tagged invalid escape), optional chains" (sys: &System) {
    a := sys.arena

    u1 := ParseOk(a, "const r = 1 + 2 * 3 ** 2 ** 1 - (4 / 2); const b = a ?? (c && d); const n = (-2) ** 3;", false).Must()
    Assert(HasNodeKind(&u1.bodies[0], NodeKind.BinaryExpr))
    Assert(HasNodeKind(&u1.bodies[0], NodeKind.LogicalExpr))

    u2 := ParseOk(a, "const s = 'hi'; const bi = 12345678901234567890n; const re = /ab+c/gi; const t = true; const f = false; const z = null;", false).Must()
    Assert(HasNodeKind(&u2.bodies[0], NodeKind.LiteralStr))
    Assert(HasNodeKind(&u2.bodies[0], NodeKind.LiteralBigInt))
    Assert(HasNodeKind(&u2.bodies[0], NodeKind.LiteralRegex))
    Assert(HasNodeKind(&u2.bodies[0], NodeKind.LiteralBool))
    Assert(HasNodeKind(&u2.bodies[0], NodeKind.LiteralNull))
    Assert(u2.lits.bigints.Len() == 1)
    Assert(u2.lits.regexes.Len() == 1)

    // Tagged template allows invalid escapes (`cooked == none`); untagged valid template has `cooked != none`.
    u3 := ParseOk(a, "const a = `x\\n${1 + 2}y`; const b = tag`\\unicode\\xZZ${x}`;", false).Must()
    Assert(HasNodeKind(&u3.bodies[0], NodeKind.TemplateExpr))
    Assert(HasNodeKind(&u3.bodies[0], NodeKind.TaggedTemplateExpr))
    Assert(u3.lits.quasis.Len() == 4)
    Assert(u3.lits.quasis.Items()[0].cooked.IsSome())
    Assert(u3.lits.quasis.Items()[2].cooked.IsNone())

    u4 := ParseOk(a, "const v = a?.b?.[c]?.(1, ...rest) ?? fallback; const p = new Foo(1, 2);", false).Must()
    Assert(HasNodeKind(&u4.bodies[0], NodeKind.OptChainExpr))
    Assert(HasNodeKind(&u4.bodies[0], NodeKind.CallExpr))
    Assert(HasNodeKind(&u4.bodies[0], NodeKind.NewExpr))
    Assert(HasNodeKind(&u4.bodies[0], NodeKind.SpreadExpr))

    u5 := ParseOk(a, "function ctor() { return new.target; }", false).Must()
    Assert(HasNodeKind(&u5.bodies[1], NodeKind.MetaProperty))
    Assert(u5.bodies[1].uses_new_target)

    u6 := ParseOk(a, "const o = { a: 1, b, [k]: 2, m(x) { return x; }, get g() { return 1; }, set g(v) {}, ...rest }; const arr = [1, , ...xs];", false).Must()
    Assert(HasNodeKind(&u6.bodies[0], NodeKind.ObjectExpr))
    Assert(HasNodeKind(&u6.bodies[0], NodeKind.Property))
    Assert(HasNodeKind(&u6.bodies[0], NodeKind.ArrayExpr))
    Assert(HasNodeKind(&u6.bodies[0], NodeKind.Elision))
}

test "parser ASI edge cases" (sys: &System) {
    a := sys.arena

    u := ParseOk(a, "function f(x) {\n  return\n  x + 1\n}\nthrow_wrap: {\n  let a = 1\n  a\n  ++a\n  a--\n}\nconst g = () =>\n  1 + 2\n", false).Must()
    Assert(u.bodies.Len() == 3)
    Assert(HasNodeKind(&u.bodies[1], NodeKind.ReturnStmt))
    Assert(HasNodeKind(&u.bodies[0], NodeKind.UpdateExpr))
}

test "parser cover grammars: arrows, async arrows, destructuring assignment & binding defaults/rest" (sys: &System) {
    a := sys.arena

    u1 := ParseOk(a, "const f0 = () => 42; const f1 = x => x + 1; const f2 = (a, b = 1, ...rest) => ({ a, b, rest });", false).Must()
    Assert(u1.bodies.Len() == 4)
    Assert(u1.bodies[1].declared_param_count == 0)
    Assert(u1.bodies[2].declared_param_count == 1)
    Assert(u1.bodies[3].declared_param_count == 3)
    Assert(u1.bodies[3].length_count == 1)
    Assert(!u1.bodies[3].has_simple_params)

    u2 := ParseOk(a, "const a1 = async x => await x; const a2 = async (a, { b: c = 2 }, ...[d, e]) => await c;", false).Must()
    Assert(u2.bodies.Len() == 3)
    Assert(u2.bodies[1].kind == FunctionKind.AsyncArrow)
    Assert(u2.bodies[2].kind == FunctionKind.AsyncArrow)
    Assert(!u2.bodies[2].has_simple_params)

    u3 := ParseOk(a, "let a, b, c, rest; ({ a, x: b = 10, ...rest } = obj); [a, , b = 2, ...[c]] = arr;", false).Must()
    Assert(HasNodeKind(&u3.bodies[0], NodeKind.ObjectPattern))
    Assert(HasNodeKind(&u3.bodies[0], NodeKind.ArrayPattern))
    Assert(HasNodeKind(&u3.bodies[0], NodeKind.AssignPattern))
    Assert(HasNodeKind(&u3.bodies[0], NodeKind.RestElement))
}

test "parser cover-error unit tests (invalid leftover cover grammars)" (sys: &System) {
    a := sys.arena
    opts := ParseOptions.Default()

    // Empty parens not followed by `=>`
    Assert(ExpectSyntaxFail(a, "()", false, opts, ParseErrorKind.InvalidCoverGrammar))
    // Spread/rest in paren expr not followed by `=>`
    Assert(ExpectSyntaxFail(a, "(...x)", false, opts, ParseErrorKind.InvalidCoverGrammar))
    // Trailing comma in paren expr not followed by `=>`
    Assert(ExpectSyntaxFail(a, "(a,)", false, opts, ParseErrorKind.InvalidCoverGrammar))
    // CoverInitializedName `{a = 1}` outside destructuring assignment or arrow params
    Assert(ExpectSyntaxFail(a, "({a = 1})", false, opts, ParseErrorKind.InvalidCoverGrammar))
    Assert(ExpectSyntaxFail(a, "x = {a = 1}", false, opts, ParseErrorKind.InvalidCoverGrammar))
    // Rest parameter with trailing comma before `=>`
    Assert(ExpectSyntaxFail(a, "(...a,) => 1", false, opts, ParseErrorKind.InvalidCoverGrammar))
    // Rest element in destructuring assignment with trailing comma
    Assert(ExpectSyntaxFail(a, "[...a,] = arr", false, opts, ParseErrorKind.InvalidAssignmentTarget))
    // Compound assignment to pattern
    Assert(ExpectSyntaxFail(a, "([a] += [1])", false, opts, ParseErrorKind.InvalidAssignmentTarget))
}

test "parser classes: declarations, expressions, extends, methods, fields, private #x, static blocks" (sys: &System) {
    a := sys.arena

    src := "class Base { #secret = 42; constructor(v) { this.#secret = v; } } class Sub extends Base { constructor() { super(1); } #x = 1; static #s = 2; static { Sub.#s = 3; } get #p() { return this.#x; } set #p(v) { this.#x = v; } *gen() { yield 1; } async m() { return #x in this; } } const C = class Named { a = 1; };"
    u := ParseOk(a, src, false).Must()
    Assert(HasNodeKind(&u.bodies[0], NodeKind.ClassDecl))
    Assert(HasNodeKind(&u.bodies[0], NodeKind.ClassExpr))
    Assert(u.classes.Len() == 3)
    Assert(u.classes[0].decls.Len() == 1)
    // Sub has `#x`, `#s`, getter `#p`, setter `#p`
    Assert(u.classes[1].decls.Len() == 4)

    var saw_ctor := false
    var saw_derived_ctor := false
    var saw_static_block := false
    var saw_field_init := false
    for b in u.bodies {
        if b.kind == FunctionKind.ClassConstructor { saw_ctor = true }
        if b.kind == FunctionKind.DerivedConstructor { saw_derived_ctor = true }
        if b.kind == FunctionKind.StaticBlock { saw_static_block = true }
        if b.kind == FunctionKind.ClassFieldInit { saw_field_init = true }
    }
    Assert(saw_ctor)
    Assert(saw_derived_ctor)
    Assert(saw_static_block)
    Assert(saw_field_init)
}

test "parser modules: import, export, import.meta, dynamic import(), import source/defer, with attributes" (sys: &System) {
    a := sys.arena

    mod_src := "import def, * as ns from 'a'; import { x, y as z } from 'b' with { type: 'json' }; import source srcMod from 'c'; import defer * as defMod from 'd'; const u = import.meta.url; const d = import('e', { with: { type: 'json' } }); export const k = 1; export function fn() {} export { k as alias }; export { p as q } from 'f' with { type: 'css' }; export * as allNs from 'g'; export * from 'h';"
    u := ParseOk(a, mod_src, true).Must()
    Assert(HasNodeKind(&u.bodies[0], NodeKind.ImportDecl))
    Assert(HasNodeKind(&u.bodies[0], NodeKind.ImportSpecifier))
    Assert(HasNodeKind(&u.bodies[0], NodeKind.ImportAttribute))
    Assert(HasNodeKind(&u.bodies[0], NodeKind.MetaProperty))
    Assert(HasNodeKind(&u.bodies[0], NodeKind.DynamicImport))
    Assert(HasNodeKind(&u.bodies[0], NodeKind.ExportDecl))
    Assert(HasNodeKind(&u.bodies[0], NodeKind.ExportSpecifier))
    Assert(HasNodeKind(&u.bodies[0], NodeKind.ExportAll))

    mod_def := ParseOk(a, "export default async function f() { await 1; }", true).Must()
    Assert(HasNodeKind(&mod_def.bodies[0], NodeKind.ExportDefaultDecl))

    mod_def2 := ParseOk(a, "export default class C {}", true).Must()
    Assert(HasNodeKind(&mod_def2.bodies[0], NodeKind.ExportDefaultDecl))

    mod_def3 := ParseOk(a, "export default 1 + 2;", true).Must()
    Assert(HasNodeKind(&mod_def3.bodies[0], NodeKind.ExportDefaultDecl))
}

test "parser cover grammars: each leftover is reported where the prefix stays an expression (03 1.3)" (sys: &System) {
    a := sys.arena
    opts := ParseOptions.Default()
    // CoverInitializedName inside array literals, member bases and async call arguments.
    Assert(ExpectSyntaxFail(a, "[{ a = 1 }];", false, opts, ParseErrorKind.InvalidCoverGrammar))
    Assert(ExpectSyntaxFail(a, "({ a = 1 }).b;", false, opts, ParseErrorKind.InvalidCoverGrammar))
    Assert(ExpectSyntaxFail(a, "async({ a = 1 });", false, opts, ParseErrorKind.InvalidCoverGrammar))
    // The same prefixes reinterpreted as patterns are valid.
    Assert(ParseOk(a, "[{ a = 1 }] = o; ({ a = 1 }) => a; async ({ a = 1 }) => a; ({ b: { a = 1 } } = o);", false).IsSome())
    // A rest element with a trailing comma, in object and array patterns.
    Assert(ExpectSyntaxFail(a, "({ ...a, } = b);", false, opts, ParseErrorKind.InvalidAssignmentTarget))
    // A parenthesized sequence is no assignment target; a parenthesized pattern is no arrow parameter.
    Assert(ExpectSyntaxFail(a, "(a, b) = 1;", false, opts, ParseErrorKind.InvalidAssignmentTarget))
    Assert(ExpectSyntaxFail(a, "(([a])) => 1;", false, opts, ParseErrorKind.InvalidCoverGrammar))
    // Arrow parameters that are not binding patterns.
    Assert(ExpectSyntaxFail(a, "(a.b) => 1;", false, opts, ParseErrorKind.InvalidCoverGrammar))
    Assert(ExpectSyntaxFail(a, "(1) => 1;", false, opts, ParseErrorKind.InvalidCoverGrammar))
}

test "parser cover grammars: a callee, a `new` callee and a class heritage stay expressions (03 1.3)" (sys: &System) {
    a := sys.arena
    opts := ParseOptions.Default()
    Assert(ExpectSyntaxFail(a, "x = {a = 1}();", false, opts, ParseErrorKind.InvalidCoverGrammar))
    Assert(ExpectSyntaxFail(a, "x = new {a = 1};", false, opts, ParseErrorKind.InvalidCoverGrammar))
    Assert(ExpectSyntaxFail(a, "class C extends {a = 1} {}", false, opts, ParseErrorKind.InvalidCoverGrammar))
    // Two `__proto__` in a literal that stays one, in the same places.
    Assert(ExpectEarly(a, "x = {__proto__: 1, __proto__: 2}();", false, ParseErrorKind.DuplicateProtoProperty))
    Assert(ExpectEarly(a, "x = new {__proto__: 1, __proto__: 2};", false, ParseErrorKind.DuplicateProtoProperty))
    Assert(ExpectEarly(a, "class C extends {__proto__: 1, __proto__: 2} {}", false, ParseErrorKind.DuplicateProtoProperty))
}

ParseOkStructs(a: &Arena, text: str, is_mod: bool): ?ParseUnit from a {
    var opts := ParseOptions.Default()
    opts.experimental_structs = true
    unit := if is_mod {
        ParseModule(a, "mod.mjs", text, opts) else { return none }
    } else {
        ParseScript(a, "test.js", text, opts) else { return none }
    }
    if unit.canonical_error.IsSome() || unit.diagnostics.Len() > 0 {
        return none
    }
    return some(unit)
}

test "L6-27 shared struct declarations: fields, extends, methods refused, flag-off SyntaxError, parity" (sys: &System) {
    a := sys.arena
    off := ParseOptions.Default()
    var on := ParseOptions.Default()
    on.experimental_structs = true

    // 1. Flag off: shared struct syntax is refused cleanly with SyntaxError.
    Assert(ExpectSyntaxFail(a, "shared struct Point { x; y; }", false, off, ParseErrorKind.UnexpectedToken))
    Assert(ExpectSyntaxFail(a, "shared struct Sub extends Base { z = 1; }", false, off, ParseErrorKind.UnexpectedToken))
    Assert(ExpectSyntaxFail(a, "export shared struct Ex { a; }", true, off, ParseErrorKind.UnexpectedToken))

    // 2. Flag on: empty struct, fields with/without initializers, extends, contextual field names, export.
    u_empty := ParseOkStructs(a, "shared struct Empty {}", false).Must()
    Assert(HasNodeKind(&u_empty.bodies[0], NodeKind.SharedStructDecl))

    src_fields := "shared struct Point { x; y = 0; 'z' = 1; 2; [k] = 3; get; set = 4; async; static = 5; }"
    u_fields := ParseOkStructs(a, src_fields, false).Must()
    Assert(HasNodeKind(&u_fields.bodies[0], NodeKind.SharedStructDecl))
    Assert(HasNodeKind(&u_fields.bodies[0], NodeKind.SharedStructField))
    var field_count := 0
    for nd in u_fields.bodies[0].nodes {
        if nd.kind == NodeKind.SharedStructField {
            field_count += 1
        }
    }
    Assert(field_count == 9)

    u_ext := ParseOkStructs(a, "shared struct Derived extends Base { z = 1 }", false).Must()
    var saw_super := false
    for nd in u_ext.bodies[0].nodes {
        if nd.kind == NodeKind.SharedStructDecl {
            saw_super = u_ext.bodies[0].extra[int(nd.a) + 1] != 0
        }
    }
    Assert(saw_super)

    u_mod := ParseOkStructs(a, "export shared struct SharedBox { value = null; }", true).Must()
    Assert(HasNodeKind(&u_mod.bodies[0], NodeKind.ExportDecl))
    Assert(HasNodeKind(&u_mod.bodies[0], NodeKind.SharedStructDecl))
    Assert(u_mod.bodies[0].exports.Len() == 1)

    // 3. Normal JS identifiers `shared` / `struct` and ASI still work with flag on.
    u_asi := ParseOkStructs(a, "let shared = 1; let struct = 2; shared\nstruct;", false).Must()
    Assert(!HasNodeKind(&u_asi.bodies[0], NodeKind.SharedStructDecl))

    // 4. Invalid forms when flag is on (methods, accessors, static blocks/fields, private names, missing/reserved name).
    Assert(ExpectSyntaxFail(a, "shared struct eval {}", false, on, ParseErrorKind.StrictEvalOrArguments))
    Assert(ExpectSyntaxFail(a, "shared struct arguments {}", false, on, ParseErrorKind.StrictEvalOrArguments))
    for bad in [
        "shared struct {}",
        "shared struct extends Base {}",
        "shared struct S { m() {} }",
        "shared struct S { get x() { return 1; } }",
        "shared struct S { set x(v) {} }",
        "shared struct S { *g() {} }",
        "shared struct S { async m() {} }",
        "shared struct S { async x; }",
        "shared struct S { static x = 1; }",
        "shared struct S { static {} }",
        "shared struct S { #priv = 1; }",
        "shared struct S { constructor; }",
        "shared struct S { constructor = 1; }",
    ] {
        Assert(ExpectSyntaxFail(a, bad, false, on, ParseErrorKind.UnexpectedToken))
    }

    // 5. Identical parse output for normal JS when experimental_structs is ON vs OFF.
    normal_src := "var shared = 1, struct = 2; function add(a, b) { let s = shared + struct; return s + a + b; } shared\nstruct; add(3, 4);"
    u_off := ParseScript(a, "p.js", normal_src, off).Must()
    u_on := ParseScript(a, "p.js", normal_src, on).Must()
    Assert(u_off.atoms.Count() == u_on.atoms.Count())
    Assert(u_off.bodies.Len() == u_on.bodies.Len())
    Assert(u_off.scopes.Len() == u_on.scopes.Len())
    for bi in 0..u_off.bodies.Len() {
        b0 := &u_off.bodies[bi]
        b1 := &u_on.bodies[bi]
        Assert(b0.nodes.Len() == b1.nodes.Len())
        Assert(b0.extra.Len() == b1.extra.Len())
        for ni in 0..b0.nodes.Len() {
            Assert(b0.nodes[ni].kind == b1.nodes[ni].kind)
            Assert(b0.nodes[ni].flags == b1.nodes[ni].flags)
            Assert(b0.nodes[ni].a == b1.nodes[ni].a)
            Assert(b0.nodes[ni].b == b1.nodes[ni].b)
        }
    }
}
