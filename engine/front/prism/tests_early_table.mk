// Why: Provides planted negative-case tests covering remaining static early-error clauses across lexer, parser, body analysis, resolution, and cover grammars.
// What: `ExpectLexEarly` and 13 grouped early-error test suites.
// How: Each test feeds a minimal violating script or module and asserts the expected `LexErrorKind` or `ParseErrorKind`.

// True iff parsing `text` fails with a lexical error of `want`.
ExpectLexEarly(a: &Arena, text: str, is_mod: bool, want: LexErrorKind): bool {
    opts := ParseOptions.Default()
    _ = if is_mod {
        ParseModule(a, "lex.mjs", text, opts) else err {
            match err {
                LexError(kind: k, pos: _) { return k == want }
                _ { return false }
            }
        }
    } else {
        ParseScript(a, "lex.js", text, opts) else err {
            match err {
                LexError(kind: k, pos: _) { return k == want }
                _ { return false }
            }
        }
    }
    return false
}

test "early errors (03 1.4 parser stage): regular expressions, yield and await, using, import phases" (sys: &System) {
    a := sys.arena
    // Regex literal patterns and flags through the pattern validator.
    Assert(ExpectLexEarly(a, "x = /(/;", false, LexErrorKind.InvalidRegExpPattern))
    Assert(ExpectLexEarly(a, "x = /a/gg;", false, LexErrorKind.InvalidRegExpFlags))
    Assert(ExpectLexEarly(a, "x = /a/uv;", false, LexErrorKind.InvalidRegExpFlags))
    // `yield` and `await` as identifiers where the production forbids them.
    Assert(ExpectEarly(a, "function* g() { var yield; }", false, ParseErrorKind.IllegalYield))
    Assert(ExpectEarly(a, "async function f() { var await; }", false, ParseErrorKind.IllegalAwait))
    Assert(ExpectEarly(a, "var await;", true, ParseErrorKind.IllegalAwait))
    Assert(ParseOk(a, "var yield, await; function f(yield) {}", false).IsSome())
    // `using` outside the positions explicit resource management allows.
    Assert(ExpectEarly(a, "using x = f();", false, ParseErrorKind.InvalidUsingDeclaration))
    Assert(ExpectEarly(a, "switch (v) { case 1: using x = f(); }", false, ParseErrorKind.InvalidUsingDeclaration))
    Assert(ParseOk(a, "using x = f();", true).IsSome())
    // `import defer` takes a namespace only; `import source` a default binding only.
    Assert(ExpectEarly(a, "import defer x from 'm';", true, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "import source * as x from 'm';", true, ParseErrorKind.UnexpectedToken))
    // `new.target` outside a function, `super` outside a method.
    Assert(ExpectEarly(a, "const f = () => new.target;", false, ParseErrorKind.IllegalNewTarget))
    Assert(ExpectEarly(a, "({ m: function () { return super.x; } });", false, ParseErrorKind.IllegalSuperProperty))
    Assert(ParseOk(a, "({ m() { return super.x; } });", false).IsSome())
}

test "early errors (03 1.4 body analysis): labels, let in for heads, class elements" (sys: &System) {
    a := sys.arena
    // An undefined `break` label.
    Assert(ExpectEarly(a, "l: { break m; }", false, ParseErrorKind.IllegalBreak))
    // `let` declaring `let` in a for head.
    Assert(ExpectEarly(a, "for (let let of x);", false, ParseErrorKind.LetInLexicalBinding))
    // A lexical name that is also a var name inside a block.
    Assert(ExpectEarly(a, "{ let x; { var x; } }", false, ParseErrorKind.VarLexicalConflict))
    // Two constructors; a static `prototype` element.
    Assert(ExpectEarly(a, "class C { constructor() {} constructor() {} }", false, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "class C { static prototype() {} }", false, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "class C { constructor = 1; }", false, ParseErrorKind.UnexpectedToken))
    // A parenthesized pattern is not a destructuring target.
    Assert(ExpectEarly(a, "({ a }) = o;", false, ParseErrorKind.InvalidAssignmentTarget))
}

test "early errors (03 1.4 resolution pass): parameters against the body's strictness, module records" (sys: &System) {
    a := sys.arena
    // Duplicate parameters of a sloppy function that its own directive makes strict.
    Assert(ExpectEarly(a, "function f(a, a) { 'use strict'; }", false, ParseErrorKind.DuplicateParameter))
    // A parameter named like a lexical declaration of the body.
    Assert(ExpectEarly(a, "function f(a) { const a = 1; }", false, ParseErrorKind.DuplicateLexicalBinding))
    // `eval` as a parameter of a function its directive makes strict.
    Assert(ExpectEarly(a, "function f(eval) { 'use strict'; }", false, ParseErrorKind.StrictEvalOrArguments))
    // Duplicate default exports.
    Assert(ExpectEarly(a, "export default 1; export default 2;", true, ParseErrorKind.DuplicateExport))
}

test "early errors: a function's name is read in the context that binds it (15.2.1, 15.5.1)" (sys: &System) {
    a := sys.arena
    // A declaration's name belongs to the enclosing scope; an expression's to the function's own.
    Assert(ParseOk(a, "function* yield() {} async function await() {}", false).IsSome())
    Assert(ExpectEarly(a, "(function* yield() {});", false, ParseErrorKind.IllegalYield))
    Assert(ExpectEarly(a, "(async function await() {});", false, ParseErrorKind.IllegalAwait))
    // A name its own directive makes strict.
    Assert(ExpectEarly(a, "function eval() { 'use strict'; }", false, ParseErrorKind.StrictEvalOrArguments))
    Assert(ExpectEarly(a, "function static() { 'use strict'; }", false, ParseErrorKind.StrictEvalOrArguments))
    // Class code is strict up to its `}`; the token after it is not (11.2.2).
    Assert(ParseOk(a, "class A {} 077; x = class {} + 010;", false).IsSome())
    // A property named `await` in an async arrow's parameters is a key, not an await.
    Assert(ParseOk(a, "f = async ({ await: a }) => a;", false).IsSome())
}

test "early errors: export lists name local bindings only without `from` (16.2.3.1)" (sys: &System) {
    a := sys.arena
    Assert(ExpectEarly(a, "export { if };", true, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "export { 'a' };", true, ParseErrorKind.UnexpectedToken))
    Assert(ParseOk(a, "export { if, 'a' as b, default } from 'm';", true).IsSome())
    Assert(ParseOk(a, "const x = 1; export { x as if, x as 'y' };", true).IsSome())
}

test "early errors: arrow parameters against the arrow's own strictness (15.3.1)" (sys: &System) {
    a := sys.arena
    // A name its body's directive forbids, for a single-name and a parenthesized head.
    Assert(ExpectEarly(a, "f = eval => { 'use strict'; };", false, ParseErrorKind.StrictEvalOrArguments))
    Assert(ExpectEarly(a, "f = (a, { b: arguments }) => { 'use strict'; };", false, ParseErrorKind.StrictEvalOrArguments))
    Assert(ParseOk(a, "f = eval => eval; g = (interface) => interface;", false).IsSome())
    // A default of an async arrow's parameter holds no await, also inside a shorthand cover.
    Assert(ExpectEarly(a, "async function g() { f = async ({ a = await 1 }) => a; }", false, ParseErrorKind.IllegalAwait))
}

test "early errors: declarations in sibling blocks, catch clauses and do-while bodies (14.2.1, 14.15.1)" (sys: &System) {
    a := sys.arena
    // A `var` in a closed sibling block does not lie in a later block.
    Assert(ParseOk(a, "{ var x; } { let x; } function f() { { { var y; } } { let y; } }", false).IsSome())
    // A `var` inside a block conflicts with that block's lexical name, whichever comes first.
    Assert(ExpectEarly(a, "{ { var x; } let x; }", false, ParseErrorKind.VarLexicalConflict))
    // The catch parameter and the catch block's lexical names are one scope.
    Assert(ExpectEarly(a, "try {} catch (e) { let e; }", false, ParseErrorKind.DuplicateLexicalBinding))
    Assert(ExpectEarly(a, "try {} catch (e) { function e() {} }", false, ParseErrorKind.DuplicateLexicalBinding))
    Assert(ExpectEarly(a, "try {} catch ([e]) { var e; }", false, ParseErrorKind.VarLexicalConflict))
    // Annex B.3.4: a `var` may repeat a one-name catch parameter, strict code included.
    Assert(ParseOk(a, "try {} catch (e) { var e; } 'use strict'; try {} catch (e) { for (var e of []); }", false).IsSome())
    Assert(ParseOk(a, "'use strict'; try {} catch (e) { var e; }", false).IsSome())
    // A do-while body is checked like any other.
    Assert(ExpectEarly(a, "do { let a; let a; } while (0)", false, ParseErrorKind.DuplicateLexicalBinding))
}

test "early errors: await, async function and let where only a Statement or a non-async body may stand" (sys: &System) {
    a := sys.arena
    // A module reserves `await`; only an async body and the module's top level await (15.8, 16.1).
    Assert(ExpectEarly(a, "function f() { await x; }", true, ParseErrorKind.IllegalAwait))
    Assert(ExpectEarly(a, "const f = () => await x;", true, ParseErrorKind.IllegalAwait))
    Assert(ExpectEarly(a, "function f() { for await (x of y); }", true, ParseErrorKind.IllegalAwait))
    Assert(ParseOk(a, "await x; for await (x of y); async function g() { await x; }", true).IsSome())
    // ExpressionStatement's lookahead (14.5): no `async function`, no `let [`.
    Assert(ExpectEarly(a, "if (x) async function f() {}", false, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "while (0) async function f() {}", false, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "if (false) let\n[a] = 1;", false, ParseErrorKind.UnexpectedToken))
    // `let` then a line break before a name or a block is the identifier `let` and ASI.
    Assert(ParseOk(a, "if (false) let // ASI\n{} if (false) let // ASI\nx = 1; l: let // ASI\ny = 2;", false).IsSome())
    // `async [no LineTerminator here] (`: else a call, which `=>` cannot follow.
    Assert(ExpectEarly(a, "async\n(foo) => {}", false, ParseErrorKind.UnexpectedToken))
}

test "early errors: labels, for-of heads, private `in`, arrows and module names (14.7.5, 13.10, 15.3.1, 16.2.2)" (sys: &System) {
    a := sys.arena
    // A label directly labelling a loop's label labels the loop (ContainsUndefinedContinueTarget).
    Assert(ParseOk(a, "a: b: while (1) { continue a; } c: d: e: for (;;) { continue d; }", false).IsSome())
    Assert(ExpectEarly(a, "a: { b: while (1) { continue a; } }", false, ParseErrorKind.IllegalContinue))
    // `of` may follow no head that starts with `let`, nor the lone `async`.
    Assert(ExpectEarly(a, "for (let.x of []) ;", false, ParseErrorKind.InvalidForInOfHead))
    Assert(ParseOk(a, "for (let.x in {}) ; for (async.x of []) ;", false).IsSome())
    // `#x in o` is a RelationalExpression, never a tighter operator's operand.
    Assert(ExpectEarly(a, "class C { #x; m(y) { return 1 + #x in y; } }", false, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "class C { #x; m(y) { return 1 < #x in y; } }", false, ParseErrorKind.UnexpectedToken))
    Assert(ParseOk(a, "class C { #x; m(y) { return a ?? #x in y; } }", false).IsSome())
    // ContainsArguments descends into arrows (15.7.1), not into functions.
    Assert(ExpectEarly(a, "class C { x = () => arguments; }", false, ParseErrorKind.ArgumentsInClassFieldOrStatic))
    Assert(ExpectEarly(a, "class C { static { () => arguments; } }", false, ParseErrorKind.ArgumentsInClassFieldOrStatic))
    Assert(ParseOk(a, "class C { x = function () { return arguments; }; }", false).IsSome())
    // Arrow parameters contain no YieldExpression or AwaitExpression; an async arrow's no `await`.
    Assert(ExpectEarly(a, "function* g() { (a = yield) => 1; }", false, ParseErrorKind.IllegalYield))
    Assert(ExpectEarly(a, "async function f() { (a = await 1) => 1; }", false, ParseErrorKind.IllegalAwait))
    Assert(ExpectEarly(a, "async ({ [await]: y }) => 1;", false, ParseErrorKind.IllegalAwait))
    // Two `__proto__` are an error only in a literal that stays one.
    Assert(ParseOk(a, "({ __proto__: a, __proto__: b } = o); ({ __proto__: a, __proto__: b }) => 1;", false).IsSome())
    // `delete` of a private member through an optional chain.
    Assert(ExpectEarly(a, "class C { #x; m() { delete this?.#x; } }", false, ParseErrorKind.IllegalDelete))
    // A string ModuleExportName is well-formed Unicode.
    Assert(ExpectEarly(a, "var x; export { x as '\\uD800' };", true, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "import { '\\uD800' as x } from 'm';", true, ParseErrorKind.UnexpectedToken))
}

test "early errors: arrows are AssignmentExpressions, labelled functions no sub-statements, `use strict` in strict code (13, 14.6.1, 15.2.1)" (sys: &System) {
    a := sys.arena
    // `"use strict"` with non-simple parameters, though the code around is strict already.
    Assert(ExpectEarly(a, "'use strict'; function f(a = 1) { 'use strict'; }", false, ParseErrorKind.UseStrictNonSimpleParams))
    Assert(ExpectEarly(a, "class C { m(...a) { 'use strict'; } }", false, ParseErrorKind.UseStrictNonSimpleParams))
    // An arrow is no operand, heritage, callee or member base.
    Assert(ExpectEarly(a, "x = 1 + () => 2;", false, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "x = !() => 2;", false, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "x = () => {} ? a : b;", false, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "class C extends () => {} {}", false, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "class C { #x; m() { return 1 + #x in () => {}; } }", false, ParseErrorKind.UnexpectedToken))
    Assert(ParseOk(a, "x = (() => 1) + 2; y = a ? () => 1 : () => 2; z = () => 1 ? a : b;", false).IsSome())
    // SuperProperty names no private member.
    Assert(ExpectEarly(a, "class C { #m; n() { return super.#m; } }", false, ParseErrorKind.IllegalSuperProperty))
    // IsLabelledFunction: no loop body, `if` arm or `with` body (14.6.1, 14.7.1.1, 14.11.1).
    Assert(ExpectEarly(a, "while (0) l: function f() {}", false, ParseErrorKind.IllegalLabelledDecl))
    Assert(ExpectEarly(a, "if (1) l: m: function f() {}", false, ParseErrorKind.IllegalLabelledDecl))
    Assert(ParseOk(a, "l: function f() {} if (1) function g() {}", false).IsSome())
}

test "early errors: arrow parameter patterns, rest elements, for heads and import attributes (14.3.3, 14.7, 15.9, 16.2.2)" (sys: &System) {
    a := sys.arena
    // A pattern a nested `=` made is a binding pattern in an arrow's parameters.
    Assert(ParseOk(a, "f = ([[x] = [1]]) => x; g = ({ a: [b] = [] }) => b; h = ([{ c } = {}]) => c;", false).IsSome())
    // A rest element has no initializer and no comma after it, at any depth.
    Assert(ExpectEarly(a, "f = ([...x = []]) => x;", false, ParseErrorKind.InvalidCoverGrammar))
    Assert(ExpectEarly(a, "f = async (...a,) => a;", false, ParseErrorKind.InvalidCoverGrammar))
    // An arrow inside an async arrow's parameters binds no `await` either (15.9, [+Await]).
    Assert(ExpectEarly(a, "async (a = (await) => {}) => {};", false, ParseErrorKind.IllegalAwait))
    Assert(ExpectEarly(a, "async (a = (...await) => {}) => {};", false, ParseErrorKind.IllegalAwait))
    // A `for` head that `in` or `of` makes a pattern keeps its cover errors until then.
    Assert(ParseOk(a, "var yield; for ({ x = 1 } of [{}]); for ([{ x = yield }] of [[{}]]); for ({ x = 1 } in {});", false).IsSome())
    Assert(ExpectEarly(a, "for ({ x = 1 };;);", false, ParseErrorKind.InvalidCoverGrammar))
    // `for await (async of ...)` has no lookahead restriction; `let of` and `using of` declare `of`.
    Assert(ParseOk(a, "async function f() { for await (async of x); }", false).IsSome())
    Assert(ParseOk(a, "{ for (using x = null;;) break; for (let of = null;;) break; for (using of = null;;) break; for (let of of []); }", false).IsSome())
    // A line break may precede `with` in import attributes.
    Assert(ParseOk(a, "import x from 'm'\nwith { type: 'json' };", true).IsSome())
}

test "early errors: import and export forms, constant `for` heads, the token around a directive (16.2.2, 16.2.3, 14.3.1.1, 11.2.1)" (sys: &System) {
    a := sys.arena
    // An imported name is a ModuleExportName: no other token, even before `as`.
    Assert(ExpectEarly(a, "import { , as x } from 'm';", true, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "import { 1 as x } from 'm';", true, ParseErrorKind.UnexpectedToken))
    Assert(ParseOk(a, "import { default as x, 'a b' as y, if as z, w } from 'm';", true).IsSome())
    // `export` takes a declaration, never a statement, nor `using` or `await using`.
    Assert(ExpectEarly(a, "var x; export x = 1;", true, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "export ;", true, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "export if (1) {}", true, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "export using x = null;", true, ParseErrorKind.UnexpectedToken))
    Assert(ExpectEarly(a, "export await using x = null;", true, ParseErrorKind.UnexpectedToken))
    Assert(ParseOk(a, "export var a = 1; export let b; export const c = 1; export function d() {} export async function e() {} export class F {}", true).IsSome())
    // A `using` declaration is constant: each declarator of a classic `for` head has an initializer.
    Assert(ExpectEarly(a, "{ for (using x;;) break; }", false, ParseErrorKind.InvalidUsingDeclaration))
    // The token after a directive was lexed before it took effect: checked once it does.
    Assert(ExpectEarly(a, "function f() { 'use strict'; 010 }", false, ParseErrorKind.StrictOctalInDirective))
    Assert(ExpectEarly(a, "'use strict'; '\\07';", false, ParseErrorKind.StrictOctalInDirective))
    Assert(ExpectEarly(a, "'use strict'\n08;", false, ParseErrorKind.StrictOctalInDirective))
    // A body's own directive ends with it: the sloppy code after it lexes sloppy.
    Assert(ParseOk(a, "function f() { 'use strict'; } var x = 010; var g = () => { 'use strict'; }, y = '\\07';", false).IsSome())
}

test "cover grammars: pending cover errors are found by node, in any order of decision (03 1.3)" (sys: &System) {
    a := sys.arena
    // Several covers decided out of their order: each clears its own errors.
    Assert(ParseOk(a, "({ a = 1 }, { b = 2 }) => 0; [{ a = 1 }, [{ b = 2 }] = [{}]] = [{}, []];", false).IsSome())
    Assert(ParseOk(a, "x = [({ a = 1 }) => a, { b = 2 } = {}];", false).IsSome())
    // Each left in a literal that stays one is reported.
    Assert(ExpectEarly(a, "x = [{ a = 1 }, { b = 2 }];", false, ParseErrorKind.InvalidCoverGrammar))
    Assert(ExpectEarly(a, "[{ a = 1 }, [{ b = 2 }] = [{}]];", false, ParseErrorKind.InvalidCoverGrammar))
    Assert(ExpectEarly(a, "x = [{ __proto__: 1, __proto__: 2 }, { __proto__: 1, __proto__: 2 }];", false, ParseErrorKind.DuplicateProtoProperty))
}
