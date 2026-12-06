// Why: Tests valid parsing and skim parity across representative ECMAScript statements, declarations, expressions, arrows, and modules.
// What: `ParsesWith`, `ParsesWithFlags`, and grammar unit tests covering ECMA-262 sections 13 through 16.
// How: Asserts each planted source parses with zero diagnostics, preserves skim parity, and emits the expected `AstNode` kind/flags.

// True iff `text` parses cleanly and some body's tree holds a node of `kind`.
ParsesWith(a: &Arena, text: str, is_mod: bool, kind: NodeKind): bool {
    u := ParseOk(a, text, is_mod) else { return false }
    for b in u.bodies {
        for n in b.nodes {
            if n.kind == kind {
                return true
            }
        }
    }
    return false
}

// True iff some node of `kind` in `text`'s bodies has all of `flags`.
ParsesWithFlags(a: &Arena, text: str, kind: NodeKind, flags: u16): bool {
    u := ParseOk(a, text, false) else { return false }
    for b in u.bodies {
        for n in b.nodes {
            if n.kind == kind && (n.flags & flags) == flags {
                return true
            }
        }
    }
    return false
}

test "grammar: statements (ECMA-262 14)" (sys: &System) {
    a := sys.arena
    Assert(ParsesWith(a, "{ ; }", false, NodeKind.Block))
    Assert(ParsesWith(a, ";", false, NodeKind.EmptyStmt))
    Assert(ParsesWith(a, "a;", false, NodeKind.ExprStmt))
    Assert(ParsesWith(a, "if (a) b; else c;", false, NodeKind.IfStmt))
    Assert(ParsesWith(a, "do a(); while (b)", false, NodeKind.DoWhileStmt))
    Assert(ParsesWith(a, "while (a) b();", false, NodeKind.WhileStmt))
    Assert(ParsesWith(a, "for (;;) break;", false, NodeKind.ForStmt))
    Assert(ParsesWith(a, "for (x in o);", false, NodeKind.ForInStmt))
    Assert(ParsesWith(a, "for ([a, b] of o);", false, NodeKind.ForOfStmt))
    Assert(ParsesWithFlags(a, "async function f() { for await (const x of s); }", NodeKind.ForOfStmt, NodeFlagAsync))
    Assert(ParsesWith(a, "l: for (;;) { continue l; }", false, NodeKind.ContinueStmt))
    Assert(ParsesWith(a, "l: { break l; }", false, NodeKind.BreakStmt))
    Assert(ParsesWith(a, "function f() { return; }", false, NodeKind.ReturnStmt))
    Assert(ParsesWith(a, "with (o) x;", false, NodeKind.WithStmt))
    Assert(ParsesWith(a, "switch (v) { case 1: default: }", false, NodeKind.SwitchCase))
    Assert(ParsesWith(a, "l: a;", false, NodeKind.LabelledStmt))
    Assert(ParsesWith(a, "throw e;", false, NodeKind.ThrowStmt))
    Assert(ParsesWith(a, "try {} catch {} finally {}", false, NodeKind.CatchClause))
    Assert(ParsesWith(a, "try {} catch ({ message }) {}", false, NodeKind.ObjectPattern))
    Assert(ParsesWith(a, "debugger;", false, NodeKind.DebuggerStmt))
    // Annex B: a labelled function and a function in an `if` arm, in sloppy scripts.
    Assert(ParsesWith(a, "l: function f() {} if (a) function g() {}", false, NodeKind.FunctionDecl))
}

test "grammar: declarations, functions, generators, async and classes (ECMA-262 14.3, 15)" (sys: &System) {
    a := sys.arena
    Assert(ParsesWith(a, "var [a, , ...b] = c, { d, e: [f] = g } = h;", false, NodeKind.ArrayPattern))
    Assert(ParsesWithFlags(a, "{ using r = f(); }", NodeKind.LexicalDecl, NodeFlagUsing))
    Assert(ParsesWithFlags(a, "async function f() { await using r = g(); }", NodeKind.LexicalDecl, NodeFlagUsing | NodeFlagAsync))
    Assert(ParsesWithFlags(a, "const g = function* () { yield* h(); };", NodeKind.YieldExpr, NodeFlagGenerator))
    Assert(ParsesWithFlags(a, "const g = async function* () { yield await 1; };", NodeKind.FunctionExpr, NodeFlagAsync | NodeFlagGenerator))
    Assert(ParsesWith(a, "function f(a, b = 1, [c] = [], { d } = {}, ...e) {}", false, NodeKind.RestElement))
    Assert(ParsesWith(a, "const C = class extends B { constructor() { super(); super.m(); } };", false, NodeKind.SuperExpr))
    Assert(ParsesWith(a, "class C { static async *m() {} get [k]() { return 1; } set [k](v) {} 'x' = 1; 2 = 3; #p; static #q() {} static {} }", false, NodeKind.ClassStaticBlock))
    Assert(ParsesWith(a, "class C { #p; has(o) { return #p in o; } }", false, NodeKind.PrivateIdentRef))
    Assert(ParsesWith(a, "class C { m() { return new.target; } }", false, NodeKind.MetaProperty))
}

test "grammar: expressions (ECMA-262 13)" (sys: &System) {
    a := sys.arena
    Assert(ParsesWith(a, "this;", false, NodeKind.ThisExpr))
    Assert(ParsesWith(a, "[1, , ...a];", false, NodeKind.Elision))
    Assert(ParsesWith(a, "({ a, b: 1, [c]: 2, ...d, __proto__: e });", false, NodeKind.SpreadExpr))
    Assert(ParsesWith(a, "({ m() {}, get g() { return 1; }, set s(v) {}, async *ag() {} });", false, NodeKind.MethodProperty))
    Assert(ParsesWith(a, "`a${b}c${d}`;", false, NodeKind.TemplateExpr))
    Assert(ParsesWith(a, "tag`a${b}`;", false, NodeKind.TaggedTemplateExpr))
    Assert(ParsesWith(a, "class Q { #d; m() { a.b[c].#d; } }", false, NodeKind.KeyedMemberExpr))
    Assert(ParsesWith(a, "new A; new A(1)(2);", false, NodeKind.NewExpr))
    Assert(ParsesWith(a, "a?.b?.[c]?.(d).e;", false, NodeKind.OptChainExpr))
    Assert(ParsesWith(a, "import('m');", false, NodeKind.DynamicImport))
    Assert(ParsesWith(a, "a++; --b;", false, NodeKind.UpdateExpr))
    Assert(ParsesWith(a, "delete a.b; void 0; typeof x; +a; -a; ~a; !a;", false, NodeKind.UnaryExpr))
    Assert(ParsesWith(a, "a ** b ** c; a * b / c % d + e - f << g >> h >>> i < j > k <= l >= m instanceof n in o == p != q === r !== s & t ^ u | v;", false, NodeKind.BinaryExpr))
    Assert(ParsesWith(a, "a && b || c; (a ?? b) || c;", false, NodeKind.LogicalExpr))
    Assert(ParsesWith(a, "a ? b : c ? d : e;", false, NodeKind.ConditionalExpr))
    Assert(ParsesWith(a, "a = b; a += 1; a -= 1; a *= 1; a /= 1; a %= 1; a **= 1; a <<= 1; a >>= 1; a >>>= 1; a &= 1; a |= 1; a ^= 1; a &&= 1; a ||= 1; a ??= 1;", false, NodeKind.AssignExpr))
    Assert(ParsesWith(a, "a, b, c;", false, NodeKind.SequenceExpr))
    Assert(ParsesWith(a, "[a.b, c[0] = 1, ...d.e] = f; ({ g: h.i = 2 } = j);", false, NodeKind.AssignPattern))
    Assert(ParsesWith(a, "f(...a, b);", false, NodeKind.CallExpr))
    Assert(ParsesWith(a, "async function f() { await g(); }", false, NodeKind.AwaitExpr))
    Assert(ParsesWith(a, "x = /a[/]b/dgimsuy; y = /[\\p{L}--\\p{N}]/v;", false, NodeKind.LiteralRegex))
    Assert(ParsesWith(a, "x = 0x1F + 0o7 + 0b1 + 1_000 + .5e-3 + 1n;", false, NodeKind.LiteralBigInt))
}

test "grammar: arrow functions and their cover grammar (ECMA-262 15.3, 15.9)" (sys: &System) {
    a := sys.arena
    Assert(ParsesWith(a, "x => x; () => {}; (a, b) => a; ([a], { b }, ...c) => a;", false, NodeKind.ArrowExpr))
    Assert(ParsesWithFlags(a, "async x => x; async (a) => await a; async () => {};", NodeKind.ArrowExpr, NodeFlagAsync))
    // `async` as an identifier, a call and a parenthesized arrow body.
    Assert(ParsesWith(a, "async(a, b); var async; async = 1; f = () => ({});", false, NodeKind.CallExpr))
}

test "grammar: modules (ECMA-262 16.2)" (sys: &System) {
    a := sys.arena
    Assert(ParsesWith(a, "import 'm'; import d from 'm'; import * as ns from 'm'; import { a, b as c, 'd-e' as f } from 'm';", true, NodeKind.ImportSpecifier))
    Assert(ParsesWith(a, "export var v; export let l; export const c = 1; export function f() {} export class C {}", true, NodeKind.ExportDecl))
    Assert(ParsesWith(a, "const x = 1; export { x, x as 'y-z' }; export { a as b } from 'm'; export * as ns from 'm'; export * from 'n';", true, NodeKind.ExportAll))
    Assert(ParsesWith(a, "export default class {}", true, NodeKind.ExportDefaultDecl))
    Assert(ParsesWith(a, "export default function* () {}", true, NodeKind.ExportDefaultDecl))
    Assert(ParsesWith(a, "export default (1, 2);", true, NodeKind.ExportDefaultDecl))
    Assert(ParsesWith(a, "await 1; const m = import.meta;", true, NodeKind.AwaitExpr))
    Assert(ParsesWith(a, "import j from 'j' with { type: 'json' };", true, NodeKind.ImportAttribute))
}

test "grammar: identifier arrow heads are read once, as expressions (03 1.2)" (sys: &System) {
    a := sys.arena
    Assert(ParsesWith(a, "f = x => x; g = async y => y; for (async of => {}; ; ) break; h = a / b / c;", false, NodeKind.ArrowExpr))
    Assert(ParsesWithFlags(a, "f = async y => y;", NodeKind.ArrowExpr, NodeFlagAsync))
    // A line break after `async` ends the statement: `async;` then the arrow `x => x`.
    Assert(ParsesWith(a, "var async; async\nx => x;", false, NodeKind.ArrowExpr))
}

test "grammar: a numeric property name is the string of its value (13.2.5.3)" (sys: &System) {
    a := sys.arena
    u := ParseOk(a, "o = { 0x10() {}, 1.50() {}, 1e3: 1 };", false).Must()
    // Bodies 0 script, 1 the method `16`, 2 the method `1.5`.
    Assert(u.atoms.Name(u.bodies[1].name_atom) == "16")
    Assert(u.atoms.Name(u.bodies[2].name_atom) == "1.5")
    Assert(u.atoms.Lookup("1000") != NoAtom)
}

test "grammar: a label is found past a comment or a line break before its colon (14.13)" (sys: &System) {
    a := sys.arena
    // The byte after the name does not decide these: the lexer looks.
    Assert(ParsesWith(a, "a /* c */: b;", false, NodeKind.LabelledStmt))
    Assert(ParsesWith(a, "a\n: b;", false, NodeKind.LabelledStmt))
    Assert(ParsesWith(a, "a <!-- c\n: b;", false, NodeKind.LabelledStmt))
    Assert(ParsesWith(a, "a // c\n: b;", false, NodeKind.LabelledStmt))
    // An identifier followed by anything else starts an expression statement.
    Assert(!ParsesWith(a, "a / 2; b(1); c = 3; d.e;", false, NodeKind.LabelledStmt))
}
