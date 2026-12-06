// Why: Tests `SkimSource` brace classification, regex-vs-division tracking, directive strictness, IIFE hints, and skim-vs-parser parity.
// What: `SkimScript`, `SkimParityHolds`, `RowsMatch`, and 7 skim unit tests.
// How: Compares predicted `BodyRow` extents, parent links, kinds, and strictness flags directly against `ParseSource` output.

SkimScript(a: &Arena, text: str): ?SkimResult from a {
    src := Source.FromStr(a, "skim.js", text, SourceKind.Script, ParseGoal.ScriptGoal) else { return none }
    sk := SkimSource(a, &src) else { return none }
    return some(sk)
}

// Core premise for the parser's unit sources: the skim predicts every
// body's extent, parent, kind and strictness exactly as the full parse finds them.
SkimParityHolds(a: &Arena, text: str, is_mod: bool): bool {
    kind := if is_mod { SourceKind.Module } else { SourceKind.Script }
    goal := if is_mod { ParseGoal.ModuleGoal } else { ParseGoal.ScriptGoal }
    src := Source.FromStr(a, "parity.js", text, kind, goal) else { return false }
    skim := SkimSource(a, &src) else { return false }
    parsed := ParseSource(a, src, ParseOptions.Default()) else { return false }
    return RowsMatch(skim.rows, parsed.bodies)
}

RowsMatch(rows: []BodyRow, bodies: []BodyRecord): bool {
    if rows.Len() != bodies.Len() {
        return false
    }
    for i in 0..rows.Len() {
        r := rows[i]
        b := &bodies[i]
        if r.body_start != b.body_start_pos || r.body_end != b.body_end_pos || r.parent_id != b.parent_body_id ||
            r.kind != SkimKindOf(b.kind) || r.strict != b.strict {
            return false
        }
    }
    return true
}

test "skim: open-brace classification by previous token (03 1.6 table)" (sys: &System) {
    _ = sys
    Assert(SkimClassifyOpenBrace(SkimPrevKind.OpOrOperandExpect) == SkimBracketKind.ObjectLiteral)
    Assert(SkimClassifyOpenBrace(SkimPrevKind.ExportPrefix) == SkimBracketKind.ObjectLiteral)
    Assert(SkimClassifyOpenBrace(SkimPrevKind.None) == SkimBracketKind.Block)
    Assert(SkimClassifyOpenBrace(SkimPrevKind.StmtBoundary) == SkimBracketKind.Block)
    Assert(SkimClassifyOpenBrace(SkimPrevKind.LabelColon) == SkimBracketKind.Block)
    Assert(SkimClassifyOpenBrace(SkimPrevKind.ControlHeadClose) == SkimBracketKind.Block)
    Assert(SkimClassifyOpenBrace(SkimPrevKind.ExprParenClose) == SkimBracketKind.Block)
}

test "skim: regex-vs-division disambiguation edge cases (03 1.6)" (sys: &System) {
    a := sys.arena

    // Unit checks on SkimNextLexGoal
    Assert(SkimNextLexGoal(SkimPrevKind.ValueExpr, false) == LexGoal.Div)
    Assert(SkimNextLexGoal(SkimPrevKind.ExprParenClose, false) == LexGoal.Div)
    Assert(SkimNextLexGoal(SkimPrevKind.ControlHeadClose, false) == LexGoal.RegExp)
    Assert(SkimNextLexGoal(SkimPrevKind.StmtBoundary, false) == LexGoal.RegExp)
    Assert(SkimNextLexGoal(SkimPrevKind.OpOrOperandExpect, false) == LexGoal.RegExp)
    Assert(SkimNextLexGoal(SkimPrevKind.OpOrOperandExpect, true) == LexGoal.RegExpOrTemplateTail)
    Assert(SkimNextLexGoal(SkimPrevKind.ValueExpr, true) == LexGoal.TemplateTail)

    // End-to-end skim+parse parity on subtle regex-vs-division cases!
    // Block `{}` vs expr `({})`; `if (x) /re/`; `a++ / 2`; function decl vs expr; class decl vs expr; template `${/re/}`; return `/re/`
    Assert(SkimParityHolds(a, "const d = 10 / 2; if (cond) /abc/g.test(s); ({}) / 2; {} /def/i;", false))
    Assert(SkimParityHolds(a, "function f() {} /re/g; const x = (function() {}) / 2;", false))
    Assert(SkimParityHolds(a, "class C {} /re/i; const y = (class {}) / 2;", false))
    Assert(SkimParityHolds(a, "const t = `a${/x+y/i}b`; function g() { return /z/; } let n = 1; n++ / 2;", false))
    // A `}` or `)` inside a regular expression would end the body early if the
    // skim read `/` as division there.
    Assert(SkimParityHolds(a, "function f(s) { if (s) /}/.test(s); return /[)]/; } function g() { x = a / b / c; }", false))
    Assert(SkimParityHolds(a, "function f() { {} /}/; } const h = () => { return typeof /}/; };", false))
    // After an expression `}` the `/` divides: an object literal, a function expression.
    Assert(SkimParityHolds(a, "function f() { x = {} / 1 / 2; y = function () {} / 2 / 3; }", false))
}

test "skim: directive prologue strictness and F5 eager IIFE heuristic" (sys: &System) {
    a := sys.arena

    // Strict directive prologue vs after non-directive statement vs escaped string
    sk := SkimScript(a, "function s1() { 'use strict'; return 1; } function s2() { 1; 'use strict'; } function s3() { 'use\\x20strict'; }").Must()
    Assert(sk.rows.Len() == 4)
    Assert(!sk.rows[0].strict)
    Assert(sk.rows[1].strict)
    Assert(!sk.rows[2].strict)
    Assert(!sk.rows[3].strict)

    // Eager-compilation heuristic for IIFEs: `(function(){})()`, `!function(){}()`
    sk_e := SkimScript(a, "function lazy() {} (function eager1() {})(); !function eager2() {}();").Must()
    Assert(sk_e.rows.Len() == 4)
    Assert(!sk_e.rows[1].eager)
    Assert(sk_e.rows[2].eager)
    Assert(sk_e.rows[3].eager)
}

test "skim parity: tricky shapes (labels, case, heritage, element heads, nested bodies)" (sys: &System) {
    a := sys.arena
    // Labels and `case`/`default` colons open blocks, not object literals.
    Assert(SkimParityHolds(a, "lbl: { g(); } function h() { a: { m() } }", false))
    Assert(SkimParityHolds(a, "switch (v) { case 1: { f(() => 1); } default: { } } try {} catch (e) { (() => e)(); }", false))
    // Ternaries inside and around concise bodies.
    Assert(SkimParityHolds(a, "const t = c ? x => x ? 1 : 2 : y => 3; const u = { k: c ? 1 : 2, m() { return 4; } };", false))
    // Bodies inside a concise body, and arrows in arrow parameter defaults (parsed in the parent).
    Assert(SkimParityHolds(a, "const p = x => function inner() { return y => x + y; }; const q = (a, b = () => a) => b;", false))
    // Class heritage is class code (strict); an object literal right after `extends`.
    Assert(SkimParityHolds(a, "class A extends (function base() {}) {} class B extends {}.constructor { m() {} }", false))
    Assert(SkimParityHolds(a, "class C extends class D { n() {} } { o() {} }", false))
    // A field named `get` or `set` before a generator method on the next line.
    Assert(SkimParityHolds(a, "class A { get\n *a() {} static set\n *b() {} }", false))
    // Element heads: names that are modifier words or keywords, ASI between fields, computed and string keys.
    Assert(SkimParityHolds(a, "class E { static() {} get() {} set() {} async() {} static static() {} function() {} class() {} }", false))
    Assert(SkimParityHolds(a, "class F { x\n y() {} async\n z() {} get\n w() { return 1; } ['k']() {} 'constructor'() {} static constructor() {} }", false))
    Assert(SkimParityHolds(a, "class G { a = 1\n b = () => 2\n static c = function () {}\n d = { e() {} }; static async *f() {} }", false))
    Assert(SkimParityHolds(a, "const o = { get: 1, set() {}, async *gen() {}, get [k]() { return 1; }, 'q'(x) {}, f: function () {} }; ({ a = () => 1, b: [c] = function () {} } = {});", false))
    // Templates whose substitutions hold bodies and nested templates.
    Assert(SkimParityHolds(a, "const s = `a${x => `b${() => 1}c`}d${function () { return `e`; }}f`;", false))
    // Directive prologues: strict functions, strictness after a non-directive, ASI-ended directives.
    Assert(SkimParityHolds(a, "function s1() { 'use strict'; return 1; } function s2() { 1; 'use strict'; } function s3() { 'a'\n 'use strict'\n return () => 1; } function s4() { 'use strict' + 1; }", false))
}

test "skim parity: async forms, generators and module shapes" (sys: &System) {
    a := sys.arena
    Assert(SkimParityHolds(a, "async function* ag() { yield 1; } const ae = async function () {}; const aa = async (x) => x; const ai = async x => x; async\nfunction notAsync() {}", false))
    Assert(SkimParityHolds(a, "const g = function* () { yield () => 1; }; for await (const x of y) {} ", true))
    Assert(SkimParityHolds(a, "export default function () {} export const k = () => 1; export class Q { r() {} }", true))
    Assert(SkimParityHolds(a, "export default (x) => x;", true))
    Assert(SkimParityHolds(a, "export default { m() {} };", true))
}

test "skim: deep or wide input never panics (G1)" (sys: &System) {
    a := sys.arena
    // More `?` at one depth than a 16-bit count holds, deep brackets, and stray closers.
    Assert(SkimScript(a, Repeat(a, "x = a", " ? a", 70_000, ";")).IsSome())
    Assert(SkimScript(a, Repeat(a, "x = ", "([{", 50_000, "")).IsSome())
    Assert(SkimScript(a, Repeat(a, "", "}) ] ", 1_000, "function f() {}")).IsSome())
}

test "skim parity: keywords as property names after `.` and `?.`" (sys: &System) {
    a := sys.arena
    Assert(SkimParityHolds(a, "x = a.class; function f() { return 1; } y = b.function / 2; z = Symbol.for(k) / 2; w = m.default / 2; p.catch(e => {}); q?.if; function g() { 'use strict'; }", false))
    Assert(SkimParityHolds(a, "o.class\nfunction h() { with (o) {} }", false))
}
