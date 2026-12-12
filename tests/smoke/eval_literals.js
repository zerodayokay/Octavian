// Why: One-off eval must preserve syntax checks and fresh per-realm values.
// What: Literal results, strict errors, stateful regexes and ordinary eval with side effects.
// How: Exercise direct, indirect and cross-realm evaluation through a collection.
// expect-exit: 0
// expect-args: --nursery=8
// expect-stdout: evaluated literals ok
function check(ok, why) { if (!ok) throw Error(why); }
check(eval("(true)") && !eval("false;") && eval("null") === null, "primitives");
check(eval("0x2a") === 42 && eval("1e310") === Infinity && Object.is(eval("-0"), -0), "numbers");
check(eval("0x1_0000n;") === 65536n, "bigint");
check(eval("'\\uD800'") === "\uD800" && eval("'use strict'") === "use strict", "strings");
check(eval("/* start */ ('\\u{1F68C}')") === "🚌", "unicode");
for (const src of ["", " ; ;", "/* x */", "// \\n", "//\uD800", ";\n/*x*/;"]) {
    check(eval(src) === undefined && (0, eval)(src) === undefined, "empty eval");
}
check(eval("; 42; ; // end") === 42, "preserve completion");
check(eval("#! /bin/js\n;\n<!-- comment\n;") === undefined, "script trivia");
check(eval("\uFEFF/* lead */ ;") === undefined && eval("\uFEFF 123") === 123, "BOM is whitespace");
check(eval(";\n/*\n*/--> comment\n;99") === 99, "Annex B comment boundary");
check(eval(";/* lead */ /[;]+/.test(';;')") === true, "regexp after empty statement");
const exact = "function f( ) { /* 文 */ return 8; }";
const wrapped = "\uFEFF\uFEFF(" + exact + ") /* enough trailing text */";
const direct = eval(wrapped);
const indirect = (0, eval)(wrapped);
$262.gc();
check(direct.toString() === exact && indirect.toString() === exact, "eval source offsets");
check(eval("1; ; 2;") === 2, "last expression");
const readers = [];
for (let i = 0; i < 4; ++i) {
    const comment = "// line " + i;
    check(eval(comment) === undefined, "per-iteration block");
    readers.push(eval("() => i"));
}
check(readers.map(read => read()).join() === "0,1,2,3", "eval captured each iteration");
for (const end of ["\n", "\r", "\u2028", "\u2029"]) {
    check(eval("// text" + end + "123") === 123, "line terminator");
}
const a = eval("/hi/gi");
const b = (0, eval)("/hi/gi");
check(a !== b && a.test("HI") && b.lastIndex === 0, "fresh mutable state");
const realm = $262.createRealm().global;
const c = realm.eval("/hi/gi");
$262.gc();
check(c instanceof realm.RegExp && !(c instanceof RegExp), "realm");
check(c.source === "hi" && c.flags === "gi" && a.lastIndex === 2, "survival");
function strict() {
    "use strict";
    try { eval("077"); } catch(e) { return e instanceof SyntaxError; }
}
check(strict(), "strict caller");
for (const src of ["/*", "; /*", "// closed\n; /*", ";#! invalid", "\uFEFF#! misplaced",
                   "\uFEFF#! misplaced\n42", "/x/gg", "/[/", "'unfinished", "0x_2"]) {
    let failed = false;
    try { eval(src); } catch(e) { failed = e instanceof SyntaxError; }
    check(failed, src);
}
let changed = 0;
check(eval("changed++; /hi/g;").global && changed === 1, "statement execution");
check(eval("var sideEffect = 7; 4") === 4 && sideEffect === 7, "declaration");
print("evaluated literals ok");
