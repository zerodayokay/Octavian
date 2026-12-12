// Why: A JavaScript string is a sequence of UTF-16 units, including lone surrogates.
// What: Exercise source compilation in eval, dynamic functions, realms and regexp literals.
// How: Build source at run time so the compiler receives the actual units, then force GC.
// expect-args: --proposals=ShadowRealm --nursery=8
// expect-exit: 0
// expect-stdout: dynamic source ok
function check(condition, label) {
    if (!condition) throw new Error(label);
}
const other = $262.createRealm();
const shadow = new ShadowRealm();
for (const c of ["\ud800", "\udfff", "x\udc00\ud800", "\ud800\udc00"]) {
    const source = "'" + c + "'";
    const literal = "/" + c + "/";
    check(eval(source) === c, "eval");
    check((0, eval)("//" + c + "\n" + source) === c, "indirect");
    check(eval(literal).source === c && eval(literal).test(c), "regexp");
    check(new Function("a = " + source, "return a")() === c, "parameter");
    check(new Function("return " + source)() === c, "body");
    check($262.evalScript(source) === c && other.evalScript(source) === c, "host");
    check(shadow.evaluate(source) === c, "shadow");
    const closure = eval("() => " + source);
    $262.gc();
    check(closure() === c, "closure");
}
let invalid = false;
try { eval("var \ud800 = 1"); } catch (e) { invalid = e instanceof SyntaxError; }
check(invalid, "invalid identifier");
print("dynamic source ok");
