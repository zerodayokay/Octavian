// Why: Primitive patterns skip symbol dispatch, while object patterns can supply custom methods.
// What: Check all six String methods and propagation of errors from object hooks.
// How: Install throwing getters and exercise both paths under the same prototype changes.
// expect-exit: 0
// expect-stdout: primitive patterns ok
const marker = {};
const keys = [Symbol.match, Symbol.matchAll, Symbol.replace, Symbol.search, Symbol.split];
for (const proto of [Number.prototype, BigInt.prototype, Boolean.prototype, String.prototype]) {
    for (const k of keys) Object.defineProperty(proto, k, {get() { throw marker; }});
}
function check(cond) {
    if (!cond) throw new Error("string dispatch");
}
for (const pattern of [4, 4n, "4", true]) {
    const text = "a" + pattern + "b" + pattern;
    check(text.match(pattern).index === 1);
    check(Array.from(text.matchAll(pattern)).length === 2);
    check(text.replace(pattern, "X") === "aXb" + pattern);
    check(text.replaceAll(pattern, "X") === "aXbX");
    check(text.search(pattern) === 1);
    check(text.split(pattern).join(":") === "a:b:");
}
for (const method of ["match", "matchAll", "replace", "replaceAll", "search", "split"]) {
    let count = 0;
    const key = method === "replaceAll" ? Symbol.replace : Symbol[method];
    const pattern = { [key](s) { ++count; check(this === pattern && s === "a"); return "ok"; } };
    check("a"[method](pattern, "") === "ok" && count === 1);
    let caught = false;
    try { "a"[method](new String("a")); } catch (e) { caught = e === marker; }
    check(caught);
}
print("primitive patterns ok");
