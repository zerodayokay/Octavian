// Why: function strings can be property keys, including in dynamically
// compiled code. Printing the native fallback changes program behavior.
// What: exact syntax, CR line endings and source from a foreign realm.
// How: check byte ranges after collection and avoid observable name reads.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: function source ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
const keyed = { [ { m(){} }.m ](x) { return x; } };
const method = keyed["m(){}"];
check(method(7) === 7, "computed key");
Object.defineProperty(method, "name", {get() {throw new Error("getter");}});
check(String(method) === "[ { m(){} }.m ](x) { return x; }", "method syntax");
const source = "function\r// comment\rf(x) { return '" + "\uD800" + "'; }";
const f = eval("(" + source + ")");
const other = $262.createRealm().global;
const arrow = other.eval("/* λ */ (x => /* exact */ 2*x )");
$262.gc();
check(String(f) === source, "dynamic code units");
check(Function.prototype.toString.call(arrow) === "x => /* exact */ 2*x", "other realm");
const proxy = new Proxy(f, {get() { throw new Error("proxy"); }});
check(Function.prototype.toString.call(proxy).includes("[native code]"), "proxy");
check(String(arrow.bind(null)).includes("[native code]"), "bound");
print("function source ok");
