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
// Implicit constructors add code records before the parsed bodies.
class A /* base */ { m() { return 1; } }
const D = class extends A { constructor() { super(); } #n = 2; };
class E extends D {}
class Static {
    static /* before */ async f() {}
    static() {}
}
function neighbor() { return 4; }
const sibling = () => 5;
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
check(String(A) === "class A /* base */ { m() { return 1; } }", "implicit base constructor");
check(String(A.prototype.m) === "m() { return 1; }", "method in class");
check(String(D) === "class extends A { constructor() { super(); } #n = 2; }", "explicit derived constructor");
check(String(E) === "class E extends D {}", "implicit derived constructor");
check(String(Static.f) === "async f() {}", "static modifier");
check(String(Static.prototype.static) === "static() {}", "static method name");
check(String(neighbor) === "function neighbor() { return 4; }", "unrelated function");
check(String(sibling) === "() => 5", "unrelated arrow");
check(String(f) === source, "dynamic code units");
check(Function.prototype.toString.call(arrow) === "x => /* exact */ 2*x", "other realm");
const proxy = new Proxy(f, {get() { throw new Error("proxy"); }});
check(Function.prototype.toString.call(proxy).includes("[native code]"), "proxy");
check(String(arrow.bind(null)).includes("[native code]"), "bound");
print("function source ok");
