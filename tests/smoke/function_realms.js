// Why: A callee, its newTarget and the caller can belong to different realms.
// What: Check globals and errors across builtins, proxy chains and bound constructors.
// How: Use two live peers, force collection in the prototype getter, and cross back.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: function realms ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
const a = $262.createRealm().global;
const b = $262.createRealm().global;
const getGlobal = a.Function("return globalThis");
check(getGlobal() === a && a.Function("return this")() === a, "callee global");
check(a.Function("fn", "return fn()")(function () { return this; }) === globalThis, "caller global");
let caught;
try { b.Function.prototype.apply.call(0, null, []); } catch (e) { caught = e; }
check(caught instanceof b.TypeError && !(caught instanceof TypeError), "callee TypeError");
const outer = a.eval("(class extends Object { constructor() { return null; } })");
try { new outer(); } catch (e) { caught = e; }
check(caught instanceof TypeError, "derived return TypeError");
const nt = new b.Function();
nt.prototype = 42;
let reads = 0;
const viaProxy = new Proxy(new Proxy(nt, {}), {
    get(target, key, receiver) {
        if (key === "prototype") {
            ++reads;
            $262.gc();
        }
        return Reflect.get(target, key, receiver);
    }
});
const bound = a.Function.prototype.bind.call(nt, null);
for (const [name, args] of [
    ["Array", [1, 2]], ["Uint32Array", [4]], ["Map", []], ["ArrayBuffer", [16]],
    ["Iterator", []], ["TypeError", ["bad"]], ["Date", [0]], ["RegExp", ["a"]]
]) {
    for (const target of [viaProxy, bound]) {
        const result = Reflect.construct(a[name], args, target);
        check(Object.getPrototypeOf(result) === b[name].prototype, name);
    }
}
check(reads === 8, "single observable read");
const dyn = Reflect.construct(a.Function, ["return globalThis"], bound);
check(Object.getPrototypeOf(dyn) === b.Function.prototype && dyn() === a, "dynamic prototype");
let revocable;
revocable = Proxy.revocable(nt, {
    get() {
        revocable.revoke();
        return null;
    }
});
let error;
try { Reflect.construct(Object, [], revocable.proxy); } catch (e) { error = e; }
check(error instanceof TypeError, "revoked newTarget");
for (const source of ["", "thisProbe = () => this;", "eval('1')"]) {
    const C = a.eval("var thisProbe; (class extends Object { constructor() {" + source + "} })");
    let missing;
    try { new C(); } catch (e) { missing = e; }
    check(missing instanceof ReferenceError, "caller realm for missing super");
}
check((new Function("return globalThis"))() === globalThis, "realm restored");
print("function realms ok");
