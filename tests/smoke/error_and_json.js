// Why: A stack assignment can re-enter through a proxy or own setter. A boxed
// BigInt must be unwrapped only after JSON replacers have seen the wrapper.
// What: Exercise proxy exceptions, collection, cross-realm homes and JSON order.
// How: Invoke the original setter directly and use a wrapper with hostile hooks.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: stack and json ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
const set = Object.getOwnPropertyDescriptor(Error.prototype, "stack").set;
function rejects(action, why) {
    let e;
    try { action(); } catch (error) { e = error; }
    check(e instanceof TypeError, why);
}
rejects(() => set.call(Error.prototype, "stack"), "home");
rejects(() => set.call({}, { toString() { throw 1; } }), "non-string");
rejects(() => set.call(Object.preventExtensions({}), "bad"), "non-extensible");
const peer = $262.createRealm().global;
const otherSet = Object.getOwnPropertyDescriptor(peer.Error.prototype, "stack").set;
let caught;
try { otherSet.call(peer.Error.prototype, "bad"); } catch (e) { caught = e; }
check(caught instanceof peer.TypeError, "setter realm");
const obj = {};
Object.defineProperty(obj, "stack", { value: "a", writable: true });
set.call(obj, "b");
check(obj.stack === "b" && Object.keys(obj).length === 0, "attributes");
let seen;
const accessor = { set stack(x) { seen = [this, x]; } };
set.call(accessor, "c");
check(seen[0] === accessor && seen[1] === "c", "own setter");
const calls = [];
const wrapped = new Proxy({}, {
    getOwnPropertyDescriptor() {
        calls.push("check");
        $262.gc();
    },
    defineProperty(target, key, d) {
        $262.gc();
        calls.push(key);
        return Reflect.defineProperty(target, key, d);
    }
});
set.call(wrapped, "d".repeat(100));
check(wrapped.stack === "d".repeat(100) && calls.join(",") === "check,stack", "trap order");
const token = {};
caught = null;
try { set.call(new Proxy({}, { getOwnPropertyDescriptor() { throw token; } }), "x"); }
catch (e) { caught = e; }
check(caught === token, "propagated trap");
const boxed = Object(123n);
boxed.valueOf = () => { throw token; };
rejects(() => JSON.stringify({ boxed }), "boxed bigint");
rejects(() => JSON.stringify(peer.Object(2n)), "other realm");
check(JSON.stringify([boxed], (k, x) => x === boxed ? "value" : x) === '["value"]', "replacer");
boxed.toJSON = () => 42;
check(JSON.stringify(boxed) === "42", "toJSON");
print("stack and json ok");
