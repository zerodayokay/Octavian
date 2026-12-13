// Why: imports must observe getters in order and preserve the original exception.
// What: import attributes, TDZ-safe namespace descriptors and live bindings.
// How: combine static and dynamic requests with a collecting proxy trap.
// expect-args: --module --nursery=8
// expect-exit: 0
// expect-stdout: module attributes ok
import * as ns from "./fixtures/live.mjs";
function check(value, label) {
    if (!value) throw new Error(label);
}
const same = (name, v) => Reflect.defineProperty(ns, name, {value: v});
check(same("nan", NaN) && same("zero", -0) && !same("zero", 0), "SameValue");
check(Reflect.defineProperty(ns, "answer", {writable: true}), "no-op");
check(!Reflect.defineProperty(ns, "answer", {writable: false}), "read-only");
check(!Reflect.set({}, Symbol.toStringTag, "Module", ns), "tag set");
check(same(Symbol.toStringTag, "Module"), "tag define");
check(Object.seal(ns) === ns && Object.isSealed(ns), "seal");
for (let n = 0; n < 3; ++n) {
    try { Object.freeze(ns); throw new Error("freeze succeeded"); }
    catch (e) { check(e instanceof TypeError && !Object.isFrozen(ns), "freeze"); }
}
ns.increment();
check(same("answer", 42) && !same("answer", 41), "live binding");
const order = [];
const marker = {};
const path = "./fixtures/live.mjs";
const fail = promise => promise.then(() => { throw new Error("fulfilled"); }, e => e);
const attrs = new Proxy({}, {
    ownKeys() { return ["bad", Symbol(), "0", "last"]; },
    getOwnPropertyDescriptor(_, k) {
        order.push("has " + k);
        return {enumerable: true, configurable: true};
    },
    get(_, k) {
        order.push("get " + k);
        $262.gc();
        if (k === "last") throw marker;
        return k === "bad" ? null : "x";
    }
});
const bad = fail(import({toString() { order.push("spec"); return path; }},
    {get with() { order.push("with"); return attrs; }}));
check(order.join("/") === "spec/with/has bad/get bad/has 0/get 0/has last/get last", "order");
Promise.all([bad, fail(import(path, null)), fail(import(path, {with: {type: 0}})),
             import(path, {with: undefined})]).then(([a, b, c, live]) => {
    check(a === marker && b instanceof TypeError && c instanceof TypeError, "reject");
    check(live === ns && live.answer === 42, "identity");
    print("module attributes ok");
});
