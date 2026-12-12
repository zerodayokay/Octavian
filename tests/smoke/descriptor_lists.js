// Why: numeric storage widening must not change attributes or signed zeros.
// What: preserve keys and values until every descriptor has been converted.
// How: collect from proxy traps and force more than 4096 temporary roots.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: descriptor lists ok
function check(v, message) { if (!v) throw new Error(message); }
for (const key of ["0", "1", "2147483648", "4294967294", "4294967295", "name", Symbol()]) {
    for (const value of [100, -0, 1.25, NaN, 2 ** 32]) {
        const target = [];
        Object.defineProperties(target, { [key]: { value, enumerable: true, writable: true } });
        const desc = Object.getOwnPropertyDescriptor(target, key);
        check(desc.enumerable && desc.writable && !desc.configurable && Object.is(desc.value, value), "descriptor");
    }
}
const locked = Object.defineProperty({}, 0, { value: 0 });
let failed = false;
try { Object.defineProperties(locked, { 0: { value: -0 } }); }
catch (error) { failed = error instanceof TypeError; }
check(failed && Object.is(locked[0], 0), "signed zero");
const order = [];
const token = Symbol("last");
const fields = new Proxy({}, {
    ownKeys() { return ["b", "2", token]; },
    getOwnPropertyDescriptor(_, key) {
        $262.gc();
        order.push("check " + String(key));
        return { enumerable: true, configurable: true };
    },
    get(_, key) {
        $262.gc();
        order.push("get " + String(key));
        return { value: { key } };
    }
});
const receiver = new Proxy({}, {
    defineProperty(_, key, desc) {
        $262.gc();
        check(desc.value.key === key, "relocation");
        order.push("set " + String(key));
        return true;
    }
});
Object.defineProperties(receiver, fields);
check(order.join() === "check b,get b,check 2,get 2,check Symbol(last),get Symbol(last),set b,set 2,set Symbol(last)", "order");
const wide = {};
for (let i = 0; i < 1400; ++i) wide["item" + i] = { value: { i } };
wide.end = { get value() { $262.gc(); return 1; } };
const saved = Object.create(null, wide);
check(saved.end === 1 && saved.item0.i === 0 && saved.item1399.i === 1399, "spill");
print("descriptor lists ok");
